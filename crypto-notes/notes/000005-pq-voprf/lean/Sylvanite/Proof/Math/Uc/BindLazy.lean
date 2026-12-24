import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.BindLower
import Sylvanite.Proof.Math.Uc.BindNizk
import Sylvanite.Proof.Math.Final.LazyNear
/-! The world of keys of the lazy scheme is the typed world of keys. -/
open ENNReal
namespace Sylvanite.Final.Uc.Bind
open Function (partialInv)
open Bridge Hash Nizk Consts Pair Suite Seeding
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {α β σ τ Leak : Type}

abbrev inPk (q : (proofs C.hashes c k).pk.Q) : ZQ C c k := .inl (.inr (.inr q))

theorem _root_.Sylvanite.Pair.Still.pk {V : Pair (ZQ C c k) (ZR C c k) σ τ} {q} (h : V.Still (inPk q)) :
    (V.comap inPk).Still q := ⟨h.left, h.right⟩

/-- What the programs on typed queries need. -/
structure Typed (V : Pair (ZQ C c k) (ZR C c k) σ τ) : Prop where
  still : ∀ q, ¬ kept q → V.Still q
  extra : ∀ q, (∀ π, q = .kid2 π → ShortPk C k π) → V.Ok (extra q)
  near : (C.seeded c k).Near ((C.clCodec c).Wf c.l) (ShortPk C k) V.H V.H'
  prove : ∀ pk A w m r, (V.comap inPk).Ok ((proofs C.hashes c k).provePk pk A w m r)
  verify : ∀ pk A π, ShortPk C k π → (V.comap inPk).Ok ((proofs C.hashes c k).pk.verify pk A π)
  init : ∀ s, V.H (inPk (.inl (.init s))) = V.H' (inPk (.inl (.init s)))
  root : ∀ a b, V.H (inPk (.inl (.root a b))) = V.H' (inPk (.inl (.root a b)))
  chal : ∀ a, V.H (inPk (.inr (.chal 0 a))) = V.H' (inPk (.inr (.chal 0 a)))

namespace Typed
variable {V : Pair (ZQ C c k) (ZR C c k) σ τ}

theorem lbind {p : (C.full c k).M α} {f : α → (C.full c k).M β} (h : V.Ok ((C.seeded c k).lift p))
    (hf : ∀ a ∈ (p.eval (induced V.H')).support, V.Ok ((C.seeded c k).lift (f a))) :
    V.Ok ((C.seeded c k).lift (p >>= f)) := by
  rw [Seeding.lift, Comp.subst_bind]
  exact h.bind' fun a e => hf a (eval_lift V.H' p ▸ e)

theorem lpk {p : Comp (proofs C.hashes c k).pk.Q (proofs C.hashes c k).pk.R α}
    (h : (V.comap inPk).Ok p) : V.Ok ((C.seeded c k).lift (liftPk p)) := by
  unfold Seeding.lift Suite.liftPk; erw [subst_subst]; exact Ok.comap h

variable (t : Typed V)
include t

theorem expA (ρ) : V.Ok ((C.seeded c k).lift (Suite.hash (.expA ρ))) :=
  (Ok.ask (t.still (.inl (.inl (.expA ρ))) nofun).quiet (t.near.hash _ nofun)).bind fun _ => .pure _

theorem kid (pk) {π} (e : ShortPk C k π) : V.Ok ((C.seeded c k).lift (Suite.hash (.kid pk π))) :=
  Ok.bind ((t.extra (.kid1 pk) nofun).bind fun d => (t.extra (.kid2 π) (by rintro _ ⟨⟩; exact e)).bind
    fun d' => t.extra (.kid0 d d') nofun) fun _ => .pure _

theorem checkKey (pk) {π} (e : ShortPk C k π) :
    V.Ok ((C.seeded c k).lift ((C.full c k).checkKey pk π)) := by
  refine lbind (t.expA _) fun r _ => ?_
  split
  · refine lbind (lpk (t.verify _ _ _ e)) fun b _ => ?_
    split
    · exact lbind (t.kid _ e) fun _ _ => .pure _
    · exact .pure _
  · exact .pure _

theorem keyAttempt (x) : V.Ok ((C.seeded c k).lift ((C.seeded c k).keyAttempt x)) := by
  refine lbind (t.expA _) fun r _ => ?_
  split
  · dsimp only
    split
    · exact .pure _
    split
    · refine lbind (lpk (t.prove _ _ _ _ _)) fun o ho => ?_
      split
      · rw [eval_liftPk] at ho
        exact lbind (t.kid _ (t.near.okPk _ _ _ _ _ _ _ ho)) fun _ _ => .pure _
      · exact .pure _
    · exact .pure _
  · exact .pure _

theorem keyGen (s) : V.Ok ((C.seeded c k).keyGen s) := by
  refine Ok.bind ((Ok.forFin fun a => t.extra (.kseed a _) nofun).bind fun σ =>
    .forFin fun a => t.extra (.ktape (σ a)) nofun) fun ts => ?_
  induction List.finRange (C.full c k).P.keyTries with
  | nil => exact .pure _
  | cons a l ih =>
    refine lbind (lbind (t.keyAttempt _) fun _ _ => .pure _) ?_
    rintro (_ | _) -
    exacts [ih, .pure _]

theorem evaluate (sk tag) {r : (C.full c k).Request} (e : (C.clCodec c).Wf c.l r.π) :
    V.Ok ((C.seeded c k).lift ((C.full c k).evaluate sk tag r)) := by
  refine Ok.still (Within.subst (p := fun q => Pair.Within V.Still ((C.seeded c k).base q)) ?_ fun _ e => e)
    (Near.lift (t.near.evaluate sk tag e))
  refine (Within.ask (.ask (t.still _ nofun))).bind fun _ => ?_
  split
  · refine Within.bind ((Within.all (p := fun _ => True) (fun _ => trivial) _).subst
      fun q _ => .ask (.ask (t.still (.inl (.inr (.inl q))) nofun))) fun _ => ?_
    split
    · refine Within.map ?_ _
      unfold Suite.respond; dsimp only; split
      · exact .pure _
      · exact (Within.ask (.ask (t.still _ nofun))).bind fun _ => .pure _
    · exact .pure _
  · exact .pure _

theorem extract (W) (E : Entries C c k) (pk) : V.Ok (E.extract W pk) := by
  unfold Entries.extract; split
  · exact .pure _
  · rename_i pk π _
    refine lpk (Ok.bind ?_ fun a => Ok.bind ?_ fun b => Ok.bind ?_ fun _ => .pure _)
    · exact Ok.ask (t.still (inPk (.inl (.init pk))) Bool.false_ne_true).pk.quiet (t.init _)
    · exact Ok.ask (t.still (inPk (.inl (.root a π.rt))) Bool.false_ne_true).pk.quiet (t.root _ _)
    · exact Ok.ask (t.still (inPk (.inr (.chal 0 b))) Bool.false_ne_true).pk.quiet (t.chal _)
end Typed

variable {T : Final.Setting C (proofs C.hashes c k)} {Y : Parties C (proofs C.hashes c k) Leak}
  (f : ProofFits c k) (s : C.Small c k)

theorem partialInv_some {A B : Type} {g : A → B} {b a} (e : partialInv g b = some a) : b = g a := by
  unfold partialInv at e; split at e
  · rename_i h; cases e; exact h.choose_spec.symm
  · cases e

include f s in
theorem Typed.runs [pl : Plainly T Y] (hW : T.W = C.wire c k) {X : Pair (TQ' C c k) (TR' C c k) σ τ}
    (t : Typed (X.comap Sum.inr)) (str : ∀ b, X.Ok (Comp.ask (.inl b)))
    (kg : ∀ s, (X.comap Sum.inr).Ok (Y.keyGen s)) (up : ∀ k b, (X.comap Sum.inr).Ok (Y.upkeep k b)) :
    Mirrors T Y X := by
  have r : ∀ {α} {p : (C.seeded c k).M α}, (X.comap Sum.inr).Ok p → X.Ok (liftR p) := Ok.comap
  obtain ⟨_, ev⟩ := pl.validate
  obtain ⟨_, el⟩ := pl.load
  obtain ⟨_, ee⟩ := pl.blindEval
  refine ⟨str, fun seed => ?_, fun _ => (r (up _ _)).map _, fun sk tag q => ?_, fun pk ref => ?_,
    fun sh ref => ?_, fun E pk => r (t.extract _ _ _), fun _ _ => ?_⟩
  · unfold ty typed; dsimp only; split
    · exact .pure _
    refine r (Ok.bind' (kg _) ?_)
    rintro ⟨l, _ | ⟨a, g⟩⟩ ho
    · exact .pure _
    have := cut_pk T.fits f s (keyGen_val (T := T) ho)
    exact (t.extra (.kid2 g.π) (by rintro _ ⟨⟩; exact ⟨this.2.2, this.2.1⟩)).bind fun _ => .pure _
  · unfold ty typed; dsimp only; rw [ee]
    refine r (Ok.map ?_ _)
    unfold wEvaluate; split
    · rename_i e; rw [hW] at e
      exact (t.evaluate _ _ (wf_of_cut_req T.fits f (partialInv_some e)).1).map _
    · exact .pure _
  · unfold ty typed; dsimp only; rw [ev]
    refine (r (Ok.map ?_ _)).map _
    unfold wValidate; split
    · rename_i e; rw [hW] at e
      exact t.checkKey _ (wf_of_cut_pk T.fits f (partialInv_some e))
    · exact .pure _
  · unfold ty typed; dsimp only; rw [el]
    refine (r (Ok.map ?_ _)).map _
    unfold loadShort; split
    · exact .pure _
    refine (t.expA _).bind fun _ => ?_
    split
    · exact ((t.extra (.kid1 _) nofun).bind fun d => t.extra (.kid0 d _) nofun).bind fun _ => .pure _
    · exact .pure _
  · rename_i a b
    have := t.still (.inl (.inl (.ht a b))) nofun
    exact ⟨this.left, this.right⟩

theorem within_used {p : Bytes → Prop} {q : Comp Bytes (RB Bytes Block) α} (h : Pair.Within p q) :
    Pair.Within p (q.subst askUsed) := h.subst fun b e => by
  unfold askUsed; split
  exacts [.ask e, .pure _]

theorem within_nonce {p : Bytes → Prop} {B dom g h n} (e : ∀ j, p (nonceAt dom h n j)) :
    Pair.Within p (askNonce B dom g h n) := by
  have u : ∀ j, Pair.Within p (askUsed (nonceAt dom h n j)) := fun j => by
    unfold askUsed; split
    exacts [.ask (e j), .pure _]
  have b : ∀ m, Pair.Within p (askBlocks (nonceAt dom h n) m) := fun m => by
    induction m with
    | zero => exact .pure _
    | succ m ih => exact ih.bind fun _ => (u m).map _
  refine (u 0).bind fun _ => ?_
  dsimp only; split
  · exact (b _).bind fun _ => .pure _
  · exact .pure _

theorem read_used {β : Bridge Bytes Block (ZQ C c k) (ZR C c k)} {q} (e : ∀ i, Used (β.enc ⟨q, i⟩)) :
    (β.read q).subst askUsed = β.read q := by
  rw [Bridge.read, subst_map]; congr 1
  induction (Finset.univ : Finset (β.I q)).toList with
  | nil => rfl
  | cons i l ih =>
    simp only [readList, subst_query, askUsed, if_pos (e i), subst_map, ih]; rfl

theorem keep_kind (hE : T.E = proofBytes T.fits f) {b} (e : keep T.β b) :
    kindOf b ∈ [0, 0x82, 0x83, 0xbf] := by
  unfold Final.Setting.β at e
  rw [hE] at e
  obtain ⟨x, hx, e⟩ := (Option.any_eq_true ..).1 e
  obtain rfl := Bridge.dec_eq_some _ hx
  clear hx
  have kd : ∀ {b j i}, j < 64 → i < 2 ^ 32 → wordAt b 0 = tag (C.dom 0x80 + j) i → kindOf b = 0x80 + j :=
    fun hj hi e => kindOf_eq T.fits.id (by omega) hi (e.trans (C.tag_dom 0x80 _ _))
  obtain ⟨q, u⟩ := x
  have xk : ∀ x, (C.xTag _ x).1 = 0 → kindOf (C.xEnc _ (proofBytes T.fits f).w x) ∈ [0, 0x82, 0x83, 0xbf] :=
    fun x e => by
      rw [kindOf_eq T.fits.id (by omega) (xTag_mem _ T.fits x).2 (C.wordAt_xEnc _ _ x), e]; decide
  match q, u, e with
  | .inr (.kid0 a b), u, _ => exact xk ⟨.kid0 a b, u⟩ rfl
  | .inr (.kid1 a), u, _ => exact xk ⟨.kid1 a, u⟩ rfl
  | .inr (.kid2 a), u, _ => exact xk ⟨.kid2 a, u⟩ rfl
  | .inl (.inr (.inr (.inl (.leaf i v)))), u, _ =>
    change kindOf (Option.getD (Wire.hashStr (C.pkCodec k).toWire (.leaf i v)) _) ∈ _
    rw [Wire.hashStr]; split
    · exact kd (j := 2) (by omega) ‹_› (wordAt_zero ..) ▸ by decide
    · exact kd (j := 63) (i := 0) (by omega) (by omega) (wordAt_zero ..) ▸ by decide
  | .inl (.inr (.inr (.inl (.node i a b)))), u, _ =>
    change kindOf (Option.getD (Wire.hashStr (C.pkCodec k).toWire (.node i a b)) _) ∈ _
    rw [Wire.hashStr]; split
    · exact kd (j := 3) (by omega) ‹_› (wordAt_zero ..) ▸ by decide
    · exact kd (j := 63) (i := 0) (by omega) (by omega) (wordAt_zero ..) ▸ by decide

theorem single_of_eq (hE : T.E = proofBytes T.fits f) : Single T := by
  unfold Single Final.Setting.β
  rw [hE]
  rintro ((_ | _ | (_ | _ | _ | _ | _) | _) | (_ | _ | _ | _ | _ | _ | _ | _)) e <;>
    first | exact ⟨(), fun _ => rfl, fun _ => rfl⟩ | cases e

open Classical in
include s in
theorem typed_lazy (z : LazyFits c k) (hE : T.E = proofBytes T.fits f) (O) :
    Typed ((pair T O (lazyRead T.β) (lazyFn O T.β) (eval_lazyRead O T.β)).comap Sum.inr) := by
  have hS := single_of_eq f hE
  have hβ : T.β = bridge T.fits (proofBytes T.fits f) := by rw [← hE]; rfl
  haveI := countable_of_st (fun _ => rfl) (stPk_inj T.fits)
  haveI : NeZero k.B := ⟨f.Bk⟩
  set V := (pair T O (lazyRead T.β) (lazyFn O T.β) (eval_lazyRead O T.β)).comap Sum.inr with hV
  have st : ∀ q, ¬ kept q → V.Still q := fun q hq => by
    have nonce : ∀ sys, sys = 0x40 ∨ sys = 0x80 → ∀ h n j, ¬ keep T.β (nonceAt (domOf C sys) h n j) :=
      fun sys hs h n j e => by
        have := keep_kind f hE e
        rw [kindOf_eq (b := nonceAt (domOf C sys) h n j) T.fits.id (k := sys + 6) (i := 0) (by omega) (by omega)
          ((wordAt_zero ..).trans (C.tag_dom sys 6 0))] at this
        rcases hs with rfl | rfl <;> simp at this
    have : (pair T O (lazyRead T.β) (lazyFn O T.β) (eval_lazyRead O T.β)).Still (.inr q) := by
      refine still hq ?_
      rcases q with (_ | (_ | _ | _) | (_ | _ | _)) | _
      any_goals exact within_used (within_read hq)
      exacts [within_nonce (nonce _ (.inl rfl) _ _), within_nonce (nonce _ (.inr rfl) _ _)]
    exact ⟨this.left, this.right⟩
  have kp : ∀ q, kept q → lazyRead T.β (.inr q) = (T.β.read q).subst askUsed →
      (∀ i, Used (T.β.enc ⟨q, i⟩)) → V.Ok (Comp.ask q) := fun q hq e u l l' r => by
    have := ok_kept (O := O) (hF := eval_lazyRead O T.β) hS hq (e.trans (read_used u)) l l' r
    simp only [run_ask] at this ⊢; exact this
  have near : (C.seeded c k).Near ((C.clCodec c).Wf c.l) (ShortPk C k) V.H V.H' := by
    have := lazy_near O T.fits f s z
    rw [← hβ] at this; exact this
  have npk : Near (Raw.grind k.g) (Raw.pos k.g k.logD k.l) (fun i m => ((C.pkCodec k).msg i m).isSome)
      (fnOracle fun q => lazyFn O T.β (.inr (inPk q))) (fnOracle fun q => T.β.typedFn O (inPk q)) := by
    rw [hβ]
    exact wire_near O (pkCodec_ok T.fits f).inj z.pk.1 z.pk.2.1 (fun _ => rfl)
      (fun _ _ => used_pk T.fits s) (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have fpk : ∀ A, ((k.tail C.hashes).iop.comap (·, A)).Fit
      fun i m => ((C.pkCodec k).msg i m).isSome := fun A =>
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z.pk.2.2), show 3 ≤ _ by decide, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2,
      fun st W r => TailB.msg_isSome (k.tail C.hashes) rfl k.bits (st, A) W r⟩
  have st' : ∀ q, ¬ kept (inPk q) → (V.comap inPk).Still q := fun q e => ⟨(st _ e).left, (st _ e).right⟩
  have kp' : ∀ q, kept (inPk (.inl q)) → ((C.pkCodec k).toWire.hashStr q).isSome →
      (V.comap inPk).Ok (Comp.ask (.inl q)) := fun q e u l l' r => by
    have := kp _ e rfl (by
      rw [hβ]; intro i
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 u
      change Used (Option.getD (Wire.hashStr _ q) _)
      rw [hb]; exact used_pk T.fits s (B := k.B) (x := ⟨.inl q, ()⟩) hb) l l' r
    rw [run_ask, run_ask] at this; erw [run_ask, run_ask]; exact this
  have tr : Tree (V.comap inPk) :=
    ⟨fun i hi v => kp' _ rfl (by rw [Wire.hashStr, if_pos hi]; rfl),
      fun i hi a b => kp' _ rfl (by rw [Wire.hashStr, if_pos hi]; rfl),
      fun _ => st' _ nofun, fun _ _ => st' _ nofun, fun _ _ _ => st' _ nofun, fun _ => st' _ nofun⟩
  refine ⟨st, fun q e => ?_, near, fun pk A w m r => tr.prove npk (fpk A) _ _ _, fun pk A π w => ?_,
    npk.init, npk.root, npk.chal 0 (by omega)⟩
  · by_cases hq : kept (.inr q : ZQ C c k)
    · refine kp _ hq rfl ?_
      rw [hβ]
      exact fun i => used_xEnc T.fits s ⟨q, i⟩ fun π _ e' => (e π (congrArg Sigma.fst e')).2
    · exact .ask (st _ hq).quiet (near.extra q e)
  · change Pair.Ok _ (if π.msgs.length = _ then _ else _)
    erw [if_pos w.1.len]; exact tr.verify npk (fpk A) _ w.1.len w.1.msg w.1.nonce

/-- The pair of oracles of the lazy scheme, on typed queries. -/
noncomputable abbrev lazyPair (T : Final.Setting C (proofs C.hashes c k)) (O) :=
  (pair T O (lazyRead T.β) (lazyFn O T.β) (eval_lazyRead O T.β)).comap Sum.inr

theorem lowers_lazy_of [Plainly T Y] (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k)
    (hE : T.E = proofBytes T.fits f) (hw : T.wcl = (C.clCodec c).words) (hL : T.Lens)
    (h : ∀ O, Typed (lazyPair T O) → (∀ s, (lazyPair T O).Ok (Y.keyGen s)) ∧
      ∀ k b, (lazyPair T O).Ok (Y.upkeep k b)) : Lowers T Y (lazyRead T.β) :=
  lowers_of hL (fun _ => rfl) fun O =>
    have t := typed_lazy f s z hE O
    ⟨_, eval_lazyRead O T.β, t.runs f s (by unfold Final.Setting.W; rw [hE, hw]; rfl)
      (fun _ => ok_str (single_of_eq f hE) rfl) (h O t).1 (h O t).2⟩

instance : Plainly T (attempts T.W) where
  validate := ⟨0, fun _ => rfl⟩
  load := ⟨0, fun _ => rfl⟩
  blindEval := ⟨0, fun _ _ _ => rfl⟩
  det s := (Fresh.det_keyGen T s).map _
  log L s o e := by
    obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 ((Log.evalLog_map ..).symm.trans e); exact e'
  val H s := congrArg (val H) ((Functor.map_map (fun x => (0, x)) Prod.snd _).trans (id_map _))
  costs := ⟨_, _, _, _, T.costs.weaken (Nat.le_succ _) le_rfl le_rfl le_rfl le_rfl le_rfl⟩

theorem lowers_lazy (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k)
    (hE : T.E = proofBytes T.fits f) (hw : T.wcl = (C.clCodec c).words) (hL : T.Lens) :
    Lowers T (attempts T.W) (lazyRead T.β) :=
  lowers_lazy_of f s z hE hw hL fun _ t => ⟨fun _ => (t.keyGen _).map _, fun _ _ => .pure _⟩

end Sylvanite.Final.Uc.Bind

namespace Sylvanite.Suites
open Final Final.Uc.Bind
protected theorem _root_.Sylvanite.SuiteId.lowers_lazy (s : SuiteId) : Lowers s.setting (attempts s.setting.W) (lazyRead s.setting.β) :=
  lowers_lazy s.proofFits s.small s.lazyFits rfl rfl s.setting_lens
end Sylvanite.Suites
