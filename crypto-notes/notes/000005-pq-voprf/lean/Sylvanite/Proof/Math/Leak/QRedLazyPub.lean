import Sylvanite.Proof.Math.Quantum.SeekLazy
import Sylvanite.Proof.Math.Quantum.LeakInst
import Sylvanite.Spec.Math.Leak.QPrfTell
import Sylvanite.Proof.Math.Leak.QPrfDefs
/-! The parties with leakage, as programs, do not depend on answers that they do not use. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Final
open Sylvanite.Comp hiding pure

namespace Nizk
open Merkle
variable {T : Type} {RT : T → Type} {St Wit Coins Msg Part Leaf X : Type}
  {P : Iop St Wit Coins Msg Part Leaf X} (shown : St → List Msg → List X → Words) {tried : X → Words}
  {enc : ℕ → Msg → Prop} {H H' : ∀ q, Ans St Msg Leaf Digest X q}
  (h : Near P.grind P.pos enc ⟨fun q => H (.inl q), fun q => H (.inr q)⟩
    ⟨fun q => H' (.inl q), fun q => H' (.inr q)⟩) (hf : P.Fit enc)
  (ht : ∀ d, ∀ n < 2 ^ 32, P.grind (H' (.inr (.query d n))) →
    tried (H (.inr (.query d n))) = tried (H' (.inr (.query d n))))
  {ι ι' : ∀ q, Comp T RT (Ans St Msg Leaf Digest X q)}
  (e : ∀ q, H (.inl q) = H' (.inl q) → ι (.inl q) = ι' (.inl q))
  (x : ∀ q, ι (.inr q) = .pure (H (.inr q))) (x' : ∀ q, ι' (.inr q) = .pure (H' (.inr q)))

include h hf e x x' in
theorem roundsL_prog (st w c r h₀ xs) (hr : xs.length + r ≤ P.n) :
    P.roundsL shown ⟨fun q => ι (.inl q), fun q => ι (.inr q)⟩ st w c r h₀ (P.transcript st w c xs) xs =
      P.roundsL shown ⟨fun q => ι' (.inl q), fun q => ι' (.inr q)⟩ st w c r h₀
        (P.transcript st w c xs) xs := by
  induction r generalizing h₀ xs with
  | zero => rfl
  | succ r ih =>
    have := hf.n
    simp only [Iop.roundsL]
    rw [x, x', show H (.inr (.chal xs.length h₀)) = H' _ from h.chal _ (by omega) _]
    simp only [← pure_def, pure_bind]
    split
    · rename_i hk
      rw [← P.transcript_concat] at hk ⊢
      rw [e _ (h.absorb _ (by omega) _ _ (hf.msg _ _ _ _ _ (by simp) (by omega) hk))]
      congr 1; funext a
      rw [ih _ _ (by simp; omega)]
    · rfl

include x in
theorem findNonceL_prog (h₀ r s) :
    P.findNonceL ⟨fun q => ι (.inl q), fun q => ι (.inr q)⟩ h₀ r s =
      .pure (P.findNonceL (m := Id) ⟨fun q => H (.inl q), fun q => H (.inr q)⟩ h₀ r s) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    simp only [Iop.findNonceL, id_bind]
    rw [x]
    simp only [← pure_def, pure_bind]
    split
    · rfl
    · rw [ih]; rfl

include h hf ht e x x' in
theorem proveL_prog (st w c) : (P.proveL shown tried romOracle st w c).subst ι =
    (P.proveL shown tried romOracle st w c).subst ι' := by
  have r : ∀ ι : ∀ q, Comp T RT (Ans St Msg Leaf Digest X q), Oracle.Rel
      (Sim.ofHom (fun x => x.subst ι) (fun _ => rfl) fun _ _ => subst_bind ..) romOracle
      ⟨fun q => ι (.inl q), fun q => ι (.inr q)⟩ := fun _ => ⟨fun _ => subst_ask .., fun _ => subst_ask ..⟩
  refine ((r ι).proveL shown st w c).trans (Eq.trans ?_ ((r ι').proveL shown st w c).symm)
  have hN := hf.logN
  simp only [Iop.proveL, Iop.hashLeaves]
  rw [e _ (h.init _), mapM_prog (g := fun y => ι' (.inl (.leaf (2 ^ P.logN + y) (P.leaf st w c y))))
    fun i hi => e _ (h.leaf _ (by have := List.mem_range.1 hi; omega) _)]
  congr 1; funext h₀; congr 1; funext ds
  rw [build_prog (N := 2 ^ 32) (g := fun i a b => ι' (.inl (.node i a b)))
    (fun i hi => by funext a b; exact e _ (h.node i hi a b)) _ (by omega)]
  congr 1; funext t
  rw [e _ (h.root _ _)]
  congr 1; funext h₁
  have e3 := roundsL_prog shown h hf e x x' st w c P.n h₁ [] (by simp)
  erw [e3]
  congr 1; funext o
  rcases o with ⟨l, _ | ⟨h₂, ms, xs⟩⟩
  · rfl
  have e4 := h.findNonceL ht h₂ P.maxNonce 0 (by simpa using hf.nonce)
  dsimp only
  rw [findNonceL_prog x, findNonceL_prog x']
  simp only [← pure_def, pure_bind]
  generalize P.findNonceL (m := Id) ⟨fun q => H (.inl q), fun q => H (.inr q)⟩ h₂ _ _ = a at e4 ⊢
  generalize P.findNonceL (m := Id) ⟨fun q => H' (.inl q), fun q => H' (.inr q)⟩ h₂ _ _ = a' at e4 ⊢
  rcases a with ⟨g, _ | ⟨n, y⟩⟩ <;> rcases a' with ⟨g', _ | ⟨n', y'⟩⟩ <;> try cases e4
  · rfl
  simp only [Prod.map, id, Option.map_some, Prod.mk.injEq, Option.some.injEq] at e4
  obtain ⟨rfl, rfl, e5, e6⟩ := e4
  dsimp only
  rw [e5, e6]
end Nizk

namespace Final
open Leak QPrfL
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Y : Type} {RY : Y → Type}

theorem _root_.Sylvanite.SameP.firstL {Q T α : Type} {R : Q → Type} {ι ι' : ∀ q, Comp Y RY (R q)}
    {c : T → Comp Q R (Words × Option α)} (h : ∀ t, SameP ι ι' (c t)) (ts) :
    SameP ι ι' (Leak.firstL c ts) := by
  induction ts with
  | nil => exact .pure _
  | cons t ts ih => exact (h t).bind fun | (_, none) => ih.map _ | (_, some _) => .pure _

/-- What the two functions must share for the provers with leakage and for `kept`. -/
structure ProgAlikeL (L : N.Shows) (kept : Kept C N) (W : (C.suite N).Codec) (okCl okPk)
    (shut : N.cl.Q → Prop) (H H' : ∀ q, TR C N q) : Prop extends ProgAlike W okCl okPk shut H H' where
  ok : L.Ok
  shows : NearShows L (fun q => H (.inr q)) fun q => H' (.inr q)
  proveL : ∀ {Y : Type} {RY : Y → Type} {ι ι' : ∀ q, Comp Y RY (N.cl.R q)},
    HandC shut (fun q => H (.inr (.inl (.inr (.inl q))))) (fun q => H' (.inr (.inl (.inr (.inl q)))))
      ι ι' → ∀ st K w m r, SameP ι ι' (L.proveCl st K w m r)
  detL : ∀ pk A w m r, (L.provePk pk A w m r).Det
  kept : ∀ {Y : Type} {RY : Y → Type} {ι ι' : ∀ q, Comp Y RY (TR C N q)}, HandK H H' ι ι' →
    ∀ pk π p, okPk π → SameP (ProgAlike.sh ι) (ProgAlike.sh ι') (kept pk π p)

namespace ProgAlikeL
open ProgAlike
variable {L : N.Shows} {kept : Kept C N} {W : (C.suite N).Codec} {okCl okPk shut} {H H' : ∀ q, TR C N q}
  (z : ProgAlikeL L kept W okCl okPk shut H H') {ι ι' : ∀ q, Comp Y RY (TR C N q)} {α : Type}
include z

theorem okPkL {pk A w m r l π} (ho : (l, some π) ∈ ((L.provePk pk A w m r).eval
    fun q => H' (.inr (.inl (.inr (.inr q))))).support) : okPk π := by
  have := (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨_, ho, rfl⟩
  erw [← eval_map, z.ok.pk] at this
  exact z.near.okPk _ _ _ _ _ _ _ this

section Key
variable (h : HandK H H' ι ι')
include h

theorem keyAttempt (t) : SameP (sh ι) (sh ι') (Leak.keyAttempt L t) ∧
    ((Leak.keyAttempt L t).subst (sh ι')).Ends fun o => ∀ k, o.2 = some k → okPk k.π := by
  unfold Leak.keyAttempt
  refine ⟨(z.toProgAlike.hsh h _).bind fun r => ?_, ?_⟩
  · dsimp only
    iterate 2 (split <;> try exact .pure _)
    cases (C.seeding N).keyProver t with
    | none => exact .pure _
    | some p =>
      dsimp only
      split
      · exact .pure _
      obtain ⟨a, b⟩ := ProgAlike.onPk h (z.detL ..) (z.shows.pk ..)
      refine a.bind' b fun ⟨l, o⟩ ho => ?_
      rcases o with _ | π
      · exact .pure _
      · exact (z.toProgAlike.kid h _ (z.okPkL ho)).bind fun _ => .pure _
  · rw [Comp.subst_bind]
    refine Ends.bind' _ fun r => ?_
    dsimp only
    iterate 2 (split <;> try exact .pure _ nofun)
    cases (C.seeding N).keyProver t with
    | none => exact .pure _ nofun
    | some p =>
      dsimp only
      split
      · exact .pure _ nofun
      rw [Comp.subst_bind]
      refine (ProgAlike.onPk h (z.detL ..) (z.shows.pk ..)).2.bind fun ⟨l, o⟩ ho => ?_
      rcases o with _ | π
      · exact .pure _ nofun
      · dsimp only; rw [Comp.subst_bind]
        exact Ends.bind' _ fun _ => .pure _ (by rintro _ ⟨⟩; exact z.okPkL ho)

theorem keyGenL (s) : SameP (ProgAlike.zh ι) (ProgAlike.zh ι') (Leak.keyGen L s) ∧
    ((Leak.keyGen L s).subst (ProgAlike.zh ι')).Ends fun o => ∀ k, o.2 = some k → okPk k.2.π := by
  have l : ∀ (ts : Fin P.keyTries → (C.seeding N).KT) l,
      ((Leak.firstL (fun a => Prod.map id (Option.map (a, ·)) <$> Leak.keyAttempt L (ts a)) l).subst
        (sh ι')).Ends fun o => ∀ k, o.2 = some k → okPk k.2.π := fun ts l => by
    induction l with
    | nil => exact .pure _ nofun
    | cons a l ih =>
      simp only [Leak.firstL, Comp.subst_bind, bind_map_left]
      refine (z.keyAttempt h _).2.bind ?_
      rintro ⟨w, _ | k⟩ hk
      · dsimp only [Prod.map, Option.map]
        rw [subst_map]
        exact ih.bind fun o ho => .pure _ ho
      · exact .pure _ (by rintro _ ⟨⟩; exact hk _ rfl)
  refine ⟨SameP.bind ((SameP.forFin fun a => z.toProgAlike.x h (.kseed a _)).bind fun σ =>
    .forFin fun a => z.toProgAlike.x h (.ktape (σ a))) fun ts =>
      lift (.firstL (fun _ => (z.keyAttempt h _).1.map _) _), ?_⟩
  erw [Leak.keyGen, Comp.subst_bind]
  refine Ends.bind' _ fun ts => ?_
  erw [keyGenOn, Seeding.lift, subst_subst]
  exact l ts _

variable (Good : P.PkWit → Prop)

theorem keyGenK (s) : SameP ι ι' ((typed W (partiesK L W) Good).keyGen s) := by
  simp only [Final.typed]; split
  · exact .pure _
  refine typ (SameP.bind' (p := fun o => ∀ k, o.2 = some k → okPk k.2.π)
    ((z.keyGenL h _).1.bind ?_) ?_ fun ⟨l, o⟩ e => ?_)
  · rintro ⟨g, _ | k⟩
    exacts [.pure _, (lift ((z.toProgAlike.hsh h _).map _)).map _]
  · erw [Comp.subst_bind]
    refine (z.keyGenL h _).2.bind ?_
    rintro ⟨g, _ | k⟩ hk
    · exact .pure _ nofun
    · dsimp only [Option.elim]
      rw [subst_map]
      exact Ends.bind' _ fun _ => .pure _ (by rintro _ ⟨⟩; exact hk _ rfl)
  rcases o with _ | ⟨a, sk⟩
  · exact .pure _
  · exact (z.toProgAlike.x h _ (by rintro _ ⟨⟩; exact e _ rfl)).bind fun _ => .pure _

theorem makeK : SameP ι ι' (typed W (partiesK L W) Good).make :=
  (SameP.coin _).bind (z.keyGenK h Good)

theorem own (pk) {π} (e : okPk π) : SameP (sh ι) (sh ι')
    (Leak.own L kept pk π >>= fun g => code g <$> loadShown pk) := by
  refine SameP.bind ((SameP.coin _).bind fun ts =>
    (SameP.firstL (fun t => (z.keyAttempt h t).1.map _) _).bind fun r => ?_)
    fun _ => ((z.toProgAlike.hsh h _).map _).map _
  split
  exacts [(z.kept h _ _ _ e).map _, .pure _]

theorem validate (pk r) : SameP ι ι' ((typed W (parties L W) Good).validate pk r) :=
  (typ ((z.toProgAlike.wValidate h pk).map _)).map _

theorem stored (b r) : SameP ι ι' ((typed W (parties L W) Good).stored b r) := by
  refine (typ (SameP.map ?_ _)).map _
  unfold loadShort; split
  · exact .pure _
  refine (lift (z.toProgAlike.hsh h _)).bind fun r => ?_
  split
  · exact SameP.bind ((z.toProgAlike.x h (.kid1 _)).bind fun _ => z.toProgAlike.x h (.kid0 ..))
      fun _ => .pure _
  · exact .pure _

theorem finish (st r) : SameP ι ι' ((Leak.clientSim L W Good).finish st r) :=
  (z.toProgAlike.finish h Good st r).map _

theorem reply (st) : SameP ι ι' ((Leak.echo L W Good).reply st) := z.toProgAlike.reply h Good st

theorem afterTag (r t n l) : SameP ι ι' (Leak.afterTag W r t n l) := by
  unfold Leak.afterTag; split
  exacts [(typ (lift (z.toProgAlike.hsh h _))).map _, .pure _]

theorem verdict (r t n m b) : SameP ι ι' ((Leak.lastT L W Good).verdict r t n m b) := by
  simp only [Leak.lastT]; split
  exacts [(z.afterTag h ..).map _, .pure _]
end Key

variable (h : Hand shut H H' ι ι') (Good : P.PkWit → Prop)
include h

theorem start (k t l) : SameP ι ι' ((Leak.clientSim L W Good).start k t l) := by
  simp only [Leak.clientSim]; split
  swap; · exact .pure _
  split
  · exact .pure _
  refine (typ (lift ((z.toProgAlike.hsh h.toHandK _).bind fun r => ?_))).map _
  split
  swap; · exact .pure _
  refine (SameP.coin _).bind fun _ =>
    (ProgAlike.onCl (SameP.firstL (fun t => SameP.map ?_ _) _)).bind fun _ => .pure _
  unfold Leak.attempt; split
  swap; · exact .pure _
  dsimp only; split
  swap; · exact .pure _
  refine (z.proveL (handC h) ..).bind fun o => ?_
  split <;> exact .pure _

theorem again (pk t q r) : SameP ι ι' ((Leak.echo L W Good).again pk t q r) := by
  have := (z.toProgAlike.again h Good pk t q r).map fun o => (((0, []) : Leak.Shown), o.2)
  simp only [Final.echo, Functor.map_map] at this
  exact this
end ProgAlikeL

open Nizk Consts
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k)

include s z in
open Classical in
theorem progAlikeL (O) : ProgAlikeL (shows C.hashes c k) (keptLazy C c k) (C.wire c k)
    ((C.clCodec c).Wf c.l) (ShortPk C k) (fun q => Sum.isRight q)
    (lazyFn O (bridge h (proofBytes h f))) (fullFn (bridge h (proofBytes h f)) O) := by
  have := countable_of_st (fun _ => rfl) (stCl_inj h)
  have := countable_of_st (fun _ => rfl) (stPk_inj h)
  have : NeZero c.B := ⟨f.Bc⟩
  have : NeZero k.B := ⟨f.Bk⟩
  have ncl := wire_near O (clCodec_ok h f).inj (g := c.g) (logN := c.logN) z.cl.1 z.cl.2.1
    (fun _ => rfl) (fun _ _ => used_cl h s)
    (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have fcl : ∀ key, ((c.tail C.hashes).iop.comap (·, key)).Fit
      fun i m => ((C.clCodec c).msg i m).isSome := fun key =>
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z.cl.2.2.1),
      show c.μ + 3 ≤ _ by have := z.cl.2.2.2; omega, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2,
      fun st W r => TailA.msg_isSome (c.tail C.hashes) rfl c.bits (st, key) W r⟩
  have a := progAlike h f s z O
  refine ⟨a, shows_ok .., lazy_nearShows O h f s z, fun g st key w m r => ?_,
    fun _ _ _ _ _ => rel_det.proveL .., fun g pk π p hk => ?_⟩
  · exact proveL_prog _ (tried := Raw.tried c.logN c.l)
      (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
      (H' := (Wire.bridge (clCodec_ok h f).inj c.B).typedFn O) ncl (fcl key)
      (fun a b => by exact wire_tried O (clCodec_ok h f).inj z.cl.1 z.cl.2.1 (fun _ _ => used_cl h s) a b)
      (fun q => g.same (.inl q)) (fun q => g.cl (.inr q) rfl) (fun q => g.cl' (.inr q) rfl) ..
  · refine (a.hsh g _).bind fun raw => SameP.bind (ProgAlike.onPk g (Iop.det_replayShown ..) ?_).1
      fun _ => .pure _
    exact Iop.same_replayShown (P := (k.tail C.hashes).iop.comap (·, (C.toA raw).getD 0)) _
      (Raw.tried k.logD k.l) (wire_near O (pkCodec_ok h f).inj (g := k.g) (logN := k.logD) z.pk.1
        z.pk.2.1 (fun _ => rfl) (fun _ _ => used_pk h s)
        (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inr q)))))
        (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
      (fun a b => by exact wire_tried O (pkCodec_ok h f).inj z.pk.1 z.pk.2.1 (fun _ _ => used_pk h s) a b)
      (show 3 ≤ _ by decide) _ hk.1.msg hk.1.nonce

end Final
end Sylvanite
