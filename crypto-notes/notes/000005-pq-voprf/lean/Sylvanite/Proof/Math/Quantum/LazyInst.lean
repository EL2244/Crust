import Sylvanite.Spec.Math.Quantum.LazyInst
import Sylvanite.Proof.Math.Quantum.LazyVerify
import Sylvanite.Proof.Math.Quantum.LazyBody
import Sylvanite.Proof.Math.Quantum.ThinInst
import Sylvanite.Proof.Math.Quantum.ThinPub
/-!
Lemmas for reading typed queries lazily with `lazyTyped`: the named forger has the same value as under a full read,
and bounds on the strings that a lazy read asks for.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
theorem Comp.Cost.of_zero {Q α : Type} {R : Q → Type} {w v : Q → ℕ} (e : ∀ q, w q = 0 → v q = 0)
    {c : Comp Q R α} (h : c.Cost w 0) : c.Cost v 0 := by
  induction c with
  | pure a => exact .pure _ _
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)
  | query q k ih =>
    obtain ⟨h0, hk⟩ := h.of_query
    exact .query' (fun r => ih r ((hk r).mono (Nat.sub_le ..))) (by rw [e q (Nat.le_zero.1 h0)])

theorem Comp.Cost.odd {α : Type} {R : Final.Bytes → Type} {c : Comp Final.Bytes R α}
    (h : c.Cost (fun b => if Final.Used b then 0 else 1) 0) (v : Final.Bytes → ℕ) :
    c.Cost (fun b => if Final.Used b then 0 else v b) 0 :=
  h.of_zero fun b e => by split_ifs at e ⊢; rfl

end Sylvanite

namespace Sylvanite
open Quantum Suite Seeding Bridge Nizk Consts Final
open Sylvanite.Comp hiding pure

theorem Comp.Det.subst_eq {Q Z α : Type} {R : Q → Type} {RZ : Z → Type} {H : ∀ q, R q}
    {c : Comp Q R α} (d : c.Det) {a} (h : c.eval H = PMF.pure a) :
    c.subst (fun q => (.pure (H q) : Comp Z RZ _)) = .pure a := by
  induction d with
  | pure b => exact congrArg _ ((PMF.mem_support_pure_iff _ _).1
      (h ▸ (PMF.mem_support_pure_iff b b).2 rfl : b ∈ (PMF.pure a).support))
  | query q k _ ih => exact ih _ h

theorem Nizk.Iop.nonce_lt_of_trace {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X]
    (P : Iop St Wit Coins Msg Part Leaf X) (t : P.Tape D) (h : D) (r s : ℕ) {o}
    (e : ((P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s).trace
      (P.ans t)).1 = some o) : o.1 < s + r := by
  induction r generalizing s with
  | zero => cases e
  | succ r ih =>
    rw [Iop.trace_findNonce_succ] at e
    dsimp only at e
    split at e
    · cases e; omega
    · have := ih _ e; omega

theorem Nizk.Iop.assemble_some {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X]
    [Inhabited Msg] [Inhabited Leaf] (P : Iop St Wit Coins Msg Part Leaf X) (st h₀) (t : P.Tape D)
    {v : List Msg × List Leaf} (hv : v.1.length = P.n) {π} (e : (P.assemble st h₀ t v).1 = some π) :
    π.msgs = v.1 ∧ (∀ i < P.n, ∃ xs : List X, xs.length = i + 1 ∧ P.ok st (v.1.take (i + 1)) xs) ∧
      π.nonce < P.maxNonce ∧ π.parts.length = v.2.length ∧
      ∃ x, P.pos x = some (P.tapePos t) ∧ π.sibs.length ≤ (P.tapePos t).length * P.logN := by
  have rounds : ∀ r h (xs : List X) o, xs.length + r = P.n → (((P.script v.1).rounds romOracle st () () r h
      (v.1.take xs.length) xs).trace ((P.script v.1).ans t)).1 = some o → o.2.1 = v.1 ∧
      ∀ i, xs.length ≤ i → i < P.n →
        ∃ xs : List X, xs.length = i + 1 ∧ P.ok st (v.1.take (i + 1)) xs := fun r => by
    induction r with
    | zero =>
      intro h xs o hr e
      cases e
      exact ⟨List.take_of_length_le (by omega), fun i _ _ => by omega⟩
    | succ r ih =>
      intro h xs o hr e
      erw [Iop.trace_rounds_succ] at e
      have m : v.1.take xs.length ++ [(P.script v.1).msg st () () (xs ++ [at' t.2.2.1 xs.length])] =
          v.1.take (xs.length + 1) := by
        rw [List.take_add_one]; simp [Iop.script, List.getElem?_eq_getElem (show xs.length < v.1.length by omega)]
      dsimp only at e
      erw [m] at e
      split at e
      swap; · cases e
      rename_i hk
      obtain ⟨a, b⟩ := ih _ (xs ++ [at' t.2.2.1 xs.length]) o (by simp; omega)
        (by rw [List.length_append]; exact e)
      refine ⟨a, fun i h1 h2 => ?_⟩
      rcases h1.eq_or_lt with rfl | h1
      exacts [⟨_, by simp, hk⟩, b i (by simpa using h1) h2]
  replace e : (((P.script v.1).afterLeaves romOracle st () () h₀ (fun i => at' t.1 (2 ^ P.logN + i))
    fun _ => v.2.map P.part).trace ((P.script v.1).ans t)).1 = some π := e
  erw [Iop.trace_afterLeaves] at e
  dsimp only at e
  generalize (Comp.trace _ (Merkle.build ..)).1 = tr at e
  generalize hr : (Comp.trace _ (Iop.rounds ..)).1 = o at e
  rcases o with _ | ⟨d, ms, xs⟩
  · cases e
  obtain ⟨a, b⟩ := rounds _ _ [] _ (Nat.zero_add _) hr
  have tp := (P.trace_findNonce (St := St) (Msg := Msg) (Leaf := Leaf) t d default P.maxNonce 0).1
  simp only [Iop.lastSteps, Comp.trace_seq, Iop.findNonce_script] at e
  have nb := fun o => P.nonce_lt_of_trace t d P.maxNonce 0 (o := o)
  unfold Iop.tapePos
  rw [← tp]
  change (Comp.trace _ (match (Comp.trace (P.ans t) (P.findNonce romOracle d P.maxNonce 0)).1 with
    | none => _ | some (nonce, x) => _)).1 = _ at e
  generalize (Comp.trace (P.ans t) (P.findNonce romOracle d P.maxNonce 0)).1 = o at e nb
  rcases o with _ | ⟨n, x⟩
  · cases e
  change (Comp.trace _ (match P.pos x with | none => _ | some S => _)).1 = _ at e
  cases hS : P.pos x <;> rw [hS] at e <;> cases e
  exact ⟨a, fun i => b i (Nat.zero_le _), by simpa using nb _ rfl, by simp, x, by simp [hS],
    by simp only [hS]; exact Merkle.length_siblings ..⟩

theorem Nizk.chals_near {St Wit Coins Msg Part Leaf X D : Type} {P : Iop St Wit Coins Msg Part Leaf X}
    {enc} {O O' : Oracle Id St Msg Leaf D X} (h : Near P.grind P.pos enc O O') (st)
    (π : Proof Msg Part D) (hl : π.msgs.length ≤ 2 ^ 32) (hm : ∀ i m, π.msgs[i]? = some m → enc i m) :
    chalsM O st π = chalsM O' st π := by
  simp only [chalsM, id_bind]
  rw [h.init, h.root, h.replay _ [] _ (by simpa using hl) (by simpa using hm)]

namespace Final
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

theorem det_lazyTyped (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R) (q) :
    (lazyTyped β q).Det := by
  have u : ∀ b, (askUsed b).Det := fun b => by unfold askUsed; split; exacts [Det.ask _, .pure _]
  have bl : ∀ s n, (askBlocks s n).Det := fun s n => by
    induction n with
    | zero => exact .pure _
    | succ n ih => exact ih.bind fun _ => (u _).bind fun _ => .pure _
  have no : ∀ B d g h n, (askNonce B d g h n).Det := fun _ _ _ _ _ => (u _).bind fun _ => by
    dsimp only; split; exacts [(bl ..).bind fun _ => .pure _, .pure _]
  have rd : ∀ q, ((β.read q).subst askUsed).Det := fun q => by
    refine Det.subst ?_ u
    have : ∀ l, (β.readList q l).Det := fun l => by
      induction l with
      | nil => exact .pure _
      | cons i l ih => exact .query _ _ fun _ => ih.bind fun _ => .pure _
    exact (this _).bind fun _ => .pure _
  rcases q with (q | (q | q | q) | q | q | q) | q <;> first | exact rd _ | exact no ..

theorem lazyTyped_at (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R) {T D} (O q) :
    (liftR (lazyTyped β q)).subst (atR (RX := fun _ : T => D) O) = .pure (lazyFn O β (.inr q)) := by
  rw [liftR, subst_subst]; exact (det_lazyTyped β q).subst_eq (eval_lazyRead O β _)

variable (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k) {a : ℕ} (ok : c.Ok)
  (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks)
include s z

open Classical in
theorem readAlike (O) : ReadAlike (N := proofs C.hashes c k) (ok.thin C.hashes hn ha pk) (C.wire c k) ((C.clCodec c).Wf c.l)
    (ShortPk C k) (fun q => lazyFn O (bridge h (proofBytes h f)) (.inr q))
    ((bridge h (proofBytes h f)).typedFn O) := by
  have := countable_of_st (fun _ => rfl) (stCl_inj h)
  have : NeZero c.B := ⟨f.Bc⟩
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
  have al := lazy_agree h f s z O
  refine ⟨al.near, al.req, fun sd i sk e => ?_, fun st key π w => ?_, fun st π w => ?_⟩
  · obtain ⟨o, ho⟩ := al.det ((bridge h (proofBytes h f)).typedFn O) sd
    rw [eval_of_val ho, PMF.mem_support_pure_iff] at e
    exact al.key _ _ _ _ (e ▸ ho)
  · change Comp.subst _ (if π.msgs.length = _ then _ else _) =
      Comp.subst _ (if π.msgs.length = _ then _ else _)
    erw [if_pos w.len]
    exact verify_prog (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
      (H' := (Wire.bridge (clCodec_ok h f).inj c.B).typedFn O) ncl (fcl key)
      (fun q e => congrArg (fun x => Option.elim _ (Comp.pure x) _) e)
      (fun _ => rfl) (fun _ => rfl) _ w.len w.msg w.nonce
  · refine (subst_chalsM _ st π).trans (Eq.trans (congrArg _ ?_) (subst_chalsM _ st π).symm)
    exact chals_near (P := (c.tail C.hashes).iop.comap (·, (⟨⟨0, 0, 0⟩, 0⟩ : P.FullKey))) ncl st π (by have := z.cl.2.2.2; have := w.len; change _ = c.μ + 3 at this; omega)
      w.msg

include h f in
theorem asm_short (M pk zz r h₀ t π)
    (e : ((Cost.pkIop C k M).asm (Cost.pkView C k pk M zz r) pk h₀ t).1 = some π) : ShortPk C k π := by
  have hl : ∀ x S, (Cost.pkIop C k M).pos x = some S → S.length = k.l :=
    fun _ _ e => (Sampler.run_queries e).2.2
  obtain ⟨e1, e2, e3, e4, x, e5, e6⟩ := Iop.assemble_some _ _ _ _ rfl e
  have wf : (C.pkCodec k).Wf k.l π := by
    refine ⟨by rw [e1]; rfl, fun i m hi => ?_, e3, e4.trans ((List.length_map _).trans (hl _ _ e5))⟩
    rw [e1] at hi
    rcases i with _ | _ | _ | i <;> cases hi
    · rfl
    · obtain ⟨xs, h1, h2⟩ := e2 1 (show 1 < 3 by decide)
      obtain ⟨x₀, x₁, rfl⟩ := List.length_eq_two.1 h1
      exact encZ_isSome (B := k.B) (st := (pk, M)) h2
    · rfl
  have h1 := (pk_sizes s).words (pkCodec_ok h f) wf
  rw [hl _ _ e5] at e6
  have h3 := s.pk
  exact ⟨wf, by change _ ≤ num(digestWords + 1) + 3 * _ + _ + _ at h1; change _ ≤ k.l * k.logD at e6; omega⟩

include h f in
theorem pubS_short (nZ zS M mat) : (Cost.pubS (bridge h (proofBytes h f)) nZ zS M mat).Ends
    fun o => ∀ key, o = some key → ShortPk C k key.π := by
  have sub : ∀ {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α} {p : α → Prop} {c : Comp Q R α}
      (g : ∀ q, Comp Q' R' (R q)), c.Ends p → (c.subst g).Ends p := fun g h => by
    induction h with
    | pure a ha => exact .pure _ ha
    | query q k _ ih => exact Ends.bind' _ ih
    | sample p k _ ih => exact .sample _ _ ih
  refine Ends.bind' _ fun ws => Ends.bind (P := fun o => ∀ x, o = some x → ShortPk C k x.2.1)
    (sub _ (Ends.bind' _ fun raw => Ends.bind (P := fun r => ∀ π, r.1 = some π → ShortPk C k π)
      (sub _ (Ends.bind' _ fun _ => Ends.bind' _ fun _ => Ends.bind' _ fun _ =>
        .pure _ fun π e => asm_short h f s z _ _ _ _ _ _ _ e)) fun r hr => .pure _ fun x e => ?_)) ?_
  · obtain ⟨π, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact hr _ e'
  · rintro (_ | ⟨pk, π, E⟩) ho
    · exact .pure _ nofun
    · exact Ends.bind' _ fun _ => Ends.bind' _ fun _ => .pure _ (by rintro _ ⟨⟩; exact ho _ rfl)

/-- **The named forger has the same value** whether typed queries are read lazily or in full. -/
theorem val_lazy {M : Reg Bytes} {DT} (hD : (carve (bridge h (proofBytes h f))
      (ok.thin C.hashes hn ha pk)).Dom M DT) (Good t u) [NeZero u]
    {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Scheme.Forgery} (hA : Model.Calls A Scheme.wOther 0)
    {key : (C.full c k).Pub} (hk : ShortPk C k key.π) (O G) :
    let β := bridge h (proofBytes h f)
    let B : (qromT β M).Adv _ _ _ := cache (C.wire c k) t ((typed (C.wire c k) (attempts (C.wire c k)) Good).fresh.guess u
      (Model.upA β.lower askStr A)) key.pk key.π
    (carve β _).val hD O G (playR β _ (lazyTyped β) key B) = (carve β _).val hD O G (playS β _ key B) :=
  have l := readAlike h f s z ok hn ha pk O
  l.val (lazyTyped_at _ O) (read_at _ _ O)
    (l.forger (lazyTyped_at _ O) (read_at _ _ O) Good t u hA key.pk hk)

omit s z

/-- The number of strings that a lazy read of `q` asks for. -/
noncomputable def lazySize (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R) :
    (C.seeded c k).Q → ℕ
  | .inl (.inr (.inl (.inr (.query ..)))) => num(nonceBlocks + 1)
  | .inl (.inr (.inr (.inr (.query ..)))) => num(nonceBlocks + 1)
  | q => Fintype.card (β.I q)

theorem lazySize_le (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R) {m} (h4 : num(nonceBlocks + 1) ≤ m)
    (hm : ∀ q, Fintype.card (β.I q) ≤ m) (q) : lazySize β q ≤ m := by
  rcases q with (q | (q | q | q) | q | q | q) | q <;> first | exact h4 | exact hm _

theorem lazy_sizes {n : ℕ} (he : P.e ≤ 1)
    (hs : (c.μ + 3) * (2 * c.B + 1) + c.l * (c.logN + 1) + num(nonceBlocks + 3) ≤ n) :
    SizesR (ok.thin C.hashes hn ha pk) (lazyTyped (bridge h (proofBytes h f)))
      (lazySize (bridge h (proofBytes h f))) 65 n n := by
  have y := thin_sizes h f ok hn ha pk he le_rfl
  have one : ∀ i : Fintype Unit, @Fintype.card Unit i = 1 := fun i => by convert Fintype.card_unit
  have two : ∀ i : Fintype (Fin 2 × Fin c.B), @Fintype.card _ i = 2 * c.B := fun i => by
    convert Fintype.card_prod (Fin 2) (Fin c.B) <;> simp
  have hh := fun q => (Cost.ask (R := (c.sys C.hashes).R) (w := fun q => lazySize
    (bridge h (proofBytes h f)) (.inl (.inr (.inl q)))) (.inl q)).mono (one _).le
  have hx := fun i d => (Cost.ask (R := (c.sys C.hashes).R) (w := fun q => lazySize
    (bridge h (proofBytes h f)) (.inl (.inr (.inl q)))) (.inr (.chal i d))).mono (two _).le
  refine ⟨fun q => ?_, fun q => ?_, y.ht, y.h1, y.h2, y.hc, fun st K π => ?_, fun st K π => ?_⟩
  · rcases q with (q | (q | q | q) | q | q | q) | q <;>
      first | exact askNonce_cost (a := 1) fun _ _ => le_rfl
            | exact read_count _ _ (Nat.card_eq_fintype_card).le
  · rcases q with (q | (q | q | q) | q | q | q) | q <;>
      first | exact Fintype.card_pos | exact Nat.succ_pos _
  · by_cases e : π.msgs.length = (c.tail C.hashes).iop.n
    swap; · exact (congrArg (Cost _ · n) (if_neg e)).mpr (.pure _ _)
    refine (congrArg (Cost _ · n) (if_pos e)).mpr <| (weighted_verify (G := gradedCost _ _)
      (O := romOracle) hh hx _ (b := num(nonceBlocks + 1)) (fun _ _ => Cost.ask _)
      (fun x S e => ((ok.wf (H := C.hashes)).pos.shape x S e).1.le) st π).mono ?_
    rw [e]; exact hs
  · by_cases e : π.msgs.length = (c.tail C.hashes).iop.n
    · refine .inl (((hh _).bind fun _ => (hh _).bind fun _ => Cost.map
        (weighted_replay (G := gradedCost _ _) (O := romOracle) hh hx ..) _).mono ?_)
      rw [e]
      exact le_trans (show 1 + (1 + (c.μ + 3) * (2 * c.B + 1)) ≤ _ by omega) hs
    · exact .inr (if_neg e)

end Final

namespace Seeding
variable {S : Suite} {Z : Seeding S} {β : Bridge Bytes Block Z.Q Z.R} {E : S.cl.Thin} {M : Reg Bytes}
  {ρ : ∀ q : Z.Q, Comp Bytes (RB Bytes Block) (Z.R q)} {v : Bytes → ℕ}
  {p₀ : Op (RB Bytes Block) M → ℕ} (hρ : ∀ q, (ρ q).Cost v 0)

/-- The weight `v` on classical reads of strings and `p₀` on operations. -/
def wStr (p₀ : Op (RB Bytes Block) M → ℕ) (v : Bytes → ℕ) :
    TQry (RB Bytes Block) M E.T E.D E.Tab S.SymQ → ℕ
  | .inl (.inl (.inl o)) => p₀ o
  | .inl (.inl (.inr (.inr b))) => v b
  | _ => 0

include hρ in
/-- If `ρ` asks no string of weight `v`, the experiment asks those of the forger only. -/
theorem playR_strings (k : S.Pub) {B n}
    (h : Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) B n) :
    (playR β E ρ (M := M) k B).Cost (wStr p₀ v) n := by
  have rd : ∀ {α} {p : Comp (E.T ⊕ Bytes) (SumR (fun _ => E.D) (RB Bytes Block)) α} {m},
      p.Cost (Sum.elim (fun _ => 0) v) m → (TProg.reads p : SProg E Block M α).Cost (wStr p₀ v) m :=
    fun h => Cost.subst (by rintro (_ | _) <;> exact Cost.ask _) h
  have lo : ∀ {α} (c : S.SymM α), (lowerS E ρ (M := M) c).Cost (wStr p₀ v) 0 := fun c =>
    Cost.subst (w := fun _ => 0) (by rintro (_ | _); exacts [rd (hρ _).liftR, Cost.ask _]) (Cost.zero c)
  have at' : ∀ q, (E.read (fun q => ρ (.inl (.inr (.inl q)))) q).Cost (Sum.elim (fun _ => 0) v) 0 :=
    fun q => by
      unfold ProofSys.Thin.read
      cases E.src q
      exacts [(hρ _).liftR, (Cost.ask _).map _]
  have ty : ∀ q, (readS β E ρ (.inr q)).Cost (Sum.elim (fun _ => 0) v) 0 := by
    rintro ((q | q | q) | q)
    exacts [(hρ _).liftR, at' q, (hρ _).liftR, (hρ _).liftR]
  refine Cost.bind (m := 0) (Cost.simE (fun x st => ?_) h _) ?_
  · rcases x with (o | b | q) | q | ⟨tag, req⟩ | ⟨tag, i, o⟩
    · exact (Cost.ask _).map _
    · refine (rd (Cost.bind (m := 0) (Cost.ask (w := v) b).liftR fun r => ?_)).map _
      cases (carve β E).src b
      exacts [.pure _ _, (Cost.ask _).map _]
    · exact (rd (ty q)).map _
    · exact (rd (ty _)).map _
    · refine Cost.bind (m := 0) (rd (hρ _).liftR) fun r => ?_
      split
      swap; · exact .pure _ _
      refine Cost.bind (n := 0) (m := 0) (Cost.bind (m := 0)
        (rd (Cost.subst (w := fun _ => 0) at' (Cost.zero _))) fun b => ?_) ?_
      · split
        · exact Cost.bind (m := 0) (rd (Cost.liftR (Cost.subst (w := fun _ => 0) (fun _ => hρ _)
            (Cost.zero _)))) fun _ => (Cost.ask _).map _
        · exact .pure _ _
      · rintro (_ | _ | w)
        exacts [.pure _ _, .pure _ _, (lo _).map _]
    · exact (lo _).map _
  · rintro (_ | ⟨fg, st⟩)
    · exact .pure _ _
    dsimp only
    split
    exacts [lo _, .pure _ _]

end Seeding

namespace Final
open Model Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R} {M : Reg Bytes} {v : Bytes → ℕ}
  {p₀ : Op (RB Bytes Block) M → ℕ}

/-- The wrappers ask no string and make no operation of their own. -/
theorem forger_strings (W Good t u) [NeZero u] {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery} {n}
    (hA : Calls A wOther 0) (h : Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr b) => v b | _ => 0) A n) (pk π) :
    Cost (fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) (cache (M := qromT β M) W t
      ((typed W (attempts W) Good).fresh.guess u (upA β.lower askStr A)) pk π) n := by
  have up : ∀ {G RG α} {w : ((qromT β M).E ⊕ TQ C N) ⊕ G → ℕ} {c : Comp (TQ C N) (TR C N) α},
      (∀ q, w (.inl (.inr q)) = Sum.elim v (fun _ => 0) q) → c.Cost (Sum.elim v fun _ => 0) 0 →
      (alone (hon c) : (qromT β M).Adv G RG α).Cost w 0 := fun {_ _ _ w _} hw h =>
    Cost.subst (w := fun x => w (.inl x)) (fun _ => Cost.ask _)
      (Cost.subst (w' := fun x => w (.inl x)) (fun q => (Cost.ask (Sum.inr q)).mono (hw q).le) h)
  have ty : ∀ {α} (c : (C.seeding N).M α), (liftR c : Comp (TQ C N) (TR C N) α).Cost
      (Sum.elim v fun _ => 0) 0 := fun c => (Cost.zero c).liftR
  have seed : ∀ src s, ((typed W (attempts W) Good).fresh.newSeed src s).Cost
      (Sum.elim v fun _ => 0) 0 := by
    rintro (_ | ⟨j, l⟩) s
    · exact (Cost.coin _ _).map _
    simp only [newSeed]; split
    exacts [.pure _ _, .bind (m := 0) (.coin _ 0) fun _ => .bind (m := 0) (.coin _ 0) fun _ => .pure _ _]
  have srv : ∀ q, wOther q = 0 → ∀ s, ((typed W (attempts W) Good).fresh.servers q s).Cost
      (Sum.elim v fun _ => 0) 0 := fun q hq s => by
    cases q with
    | key src =>
      refine .bind (m := 0) (seed _ _) ?_
      rintro ⟨_ | sd, s'⟩
      · exact .pure _ _
      refine .bind (n := 0) (m := 0) ?_ fun _ => .pure _ _
      simp only [Scheme.fresh, typed]; split
      exacts [.pure _ _, ty _]
    | corrupt | upkeep => rw [Scheme.servers, onKey]; split <;> exact .pure _ _
    | eval | check => rw [Scheme.servers, onKey]; split; exacts [((ty _).map _).map _, .pure _ _]
    | _ => cases hq
  refine .bind' (n := 0) (m := n) (up (by rintro (_ | _) <;> rfl) (ty _)) (fun ck => .map
    (Cost.sim (w := fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) (fun x c => ?_)
      (.sample _ _ _ fun i => .map ?_ _) _) _) (by omega)
  · rcases x with (o | b | q) | ⟨info, req⟩ | ⟨info, x, y⟩ | _
    iterate 3 exact (Cost.ask _).map _
    · simp only [cached]
      split
      swap; · exact .pure _ _
      split
      exacts [(up (by rintro (_ | _) <;> rfl) (ty _)).map _, (Cost.ask _).map _]
    · simp only [cached]
      split
      exacts [(Cost.ask _).map _, .pure _ _]
    · exact .pure _ _
  generalize (([0], some (W.pk (pk, π), kref C ck.kid)) : List ℕ × Option (Bytes × Bytes)) = m
  generalize (({}, false) : (typed W (attempts W) Good).fresh.Servers × Bool) = s
  induction h generalizing s with
  | pure a n => exact .pure _ _
  | sample p g n _ ih => exact .sample _ _ _ fun b => ih b (hA.of_sample b) s
  | query x g n _ ih =>
    obtain ⟨h0, hk⟩ := Cost.of_query hA
    replace h0 := Nat.le_zero.1 h0
    rw [upA, subst_query, wrap_bind]
    refine Cost.bind ?_ fun o => ih _ ((hk _).mono (Nat.sub_le ..)) _
    rcases x with (o | b) | q
    · rw [wrap_alone]; exact (Cost.ask _).map _
    · rw [wrap_alone]; exact (Cost.ask _).map _
    · rw [wrap_call]
      have own := fun s => (up (G := One) (RG := fun q => q.srv.Ans ℕ)
        (w := fun | .inl (.inl o) => p₀ o | .inl (.inr (.inl b)) => v b | _ => 0) (by rintro (_ | _) <;> rfl) (srv q h0 s))
      cases q <;> simp only [others] <;> first | (cases h0; done) | skip
      case corrupt => exact (own _).map _
      case key => split; exacts [(own _).map _, (up (by rintro (_ | _) <;> rfl) (seed _ _)).map _]
      all_goals split; exacts [(Cost.ask _).map _, (own _).map _]

end Final
end Sylvanite
