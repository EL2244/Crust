import Sylvanite.Proof.Math.Quantum.ClaimBound
import Sylvanite.Proof.Math.Quantum.ClientDefs
import Sylvanite.Proof.Math.Quantum.Pointwise
import Sylvanite.Proof.Math.Final.Zero
/-! `ClaimCore` and `ClaimCore₂` against quantum adversaries, and bounds on the zero judge and the zero game. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum.Claim
open Sylvanite.Comp Final Privacy Suite Seeding Bridge
section
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [DecidableEq (KQ Z Bq)] [Fintype A] [Nonempty A]
  {M : Reg (KQ Z Bq)} {α : Type} {Fit : S.P.PkWit → Prop} {εpk : ℕ → ℝ≥0∞} {κ εx εT : ℝ≥0∞}

theorem pr_pick (B : Prog (KR Z Bq A) M _ (KR Z Bq A) α) {β} {p : α → Comp _ (KR Z Bq A) β} {H}
    {f : α → β} (h : ∀ a, (p a).eval H = PMF.pure (f a)) (E : β → Prop) :
    Pr (evalAt (B >>= fun a => liftR (p a)) H) E = Pr (evalAt B H) fun a => E (f a) := by
  rw [evalAt_bind_liftR]; simp only [h]; exact Pr_map _ f E

/-- A judged claim whose success shows bad values on the list `l`, which `p` computes. -/
theorem judged_bad (hs : S.H.Spread εx εT) (h1 : (Fintype.card Z.Sd : ℝ≥0∞)⁻¹ ≤ κ)
    (h2 : (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹ ≤ κ) {B : Prog (KR Z Bq A) M _ (KR Z Bq A) α} {T k n : ℕ}
    (hB : B.Cost (weight 1 fun _ => 1) T) {j : α → Comp _ (KR Z Bq A) Bool}
    {p : α → Comp _ (KR Z Bq A) (List (KQ Z Bq))} (hp : ∀ a, (p a).QBound k)
    (l : (∀ q, KR Z Bq A q) → α → List (KQ Z Bq)) (hl : ∀ H a, (p a).eval H = PMF.pure (l H a))
    (h : ∀ H a, ∃ b, (j a).eval H = PMF.pure b ∧ (b = true → BadOn Fit n H (l H a))) :
    Pr ((qrom _ M).run (B >>= fun a => liftR (j a))) (· = true) ≤ badErr κ εx εT (T + k + n) := by
  refine bad_le (Fit := Fit) hs h1 h2 _ _ (hB.bind fun a => (hp a).liftR) fun H => ?_
  choose b hb hb' using h H
  exact (pr_pick B hb _).trans_le ((Pr_mono _ fun a _ => hb' a).trans (pr_pick B (hl H) _).ge)

/-- The same, or an accepted key without a witness. -/
theorem judged_le (hy : Hyp Z Fit εpk κ εx εT) {B : Prog (KR Z Bq A) M _ (KR Z Bq A) α} {T' T k n : ℕ}
    (hB' : B.Cost (weight 1 Z.wKey) T')
    (hB : B.Cost (weight 1 fun _ => 1) T) {j : α → Comp _ (KR Z Bq A) Bool}
    (f : α → Option (PubKey S.H × S.pk.Proof))
    {p : α → Comp _ (KR Z Bq A) (List (KQ Z Bq))} (hp : ∀ a, (p a).QBound k)
    (l : (∀ q, KR Z Bq A q) → α → List (KQ Z Bq)) (hl : ∀ H a, (p a).eval H = PMF.pure (l H a))
    (h : ∀ H a, ∃ b, (j a).eval H = PMF.pure b ∧
      (b = true → Unsound Fit H (f a) ∨ BadOn Fit n H (l H a))) :
    Pr ((qrom _ M).run (B >>= fun a => liftR (j a))) (· = true) ≤
      εpk T' + badErr κ εx εT (T + k + n) := by
  refine claims_le hy _ _ (B₁ := B >>= fun a => liftR (.pure (f a)))
    (hB'.bind (m := 0) fun a => .pure _ _) (hB.bind fun a => (hp a).liftR) fun H => ?_
  choose b hb hb' using h H
  exact (pr_pick B hb _).trans_le (((Pr_mono _ fun a _ => hb' a).trans (Pr_or ..)).trans
    (add_le_add (pr_pick B (p := fun a => .pure (f a)) (fun _ => rfl) _).ge (pr_pick B (hl H) _).ge))

/-- The typed part of `H`. -/
abbrev ty (H : ∀ q, KR Z Bq A q) : ∀ q, Z.R q := fun q => H (.inr q)

/-- The inputs that tie a key to its id and to the points of `xs`. -/
def chainOf (H : ∀ q, KR Z Bq A q) (k : PubKey S.H × S.pk.Proof) (t : S.H.Tag) (xs : List S.H.Input) :
    List (KQ Z Bq) :=
  k1 k.1 :: k0 (H (k1 k.1)) (H (k2 k.2)) :: qt (H (k0 (H (k1 k.1)) (H (k2 k.2)))) t ::
    xs.map (q1 (H (k0 (H (k1 k.1)) (H (k2 k.2)))) t)

def readChain (k : PubKey S.H × S.pk.Proof) (t : S.H.Tag) (xs : List S.H.Input) :
    Comp (KQ Z Bq) (KR Z Bq A) (List (KQ Z Bq)) :=
  .query (k1 k.1) fun d => .query (k2 k.2) fun e => .query (k0 d e) fun κ =>
    .pure (k1 k.1 :: k0 d e :: qt κ t :: xs.map (q1 κ t))

theorem readChain_qbound (k t xs) : (readChain (Z := Z) (Bq := Bq) (A := A) k t xs).QBound 3 :=
  .query _ _ 2 fun _ => .query _ _ 1 fun _ => .query _ _ 0 fun _ => .pure _ _

theorem bad_of_zero {H : ∀ q, KR Z Bq A q} {k t xs x} (hx : x ∈ xs)
    (h : S.IsZero (keyAt Fit H k.1) (induced (ty H) (.inl (.ht (induced (ty H) (.inl (.kid k.1 k.2))) t)))
      (induced (ty H) (.inl (.h1 (induced (ty H) (.inl (.kid k.1 k.2))) t x)))) :
    Bad (keyAt Fit H) (hasOn H (chainOf H k t xs)) := by
  obtain ⟨v, hv, h⟩ := h
  have m : q1 (H (k0 (H (k1 k.1)) (H (k2 k.2)))) t x ∈ chainOf H k t xs :=
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem hx)))
  rcases h with h | h
  · exact .inr (.inl ⟨_, _, _, _, ⟨_, m, rfl⟩, h⟩)
  · exact .inr (.inr (.inr ⟨_, _, _, _, _, _, _, _, v, ⟨_, .head _, rfl⟩, ⟨_, .tail _ (.head _), rfl⟩,
      ⟨_, .tail _ (.tail _ (.head _)), rfl⟩, hv, ⟨_, m, rfl⟩, h⟩))

theorem val_checkKey (hd : ∀ st ctx π, (S.pk.verify st ctx π).Det) (H : ∀ q, KR Z Bq A q) (pk π) :
    ∃ o, (S.checkKey pk π).val (induced (ty H)) = some o ∧ ∀ ck, o = some ck → ∃ a,
      matOf H pk = some a ∧ (S.pk.verify pk a π).eval (pkPart H) = PMF.pure true ∧
      ck = ⟨induced (ty H) (.inl (.kid pk π)), ⟨pk.mat, a⟩⟩ := by
  simp only [checkKey, val_bind, val_hash, Option.bind_some]
  rcases e : S.H.toA (induced (ty H) (.inl (.expA pk.seed))) with _ | a
  · exact ⟨none, rfl, by simp⟩
  obtain ⟨b, hb⟩ := (hd pk a π).eval_pure (H := pkPart H)
  have hv := (hd pk a π).val_of_eval hb
  simp only [checkKeyWith, val_bind, val_liftPk]
  erw [hv]
  cases b
  · exact ⟨none, rfl, by simp⟩
  · exact ⟨_, rfl, by rintro _ ⟨rfl⟩; exact ⟨a, e, hb, rfl⟩⟩

theorem judge_le (hy : Hyp Z Fit εpk κ εx εT)
    {B : Prog (KR Z Bq A) M _ (KR Z Bq A) (Option (Claim S))} {T' T : ℕ}
    (hB' : B.Cost (weight 1 Z.wKey) T') (hB : B.Cost (weight 1 fun _ => 1) T) :
    Pr ((qrom _ M).run (B >>= fun c => liftR (liftR (Z.lift (judge Fit c))))) (· = true) ≤
      εpk T' + badErr κ εx εT (T + 3 + (3 + S.P.nMain)) := by
  classical
  refine judged_le hy hB' hB (Option.map Prod.fst)
    (p := fun c => c.elim (.pure []) fun c => readChain c.1 c.2.1 (List.ofFn c.2.2))
    (fun c => by cases c; exacts [.pure _ _, readChain_qbound ..])
    (fun H c => c.elim [] fun c => chainOf H c.1 c.2.1 (List.ofFn c.2.2))
    (fun H c => by cases c <;> rfl) fun H c => ?_
  suffices ∃ b, (judge Fit c).val (induced (ty H)) = some b ∧ (b = true → _) by
    obtain ⟨b, e, h⟩ := this
    exact ⟨b, by rw [eval_liftR]; exact eval_of_val ((val_lift ..).trans e), h⟩
  rcases c with _ | ⟨⟨pk, π⟩, t, xs⟩
  · exact ⟨false, rfl, by simp⟩
  obtain ⟨o, ho, hk⟩ := val_checkKey hy.det H pk π
  simp only [judge, val_bind, ho, Option.bind_some]
  rcases o with _ | ck
  · exact ⟨false, rfl, by simp⟩
  obtain ⟨a, ha, hv, rfl⟩ := hk ck rfl
  simp only [unfit]
  split_ifs with hw
  swap
  · exact ⟨true, rfl, fun _ => .inl ⟨pk, π, a, rfl, ha, hv, hw⟩⟩
  simp only [val_bind, val_hash, Option.bind_some]
  split
  swap
  · exact ⟨false, rfl, by simp⟩
  rename_i h hh
  rw [val_bind, val_forFin (v := fun i => S.H.toX (induced (ty H) (.inl (.h1 _ t (xs i))))) fun _ => rfl]
  refine ⟨_, rfl, fun e => .inr ⟨by simp [chainOf, add_comm, add_left_comm], ?_⟩⟩
  obtain ⟨i, hi⟩ := of_decide_eq_true e
  exact bad_of_zero (k := (pk, π)) (List.mem_ofFn.2 ⟨i, rfl⟩) ⟨h, hh, by simpa only [keyAt, ha, Option.getD_some] using hi⟩

theorem zeroJudge_le (hs : S.H.Spread εx εT) (h1 : (Fintype.card Z.Sd : ℝ≥0∞)⁻¹ ≤ κ)
    (h2 : (Fintype.card S.H.Kid : ℝ≥0∞)⁻¹ ≤ κ)
    {B : Prog (KR Z Bq A) M _ (KR Z Bq A) (Option S.ZeroClaim)} {T : ℕ}
    (hB : B.Cost (weight 1 fun _ => 1) T) :
    Pr ((qrom _ M).run (B >>= fun c => liftR (liftR (c.elim (.pure false) fun c =>
      Z.lift (S.zeroJudge Fit c))))) (· = true) ≤ badErr κ εx εT (T + 3 + 4) := by
  classical
  refine judged_bad (Fit := Fit) hs h1 h2 hB
    (p := fun c => c.elim (.pure []) fun c => readChain c.1 c.2.1 [c.2.2])
    (fun c => by cases c; exacts [.pure _ _, readChain_qbound ..])
    (fun H c => c.elim [] fun c => chainOf H c.1 c.2.1 [c.2.2])
    (fun H c => by cases c <;> rfl) fun H c => ?_
  rcases c with _ | c
  · exact ⟨false, rfl, by simp⟩
  refine ⟨_, by rw [eval_liftR]; exact eval_of_val (val_judge _ c), fun e => ⟨le_rfl, ?_⟩⟩
  exact bad_of_zero (List.mem_singleton_self _) (of_decide_eq_true e)
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Fit : P.PkWit → Prop}
  {εpk : ℕ → ℝ≥0∞} {κ εx εT : ℝ≥0∞} {M : Reg (TQ C N)}

theorem cost_weight {α} {B : (qrom (TR C N) M).Prog α} {T}
    (h : B.Cost (Sum.elim (qrom (TR C N) M).cost fun _ => 1) T) :
    Cost (weight (R := TR C N) (M := M) 1 fun _ => 1) B T :=
  h.mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)

theorem claimCore (hy : Hyp (C.seeding N) Fit εpk κ εx εT) :
    ClaimCore C N Fit fun T => εpk T + badErr κ εx εT (T + 3 + (3 + P.nMain)) :=
  fun _ _ _ hB => judge_le (Z := C.seeding N) hy (cost_wKey (cost_weight hB)) (cost_weight hB)

theorem cost_weight' {α} {B : (qrom (TR C N) M).Prog α} {w T}
    (h : B.Cost (Sum.elim (qrom (TR C N) M).cost w) T) :
    Cost (weight (R := TR C N) (M := M) 1 w) B T :=
  h.mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)

theorem claimCore₂ (hy : Hyp (C.seeding N) Fit εpk κ εx εT) :
    ClaimCore₂ C N Fit fun h T => εpk h + badErr κ εx εT (T + 3 + (3 + P.nMain)) :=
  fun _ _ _ _ hB' hB => judge_le (Z := C.seeding N) hy (cost_weight' hB') (cost_weight hB)

theorem zeroGame_le (hs : (C.suite N).H.Spread εx εT) {B : (qrom (TR C N) M).Prog _} {T : ℕ}
    (hB : B.Cost (Sum.elim (qrom (TR C N) M).cost fun _ => 1) T) :
    Pr ((qrom (TR C N) M).run (zeroGame Fit B)) (· = true) ≤
      badErr (Fintype.card Digest : ℝ≥0∞)⁻¹ εx εT (T + 3 + 4) :=
  zeroJudge_le (Z := C.seeding N) hs le_rfl le_rfl (cost_weight hB)

end Sylvanite.Quantum.Claim
