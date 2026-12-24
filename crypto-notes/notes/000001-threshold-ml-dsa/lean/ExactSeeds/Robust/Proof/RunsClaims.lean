import ExactSeeds.Robust.Statement.Completes
import ExactSeeds.Proof.RunsClaims
/-! # Attempts in turn are the standard's loop, and what follows from the outcome of a run -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Common Robust.Completes
open ExactSeeds.Proof (pass_accepted challengeOf_fixed muOf zero_signs_honest)
open ExactSeeds.Proof.Loop hiding inTurn_cons inTurn_nil inTurn_one inTurn_first inTurn_pass inTurn_head gate_range
open LowerBounds.Exact (law fixedHash)

namespace Turns
variable {S : Type} (H : Bytes → Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes) (y : ℕ → Vec 5 ℤ) (m : ℕ → Vec 6 ℤ)
  (slot gateSlot : ℕ → S)
theorem inTurn_cons (a : ℕ) (more free : List ℕ) : inTurn (fixedHash H) σ B A s mu y m slot gateSlot (a :: more) free =
    if AllClear H σ A s mu (y a) then (free.find? fun g => gateSlot g = slot a).elim (pure none) fun g =>
      honest (fixedHash H) σ B A s mu (y a) (m g) >>= fun o =>
        o.elim (inTurn (fixedHash H) σ B A s mu y m slot gateSlot more (free.erase g)) fun x => pure (some x)
    else inTurn (fixedHash H) σ B A s mu y m slot gateSlot more free := by
  rw [inTurn, challengeOf_fixed, pure_bind]
  refine if_congr Iff.rfl ?_ rfl
  cases free.find? fun g => gateSlot g = slot a <;> rfl
theorem inTurn_nil (free : List ℕ) : inTurn (fixedHash H) σ B A s mu y m slot gateSlot [] free = pure none := by rw [inTurn]
variable {H σ B A s mu y m slot gateSlot}
/-- One attempt and one gate in its slot. -/
theorem inTurn_one {a g : ℕ} (e : gateSlot g = slot a) :
    inTurn (fixedHash H) σ B A s mu y m slot gateSlot [a] [g] = honest (fixedHash H) σ B A s mu (y a) (m g) := by
  rw [inTurn_cons, List.find?_cons_of_pos (by simpa using e), Option.elim_some, inTurn_nil, inTurn_nil]
  split_ifs with c
  · refine Eq.trans (congrArg _ (funext fun o => ?_)) (bind_pure _)
    cases o <;> rfl
  · exact (honest_marked c _).symm
/-- If each slot has at least as many gates as attempts, the result is the first signature among the passes. -/
theorem inTurn_first (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hm : ∀ g k, 0 ≤ m g k ∧ m g k ≤ B) : ∀ (as free : List ℕ),
    (∀ a ∈ as, ∀ i, -524287 ≤ y a i ∧ y a i ≤ 524288) → (∀ t, as.countP (slot · = t) ≤ free.countP (gateSlot · = t)) →
    inTurn (fixedHash H) σ B A s mu y m slot gateSlot as free = pure ((as.map y).findSome? (capped H σ A s mu))
  | [], _, _, _ => inTurn_nil ..
  | a :: more, free, hy, h => by
    have hy' := fun z hz => hy z (.tail _ hz)
    have e (g) := honest_capped (H := H) (σ := σ) (A := A) (mu := mu) h1 h2 (hy a (.head _)) (hm g)
    rw [inTurn_cons, List.map_cons, List.findSome?_cons]
    split_ifs with c
    · rcases hg : free.find? fun g => gateSlot g = slot a with _ | g
      · have := h (slot a)
        rw [List.countP_cons_of_pos (by simp), List.countP_eq_zero.2 (List.find?_eq_none.1 hg)] at this
        omega
      rw [Option.elim_some, e, pure_bind]
      cases capped H σ A s mu (y a) with
      | some x => rfl
      | none =>
        refine inTurn_first h1 h2 hm more _ hy' fun t => ?_
        have := h t
        have eg : gateSlot g = slot a := by simpa using List.find?_some hg
        rw [List.countP_cons] at this
        rw [List.countP_erase]
        simp only [List.mem_of_find?_eq_some hg, eg, true_and, decide_eq_true_eq] at this ⊢
        omega
    · have e := e 0
      rw [honest_marked c] at e
      rw [← Prog.ret.inj e]
      exact inTurn_first h1 h2 hm more free hy' fun t => (List.countP_cons ▸ Nat.le_add_right _ _).trans (h t)
/-- With any gates, a signature is that of the standard's pass on one of the nonces. -/
theorem inTurn_pass (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hm : ∀ g k, 0 ≤ m g k ∧ m g k ≤ B) : ∀ (as free : List ℕ),
    (∀ a ∈ as, ∀ i, -524287 ≤ y a i ∧ y a i ≤ 524288) → ∃ o, inTurn (fixedHash H) σ B A s mu y m slot gateSlot as free = pure o ∧
      ∀ x, o = some x → ∃ a, pass (fixedHash H) A s mu (y a) = pure (some x)
  | [], _, _ => ⟨none, inTurn_nil .., nofun⟩
  | a :: more, free, hy => by
    have hy' := fun z hz => hy z (.tail _ hz)
    rw [inTurn_cons]
    split_ifs with c
    · rcases free.find? fun g => gateSlot g = slot a with _ | g
      · exact ⟨none, rfl, nofun⟩
      rw [Option.elim_some, honest_capped h1 h2 (hy a (.head _)) (hm g), pure_bind]
      cases e : capped H σ A s mu (y a) with
      | none => exact inTurn_pass h1 h2 hm more _ hy'
      | some x => exact ⟨some x, rfl, fun x' e' => ⟨a, pass_of_capped (e.trans e')⟩⟩
    · exact inTurn_pass h1 h2 hm more free hy'
/-- If the first attempt signs under the first gate of its slot, this is the result. -/
theorem inTurn_head {a g : ℕ} {more free : List ℕ} {x : Sig} (e : free.find? (fun g => gateSlot g = slot a) = some g)
    (h : honest (fixedHash H) σ B A s mu (y a) (m g) = pure (some x)) :
    inTurn (fixedHash H) σ B A s mu y m slot gateSlot (a :: more) free = pure (some x) := by
  rw [inTurn_cons, if_pos (not_not.1 fun c => by rw [honest_marked c] at h; cases h), e, Option.elim_some, h]; rfl
/-- A gate lies in its range. -/
theorem gate_range {Γ : Profile} {named : Vec 6 ℤ} (h : ∀ p, 0 ≤ named p ∧ named p ≤ Γ.f * 1023) (m : Gate) (p) :
    0 ≤ ((m p).val : ℤ) + named p ∧ ((m p).val : ℤ) + named p ≤ (Γ.setting.B : ℕ) := by
  have := h p
  have := (m p).2
  simp only [Profile.setting, Online.Setting.B]
  push_cast
  omega
theorem nonces_range {n : ℕ} {k : ℕ → Vec 3 ℤ} {f : ℕ → Vec 2 ℤ} (hk : k ∈ (many n (nonce 3) 0).support)
    (hf : f ∈ (many n (nonce 2) 0).support) : ∀ a ∈ List.range n, ∀ i, -524287 ≤ join (k a) (f a) i ∧ join (k a) (f a) i ≤ 524288 :=
  fun a ha => join_range (mem_many hk a (List.mem_range.1 ha)) (mem_many hf a (List.mem_range.1 ha))
theorem card_range (p : ℕ → Prop) {d d' : DecidablePred p} (n : ℕ) :
    #(@filter _ p d (range n)) = (List.range n).countP fun i => @decide (p i) (d' i) := by
  obtain rfl : d = d' := Subsingleton.elim _ _
  rw [List.countP_eq_length_filter]; rfl
end Turns
open Turns

theorem stockLoop_of (h : Signs) : StockLoop := fun H Γ ρ C cap a s x k g F hg => by
  rw [h H Γ ρ C cap a s x k g F, expected_eq, expected_eq, law_draws, cappedPass_eq]
  refine congrArg _ (ext_mean fun φ => ?_)
  rw [← ahead_eq_loop, mean_bind]
  refine mean_congr _ fun kept hkept => ?_
  rw [mean_bind]
  refine mean_congr _ fun fresh hfresh => ?_
  rw [mean_bind, ← mean_const (many g (unif Gate) 0) (φ _)]
  refine mean_congr _ fun m _ => ?_
  rw [inTurn_first F.short.1 F.short.2 (fun i => gate_range (F.named i) (m i)) _ _ (nonces_range hkept hfresh)
    (fun t => (card_range _ k).symm.trans_le ((hg t).trans_eq (card_range _ g))), law_pure, mean_pure]

theorem accepted_of (h : Signs) (h' : Robust.Completes.Carried) : Accepted := fun H Γ ρ C cap a s x k g o σ F e ho => by
  rcases ho with ho | ⟨rfl, rfl, hk, hc, ho⟩
  · rw [h H Γ ρ C cap a s x k g F] at ho
    have ho := mem_expected ho
    simp only [law_draws, PMF.mem_support_bind_iff] at ho
    obtain ⟨kept, hkept, fresh, hfresh, m, -, ho⟩ := ho
    obtain ⟨o', a1, a2⟩ := inTurn_pass (H := H) (σ := Γ.σ) (A := a.2) (mu := muOf H (.of a (image a.2 s)) x.msg) (slot := x.slot)
      (gateSlot := x.gateSlot) F.short.1 F.short.2 (fun i => gate_range (F.named i) (m i)) _ (List.range g) (nonces_range hkept hfresh)
    rw [a1, law_pure, PMF.mem_support_pure_iff, e] at ho
    obtain ⟨y, hy⟩ := a2 σ ho.symm
    exact pass_accepted H a F.short.2 _ hy
  · rw [h' H Γ ρ C cap a s x F hk hc] at ho
    have ho := mem_expected ho
    simp only [carried_eq, PMF.mem_support_bind_iff] at ho
    obtain ⟨k, hk, f, hf, m, -, f', hf', ho⟩ := ho
    rw [honest_capped F.short.1 F.short.2 (join_range hk (by split_ifs; exacts [hf, hf'])) (gate_range (F.named 0) m),
      law_pure, PMF.mem_support_pure_iff, e] at ho
    exact pass_accepted H a F.short.2 _ (pass_of_capped ho.symm)

theorem canSign_of (h : Signs) : CanSign := fun H Γ ρ C cap a s x k g F hσ => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero F.count.1.ne'
  rw [h H Γ ρ C cap a s x _ _ F, expected_eq, law_draws, hσ, pos_iff_ne_zero, Ne,
    PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  obtain ⟨kept, hkept⟩ := exists_many (zero_mem_nonce 3) k 0
  obtain ⟨fresh, hfresh⟩ := exists_many (zero_mem_nonce 2) k 0
  obtain ⟨m, hm⟩ := (many g (unif Gate) 0).support_nonempty
  obtain ⟨i, hi, e⟩ := mem_image.1 (F.slots ▸ mem_image_of_mem x.slot (mem_range.2 F.count.1))
  obtain ⟨i, e⟩ := Option.ne_none_iff_exists'.1 fun c : (List.range g).find? (fun i => @decide (x.gateSlot i = x.slot 0)
    (propDecidable _)) = none => List.find?_eq_none.1 c i (List.mem_range.2 (mem_range.1 hi)) (by simpa using e)
  obtain ⟨σ, e'⟩ := zero_signs_honest H a.2 F.short.1 F.short.2 (muOf H (.of a (image a.2 s)) x.msg) (gate_range (F.named i) (m i))
  refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨some σ, ?_, rfl⟩, Option.some_ne_none σ⟩
  simp only [PMF.mem_support_bind_iff]
  refine ⟨_, hkept, _, hfresh, m, hm, ?_⟩
  rw [List.range_succ_eq_map, inTurn_head e (join_zero ▸ e'), law_pure]
  exact (PMF.mem_support_pure_iff _ _).2 rfl
end ExactSeeds.Robust.Proof
