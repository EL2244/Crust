import SpongeEnd.Red
import Sponge.FiveGames
import Oracle.GenBaseA
import Oracle.Verify
/-! A game over the permutation is covered by a game over the five functions; budgets. -/
namespace Threshold.Moulin.Perm
open Skel Skel.Dist Skel.Prog Classical Orc Sponge
open E2E (Y)

/-- Both sponges agree at this point. -/
def Narrow (p : XQ) : Prop := p.1 = .shake128 → p.2.1.length < 168
theorem narrow_eq (π : St → St) {α : Type} {T : Orc α} (h : Skel.Asks Narrow T) (g : α → Rat) :
    (under (sponge π) T).E g = (under (Five.sponge π) T).E g := by
  induction T with
  | ret a => rw [under_ret, under_ret]
  | ask p k ih =>
    obtain ⟨d, M, j⟩ := p
    have c : ¬(d = .shake128 ∧ 168 ≤ M.length) := fun z => Nat.not_le.2 (h.1 z.1) z.2
    have e : Five.sponge π (d, M, j) = sponge π (d, M, j) := if_neg c
    rw [under_ask, under_ask, e]
    exact ih _ (h.2 _)
  | coin d k ih => rw [under_coin, under_coin]; exact E_congr _ fun b => ih b (h b)
section
attribute [local irreducible] Threshold.hash
theorem hash_narrow (d : Dom) (x : Bytes) (n : Nat) (h : d = .shake128 → x.length < 168) : Skel.Asks Narrow (hash d x n) := by
  rw [Orc.hash_eq]
  exact LazyTools.asks_map (LazyTools.asks_askAll _ fun p hp e => (mem_pts.1 hp).2.1 ▸ h ((mem_pts.1 hp).1 ▸ e)) _
theorem expandA_narrow (x : Bytes) : Skel.Asks Narrow (Fips.expandA (Orc.rhoOf x)) :=
  LazyTools.asks_mapM _ fun n _ => LazyTools.asks_bind (hash_narrow _ _ _ fun _ => by simp [Orc.rhoOf]) fun _ => trivial
theorem ball_narrow (x : Bytes) : Skel.Asks Narrow (Fips.sampleInBall x) := LazyTools.asks_bind (hash_narrow _ _ _ nofun) fun _ => trivial
attribute [local irreducible] Fips.expandA Fips.sampleInBall
theorem verify_narrow (x M σ : Bytes) : Skel.Asks Narrow (Fips.verify x M σ) := by
  rw [Orc.verify_eq]
  repeat' first
    | exact hash_narrow _ _ _ nofun | exact expandA_narrow _ | exact ball_narrow _ | refine LazyTools.asks_bind ?_ fun _ => ?_ | split | exact trivial
end

variable {C C' R S : Type} {f : C → C'} {an : C → R → Option R} {A : AdvP C R}
theorem wrapP_budget {k : C' ⊕ PQ → Nat} {k' : C ⊕ PQ → Nat} (h1 : ∀ c, k (.inl (f c)) ≤ k' (.inl c)) (h2 : ∀ p, k (.inr p) ≤ k' (.inr p))
    {n : Nat} (h : A.Budget k' n) : (wrapP f an A).Budget k n := by
  induction A generalizing n with
  | ret o => trivial
  | coin d g ih => rw [wrapP]; exact fun b hb => ih b (h b hb)
  | ask q g ih =>
    cases q with
    | inl c =>
      rw [wrapP]
      refine ⟨Nat.le_trans (h1 c) h.1, fun a => ?_⟩
      have m := fun a => (ih a (h.2 a)).mono (Nat.sub_le_sub_left (h1 c) n)
      cases a with
      | inr a => exact m _
      | inl a =>
        dsimp only
        cases an c a with
        | none => trivial
        | some a => exact m _
    | inr p => rw [wrapP]; exact ⟨Nat.le_trans (h2 p) h.1, fun a => (ih a (h.2 a)).mono (Nat.sub_le_sub_left (h2 p) n)⟩
theorem wrapP_cmd {k : C' → Nat} {k' : C → Nat} (h1 : ∀ c, k (f c) ≤ k' c) {n : Nat} (h : A.Budget (onCmd k') n) :
    (wrapP f an A).Budget (onCmd k) n := wrapP_budget (k := onCmd k) (k' := onCmd k') h1 (fun _ => Nat.le_refl 0) h
theorem wrapP_ends {ok : Forgery → Prop} (h0 : ok default) (h : Ends ok A) : Ends ok (wrapP f an A) := by
  induction A with
  | ret o => exact h
  | coin d g ih => rw [wrapP]; exact fun b hb => ih b (h b hb)
  | ask q g ih =>
    cases q with
    | inl c =>
      rw [wrapP]
      intro a
      cases a with
      | inr a => exact ih _ (h _)
      | inl a =>
        dsimp only
        cases an c a with
        | none => exact h0
        | some a => exact ih _ (h _)
    | inr p => rw [wrapP]; exact fun a => ih a (h a)

/-- A step x over π against a step y over the five functions: I holds after it, or the answer is lost and the flag is set. -/
def Covers (π : St → St) (I flag : S → Prop) (an : R → Option R) (x y : Orc (R × S)) : Prop :=
  ∀ g g' : R × S → Rat, (∀ r, g r ≤ 1) → (∀ a a' s, I s → an a = some a' → g (a', s) ≤ g' (a, s)) →
    (∀ a s, an a = none → flag s → 1 ≤ g' (a, s)) → (under (sponge π) x).E g ≤ (under (Five.sponge π) y).E g'
theorem passes {st : (St → St) → S → C → Orc (R × S)} {st' : S → C' → Orc (R × S)} {judge : Forgery → S → Orc Bool} {I flag : S → Prop}
    {off : C → Nat} (hs : ∀ π, Holds pinned π → ∀ s c, off c = 0 → I s → Covers π I flag (an c) (st π s c) (st' s (f c)))
    (hn : ∀ o s, Skel.Asks Narrow (judge o s)) (hf : ∀ s, flag s → judge default s = .ret true) (hA : A.Budget (onCmd off) 0) {s : S} (h : I s) :
    Sponge.wins pinned st s judge A ≤ Five.winsBy Five.sponge pinned (fun _ => st') s judge (wrapP f an A) := by
  refine E_mono_supp fun π hπ => ?_
  refine Rat.le_trans (le_of_eq' (E_under _ _ ind).symm) (Rat.le_trans ?_ (le_of_eq' (E_under _ _ ind)))
  induction A generalizing s with
  | ret o => exact le_of_eq' (narrow_eq π (hn ..) _)
  | coin d k ih =>
    simp only [wrapP, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b (hA b hb) h
  | ask c k ih =>
    have go := fun a s (z : I s) => ih a ((hA.2 a).mono (Nat.sub_le ..)) z
    cases c with
    | inr p => rw [wrapP]; exact go _ _ h
    | inl c =>
      rw [wrapP, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind]
      dsimp only
      rw [under_map, under_map]
      refine hs π (perms_supp hπ) s c (Nat.le_zero.1 hA.1) h _ _ (fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b)
        (fun a a' t z e => ?_) fun a t e z => ?_
      · simp only [e, Option.elim]
        exact go _ _ z
      · simp only [e, Option.elim, Prog.via, Prog.bind]
        rw [hf t z, under_ret, ind_true]

/-- The simulator asks one first chunk at most for each call. -/
def first (p : XQ) : Nat := if p.2.2 = 0 then 1 else 0
theorem block_first (p : XQ) : (Five.block p).Budget first 1 := by
  obtain ⟨d, M, i⟩ := p
  refine budget_map ?_ _
  rw [List.range'_succ, mapM_cons']
  refine Budget.bind (n := 1) (m := 0) ⟨by unfold first; split <;> omega, fun _ => trivial⟩ fun _ => budget_map ?_ _
  refine (LazyTools.budget_mapM_mem (k := 0) _ fun j hj => ?_).mono (Nat.le_of_eq (Nat.zero_mul _))
  exact ⟨Nat.le_of_eq (if_neg (by have := (List.mem_range'_1.1 hj).1; dsimp only; omega)), fun _ => trivial⟩
theorem step_first {L : Nat} (s : Sim) (p : PQ) : (Five.step L s p).Budget first 1 := by
  obtain ⟨_ | _, x⟩ := p <;> rw [Five.step] <;> split <;> try trivial
  · exact fun _ _ => trivial
  · intro u _
    dsimp only
    split
    · trivial
    · refine budget_map ?_ _
      cases Five.parse _ with
      | none => trivial
      | some p => exact block_first p
variable {xof : XQ → C} {get : R → Option Y} {c : C → Nat} (h : ∀ p, c (xof p) ≤ first p)
include h
theorem lift_first {α : Type} {T : Orc α} {n : Nat} (hT : T.Budget first n) : (Sponge.lift xof get T).Budget c n := by
  induction T generalizing n with
  | ret a => trivial
  | ask p k ih =>
    rw [Sponge.lift]
    refine ⟨Nat.le_trans (h p) hT.1, fun a => ?_⟩
    dsimp only
    split
    · exact (ih _ (hT.2 _)).mono (Nat.sub_le_sub_left (h p) n)
    · exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (hT x hx)
theorem joined_first {L q : Nat} (h0 : A.Budget (onCmd c) 0) (hq : A.Budget isPerm q) : (Five.joined L xof get pinned A).Budget c q := by
  refine budget_map (Budget.mono (via_budget (c := c) (c' := c) (b := 1) (fun _ _ => ?_) (fun s p => ?_) A h0 hq _) (by omega)) _
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · exact budget_map (lift_first h (step_first s p)) _
end Threshold.Moulin.Perm
