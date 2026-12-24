import Faest.QProof.IcmTreeDefs
import Faest.Proof.IdealTreeSized
import Faest.QProof.Tri
/-! Conditional sampling from one uniform value. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx Swap
variable {α β γ : Type}

/-- `Q` holds for all positive multiples of some number. -/
def Mult (Q : Nat → Prop) : Prop := ∃ n, 0 < n ∧ ∀ k, 0 < k → Q (n * k)

theorem Mult.all (l : List α) {Q : α → Nat → Prop} (h : ∀ a ∈ l, Mult (Q a)) : Mult fun N => ∀ a ∈ l, Q a N := by
  induction l with
  | nil => exact ⟨1, Nat.one_pos, fun _ _ _ h => nomatch h⟩
  | cons a l ih =>
    obtain ⟨n, hn, h1⟩ := h a List.mem_cons_self
    obtain ⟨n', hn', h2⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨n * n', Nat.mul_pos hn hn', fun k hk b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Nat.mul_assoc]; exact h1 _ (Nat.mul_pos hn' hk)
    · rw [Nat.mul_comm n, Nat.mul_assoc]; exact h2 _ (Nat.mul_pos hn hk) b hb

theorem Mult.get {Q : Nat → Prop} (h : Mult Q) : ∃ M, Q (M + 1) := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n - 1, by have := h 1 Nat.one_pos; rwa [Nat.mul_one, show n = n - 1 + 1 by omega] at this⟩

/-- `e` is the mean over a list of length `N`. -/
def Rep (e : (α → Rat) → Rat) (N : Nat) : Prop := ∃ l : List α, l.length = N ∧ ∀ g, e g * N = lsum l g

theorem Rep.mult {e : (α → Rat) → Rat} {n : Nat} (h : Rep e n) (hn : 0 < n) : Mult (Rep e) := by
  obtain ⟨l, hl, h⟩ := h
  refine ⟨n, hn, fun k _ => ⟨(List.range k).flatMap fun _ => l, ?_, fun g => ?_⟩⟩
  · rw [Tree.Sz.length_flatMap_const _ fun _ => hl, List.length_range, Nat.mul_comm]
  · rw [lsum_flatMap, lsum_const, List.length_range, ← h, Rat.natCast_mul]; grind

theorem rep_expect (p : Prog Sig.empty α) : Mult (Rep p.expect) := by
  induction p with
  | pure a => exact Rep.mult (n := 1) ⟨[a], rfl, fun g => by simp⟩ Nat.one_pos
  | query q => exact nomatch q
  | unif j k ih =>
    obtain ⟨M, h⟩ := (Mult.all (List.finRange (j + 1)) fun i _ => ih i).get
    have h' : ∀ i, Rep (k i).expect (M + 1) := fun i => h i (List.mem_finRange i)
    obtain ⟨L, hL⟩ := Classical.axiomOfChoice h'
    refine Rep.mult (n := (j + 1) * (M + 1)) ⟨(List.finRange (j + 1)).flatMap L, ?_, fun g => ?_⟩ (Nat.mul_pos (by omega) (by omega))
    · rw [Tree.Sz.length_flatMap_const _ fun i => (hL i).1, List.length_finRange]
    · rw [lsum_flatMap, ← lsum_congr fun i _ => (hL i).2 g, lsum_mul_right, expect_unif, avg, card_fin, Rat.natCast_mul]
      have : ((j + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (by omega))
      show lsum (List.finRange (j + 1)) _ / _ * _ = _
      generalize ((j + 1 : Nat) : Rat) = x at *
      grind

open Classical in
noncomputable def fibre (l : List (β × γ)) (o : β) : List (β × γ) := l.filter fun s => s.1 = o

theorem lsum_fibre (l : List (β × γ)) (o : β) (F) : lsum (fibre l o) F = lsum l fun s => ind (s.1 = o) * F s := by
  rw [fibre, lsum_filter]
  exact lsum_congr fun s _ => by by_cases e : s.1 = o <;> simp [e, ind]

theorem fibre_pos {l : List (β × γ)} {r} (h : r ∈ l) : 0 < (fibre l r.1).length :=
  List.length_pos_of_mem (a := r) (by simp [fibre, h])

theorem lsum_regroup (l : List (β × γ)) (F) :
    lsum l F = lsum l fun r => lsum (fibre l r.1) F / (fibre l r.1).length := by
  simp only [lsum_fibre, ← lsum_div]
  rw [lsum_comm]
  refine lsum_congr fun s hs => ?_
  have e : ∀ r ∈ l, ind (s.1 = r.1) * F s / (fibre l r.1).length = ind (r.1 = s.1) * 1 * (F s / (fibre l s.1).length) := fun r _ => by
    by_cases e : s.1 = r.1
    · rw [ind_true e, ind_true e.symm, e]; grind
    · rw [ind_false e, ind_false (Ne.symm e)]; grind
  rw [lsum_congr e, lsum_mul_right, ← lsum_fibre, lsum_const]
  have : ((fibre l s.1).length : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (fibre_pos hs))
  grind

theorem cond_one [Inhabited γ] (p : Prog Sig.empty (β × γ)) : Mult fun N => ∀ M, N = M + 1 →
    ∃ φ : β → Fin (M + 1) → γ, ∀ F, p.expect F = p.expect fun r => avg fun w => F (r.1, φ r.1 w) := by
  obtain ⟨N0, l, -, hl⟩ := (rep_expect p).get
  let e (o : β) (g : γ → Rat) : Rat := lsum (fibre l o) (fun s => g s.2) / (fibre l o).length
  have h1 : ∀ r ∈ l, Mult (Rep (e r.1)) := fun r hr => Rep.mult (n := (fibre l r.1).length)
    ⟨(fibre l r.1).map (·.2), List.length_map _, fun g => by
      have : ((fibre l r.1).length : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (fibre_pos hr))
      rw [lsum_map]; simp only [e]; grind⟩ (fibre_pos hr)
  obtain ⟨n, hn, h2⟩ := Mult.all l h1
  refine ⟨n, hn, fun k hk M hM => ?_⟩
  have h3 : ∀ o, ∃ m : List γ, (∃ r ∈ l, r.1 = o) → m.length = M + 1 ∧ ∀ g, e o g * (M + 1 : Nat) = lsum m g := fun o => by
    by_cases c : ∃ r ∈ l, r.1 = o
    · obtain ⟨r, hr, rfl⟩ := c
      obtain ⟨m, hm⟩ := hM ▸ h2 k hk r hr
      exact ⟨m, fun _ => hm⟩
    · exact ⟨[], fun h => absurd h c⟩
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice h3
  refine ⟨fun o w => (m o).getD w default, fun F => ?_⟩
  have n0 : ((N0 + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (by omega))
  have m0 : ((M + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (by omega))
  have key : lsum l F = lsum l fun r => avg fun w : Fin (M + 1) => F (r.1, (m r.1).getD w default) := by
    rw [lsum_regroup]
    refine lsum_congr fun r hr => ?_
    obtain ⟨a, b⟩ := hm r.1 ⟨r, hr, rfl⟩
    have c := lsum_finRange_getD (l := m r.1) (m := M + 1) (by omega) default fun x => F (r.1, x)
    rw [List.take_of_length_le (by omega), ← b] at c
    have d : lsum (fibre l r.1) F = lsum (fibre l r.1) fun s => F (r.1, s.2) := lsum_congr fun s hs => by
      have : s.1 = r.1 := by simpa [fibre] using (List.mem_filter.1 hs).2
      rw [← this]
    rw [avg, card_fin, d]
    show _ = lsum (List.finRange (M + 1)) _ / _
    rw [c]; simp only [e]; grind
  rw [← hl, ← hl] at key
  grind

theorem exists_cond {ι β γ : Type} [Enum ι] [Inhabited γ] (p : ι → Prog Sig.empty (β × γ)) :
    ∃ (M : Nat) (φ : ι → β → Fin (M + 1) → γ), Cond p φ := by
  obtain ⟨M, h⟩ := (Mult.all (Enum.elems : List ι) fun i _ => cond_one (p i)).get
  obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice fun i => h i (Enum.complete i) M rfl
  exact ⟨M, φ, hφ⟩

/-- Every output has positive probability. -/
theorem all_pos {α : Type} (p : Prog Sig.empty α) : All (fun a => 0 < p.expect fun a' => ind (a' = a)) p := by
  induction p with
  | pure a => show 0 < ind (a = a); rw [ind_true rfl]; decide
  | query q => exact nomatch q
  | unif j k ih =>
    refine fun i => (ih i).mono fun a h => ?_
    have := le_lsum_of_mem (l := Enum.elems) (f := fun i => (k i).expect fun a' => ind (a' = a))
      (fun _ _ => expect_nonneg _ fun _ => ind_nonneg _) (Enum.complete i)
    rw [expect_unif, avg]
    exact div_pos' (by grind) card_pos'

end Faest.QI.Tr
