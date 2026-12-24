import MoulinMajority.Counted.Proof.Coordinator.JudgeLeave
import MoulinMajority.Proof.Selection.Pick
import MoulinMajority.Proof.Selection.SurePick
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Judge
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {E : Library} {a b j k m m' m'' n N ρ ψ i β π : ℕ} {z : ℕ → Search G}
variable {S U out : Finset (Party G)} {p : Selector G}

theorem widths : Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 64 = 7 ∧ Nat.size 65 = 7 ∧ Nat.size (64 + 1) = 7 ∧ Nat.size 128 = 8 ∧
    Nat.size 256 = 9 ∧ Nat.size (128 + 128) = 9 ∧ Nat.size (128 + 128 + 128) = 9 ∧ Nat.size (2 ^ 13) = 14 ∧ Nat.size (2 ^ 14) = 15 := by
  decide +kernel

def others (P W : List (Finset (Party G))) : List (Finset (Party G)) := P.filter fun e => ∀ x ∈ W, Disjoint e x
def trial (y : Search G) (P W : List (Finset (Party G))) (e : ℤ) (B : List (Party G)) (j : ℕ) : Option (List (Finset (Party G)) × List (Party G)) :=
  (y.cover (others P (W.take j)) (e - 2 * j)).map fun U =>
    (W.take j ++ y.pairs U (others P (W.take j)), B.filter fun i => ¬ i ∈ U ∧ ∀ x ∈ W.take j, ¬ i ∈ x)
theorem others_eq (P W : List (Finset (Party G))) : among P (W.foldr (· ∪ ·) ∅) = others P W :=
  List.filter_congr fun e _ => by
    simp only [disjoint_left, mem_ends, not_exists, not_and, decide_eq_decide]
    exact ⟨fun h x g i u => h u x g, fun h i u x g => h x g u⟩
theorem cand_eq (y : Search G) : p.cand ρ y out j = trial y (among p.disputes out) (apart (among p.disputes out)) (places G ρ - #out)
    ((G.members ρ \ out).sort (· ≤ ·)) j := by
  unfold Selector.cand trial; simp only [others_eq]
  congr; funext U; congr 1
  exact sort_eq_of ((sortedLT_sort _).pairwise.filter _) fun i => by simp [mem_ends, and_assoc]
def Sound (ρ : ℕ) (out : Finset (Party G)) (y : List (Finset (Party G)) × List (Party G)) : Prop :=
  (y.1.length ≤ 64 ∧ Duos ρ y.1) ∧ y.2.Pairwise (· < ·) ∧ G.threshold ρ ≤ y.2.length ∧ ∀ i ∈ y.2, i ∈ G.members ρ ∧ i ∉ out
theorem cand_sound [Fair G] {x : Search G} {y} (D : Duos ρ p.disputes) (h : p.cand ρ x out j = some y) : Sound ρ out y := by
  obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 h
  have D1 : Duos ρ (among p.disputes out) := D.among
  have D2 : Duos ρ ((apart (among p.disputes out)).take j) := D1.mono ((List.take_sublist ..).trans (apart_sublist _)).subset
  obtain ⟨h1, h2⟩ := (x.least _ _).1 U hU
  obtain ⟨h3, h4, -⟩ := x.holds _ U (fun e u => (D1.among e u).1) h1
  have D3 : Duos ρ (_ ++ _) := fun e u => (List.mem_append.1 u).elim (D2 e) (D1.among.mono h3 e)
  refine ⟨⟨D3.apart ?_, D3⟩, (sortedLT_sort _).pairwise, ?_, fun i u => by simp at u; tauto⟩
  · exact List.pairwise_append.2 ⟨(apart_pairwise _).sublist (List.take_sublist ..), h4, fun a ha b hb =>
      disjoint_of_subset_left (subset_foldr_union ha) (mem_among.1 (h3 hb)).2.symm⟩
  · have := ends_card _ fun e u => (D2 e u).1
    have := List.length_take_le j (apart (among p.disputes out))
    generalize List.foldr (· ∪ ·) (∅ : Finset (Party G)) _ = T at *
    have := le_card_sdiff (out ∪ U ∪ T) (G.members ρ); have := card_union_le (out ∪ U) T; have := card_union_le out U
    rw [length_sort]; unfold places at h2; omega
abbrev tried : Cost.Rep (List (Finset (Party G)) × List (Party G)) := Cost.both (duos 128) (many seat 256)
abbrev stage (b : ℕ) : Cost.Rep ((ℕ × List (Finset (Party G)) × ℤ) × List (Finset (Party G)) × List (Party G)) :=
  Cost.both (Cost.both (sized b) (Cost.both (duos (2 ^ 13)) (sized (2 ^ 16 + 16)))) (Cost.both (duos 64) (many seat 256))
theorem others_made : Made 500 fun g => ∀ (G : Setup) [Fair G] E (x : Cost.Held (Cost.both (duos (G := G) (2 ^ 13)) (duos (G := G) 64))),
    Ev E x.w (others x.a.1 x.a.2) (duos (2 ^ 13)) g (2 ^ 31) :=
  ⟨_, fun G _ E x => Ev.le (by unfold others; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem trial_made : Made 2000 fun g => ∀ (G : Setup) [Fair G] E (z : ℕ → Search G) b ψ [Searches E z b ψ] ρ
    (x : Cost.Held (stage (G := G) b)) (j : Cost.Held (upto 65)), Duos ρ x.a.1.2.1 → x.a.1.2.2 ≤ #(G.members ρ) - G.threshold ρ →
    Ev E (pair x.w j.w) (trial (z x.a.1.1) x.a.1.2.1 x.a.2.1 x.a.1.2.2 x.a.2.2 j.a) (maybe tried) g (2 ^ 32 + 2 * ψ) :=
  ⟨_, fun G _ E z b ψ _ ρ x j e₁ e₂ => by
    have D : Duos ρ (others x.a.1.2.1 (x.a.2.1.take j.a)) := e₁.mono (List.filter_subset_self _)
    have g := (Ev.want : Ev E (pair x.w j.w) (x.a.2.1.take j.a) (duos 64) _ _).keep fun u p =>
      have : Has (duos 64) (x.a.2.1.take j.a) u := ⟨p⟩
      ((Ev.want : Ev E (pair (pair x.w j.w) u) (x.a.1.2.1, x.a.2.1.take j.a) _ _ _).once (f := fun y => others y.1 y.2)
        (others_made.spec G E)).keep fun t q =>
        have : Has (duos (2 ^ 13)) (others x.a.1.2.1 (x.a.2.1.take j.a)) t := ⟨q⟩
        have h := ev_cover (z := z) (Ev.into' (inferInstance : Ev E (pair (pair (pair x.w j.w) u) t)
          (x.a.1.1, others x.a.1.2.1 (x.a.2.1.take j.a), x.a.1.2.2 - 2 * (j.a : ℤ)) _ _ _)) D (by omega)
        Ev.caseOption (r := fun U s => few 128 U s ∧ IsLeastCover (others x.a.1.2.1 (x.a.2.1.take j.a)).toFinset U) (r' := maybe tried)
          (Option.map fun U => (x.a.2.1.take j.a ++ (z x.a.1.1).pairs U (others x.a.1.2.1 (x.a.2.1.take j.a)),
            x.a.2.2.filter fun i => ¬ i ∈ U ∧ ∀ y ∈ x.a.2.1.take j.a, ¬ i ∈ y))
          (h.mono (fun _ s => by
            cases e : (z x.a.1.1).cover _ _ <;> rw [e] at s
            exacts [s, ⟨s.1, s.2, (((z _).least _ _).1 _ e).1⟩]) le_rfl) evNone fun U =>
          have : Has (few 128) U.a U.w := ⟨U.ok.1⟩
          have := ev_pairs (z := z) (Ev.want : Ev E (pair (pair (pair (pair x.w j.w) u) t) U.w)
            (x.a.1.1, U.a, others x.a.1.2.1 (x.a.2.1.take j.a)) _ _ _) D U.ok.2
          Ev.into' (inferInstance : Ev E _ (some (_, _)) _ _ _)
    exact g.le (by simp only [wd_eq, widths]; omega), Sized.out.trans (by decide +kernel)⟩
def best (y : Search G) (P W : List (Finset (Party G))) (e : ℤ) (B : List (Party G)) (n : ℕ) := (List.range n).reverse.findSome? (trial y P W e B)
theorem best_made : Made 2500 fun g => ∀ (G : Setup) [Fair G] E (z : ℕ → Search G) b ψ [Searches E z b ψ] ρ
    (x : Cost.Held (stage (G := G) b)), Duos ρ x.a.1.2.1 → x.a.1.2.2 ≤ #(G.members ρ) - G.threshold ρ →
    Ev E x.w (best (z x.a.1.1) x.a.1.2.1 x.a.2.1 x.a.1.2.2 x.a.2.2 (x.a.2.1.length + 1)) (maybe tried) g (2 ^ 39 + 130 * ψ) :=
  ⟨_, fun G _ E z b ψ _ ρ x e₁ e₂ => by
    have g := ev_loop (f := best (z x.a.1.1) x.a.1.2.1 x.a.2.1 x.a.1.2.2 x.a.2.2) (maybe tried)
      (Ev.want : Ev E x.w (x.a.2.1.length + 1) (upto (64 + 1)) _ _) evNone fun i _ u p =>
        (Ev.caseOption (r' := maybe tried) (fun o => o.or (best (z x.a.1.1) x.a.1.2.1 x.a.2.1 x.a.1.2.2 x.a.2.2 i.a))
          (trial_made.spec G E z b ψ ρ x i e₁ e₂).inRound (ev_snd p) fun y => evSome y.ok).as fun _ q => by
          rw [best, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons]
          cases e : trial _ _ _ _ _ i.a <;> rw [e] at q <;> exact q
    exact g.le (by simp only [wd_eq, widths]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters.Judge
