import MoulinHelped.Counted.Proof.Coordinator.Rep
import MoulinHelped.Counted.Proof.Programs.SeatSet
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {α : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ : ℕ}

abbrev home : _root_.Cost.Rep ℕ := sized (2 ^ 16)
def picked (ρ : ℕ) (p : Selector G) : _root_.Cost.Rep (List (Party G)) := fun S w =>
  seatsOn ρ 128 S w ∧ S.Pairwise (· < ·) ∧ G.minBatch ρ ≤ S.length ∧ (∀ i ∈ S, i ∉ p.blamed ∧ i ∉ p.suspects) ∧ S <+: p.allowed
def picking (ρ : ℕ) : _root_.Cost.Rep (Selector G × Option (List (Party G))) := fun x w =>
  (x.2.isSome → planner ρ x.1 w.fst) ∧ maybe (picked ρ x.1) x.2 w.snd
theorem picked.manned {p : Selector G} {S : List (Party G)} (h : picked ρ p S w) : Manned G ρ := by
  have := h.2.2.1
  obtain ⟨j, e⟩ := List.exists_mem_of_length_pos (l := S) (by unfold Setup.minBatch at this; omega)
  exact ⟨j, h.1.2 j e⟩

namespace Judge
def few (n : ℕ) : _root_.Cost.Rep (Finset (Party G)) := fun s w => w = code (s.sort (· ≤ ·)) ∧ #s ≤ n
abbrev duos (n : ℕ) : _root_.Cost.Rep (List (Finset (Party G))) := many (few 2) n
def Duos (ρ : ℕ) (l : List (Finset (Party G))) : Prop := ∀ e ∈ l, #e = 2 ∧ e ⊆ G.members ρ
theorem many_in {r r' : _root_.Cost.Rep α} : ∀ {l : List α} {k w}, many r k l w → (∀ x ∈ l, ∀ u, r x u → r' x u) → many r' k l w
  | [], _, _, g, _ => many_nil.2 (many_nil.1 g)
  | x :: l, _, _, g, h => by
    obtain ⟨u, t, rfl, g1, g2⟩ := g.split
    exact (many.cons (h x (by simp) u g1) (many_in g2 fun y e => h y (by simp [e]))).le g.1
theorem pairsOn_iff {l : List (Finset (Party G))} : pairsOn ρ n l w ↔ duos n l w ∧ Duos ρ l :=
  ⟨fun h => ⟨many_in h.1 fun e g _ u => ⟨u.1, (h.2 e g).1.le⟩, h.2⟩, fun h => ⟨many_mono (fun _ _ u => ⟨u.1, u.2.trans (by decide)⟩) h.1 h.1.1, h.2⟩⟩
theorem Duos.mono {l l' : List (Finset (Party G))} (h : Duos ρ l) (e : l' ⊆ l) : Duos ρ l' := fun x g => h x (e g)
theorem Duos.near {l : List (Finset (Party G))} (h : Duos ρ l) : Near l := ⟨ρ, fun e g => ⟨(h e g).1.le, (h e g).2⟩⟩
theorem apart_card {T : Finset (Party G)} : ∀ {l : List (Finset (Party G))}, l.Pairwise Disjoint → (∀ e ∈ l, #e = 2 ∧ e ⊆ T) → 2 * l.length ≤ #T
  | [], _, _ => by simp
  | e :: l, h, g => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have := apart_card (T := T \ e) h2 fun x u => ⟨(g x (by simp [u])).1, subset_sdiff.2 ⟨(g x (by simp [u])).2, (h1 x u).symm⟩⟩
    have := card_sdiff_add_card_eq_card (g e (by simp)).2
    have := (g e (by simp)).1
    simp only [List.length_cons]; omega
variable [Fair G]
theorem Duos.apart {l : List (Finset (Party G))} (h : Duos ρ l) (e : l.Pairwise Disjoint) : l.length ≤ 64 := by
  have := apart_card e h; have := card_on (G := G) ρ; omega
theorem Duos.length {l : List (Finset (Party G))} (h : Duos ρ l) (e : l.Nodup) : l.length ≤ 2 ^ 13 := by
  rw [← List.toFinset_card_of_nodup e]
  refine (card_le_card (t := powersetCard 2 (G.members ρ)) fun x g => ?_).trans ?_
  · have := h x (List.mem_toFinset.1 g); exact mem_powersetCard.2 ⟨this.2, this.1⟩
  · rw [card_powersetCard]; exact (Nat.choose_le_choose 2 (card_on ρ)).trans (by decide +kernel)
theorem on_length {l : List (Party G)} (h : ∀ j ∈ l, j ∈ G.members ρ) (e : l.Nodup) : l.length ≤ 128 := by
  rw [← List.toFinset_card_of_nodup e]; exact (card_le_card fun x g => h x (List.mem_toFinset.1 g)).trans (card_on ρ)
theorem on_card {S : Finset (Party G)} (h : S ⊆ G.members ρ) : #S ≤ 128 := (card_le_card h).trans (card_on ρ)
theorem seats_of {l : List (Party G)} (h : many (sized a) n l w) : many seat n l w :=
  many_mono (fun j _ u => ⟨u.1, u.1 ▸ seat_size j⟩) h h.1
theorem cnts_of {l : List (Party G)} (h : many (sized a) n l w) (e : l.length ≤ k) : many cnt k l w :=
  many_mono (fun j _ u => ⟨u.1, u.1 ▸ (seat_size j).trans (by decide)⟩) h e
section
variable {S T : Finset (Party G)} {i : Party G}
instance (priority := 1050) evFewSort [h : Ev E v S (few n) c m] : Ev E v (S.sort (· ≤ ·)) (many seat n) c m :=
  h.as fun _ u => u.1 ▸ many_seats (by simpa using u.2)
instance (priority := 1050) [g : Ev E v S (few n) c' m'] [h : Ev E v (∃ y ∈ S.sort (· ≤ ·), y = i) (sized a) c m] :
    Ev E v (i ∈ S) (sized 2) c m := h.test (by simp)
instance [h : Ev E v (∀ j ∈ S, ¬ j ∈ T) (sized a) c m] : Ev E v (Disjoint S T) (sized 2) c m := h.test disjoint_left.symm
instance : _root_.Cost.Sub (few (G := G) 2) (sized 517) := ⟨fun S _ u => ⟨u.1, by have := set_size S; have := u.2; rw [u.1]; change (code S).size ≤ _; omega⟩⟩
instance : InParts (few (G := G) 2) := ⟨⟩
instance : Encodes (few (G := G) 2) 517 .id 1 := ⟨fun _ z => ev_id (Sub.out _ _ z.ok)⟩
end

structure Neat (ρ : ℕ) (p : Selector G) : Prop where
  (named : p.blamed.Nodup ∧ ∀ j ∈ p.blamed, j ∈ G.members ρ) (queue : p.queue.Nodup ∧ ∀ j ∈ p.queue, j ∈ G.members ρ)
  (suspects : p.suspects.Nodup ∧ ∀ j ∈ p.suspects, j ∈ G.members ρ) (pairs : p.disputes.Nodup ∧ Duos ρ p.disputes)
  (matched : p.matched.length ≤ 64 ∧ Duos ρ p.matched) (allowed : p.allowed.Pairwise (· < ·) ∧ ∀ j ∈ p.allowed, j ∈ G.members ρ)
section
variable {p : Selector G}
omit [Fair G] in
theorem _root_.MoulinHelped.Counted.Cheaters.planner.neat (h : planner ρ p w) : Neat ρ p :=
  let ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨⟨h1.2, h1.1.2⟩, ⟨h2.2, h2.1.2⟩, ⟨h3.2, h3.1.2⟩, ⟨h4.2, h4.1.2⟩, ⟨h5.1.1, h5.2⟩, h7, h6.2⟩
variable [h : Ev E v p (planner ρ) c m]
instance : Ev E v p.blamed (many seat 128) (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, _, _, e, u, _⟩ => e ▸ seats_of u.1.1
instance : Ev E v p.queue (many seat 128) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, _, _, _, e, _, u, _⟩ => e ▸ seats_of u.1.1
instance : Ev E v p.suspects (many seat 128) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, e, _, _, u, _⟩ => e ▸ seats_of u.1.1
instance : Ev E v p.disputes (duos (2 ^ 13)) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ ⟨_, _, _, _, _, _, e, _, _, _, u, _⟩ => e ▸ (pairsOn_iff.1 u.1).1
instance : Ev E v p.matched (duos 64) (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) :=
  h.place 4 fun _ ⟨_, _, _, _, _, _, e, _, _, _, _, u, _⟩ => e ▸ (pairsOn_iff.1 u).1
instance : Ev E v p.allowed (many seat 128) (.comp (placeCode 8) c) (m + (2 * 8 + 1) + 1) :=
  h.place 8 fun _ ⟨_, _, _, _, _, _, e, _, _, _, _, _, u, _⟩ => e ▸ seats_of u.1
omit [Fair G]
instance : Ev E v p.wide (sized 2) (.comp (placeCode 5) c) (m + (2 * 5 + 1) + 1) :=
  h.place 5 fun _ ⟨_, _, _, _, _, _, e, _⟩ => e ▸ ⟨rfl, Small.out p.wide⟩
instance : Ev E v p.stuck (sized 2) (.comp (placeCode 6) c) (m + (2 * 6 + 1) + 1) :=
  h.place 6 fun _ ⟨_, _, _, _, _, _, e, _⟩ => e ▸ ⟨rfl, Small.out p.stuck⟩
instance evFailed : Ev E v p.failed (sized 2) (.comp (placeCode 7) c) (m + (2 * 7 + 1) + 1) :=
  h.place 7 fun _ ⟨_, _, _, _, _, _, e, _⟩ => e ▸ ⟨rfl, Small.out p.failed⟩
end
abbrev parts (n₁ n₂ n₃ n₄ n₅ : ℕ) : _root_.Cost.Rep (List (Party G) × List (Party G) × List (Party G) × List (Finset (Party G)) × List (Finset (Party G)) ×
    Bool × Bool × Bool × List (Party G) × Unit) := _root_.Cost.both (many seat n₁) (_root_.Cost.both (many seat n₂) (_root_.Cost.both (many seat n₃) (_root_.Cost.both (duos n₄) (_root_.Cost.both (duos n₅)
      (_root_.Cost.both (sized 2) (_root_.Cost.both (sized 2) (_root_.Cost.both (sized 2) (_root_.Cost.both (many seat 128) (sized 1)))))))))
def spineCode : ℕ → ℕ → Code | _, 0 => .num 0 | i, n + 1 => .pair (placeCode i) (spineCode (i + 1) n)
omit [Fair G] in
theorem ev_spine : ∀ n i, Ev E w () (fun _ u => u = tuple ((List.range' i n).map (place · w))) (spineCode i n) (n * (2 * (i + n) + 2) + 1)
  | 0, _ => evEnd.mono (fun _ => id) (by omega)
  | n + 1, i => (((⟨_, _, run_place i w, rfl, le_rfl⟩ : Ev E w () (fun _ u => u = place i w) _ _).two (ev_spine n (i + 1))).as
      fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g']; rfl).le (by rw [show i + 1 + n = i + (n + 1) by omega, Nat.add_mul]; omega)
instance : Sized (spineCode 0 9) 100 := ⟨by decide +kernel⟩
theorem ev_plan {n₁ n₂ n₃ n₄ n₅ : ℕ} {p : Selector G} (e : Neat ρ p) (h : Ev E v (p.blamed, p.queue, p.suspects, p.disputes, p.matched,
    p.wide, p.stuck, p.failed, p.allowed, ()) (parts n₁ n₂ n₃ n₄ n₅) c m) : Ev E v p (planner ρ) (.comp (spineCode 0 9) c) (m + 181 + 1) :=
  h.comp fun u ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ => (ev_spine 9 0).as fun _ g =>
    ⟨_, _, _, _, _, _, by rw [g, ← h6.1, ← h7.1, ← h8.1]; rfl,
    ⟨⟨cnts_of h1 (on_length e.named.2 e.named.1), e.named.2⟩, e.named.1⟩, ⟨⟨cnts_of h2 (on_length e.queue.2 e.queue.1), e.queue.2⟩, e.queue.1⟩,
    ⟨⟨cnts_of h3 (on_length e.suspects.2 e.suspects.1), e.suspects.2⟩, e.suspects.1⟩,
    ⟨pairsOn_iff.2 ⟨h4.le (e.pairs.2.length e.pairs.1), e.pairs.2⟩, e.pairs.1⟩, pairsOn_iff.2 ⟨h5.le e.matched.1, e.matched.2⟩,
    ⟨cnts_of h9 h9.1, e.allowed.2⟩, e.allowed.1⟩

section
variable {y : Finding G} [h : Ev E v y (found ρ) c m]
instance : Ev E v y.blamed (many seat 128) (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, e, u, _⟩ => e ▸ seats_of u.1
instance : Ev E v y.disputes (duos (2 ^ 14)) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, _, e, _, u, _⟩ => e ▸ (pairsOn_iff.1 u).1
instance : Ev E v y.silent (many seat 128) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, _, _, _, e, _, _, u, _⟩ => e ▸ seats_of u.1
omit [Fair G] in
instance : Ev E v y.misfit (maybe (table vals)) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ ⟨_, _, _, _, e, _, _, _, _, u⟩ => e ▸ u
end
end Judge
end MoulinHelped.Counted.Cheaters
