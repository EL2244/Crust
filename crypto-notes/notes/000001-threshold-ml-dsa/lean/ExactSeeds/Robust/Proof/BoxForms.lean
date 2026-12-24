import ExactSeeds.Robust.Proof.BoxDefs
import RobustTools.Proof.WordsSpan
import RobustTools.Proof.EntriesForm
import RobustTools.Proof.Keys
/-! Messages and entries on all streams are the true answers of the hosts of words and of tallies. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Box
open Classical Finset Function Common Engine Setup
open SeedEngine (Points Sets)
open RobustTools (Wording Tallying Coeffs word wordPoint only holding)
open Shares (Rg)
open scoped ENNReal

section Core
variable {Γ : Profile} {G : Engine Γ} (A : Mat) (t : Vec 6 Fq) (h : G.Store)
/-- The points on wires and masks alone. -/
def core : G.Store := ⟨h.wire, h.mask, 0, 0, 0⟩
theorem folded_core (x : G.Test) (c : Rg) (n : ℕ) : x.folded A h c n = x.folded A (core h) c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Test.folded, Test.folded, ih]; rfl
theorem atNode_core (x : G.Test) (c : Rg) (n m : ℕ) (s : G.Sl) (k : ℕ) : x.atNode A h c n m s k = x.atNode A (core h) c n m s k := by
  simp only [Test.atNode, folded_core A h]
theorem tested_core (x : G.Test) (w) (c : Rg) : x.tested A h w c = x.tested A (core h) w c := by
  funext i s
  simp only [Test.tested, folded_core A h]
  rfl
theorem term_core (u : G.Sight) (j : G.H) {c : Rg} (e : G.Elem c) : u.term A t j h e = u.term A t j (core h) e := by
  cases e
  case level => simp only [Sight.term, atNode_core A h]; rfl
  case opened => simp only [Sight.term, folded_core A h]
  all_goals rfl
end Core

section Words
variable {H K S : Type} [Fintype H] [CommRing K] {π : Points H K} (T : SeedEngine.Slots π S) {f : ℕ} (P : Finset H) (σ : Finset S)
/-- The point of a sender on the wire of its own word is this word. -/
theorem wordPoint_self (r : Sets H f → Coeffs H K) (j : H) : wordPoint T P σ r j j = word T P σ r j := by
  obtain ⟨g, -, a, b⟩ := ((RobustTools.Proof.wordForm H K S π T f P σ r r).2.2 j).2.2
  exact (b j trivial).symm.trans a
/-- A word splits into the part of the known streams and the part of the hidden ones. -/
theorem wordPoint_split (C : Finset H) (hid kn : Sets H f → Coeffs H K) (j : H) [∀ U : Sets H f, Decidable (C ⊆ U.1)] :
    wordPoint T P σ (fun U => if C ⊆ U.1 then hid U else kn U) j j =
      wordPoint T P σ (fun U => if C ⊆ U.1 then 0 else kn U) j j + word T P σ (only (holding f C) hid) j := by
  rw [wordPoint_self, wordPoint_self, ← RobustTools.Proof.Word.word_add]
  congr 1
  funext U
  by_cases c : C ⊆ U.1 <;> simp [only, c]
end Words

variable (X : Setup) (μ : X.G.Streams) (w : X.words.Table) (v : X.entering.Table) (m : X.Mem) (st : X.St) (u : X.G.Sight) (j : X.G.H)
theorem core_whole : core (X.whole (X.tab μ w v) m st j) = core (X.points μ m st j) := rfl
theorem word_whole (r g c) (e : X.G.Elem c) (P σ) : (X.whole (X.tab μ w v) m st j).word r g c e P σ j =
    (X.points μ m st j).word r g c e P σ j + word e.slots P σ (only (holding X.Γ.f X.C) (w (r, g) ⟨c, e⟩)) j :=
  wordPoint_split e.slots P σ X.C (w (r, g) ⟨c, e⟩) (m.streams.word r g c e) j

theorem send_eq (hj : j ∈ u.O) : u.message X.A X.t j (X.whole (X.tab μ w v) m st j) =
    fun c e => if IsBare e then X.own μ m st u j c e else Wording.real w (X.sending μ m st u j) ⟨c, e⟩ := by
  funext c e
  have term : u.term X.A X.t j (X.whole (X.tab μ w v) m st j) e = u.term X.A X.t j (X.points μ m st j) e := by
    rw [term_core, core_whole, ← term_core]
  by_cases b : IsBare e
  · obtain ⟨x, rfl⟩ := id b
    simp only [if_pos b, own, Sight.message, term, Sight.cover, zero_mul]
  rw [if_neg b]
  by_cases s : u.Sends X.t e
  · simp only [Wording.real, sending, Setup.frame, own, Sight.message, term, Sight.cover, word_whole, mul_add, s, b, hj, if_true,
      not_false_eq_true, and_self, ← add_assoc]
    cases e
    case bare => exact (b ⟨_, rfl⟩).elim
    all_goals rfl
  · simp only [Wording.real, sending, Setup.frame, Sight.message, s, if_false, false_and, notMem_empty]
theorem entry_eq (y : X.G.Test) : u.entry X.A y j (X.whole (X.tab μ w v) m st j) =
    Tallying.real v (.enter u.g j (u.frame y) (X.ownEntry μ m st u y j)) := by
  funext c
  have tested : y.tested X.A (X.whole (X.tab μ w v) m st j) u.last c = y.tested X.A (X.points μ m st j) u.last c := by
    rw [tested_core, core_whole, ← tested_core]
  have blind (x i s) : (X.whole (X.tab μ w v) m st j).blind x c i s = (X.points μ m st j).blind x c i s +
      v.2 x c i * (X.G.ptsK c).phi ((X.G.slotsK c).a s) X.G.plus.1 ((X.G.ptsK c).x j) := by
    refine (RobustTools.Proof.Entries.point_split _ _ X.G.plus j).trans ?_
    congr 2
    · funext U
      by_cases e : U = X.G.plus
      · subst e; simp [bare, Streams.mix]
      · simp [bare, Streams.mix, e]
    · simp [tab, Streams.mix]
  have tally : (X.whole (X.tab μ w v) m st j).tally u.g c u.O j = (X.points μ m st j).tally u.g c u.O j +
      word (X.G.slotsK c) u.O {0} (only (holding X.Γ.f X.C) (v.1 u.g c)) j :=
    wordPoint_split (X.G.slotsK c) u.O {0} X.C (v.1 u.g c) (m.streams.tally u.g c) j
  by_cases e : y.Uses c
  · simp only [Tallying.real, Sight.frame, ownEntry, Sight.entry, mem_filter, mem_univ, true_and, e, if_true, tested, blind, tally,
      RobustTools.factor, add_mul, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm (f := fun i s => v.2 _ c i * _)]
    simp only [mul_assoc, mul_left_comm ((X.G.ptsK c).weight _ u.O j)]
    abel
  · simp only [Tallying.real, Sight.frame, Sight.entry, mem_filter, mem_univ, true_and, e, if_false]
/-- An involution of three uniform values gives a uniform first value. -/
theorem mean_swap {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] (k : A × B × C → A × B × C)
    (inv : Involutive k) (Φ : A → ℝ≥0∞) :
    mean (unif A) Φ = mean (unif A) fun a => mean (unif B) fun b => mean (unif C) fun c => Φ (k (a, b, c)).1 := by
  have e := mean_unif_equiv inv.toPerm fun p => Φ p.1
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [mean_const] at e
  rw [← e]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_unif_prod]
  rfl
/-- Uniform streams with uniform words and blinds put in are uniform. -/
theorem mean_tab (Φ : X.G.Streams → ℝ≥0∞) : mean (unif X.G.Streams) Φ =
    mean (unif X.G.Streams) fun μ => mean (unif X.entering.Table) fun v => mean (unif X.words.Table) fun w => Φ (X.tab μ w v) := by
  let k (p : X.G.Streams × X.entering.Table × X.words.Table) : X.G.Streams × X.entering.Table × X.words.Table :=
    (X.tab p.1 p.2.2 p.2.1, (p.1.tally, fun x c i => p.1.blind x c i X.G.plus), fun g e => p.1.word g.1 g.2 e.1 e.2)
  have inv : Involutive k := by
    rintro ⟨⟨a, b, c, d, e, f⟩, ⟨v, v'⟩, w⟩
    refine Prod.ext ?_ (Prod.ext (Prod.ext rfl ?_) rfl)
    · simp only [k, tab, Streams.mk.injEq, true_and, and_true]
      funext x c i U
      by_cases q : U = X.G.plus <;> simp [q]
    · simp only [k, tab, if_true]
  exact mean_swap k inv Φ
/-- The sets that hold the corrupt holders form a hidden family. -/
theorem hides : RobustTools.Hides X.words.corrupt X.words.hidden :=
  (RobustTools.Proof.allHide X.G.H X.Γ.f X.C ((card_le_card X.fits.corrupt).trans X.G.plus.2.le)
    (by rw [Fintype.card_fin, X.fits.profile.holders]; omega)).1
theorem residues_field (K : Type) [Field K] [Fintype K] : SeedEngine.residues K = Fintype.card K := by
  rw [SeedEngine.residues, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective (IsLocalRing.residue K)
    ⟨(IsLocalRing.residue K).injective, IsLocalRing.residue_surjective⟩)).symm
theorem entering_ok : X.entering.Ok :=
  ⟨hides X, fun c => (X.entering.large c).trans (residues_field (X.G.K c)).ge, fun _ c => Field.toIsField (X.G.K c)⟩
end ExactSeeds.Robust.Proof.Box
