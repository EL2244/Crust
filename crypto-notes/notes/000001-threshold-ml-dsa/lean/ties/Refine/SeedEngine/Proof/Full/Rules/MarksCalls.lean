import Refine.SeedEngine.Proof.Full.Rules.Marks
/-! # The calls but grow, named and check -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes most wire addNode addShown bare addStep addLine told vec_val snoc_val word_val need_refused vec_nil)
open Code
variable {c d : Program} {m n : ℕ}

theorem Firm.short' [Mode] (h : Firm c n) {k : ℕ} (hk : n + k < 2 ^ 32) : Short' c k := fun G hG => by have := h.region_len hG; omega
theorem bare_plain (round kind ring count U) : (bare round kind ring count U).mask = none ∧ (bare round kind ring count U).also.val = [] :=
  ⟨rfl, vec_nil⟩
theorem Marks.keepIn (a : Marks c d m) (f U after also) (hm : m + 240 < 2 ^ 32)
    (hs : Short' d (room (Build.head d f).ring (Build.head d f).count.val)) : Marks c (keepIn f U after also d).2 (m + 240) := by
  unfold Full.keepIn
  dsimp only
  generalize (Shaped d f ∧ _) = p
  obtain ⟨x, y⟩ := (a.need p).maskedIn (sends d .Kept f U after) .All 0#u32 also (by omega) hs
  exact x.addRow _ (fun w hw => y w (List.mem_of_mem_head? hw)) (by omega)
theorem Marks.keepDot (a : Marks c d m) (x U after) (hm : m + 240 < 2 ^ 32) (hs : Short' d (room (wire d x.left.wire).ring (lanes d x).val)) :
    Marks c (keepDot x U after d).2 (m + 240) := by
  unfold Full.keepDot
  dsimp only
  generalize (Dotted d x none ∧ _) = p
  obtain ⟨y, z⟩ := (a.need p).maskedIn (dotPlace d .Kept x none U after) .All 0#u32 0#u32 (by omega) hs
  refine y.addRow _ ?_ (by omega)
  rintro _ ⟨⟩
  refine z _ ?_
  have := a.under.1
  show _ ∈ (List.range' (vec (d.plan.nodes.val ++ _)).val.length _).map word
  rw [vec_val (by simp [slotsOf_zero]; omega)]
  simp [slotsOf_zero, masked]
theorem Marks.mapM {α β : Type} (f : α → Makes β) (k : ℕ) (hf : ∀ x d m, Marks c d m → m + k < 2 ^ 32 → Marks c (f x d).2 (m + k)) :
    ∀ (l : List α) d m, Marks c d m → m + l.length * k < 2 ^ 32 → Marks c (l.mapM (m := Makes) f d).2 (m + l.length * k)
  | [], _, _, a, _ => a.mono (by omega)
  | x :: l, d, m, a, h => by
    rw [List.length_cons, Nat.succ_mul] at h ⊢
    rw [mapM_cons']
    exact (Marks.mapM f k hf l _ _ (hf x d m a (by omega)) (by omega)).mono (by omega)
theorem Firm.dot_room [Mode] (h : Firm c n) {x : Dot} (hm : n + dotCost c x < 2 ^ 32) : Short' c (Full.room (Build.wire c x.left.wire).ring (lanes c x).val) := by
  have := room_mono (Build.wire c x.left.wire).ring (lanes_le c x)
  unfold dotCost at hm
  exact h.short' (by dsimp only at hm; omega)
theorem Marks.packed (a : Marks c d m) (on : Bool) : Marks c { d with packs := on } m := a.same rfl rfl rfl rfl same8 id
theorem Firm.marks_lateAt [Mode] (h : Firm c n) (e t : Usize) (on : Bool) (hc : n + dotCost c c.growth.ahead.val[e.val]!.inner < 2 ^ 31) :
    Marks c (Full.lateAt e t on c).2 (n + 280) := by
  have a := Marks.refl h.under
  have s := h.dot_room (x := c.growth.ahead.val[e.val]!.inner) (by omega)
  have b : ∀ s v p, Marks c (Build.need { c with slot := s, packs := on, growth.ahead := v } p) n := fun _ _ _ =>
    a.same rfl rfl rfl rfl same8 fun h => ((need_refused ..).1 h).1
  have k : ∀ s v p x U t z y L, L.wire = none → Short' c (Full.room (Build.wire c x.left.wire).ring (lanes c x).val) →
      Marks c (Full.addRow L { (Full.keepDot x U t (Build.need { c with slot := s, packs := on, growth.ahead := v } p)).2 with
        slot := z, packs := y }) (n + 280) :=
    fun s v p x U t z y L e o => (((b s v p).keepDot x U t (by omega) o).same (e := { (Full.keepDot x U t (Build.need
      { c with slot := s, packs := on, growth.ahead := v } p)).2 with slot := z, packs := y }) rfl rfl rfl rfl same8 id).addRow L
      (by simp [e]) (by omega)
  exact k _ _ _ _ _ _ _ _ _ rfl s
theorem Firm.marks [Mode] (h : Firm c n) (x : Call) (hx : Fine c x) (hc : n + x.cost c < 2 ^ 31) (h1 : x ≠ .grow) (h2 : ∀ i π, x ≠ .named i π)
    (h3 : ∀ r, x ≠ .check r) : Marks c (x.next c) (n + 50000) := by
  have a := Marks.refl h.under
  have sl := h.slots_le.1
  have src : Unturned .Source := .inl rfl
  cases x
  case grow => exact absurd rfl h1
  case named i π => exact absurd rfl (h2 i π)
  case check r => exact absurd rfl (h3 r)
  case first x =>
    cases x <;> simp only [Call.next, Build.Call.next, Call.cost, Build.Call.cost] at hc ⊢
    case output w => exact (Marks.output h.under (by omega) w).mono (by omega)
    case sourceUp | sourceDown | sourceSmall | keepUnder => exact hx.elim
    case turnTo | factors => exact (a.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl same8 id
    case tie | numbers | checkRing | guard | «seal» => exact (a.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl same8 fun h => ((need_refused ..).1 h).1
    case source => exact (a.drawnIn src _ _ _ _ _ (by omega) (h.short' (by omega))).mono (by omega)
    case paired =>
      unfold paired; dsimp only; split
      · exact (a.apart src _ _ _ _ (by omega)).mono (by omega)
      · exact ((a.apart src _ _ _ _ (by omega)).apart src _ _ _ _ (by omega)).mono (by omega)
    case given | ofSet | xor | not | and | flip | concat | sumOf | low => exact ((a.need _).addNode _ (by omega)).mono (by omega)
    case zeros => exact (a.addNode _ (by omega)).mono (by omega)
    case givenPublic => exact (a.addShown _ _ _ _ (by omega)).mono (by omega)
    case input j r k t =>
      exact ((a.need _).maskedIn (bare t (.Input j) r k (Build.one j)) _ _ _ (by omega) (h.short' (k := Full.room r k.val) (by omega))).1.mono (by omega)
    case keep => exact (a.keepIn _ _ _ _ (by omega) (h.short' (by omega))).mono (by omega)
    case «open» => exact (((a.need _).told _ ⟨rfl, vec_nil⟩ (by omega)).addRow _ (fun _ e => by cases e) (by omega)).mono (by omega)
    case loose r k v U t =>
      have := h.lengths.1
      exact (((a.need _).drawnIn (.inr (.inl rfl)) _ _ _ _ _ (by omega) (h.short' (k := Full.room r k.val) (by omega))).addStep _ (fun y hy => by
        obtain rfl : y = word c.plan.nodes.val.length := by simpa [spent, bare, Full.drawn] using hy
        exact (word_val (by omega)).ge) (by omega)).mono (by omega)
    case sum => exact (a.told _ (bare_plain ..) (by omega)).mono (by omega)
    case note => exact ((a.need _).told _ (bare_plain ..) (by omega)).mono (by omega)
    case cut => exact ((((a.need _).addShown _ _ _ _ (by omega)).addShown _ _ _ _ (by omega)).addStep _ (by simp [spent, bare]) (by omega)).mono (by omega)
    case claim => exact ((a.need _).addRow _ (fun _ e => by cases e) (by omega)).mono (by omega)
    case sourceInAll k =>
      exact (Marks.mapM (c := c) _ 80 (fun s d m a h => a.apart src _ _ _ _ h) (List.range c.plan.terms.slots.val) c n a (by simp; omega)).mono
        (by simp; omega)
  all_goals simp only [Call.next, Call.cost, Build.Call.cost] at hc ⊢
  case follow | pack => exact (a.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl same8 id
  case tieParts => exact (a.mono (Nat.le_add_right ..)).same rfl rfl rfl rfl same8 fun h => ((need_refused ..).1 h).1
  case picks => exact (a.addShown _ _ _ _ (by omega)).mono (by omega)
  case pick => exact ((a.need _).addNode _ (by omega)).mono (by omega)
  case keepIn => exact (a.keepIn _ _ _ _ (by omega) (h.short' (by omega))).mono (by omega)
  case openParts | openDot => exact (((a.need _).told _ ⟨rfl, vec_nil⟩ (by omega)).addRow _ (fun _ e => by cases e) (by omega)).mono (by omega)
  case keepDot => exact (a.keepDot _ _ _ (by omega) (h.dot_room (by omega))).mono (by omega)
  case tag => exact (a.tag _ (by omega)).mono (by omega)
  case early => exact (((a.need _).told _ ⟨rfl, vec_nil⟩ (by omega)).mono (show n + 80 ≤ n + 50000 by omega)).same rfl rfl rfl rfl same8 id
  case late e r => exact late_at e r c ▸ (h.marks_lateAt _ _ _ (by omega)).mono (by omega)

end Refine.SeedEngine.Batch.Full
