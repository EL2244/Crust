import ExactSeeds.Shares.Witness.ControlsBase
/-! # Control: the view in the labels of pads

Pads lie under the digest of the view, so they cancel only among senders on one view. If the label drops the digest, senders on two
views complete one sum. Top then opens although the senders hold two messages, where the ideal engine shows nothing. Also two
messages of one sender show the difference of its terms. With the digest in the label both values are uniform. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Sets signed)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {A : Mat} {t₀ : Vec 6 Fq} {d : Dealt G} {t : G.Streams} {u u' : G.Sight}
  {a : Fin G.most} {x : G.Spot} {j l : G.H}

/-- The streams if the labels of pads do not hold the digest of the view. -/
def viewless (t : G.Streams) : G.Streams := { t with pad := fun r _ => t.pad r (Classical.arbitrary _) }
/-- The sum at a place if the parties of `D` send on the view `u` and the others on `u'`. -/
def heardOn (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (D : Finset G.H) (u u' : G.Sight) (a : Fin G.most) (x : G.Spot) :
    x.V := ∑ j ∈ u.senders t₀ a x, (speech A t₀ d t (if j ∈ D then u else u') j).1 a x

/-- **Control, one sender.** Two views in one round with the same senders: the two messages of a sender differ by the difference
of its weighted terms, with no pad. -/
theorem view_dropped_sender (r : u.round = u'.round) (s : u.senders t₀ a x = u'.senders t₀ a x) (h : j ∈ u.senders t₀ a x) :
    (speech A t₀ d (viewless t) u j).1 a x - (speech A t₀ d (viewless t) u' j).1 a x =
      weighted A t₀ (d.at (some j)) t u j a x - weighted A t₀ (d.at (some j)) t u' j a x := by
  simp only [speech, message, if_pos h, padding, viewless, ← r, ← s, add_sub_add_right_eq_sub]; rfl
/-- **Control, two views.** If the terms agree too, the split senders give the sum of one view. -/
theorem view_dropped_sum (D : Finset G.H) (r : u.round = u'.round) (s : u.senders t₀ a x = u'.senders t₀ a x)
    (w : ∀ j, weighted A t₀ (d.at (some j)) t u j a x = weighted A t₀ (d.at (some j)) t u' j a x) :
    heardOn A t₀ d (viewless t) D u u' a x = heard A t₀ d (viewless t) u a x := by
  refine sum_congr rfl fun j h => ?_
  split_ifs
  · rfl
  · exact (sub_eq_zero.1 ((view_dropped_sender r s h).trans (sub_eq_zero.2 (w j)))).symm
/-- The first view of a request holds Top on each of its attempts. -/
theorem senders_first (m : G.Mem ρ) (r : RunReq Γ.N) (g : G.Dg) {a : ℕ} (l : a < r.attempts.length) (k i) :
    (m.first r g).senders t₀ a (.plain .two (.top k i)) = G.tops r.O r.S k :=
  if_pos (show (m.first r g).Holds t₀ a (.plain .two (.top k i)) from ⟨rfl, l, by simp [Mem.first]⟩)
/-- **The control at Top.** Two requests on the same attempts with any two messages, and the senders split between them in any way:
the messages sum to the bit of `w₁`. -/
theorem view_dropped_top (V : G.Valid) (m : G.Mem ρ) (r : RunReq Γ.N) (msg : Bytes) (g g' : G.Dg) (D : Finset G.H)
    (l : a < r.attempts.length) (o : #r.O = Γ.T ∧ r.S ⊆ r.O ∧ #r.S = Γ.approvers) (k i) :
    heardOn A t₀ d (viewless t) D (m.first r g) (m.first { r with msg := msg } g') a (.plain .two (.top k i)) =
      d.val .two (.top r.attempts[a] k i) := by
  have s := (senders_first (t₀ := t₀) m r g l k i).trans (senders_first (t₀ := t₀) m { r with msg := msg } g' l k i).symm
  rw [view_dropped_sum (u := m.first r g) (u' := m.first { r with msg := msg } g') D rfl s fun j => by rw [weighted, weighted, ← s]; rfl,
    heard_eq (n := Γ.f) ?_ (by rw [senders_first m r g l]; exact (V.tops _ _ k o.2.1 o.1 o.2.2).1.2)]
  · simp only [termAt, Seen.term, Seen.cross, Seen.line, Hand.masked, zero_add, sub_zero, Mem.first, List.getElem?_eq_getElem l]
    exact V.bits _
  · simp only [Lies, termAt, Seen.term, Seen.cross, Seen.line, Hand.masked, zero_add, sub_zero]
    exact lies_wire V d _ _ .two _
/-- The ideal engine refuses to show Top of an attempt that has not settled on a message. -/
theorem top_refused {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (C cap) (up : (y : Q₀) → Prog Q R (R₀ y)) (hash pk)
    (val : Values Q R Γ.N ρ τ) (st : Protocol.State Γ.N τ) (n : Name) (h : st.settled n = none) :
    Protocol.host Γ ρ C cap up hash pk val (.inr (.top n)) st = pure (.refused, st) := if_neg fun k => k h

/-! ## The contrast -/

/-- One pad of the pair `j`, `l` under the view `u`, which adds `y` to the message of `j`. -/
def onePad (u : G.Sight) (j l : G.H) (a : Fin G.most) (x : G.Spot) (y : x.V) : G.Streams :=
  ⟨0, 0, fun _ g p => if g = u.g ∧ p = s(j, l) then Pi.single a (Pi.single x (signed j l y)) else 0, 0, 0⟩
theorem speech_shift {C : Finset G.H} (hid known : G.Streams) (y : x.V) (v : G.Sight) (i : G.H) (hj : j ∉ C) (hl : l ∉ C) :
    (speech A t₀ d ((shift (onePad u j l a x y) hid).mix C known) v i).1 a x = (speech A t₀ d (hid.mix C known) v i).1 a x +
      if i ∈ v.senders t₀ a x then ∑ n ∈ (v.senders t₀ a x).erase i,
        if v.g = u.g ∧ s(i, n) = s(j, l) then signed i n (signed j l y) else 0 else 0 := by
  have e : ((shift (onePad u j l a x y) hid).mix C known).mask = (hid.mix C known).mask := by simp [Streams.mix, shift, onePad]
  simp only [speech, message]
  split_ifs
  · simp only [weighted, hand, e, padding, inter_univ, add_assoc, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun n _ => ?_)
    simp only [Streams.mix, shift, onePad, Equiv.coe_fn_mk, Pi.add_apply]
    by_cases k : v.g = u.g ∧ s(i, n) = s(j, l)
    · have : ∀ j' ∈ s(i, n), j' ∉ C := by rw [k.2]; simp [hj, hl]
      simp only [if_pos k, if_pos this, Pi.add_apply, Pi.single_eq_same, SeedEngine.Proof.Pad.signed_add]
    · simp only [if_neg k, add_zero]
  · exact (add_zero _).symm
section Contrast
variable {C : Finset G.H} (hid known : G.Streams) (y : x.V) (hj : j ∉ C) (hl : l ∉ C)
include hj hl
theorem speech_own (h : j ∈ u.senders t₀ a x) (h' : l ∈ (u.senders t₀ a x).erase j) :
    (speech A t₀ d ((shift (onePad u j l a x y) hid).mix C known) u j).1 a x = (speech A t₀ d (hid.mix C known) u j).1 a x + y := by
  rw [speech_shift hid known y u j hj hl, if_pos h, sum_eq_single_of_mem l h' fun n _ ne => if_neg fun k => ne (Sym2.congr_right.1 k.2),
    if_pos ⟨rfl, rfl⟩, SeedEngine.Proof.Pad.signed_signed]
theorem speech_other {v : G.Sight} {i : G.H} (h : v.g ≠ u.g ∨ (i ≠ j ∧ i ≠ l)) :
    (speech A t₀ d ((shift (onePad u j l a x y) hid).mix C known) v i).1 a x = (speech A t₀ d (hid.mix C known) v i).1 a x := by
  rw [speech_shift hid known y v i hj hl, sum_eq_zero fun n _ => if_neg fun k => ?_, ite_self, add_zero]
  rcases h with h | h
  · exact h k.1
  · rcases Sym2.eq_iff.1 k.2 with e | e
    exacts [h.1 e.1, h.2 e.1]
/-- **Contrast, one sender.** On two digests, with another honest sender on the place, the difference of the two messages of an
honest sender is uniform. -/
theorem view_kept_sender (g : u'.g ≠ u.g) (h : j ∈ u.senders t₀ a x) (h' : l ∈ (u.senders t₀ a x).erase j) :
    (unif G.Streams).map (fun hid => (speech A t₀ d (hid.mix C known) u j).1 a x - (speech A t₀ d (hid.mix C known) u' j).1 a x) =
      unif x.V :=
  unif_of_shift _ (fun y => shift (onePad u j l a x y)) fun y hid => by
    simp only [speech_own hid known y hj hl h h', speech_other hid known y hj hl (.inl g), add_sub_right_comm]
/-- **Contrast, two views.** On two digests, with an honest sender on each, the sum is uniform. -/
theorem view_kept_sum {D : Finset G.H} (g : u'.g ≠ u.g) (h : j ∈ u.senders t₀ a x) (h' : l ∈ u.senders t₀ a x) (e : j ∈ D)
    (e' : l ∉ D) : (unif G.Streams).map (fun hid => heardOn A t₀ d (hid.mix C known) D u u' a x) = unif x.V :=
  unif_of_shift _ (fun y => shift (onePad u j l a x y)) fun y hid => by
    simp only [heardOn]
    rw [← sum_erase_add _ _ h, ← sum_erase_add _ _ h, if_pos e, add_assoc,
      speech_own hid known y hj hl h (mem_erase.2 ⟨fun k => e' (k ▸ e), h'⟩)]
    refine congrArg (· + _) (sum_congr rfl fun i hi => speech_other hid known y hj hl ?_)
    split_ifs with k
    exacts [.inr ⟨ne_of_mem_erase hi, fun k' => e' (k' ▸ k)⟩, .inl g]
end Contrast
end ExactSeeds.Shares.Witness
