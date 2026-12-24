import ExactSeeds.Robust.Witness.PointsTop
/-! # Control: the digest in a word

The word of a message lies under the round and the digest of the view. If two views take one word, the two messages of a party show the
difference of their terms. With words that read no digest, starts on two requests add up to one Top, and one party that starts two runs
shows the difference of their high bits. Under two digests the messages are uniform and independent. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Coeffs word basis only holding)
open RobustTools.Proof
open Shares (Rg Place)
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {t₀ : Vec 6 Fq} {u u' : G.Sight} {c : Rg} {j : G.H}

/-- The streams if words read no digest: all digests take the words of `g₀`. -/
def noDigest (g₀ : G.Dg) (t : G.Streams) : G.Streams := { t with word := fun r _ => t.word r g₀ }
theorem noDigest_mix (g₀ : G.Dg) (hid known : G.Streams) : (noDigest g₀ hid).mix (noDigest g₀ known) = noDigest g₀ (hid.mix known) := rfl
/-- Two views of one round with one online set, on which an element has the same zeros. -/
structure Abreast (t₀ : Vec 6 Fq) (u u' : G.Sight) {c : Rg} (e : G.Elem c) : Prop where
  round : u.round = u'.round
  online : u.O = u'.O
  zone : u.zone t₀ e = u'.zone t₀ e
theorem Abreast.cover {e : G.Elem c} (b : Abreast t₀ u u' e) {h : G.Store} (w : ∀ r, h.word r u.g = h.word r u'.g) :
    u.cover t₀ j h e = u'.cover t₀ j h e := by
  obtain ⟨r, o, z⟩ := b
  cases e <;> simp only [Sight.cover, Sight.weight, w, r, o, z]
theorem Abreast.sub {e : G.Elem c} (b : Abreast t₀ u u' e) (q : u.Sends t₀ e) (q' : u'.Sends t₀ e) {h : G.Store}
    (w : ∀ r, h.word r u.g = h.word r u'.g) : u.message A t₀ j h c e - u'.message A t₀ j h c e = u.term A t₀ j h e - u'.term A t₀ j h e := by
  simp only [Sight.message, if_pos q, if_pos q', b.cover w, add_sub_add_right_eq_sub]
/-- **Control: one digest for two views.** If a party sends an element on two views of one round with one online set, the same zeros and one
digest, its two messages differ by the difference of their terms, on each store. -/
theorem one_digest {e : G.Elem c} (b : Abreast t₀ u u' e) (q : u.Sends t₀ e) (q' : u'.Sends t₀ e) (g : u.g = u'.g) (h : G.Store) :
    u.message A t₀ j h c e - u'.message A t₀ j h c e = u.term A t₀ j h e - u'.term A t₀ j h e := b.sub q q' fun _ => g ▸ rfl
/-- **Control: words that read no digest.** Then the same holds for any two digests. -/
theorem no_digest {e : G.Elem c} (b : Abreast t₀ u u' e) (q : u.Sends t₀ e) (q' : u'.Sends t₀ e) (g₀ : G.Dg) (d : Dealt G) (t : G.Streams) :
    speech A t₀ d (noDigest g₀ t) u j c e - speech A t₀ d (noDigest g₀ t) u' j c e =
      u.term A t₀ j (d.own (noDigest g₀ t) j) e - u'.term A t₀ j (d.own (noDigest g₀ t) j) e := b.sub q q' fun _ => rfl

/-! ## Two digests -/

theorem folded_congr (x : G.Test) {h h' : G.Store} (w : h.wire = h'.wire) (m : h.mask = h'.mask) (n) : x.folded A h c n = x.folded A h' c n := by
  cases h; cases h'; cases w; cases m
  induction n with
  | zero => cases c <;> rfl
  | succ n ih => rw [Test.folded, Test.folded, ih]; rfl
/-- A term reads wires and masks only. -/
theorem term_congr {h h' : G.Store} (w : h.wire = h'.wire) (m : h.mask = h'.mask) (e : G.Elem c) : u.term A t₀ j h e = u.term A t₀ j h' e := by
  cases e <;> simp only [Sight.term, Test.atNode, part_congr A _ w m, folded_congr _ w m, m]
/-- The word of an element that is not bare enters with a unit as its factor. -/
theorem cover_unit {e : G.Elem c} (n : ∀ x, e ≠ .bare x) (j : G.H) : ∃ κ : e.Pˣ, ∀ (d : Dealt G) t, u.cover t₀ j (d.own t j) e =
    κ * word e.slots u.O (u.zone t₀ e) (t.word (u.round + 1 : ℕ) u.g c e) j := by
  simp only [← wordPoint_self]
  cases e with
  | packed _ => exact ⟨1, fun _ _ => rfl⟩
  | bare x => exact (n x rfl).elim
  | summed _ => exact ⟨(Points.isUnit_weight ((G.slots c).slot 0) u.O j).unit, fun _ _ => rfl⟩
  | level _ _ => exact ⟨(Points.isUnit_weight ((G.slotsK c).slot 0) u.O j).unit, fun _ _ => rfl⟩
  | opened _ => exact ⟨(Points.isUnit_weight ((G.slotsK c).slot 0) u.O j).unit, fun _ _ => rfl⟩
theorem card_zone_le (V : G.Valid) (fit : 2 * Γ.f < #u.O) (e : G.Elem c) : 2 * Γ.f + #(u.zone t₀ e) ≤ #u.O := by
  cases e with
  | packed n =>
    have : #(u.zone t₀ (.packed n : G.Elem c)) ≤ _ := (V.pos c (#u.O - 2 * Γ.f) _ _ (Nat.sub_pos_of_lt fit)).1 n
    omega
  | _ => exact fit
/-- A set of honest online parties that sends the element, and that numbers at most `2f` with the corrupt online parties. -/
structure Few (t₀ : Vec 6 Fq) (u : G.Sight) {c : Rg} (e : G.Elem c) (E : Finset G.H) : Prop where
  sends : u.Sends t₀ e
  fit : 2 * Γ.f < #u.O
  honest : E ⊆ u.O \ G.corrupt
  few : #E + #(G.corrupt ∩ u.O) ≤ 2 * Γ.f
/-- The streams that hold `r g` at the words of one element under the digest `g`, and zeros elsewhere. -/
def atWord (e : G.Elem c) (r : G.Dg → Sets G.H Γ.f → Coeffs G.H e.P) : G.Streams := ⟨0, 0, fun _ g => Pi.single c (Pi.single e (r g)), 0, 0, 0⟩
theorem mask_atWord (d : Dealt G) (hid known : G.Streams) (e : G.Elem c) (r l) :
    (d.own ((shift (atWord e r) hid).mix known) l).mask = (d.own (hid.mix known) l).mask := by
  simp [Dealt.own, store, Streams.mix, shift, atWord]
theorem word_atWord (hid known : G.Streams) (e : G.Elem c) (r n g) : ((shift (atWord e r) hid).mix known).word n g c e =
    (hid.mix known).word n g c e + only (holding Γ.f G.corrupt) (r g) := by
  funext U
  by_cases k : G.corrupt ⊆ U.1 <;> simp [Streams.mix, shift, atWord, only, holding, k]
theorem Few.reach (F : G.Fits) {e : G.Elem c} {E : Finset G.H} (h : Few t₀ u e E) (y : G.H → e.P) :
    ∃ r, ∀ l ∈ E, word e.slots u.O (u.zone t₀ e) (only (holding Γ.f G.corrupt) r) l = y l := by
  have hides := (allHide G.H Γ.f G.corrupt ((card_le_card F.corrupt).trans G.plus.2.le)
    (by rw [Fintype.card_fin, F.profile.holders]; omega)).1
  have z := card_zone_le (t₀ := t₀) F.engine h.fit e
  have few := h.few
  refine Word.reach _ hides z (by convert h.honest) ?_ y
  unfold RobustTools.room
  exact (show #E ≤ #u.O - #(u.zone t₀ e) - #(G.corrupt ∩ u.O) by omega).trans_eq (by congr!)
/-- Hidden words move the messages of such a set by any values. -/
theorem Few.moves (F : G.Fits) {e : G.Elem c} (n : ∀ x, e ≠ .bare x) {E : Finset G.H} (h : Few t₀ u e E) (y : E → e.P) :
    ∃ r, ∀ (r' : G.Dg → _) (d : Dealt G) (hid known : G.Streams) (l : E), r' u.g = r →
      speech A t₀ d ((shift (atWord e r') hid).mix known) u l c e = speech A t₀ d (hid.mix known) u l c e + y l := by
  choose κ hκ using cover_unit (t₀ := t₀) (u := u) n
  obtain ⟨r, hr⟩ := h.reach F fun l => if k : l ∈ E then ((κ l)⁻¹ : e.Pˣ) * y ⟨l, k⟩ else 0
  refine ⟨r, fun r' d hid known ⟨l, hl⟩ e' => (speech_eq h.sends l).trans (Eq.trans ?_ (congrArg (· + _) (speech_eq h.sends l).symm))⟩
  rw [term_congr (h' := d.own (hid.mix known) l) (by rfl) (mask_atWord d hid known e r' l), hκ l d, hκ l d, word_atWord, Word.word_add, e',
    hr l hl, dif_pos hl, mul_add, Units.mul_inv_cancel_left, add_assoc]
/-- **Contrast.** On an engine that fits, take two views with two digests and an element that is not bare. On each view take honest senders
that number at most `2f` with the corrupt online parties. Their messages on both views are uniform and independent over the hidden streams,
whatever the values are, also where a party sends on both. -/
theorem own_digests (F : G.Fits) {e : G.Elem c} (n : ∀ x, e ≠ .bare x) {E E' : Finset G.H} (h : Few t₀ u e E) (h' : Few t₀ u' e E')
    (g : u.g ≠ u'.g) (d : Dealt G) (known : G.Streams) :
    (unif G.Streams).map (fun hid => ((fun l : E => speech A t₀ d (hid.mix known) u l c e),
      fun l : E' => speech A t₀ d (hid.mix known) u' l c e)) = unif ((E → e.P) × (E' → e.P)) := by
  choose r hr using h.moves (A := A) F n
  choose r' hr' using h'.moves (A := A) F n
  exact unif_of_shift _ (fun y => shift (atWord e fun x => if x = u.g then r y.1 else r' y.2)) fun y hid =>
    Prod.ext (funext fun l => hr _ _ d hid known l (if_pos rfl)) (funext fun l => hr' _ _ d hid known l (if_neg g.symm))
end ExactSeeds.Robust.Witness.Controls
