import Seed.Statement.Session
import Seed.Witness.Text
/-! # The session's premises can be met

For any setup over a finite field there are matrices, orders, decoders and a layout as the session asks. The check is a
Hankel matrix on the row as one vector, and a decoder accepts a polynomial on which 2f + 1 senders lie, if there
is one. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Seed.Session
variable {F S U V P : Type} [Field F]

/-- n elements of M, if it has as many. -/
def pick (n : ℕ) (M : Finset F) : Finset F := if h : n ≤ #M then (exists_subset_card_eq h).choose else ∅
theorem pick_spec {n : ℕ} {M : Finset F} (h : n ≤ #M) : pick n M ⊆ M ∧ #(pick n M) = n := by
  rw [pick, dif_pos h]; exact (exists_subset_card_eq h).choose_spec

/-- At each place W is a polynomial of degree at most f on which 2f + 1 senders lie. -/
def Lies {I : Type} (f : ℕ) (posts : F → Option (I → F)) (W : F → I → F) : Prop := ∀ i,
  (∃ c, ∀ x, W x i = at' f c x) ∧ ∃ J : Finset F, #J = 2 * f + 1 ∧ ∀ h ∈ J, ∃ y ∈ posts h, y i = W h i
/-- The decoder answers if more than 2f senders speak and, at each place, all lie on a polynomial of degree at most
f. -/
def Finds {I : Type} (f : ℕ) (dec : (F → Option (I → F)) → Option (F → I → F)) : Prop :=
  ∀ (W : F → I → F) (J : Finset F), (∀ i, ∃ c, ∀ x, W x i = at' f c x) → 2 * f < #J →
    (dec fun j => if j ∈ J then some (W j) else none).isSome
def decoder {I : Type} (f : ℕ) (posts : F → Option (I → F)) : Option (F → I → F) :=
  if h : ∃ W, Lies f posts W then some h.choose else none
theorem decoder_sound {I : Type} (f : ℕ) : Sound (F := F) (I := I) f (decoder f) := fun posts W h => by
  unfold decoder at h
  split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec
theorem decoder_finds {I : Type} (f : ℕ) : Finds (F := F) (I := I) f (decoder f) := fun W J hW hJ => by
  obtain ⟨J', h1, h2⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hJ)
  rw [decoder, dif_pos ⟨W, fun i => ⟨hW i, J', h2, fun h hh => ⟨W h, if_pos (h1 hh), rfl⟩⟩⟩]; rfl

variable (p : Setup F S U V P) [Fintype F] [Fintype V]
/-- A row, and the entries of a table, as vectors. -/
abbrev rowLen : ℕ := Module.finrank F p.Row
abbrev cols : ℕ := Module.finrank F (Entries p)
def rowVec : p.Row ≃ₗ[F] (Fin (rowLen p) → F) := (Module.finBasis F p.Row).equivFun
def entryVec : Entries p ≃ₗ[F] (Fin (cols p) → F) := (Module.finBasis F (Entries p)).equivFun

variable (Pr K : Type) [Fintype K] [Nonempty K] (k : ℕ)
/-- A KEM whose ciphertext is its key. The game hides keys by refusing calls, so it serves as a witness. -/
abbrev plainKinds : Kinds := { L := Unit, Sd := Unit, Cn := K, EK := Unit, DK := Unit, Ct := K }
abbrev Weights := Fin (k + rowLen p) → F
/-- The frame with these parameters, for processes with the given attempts and points. -/
def frame (attempt : Pr → S) (point : Pr → F) : Frame p Pr (plainKinds K) K (Weights p k) (Fin (cols p)) k where
  attempt := attempt
  point := point
  seed _ := ()
  lasting _ := choice ‹_›
  coins _ _ _ _ := choice ‹Nonempty K›
  base :=
    { run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk, fileId := fun c h x => (c, h, x)
      echoed := Prod.mk, slice := id, root := id, longKey := fun _ => ()
      kem := ⟨fun _ => ((), ()), fun _ c => (c, c), fun _ c => c⟩
      check := fun g => hankel k g ∘ₗ (rowVec p).toLinearMap
      streamed := fun s M i => pick (p.f s) (M.erase i), low := pick
      decCoin := fun s => decoder (p.f s), decShown := fun s _ => decoder (p.f s), decCol := fun s _ => decoder (p.f s)
      flat := fun _ _ => LinearMap.single F (fun _ => Fin (cols p) → F) 0 ∘ₗ (entryVec p).toLinearMap
      unflat := fun _ _ y => (entryVec p).symm (y 0) }

variable {p Pr K k} [Fintype Pr] [Fintype S] [Fintype U] [Fintype P]
theorem frame_ok {attempt : Pr → S} {point : Pr → F} {N B : ℕ} {ε : ℝ} (hp : p.Ok N ε)
    (hq : ∀ s, 2 * p.f s + 1 ≤ p.T s ∧ #(p.committee s) + p.f s < 2 * p.T s ∧
      (#(p.committee s)).choose (p.f s + 2) ≤ B)
    (hpt : ∀ π, point π ∈ p.committee (attempt π)) (hs : ∀ s (l l' : Fin (p.f s + 1)), (l.val : F) = l'.val → l = l') :
    (frame p Pr K k attempt point).Ok N B ε (1 / Fintype.card F ^ k) where
  setup := hp
  quorum := hq
  point := hpt
  exact r i j := ⟨fun _ _ _ _ c hc => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl, rfl⟩
  check := ⟨by positivity, fun d y hd => le_of_eq (by
    exact hankelUniversal F k (k + rowLen p) (rowLen p) (by omega) (rowVec p d) y (by simpa using hd))⟩
  streamed s M i hi hf := pick_spec (by rw [card_erase_of_mem hi]; omega)
  low _ _ h := pick_spec h
  sound s _ := ⟨decoder_sound _, decoder_sound _, decoder_sound _⟩
  slots := hs
  flat s M _ y _ _ := by simp [frame]

/-- The specification's sizes at n parties with the points 1 to n. -/
def sized (n f T : ℕ) (row : U → V) (keyed : V → Prop) : Setup Zp Unit U V Zp :=
  { text row keyed with committee := fun _ => pts n, f := fun _ => f, T := fun _ => T }
/-- Each party has c processes, and the check has 36 rows. -/
abbrev sizedFrame (n f T c : ℕ) (row : U → V) (keyed : V → Prop) :=
  frame (sized n f T row keyed) (pts n × Fin c) Key 36 (fun _ => ()) fun π => π.1.val
theorem sized_ok {n f T c B : ℕ} (hn : n ≤ 25) (h1 : 2 * f + 1 ≤ T) (h2 : n + f < 2 * T) (h3 : n.choose (f + 2) ≤ B)
    (hf : f ≤ 25) (row : U → V) (keyed : V → Prop) :
    (sizedFrame n f T c row keyed).Ok n B (1 / 3329 ^ 21) (1 / 3329 ^ 36) := by
  have := frame_ok (p := sized n f T row keyed) (Pr := pts n × Fin c) (K := Key) (k := 36)
    (attempt := fun _ => ()) (point := fun π => π.1.val) (N := n) (B := B) (ε := 1 / 3329 ^ 21)
    ⟨by positivity, fun _ => ⟨fun h => zero_notMem_pts (pts_mono hn h), (card_pts hn).le, (by omega : f < T)⟩,
      (text_ok row keyed).2.2⟩
    (fun _ => ⟨h1, by change #(pts n) + f < 2 * T; rwa [card_pts hn],
      by change (#(pts n)).choose (f + 2) ≤ B; rwa [card_pts hn]⟩) (fun π => π.1.2) fun _ l l' e => by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      have h : l.val < f + 1 := l.2
      have h' : l'.val < f + 1 := l'.2
      exact Fin.ext (by omega)
  simpa [ZMod.card] using this
/-- Four parties with f = 1 and T = 3 meet the premises, -/
theorem small_ok (c : ℕ) (row : U → V) (keyed : V → Prop) :
    (sizedFrame 4 1 3 c row keyed).Ok 4 4 (1 / 3329 ^ 21) (1 / 3329 ^ 36) :=
  sized_ok (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) row keyed
/-- and so do 25 parties with f = 8 and T = 17. -/
theorem text_frame_ok (c : ℕ) (row : U → V) (keyed : V → Prop) :
    (sizedFrame 25 8 17 c row keyed).Ok 25 3268760 (1 / 3329 ^ 21) (1 / 3329 ^ 36) :=
  sized_ok (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) row keyed
end Seed.Witness.Session
