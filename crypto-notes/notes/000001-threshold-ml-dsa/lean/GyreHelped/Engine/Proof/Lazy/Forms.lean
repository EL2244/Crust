import GyreHelped.Engine.Proof.Lazy.Near
import GyreHelped.Engine.Proof.Carry.Agree
/-! # Forms, levels and masks read near places alone

What a party deals and takes in key generation reads its streams at the places of shares, of levels, of masks and of their
pads. These are near for levels up to `M`. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

namespace Deal
variable {M N : ℕ}
theorem formPoly_congr {S : Finset (Fin M)} {v : ℕ → Fq} {st st' : Fin M → ℕ → Fq} {c : ℕ} {f : Form}
    (h : ∀ b, st b (place f.use c) = st' b (place f.use c)) : formPoly S v st c f = formPoly S v st' c f := by
  cases f with
  | share =>
    have h' : ∀ b, st b (place .share c) = st' b (place .share c) := h
    simp only [formPoly, sharePoly, h']
  | level k =>
    have h' : ∀ b, st b (place (.level k) c) = st' b (place (.level k) c) := h
    simp only [formPoly, levelPoly, h']
theorem formTaken_congr {levels : List ℕ} {S : Finset (Fin M)} {self : Option (Fin M)} {v : ℕ → Fq} {st st' : Fin M → ℕ → Fq}
    {b : Fin M} {got : List Fq} {c : ℕ} {f : Form} (h : ∀ b, st b (place f.use c) = st' b (place f.use c))
    (hp : st b (place .formPad (formIndex levels c f)) = st' b (place .formPad (formIndex levels c f))) :
    formTaken levels S self v st b got c f = formTaken levels S self v st' b got c f := by
  unfold formTaken
  rw [formPoly_congr h, h b, hp]
theorem formSent_congr {levels : List ℕ} {S : Finset (Fin M)} {self : Option (Fin M)} {n : ℕ} {v : ℕ → Fq}
    {st st' : Fin M → ℕ → Fq} {b : Fin M} (h : ∀ c < n, ∀ f ∈ forms levels, ∀ b, st b (place f.use c) = st' b (place f.use c))
    (hp : ∀ x < n * (levels.length + 1), st b (place .formPad x) = st' b (place .formPad x)) :
    formSent levels S self n v st b = formSent levels S self n v st' b := by
  unfold formSent
  split
  · rfl
  have e : ((List.range n).flatMap fun c => (forms levels).map fun f => (formPoly S v st c f).eval (helperPt b)) =
      (List.range n).flatMap fun c => (forms levels).map fun f => (formPoly S v st' c f).eval (helperPt b) :=
    List.flatMap_congr fun c hc => List.map_congr_left fun f hf => by rw [formPoly_congr (h c (List.mem_range.1 hc) f hf)]
  rw [e, List.mapIdx_eq_mapIdx_iff]
  intro i hi
  rw [hp i (by simpa [List.length_flatMap, forms] using hi)]
theorem maskPoly_congr {S : Finset (Fin N)} {st st' : Fin N → ℕ → Fq} {v : ℕ}
    (h : ∀ j, st j (place .mask v) = st' j (place .mask v)) : maskPoly S st v = maskPoly S st' v := by
  simp only [maskPoly, h]
theorem masked_congr {S : Finset (Fin N)} {st st' : Fin N → ℕ → Fq} {w : ℕ → Fq} {v : ℕ}
    (h : ∀ j, st j (place .mask v) = st' j (place .mask v)) : masked S st w v = masked S st' w v := by
  unfold masked
  rw [maskPoly_congr h]
theorem maskSent_congr {S : Finset (Fin N)} {st st' : Fin N → ℕ → Fq} {n : ℕ} {j : Fin N}
    (h : ∀ v < n, ∀ j, st j (place .mask v) = st' j (place .mask v))
    (hp : ∀ v < n, st j (place .maskPad v) = st' j (place .maskPad v)) : maskSent S st n j = maskSent S st' n j := by
  unfold maskSent
  split
  · rfl
  exact List.map_congr_left fun v hv => by rw [maskPoly_congr (h v (List.mem_range.1 hv)), hp v (List.mem_range.1 hv)]
theorem maskTaken_congr {S : Finset (Fin N)} {st st' : Fin N → ℕ → Fq} {j : Fin N} {got : List Fq} {v : ℕ}
    (h : st j (place .mask v) = st' j (place .mask v)) (hp : st j (place .maskPad v) = st' j (place .maskPad v)) :
    maskTaken S st j got v = maskTaken S st' j got v := by
  unfold maskTaken
  rw [h, hp]
theorem formIndex_le (levels : List ℕ) (c : ℕ) (f : Form) : formIndex levels c f ≤ (c + 1) * (levels.length + 1) := by
  have := List.idxOf_le_length (a := f) (l := forms levels)
  simp only [forms, List.length_cons, List.length_map] at this
  unfold formIndex forms
  nlinarith
end Deal

namespace Key
variable {S : Type} [Zero S] {N M ℓ d : ℕ}
/-- The dealings with the levels above `m` set to zero. -/
def Forms.trim (m : ℕ) (F : Forms S N M ℓ d) : Forms S N M ℓ d :=
  ⟨F.key, fun l => if l ≤ m then F.keyAt l else 0, F.blind, fun l => if l ≤ m then F.blindAt l else 0⟩
end Key

namespace Lazy
variable {p : Setup} {L : Layer.LockField}
theorem near_use (u : Deal.Use) {i : ℕ} (hu : u.tag ≤ p.M + 7) (hi : i < 2 ^ 30) : Near p (Deal.place u i) := by
  simpa only [Near, Deal.place, Nat.unpair_pair] using And.intro hu hi
theorem near_form {f : Deal.Form} {i : ℕ} (hf : ∀ l, f = .level l → l ≤ p.M) (hi : i < 2 ^ 30) : Near p (Deal.place f.use i) := by
  refine near_use _ ?_ hi
  cases f with
  | share => simp [Deal.Form.use, Deal.Use.tag]
  | level l => have := hf l rfl; simp only [Deal.Form.use, Deal.Use.tag]; omega
theorem levels_le (hp : p.Ok) : ∀ l ∈ p.levels, l ≤ p.M := fun l hl => by
  have := (hp.2.2.2.2.2.2.1 l hl).2
  omega
theorem levels_length (hp : p.Ok) : p.levels.length ≤ 1025 := by
  have h1 : p.levels.toFinset ⊆ range (p.M + 1) := fun l hl =>
    mem_range.2 (Nat.lt_succ_of_le (levels_le hp l (List.mem_toFinset.1 hl)))
  have h2 := card_le_card h1
  rw [List.toFinset_card_of_nodup hp.2.2.2.2.2.2.2.1, card_range] at h2
  have := hp.1.2.2.2
  omega
theorem d_le (sl : Key.Slots L) (hs : L.ℓ * sl.d ≤ 3124) : sl.d ≤ 3124 := by
  have := (sl.slot 0).2
  nlinarith
theorem heldCount_lt (hp : p.Ok) (sl : Key.Slots L) (hs : L.ℓ * sl.d ≤ 3124) : heldCount p.N sl.d < 2 ^ 30 := by
  have h1 := d_le sl hs
  have h2 := hp.2.2.2.1
  have : p.N * 256 * sl.d ≤ 1024 * 256 * 3124 := by gcongr
  unfold heldCount
  omega

namespace NearKey
variable {r : Run p} {ω ω' : Table p L} (h : NearKey r ω ω')
include h
theorem stream_near {κ : ℕ} (x : Proc p κ) (hx : x.run = r) (k : ℕ) (a b : Role p) {i : ℕ} (hi : Near p i) :
    x.stream ω (.inr ()) k a b i = x.stream ω' (.inr ()) k a b i := by
  unfold Proc.stream
  split_ifs
  · rfl
  · rfl
  · rw [hx]; exact h.streams k a b i hi
variable (sl : Key.Slots L)
theorem dealtValues_eq : dealtValues sl ω r = dealtValues sl ω' r := by
  funext a
  unfold dealtValues keyValues
  rw [h.key, h.blind]
variable (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
include hp hs
theorem formsSent_near (x : Proc p 1) (hx : x.run = r) : formsSent sl ω x = formsSent sl ω' x := by
  funext b
  have hc : dealtCount sl x.party ≤ 3140 := by
    unfold dealtCount
    split
    · omega
    · split <;> omega
  have hl := levels_length hp
  unfold formsSent
  rw [hx, h.dealtValues_eq sl]
  refine Deal.formSent_congr (fun c hc' f hf b' => h.stream_near x hx _ _ _ (near_form (fun l e => ?_) (by omega)))
    fun y hy => h.stream_near x hx _ _ _ (near_use _ (by simp [Deal.Use.tag]) ?_)
  · subst e
    simp only [Deal.forms, List.mem_cons, reduceCtorEq, List.mem_map, Deal.Form.level.injEq, exists_eq_right, false_or] at hf
    exact levels_le hp l hf
  · have : dealtCount sl x.party * (p.levels.length + 1) ≤ 3140 * 1026 := by gcongr; omega
    omega
theorem form_near (x : Proc p 1) (hx : x.run = r) (a : Role p) (b : Fin p.M) (got : List Fq) {c : ℕ} (hc : c < 3140) {f : Deal.Form}
    (hf : ∀ l, f = .level l → l ≤ p.M) :
    Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl ω x.run a)
        (fun b' => x.stream ω (.inr ()) 0 a (.inl b')) b got c f =
      Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl ω' x.run a)
        (fun b' => x.stream ω' (.inr ()) 0 a (.inl b')) b got c f := by
  have hl := levels_length hp
  have hi := Deal.formIndex_le p.levels c f
  have : (c + 1) * (p.levels.length + 1) ≤ 3140 * 1026 := by gcongr <;> omega
  rw [hx, h.dealtValues_eq sl]
  exact Deal.formTaken_congr (fun b' => h.stream_near x hx _ _ _ (near_form hf (by omega)))
    (h.stream_near x hx _ _ _ (near_use _ (by simp [Deal.Use.tag]) (by omega)))
theorem forms_near (x : Proc p 1) (hx : x.run = r) (V : List (Input 1)) :
    (x.forms sl ω V).trim p.M = (x.forms sl ω' V).trim p.M := by
  have hk (e : Fin L.ℓ) (c : Fin sl.d) : e.val * sl.d + c.val < 3140 := by
    have := e.2; have := c.2; nlinarith
  have hb (e : Fin 16) : (if p.settingA then L.ℓ * sl.d else 0) + e.val < 3140 := by
    have := e.2; split <;> omega
  unfold Proc.forms
  split
  · split
    · simp only [Key.Forms.trim, Key.Forms.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext i e c
        exact h.form_near sl hp hs x hx _ _ _ (hk e c) nofun
      · funext l
        split
        · rename_i hl
          funext i e c
          exact h.form_near sl hp hs x hx _ _ _ (hk e c) fun l' e => by cases e; exact hl
        · rfl
      · funext a e
        exact h.form_near sl hp hs x hx _ _ _ (hb e) nofun
      · funext l
        split
        · rename_i hl
          funext a e
          exact h.form_near sl hp hs x hx _ _ _ (hb e) fun l' e => by cases e; exact hl
        · rfl
    · rfl
  · rfl
omit hp hs in
theorem mask_near (x : Proc p 1) (hx : x.run = r) (j : Fin p.N) {v : ℕ} (hv : v < 2 ^ 30) :
    x.maskStreams ω j (Deal.place .mask v) = x.maskStreams ω' j (Deal.place .mask v) ∧
      x.maskStreams ω j (Deal.place .maskPad v) = x.maskStreams ω' j (Deal.place .maskPad v) :=
  ⟨h.stream_near x hx _ _ _ (near_use _ (by simp [Deal.Use.tag]) hv), h.stream_near x hx _ _ _ (near_use _ (by simp [Deal.Use.tag]) hv)⟩
theorem maskSent_near (x : Proc p 1) (hx : x.run = r) (S : Finset (Fin p.N)) :
    Deal.maskSent S (x.maskStreams ω) (heldCount p.N sl.d) = Deal.maskSent S (x.maskStreams ω') (heldCount p.N sl.d) := by
  have hc := heldCount_lt hp sl hs
  funext j
  exact Deal.maskSent_congr (fun v hv j => (h.mask_near x hx j (by omega)).1) fun v hv => (h.mask_near x hx j (by omega)).2
theorem toHolders_near (x : Proc p 1) (hx : x.run = r) : x.toHolders sl ω = x.toHolders sl ω' := by
  have hc := heldCount_lt hp sl hs
  funext o
  unfold Proc.toHolders
  split
  · dsimp only
    rw [h.maskSent_near sl hp hs x hx]
    congr 1
    exact List.map_congr_left fun v hv => Deal.masked_congr fun j =>
      (h.mask_near x hx j (by have := List.mem_range.1 hv; omega)).1
  · rfl
end NearKey
end Lazy
end GyreHelped.Engine
