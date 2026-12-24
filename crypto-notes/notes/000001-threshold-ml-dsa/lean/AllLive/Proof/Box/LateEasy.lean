import AllLive.Proof.Box.LateNext
/-! # Calls of the hash and new sessions -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Rime.Core.Late (prodL)
variable {r : Row} {C : Finset r.Party} {S : Finset r.Party} (qs : ℕ) (G : Bytes → Out)

/-- The step on the nonces, and the staged step, at fixed answers. -/
abbrev lstep (x : Inner.Call r) (s : Held.State r) : PMF (x.Reply × Held.State r) := fixed G (Held.answer C qs true x s)
abbrev rstep (x : Inner.Call r) (t : Both r) : PMF (x.Reply × Both r) := fixed G (staging C qs .real x t)
/-- The claim of one step. -/
def StepLe (x : Inner.Call r) : Prop := ∀ (m : Held.State r) (F : x.Reply × Held.State r → ℝ≥0∞) (F' : x.Reply × Both r → ℝ≥0∞),
  Inv C m → Next C S F F' → mean (lefts C m) (fun s => mean (lstep (C := C) qs G x s) F) ≤
    mean (rights C S m) fun t => mean (rstep (C := C) qs G x t) F'

theorem g_some {m : Held.State r} (hm : Inv C m) : m.g = some (tab m) := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hm.2; simp [tab, hg]
theorem step_f (y : Bytes) : StepLe (C := C) (S := S) qs G (.f y) := by
  intro m F F' hm H
  have e1 (v) : lstep (C := C) qs G (.f y) (fill m v) = (fixed G (Inner.look (base (some (tab m))) m.set y)).map (·, fill m v) := by
    simp only [lstep, Held.answer, fill, fixed_map, g_some hm]
  have e2 (l) : rstep (C := C) qs G (.f y) (rightOf C S m l) =
      (fixed G (Inner.look (base (some (tab m))) m.set y)).map (·, rightOf C S m l) := by
    simp only [rstep, staging, Inner.answer, rightOf, fixed_map, PMF.map_comp]; rfl
  simp only [lefts, rights, mean_map, Function.comp, e1, e2]
  rw [Common.mean_comm, Common.mean_comm (prodL _)]
  refine mean_mono _ fun a _ => ?_
  have := H.keep hm m.set a
  simpa using this

/-- A content with no bound party. -/
def fresh (mu : Dig) : Held.Content r := ⟨mu, fun _ => none, none, false, fun _ => none, fun _ => none⟩
theorem leftLaw_fresh (A : Mat) (x : r.Party → Pair) (mu : Dig) : leftLaw C A x (fresh mu) = PMF.pure (fresh mu) := by
  rw [leftLaw, show again (fresh (r := r) mu) = const _ (fresh mu) from funext fun _ => rfl, PMF.map_const]
theorem ok_fresh (mu : Dig) : Ok C (fresh (r := r) mu) := ⟨fun _ h => by simp [fresh] at h, fun _ h => by simp [fresh] at h,
  fun h => by simp [fresh] at h, fun _ _ _ => rfl, fun _ _ h => by simp [fresh] at h⟩
theorem step_start (mu : Dig) : StepLe (C := C) (S := S) qs G (.start mu) := by
  intro m F F' hm H
  have := H.append hm (fresh mu) (ok_fresh mu) ()
  simp only [leftLaw_fresh, mean_pure] at this
  simp only [lefts, rights, mean_map, Function.comp, lstep, rstep, Held.answer, staging, Inner.answer, fixed_pure, fixed_map,
    PMF.pure_map, mean_pure]
  convert this using 3
  · rfl
  · rw [show rightLaw C m.k.a.2 m.k.x (fresh mu) = PMF.pure (bare m.k.a.2 (fresh mu)) from rfl, mean_pure]; rfl

variable {qs G} {x : Inner.Call r} {m : Held.State r} {F : x.Reply × Held.State r → ℝ≥0∞} {F' : x.Reply × Both r → ℝ≥0∞}
/-- A step that both games refuse. -/
theorem idle (hm : Inv C m) (H : Next C S F F') (y : x.Reply)
    (hl : ∀ v ∈ (prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x))).support, lstep (C := C) qs G x (fill m v) = .pure (y, fill m v))
    (hr : ∀ v ∈ (prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x))).support,
      rstep (C := C) qs G x (rightOf C S m v) = .pure (y, rightOf C S m v)) :
    mean (lefts C m) (fun s => mean (lstep (C := C) qs G x s) F) ≤ mean (rights C S m) fun t => mean (rstep (C := C) qs G x t) F' := by
  have := H y m hm
  simp only [lefts, rights, mean_map] at this ⊢
  refine le_trans (mean_congr _ fun v hv => ?_).le (this.trans (mean_congr _ fun v hv => ?_).le)
  · rw [hl v hv, mean_pure]
  · rw [hr v hv, mean_pure]
/-- What a step on one content must meet, for its forms `lc` and `rc` on contents. -/
def Core {β : Type} (C : Finset r.Party) (A : Mat) (x : r.Party → Pair) (c : Held.Content r)
    (lc : Held.Content r → PMF (β × Held.Content r × Inner.Cover)) (rc : Inner.Content r → PMF (β × Inner.Content r × Inner.Cover)) : Prop :=
  ∀ (Φ : β × Held.Content r × Inner.Cover → ℝ≥0∞) (Φ' : β × Inner.Content r × Inner.Cover → ℝ≥0∞),
    (∀ y c' T, Ok C c' → mean (leftLaw C A x c') (fun b => Φ (y, b, T)) ≤ mean (rightLaw C A x c') fun b => Φ' (y, b, T)) →
    mean (leftLaw C A x c) (fun b => mean (lc b) Φ) ≤ mean (rightLaw C A x c) fun b => mean (rc b) Φ'
theorem one_side {κ κ' σ β : Type} {l : List κ} {K : κ → PMF κ'} {n : ℕ} {c : κ} (hc : l[n]? = some c) (st : List κ' → PMF (β × σ))
    (lc : κ' → PMF (β × κ' × Inner.Cover)) (mk : Inner.Cover → List κ' → σ) (F : β × σ → ℝ≥0∞)
    (h : ∀ v ∈ (prodL (l.map K)).support, ∀ b, v[n]? = some b → st v = (lc b).map fun z => (z.1, mk z.2.2 (v.set n z.2.1))) :
    mean (prodL (l.map K)) (fun v => mean (st v) F) =
    mean (K c) fun b => mean (lc b) fun z => mean (prodL (l.map K)) fun v => F (z.1, mk z.2.2 (v.set n z.2.1)) := by
  let Ψ (v : List κ') : ℝ≥0∞ := (v[n]?).elim 0 fun b => mean (lc b) fun z => F (z.1, mk z.2.2 (v.set n z.2.1))
  have e : mean (prodL (l.map K)) (fun v => mean (st v) F) = mean (prodL (l.map K)) Ψ := mean_congr _ fun v hv => by
    have lt : n < v.length := by rw [Rime.Core.Late.length_of hv]; exact (List.getElem?_eq_some_iff.1 hc).1
    have hb := List.getElem?_eq_getElem lt
    simp only [Ψ, hb, Option.elim]; rw [h v hv _ hb, mean_map]
  rw [e, Rime.Core.Late.redraw K hc]
  refine mean_congr _ fun b _ => ?_
  rw [Common.mean_comm (lc b)]
  refine mean_congr _ fun v hv => ?_
  simp only [Ψ, Rime.Core.Late.set_at hv hc b, Option.elim, List.set_set]
/-- A step on one content. -/
theorem lift (hm : Inv C m) (H : Next C S F F') {n : ℕ} {c : Held.Content r} (hc : m.contents[n]? = some c) {lc rc}
    (hl : ∀ v ∈ (prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x))).support, ∀ b, v[n]? = some b →
      lstep (C := C) qs G x (fill m v) = (lc b).map fun z => (z.1, fill { m with set := z.2.2 } (v.set n z.2.1)))
    (hr : ∀ v ∈ (prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x))).support, ∀ b, v[n]? = some b →
      rstep (C := C) qs G x (rightOf C S m v) = (rc b).map fun z => (z.1, rightOf C S { m with set := z.2.2 } (v.set n z.2.1)))
    (core : Core C m.k.a.2 m.k.x c lc rc) :
    mean (lefts C m) (fun s => mean (lstep (C := C) qs G x s) F) ≤ mean (rights C S m) fun t => mean (rstep (C := C) qs G x t) F' := by
  simp only [lefts, rights, mean_map]
  rw [one_side hc _ lc (fun T => fill { m with set := T }) F hl, one_side hc _ rc (fun T => rightOf C S { m with set := T }) F' hr]
  exact core _ _ fun y c' T ok => H.at hm hc c' ok T y
end AllLive.Proof.Late
