import Rime.Mldsa87.Proof.BoxLateForm
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Tokens (Head realHead lateHead)
open Rime.Lemmas.GadgetBinding (piPMF)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn κ β : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn}
  {G : (z : Deep ρ W) → z.Ans} {F : β × Front ρ W (Kept ρ W) → ℝ≥0∞} {F' : β × Front ρ W (Staged ρ W) → ℝ≥0∞}
theorem bodyAt_congr {m m' : Mid ρ W} (hA : m'.k.A = m.k.A) (hx : m'.x.2 = m.x.2) (ha : m'.book.asked = m.book.asked)
    (hb : m'.x.1.body = m.x.1.body) : bodyAt O m' = bodyAt O m := by
  unfold bodyAt; rw [hA, hx, ha, hb]
theorem planAt_congr {m m' : Mid ρ W} (hA : m'.k.A = m.k.A) (hx : m'.x.2 = m.x.2) (hs : m'.book.slots = m.book.slots)
    (hd : m'.book.said = m.book.said) (hz : m'.x.1.bares = m.x.1.bares) (hh : m'.shares = m.shares) :
    planAt O G m' = planAt O G m := by
  unfold planAt; rw [hA, hx, hs, hd, hz, hh]
theorem planAt_quiet {m : Mid ρ W} (h : ∀ n, m.book.said n = none) : planAt O G m = fun _ => pure none := by
  funext c
  have e : ¬ Begun m.book.said (.inl c) := fun ⟨n, f, e⟩ => by rw [h] at e; cases e
  unfold planAt planOn; cases m.book.slots c.1
  · rw [Option.elim_none]
  · rw [Option.elim_some, if_neg fun k => e k.2]
theorem planOn_exist {A : Mat} {b : Book ρ W} (ok : b.Ok) {x x' : Fin W.qC → Img ρ} (hx : ∀ n, (b.toks n).isSome → x' n = x n)
    (z sh) : planOn O A G b.slots b.said x' z sh = planOn O A G b.slots b.said x z sh := by
  funext c
  unfold planOn
  cases hc : b.slots c.1 with
  | none => rw [Option.elim_none, Option.elim_none]
  | some a =>
    rw [Option.elim_some, Option.elim_some]
    have e1 : a.full x' c.1 = a.full x c.1 := by
      obtain ⟨i, ht, -⟩ := ok.slot c.1 a hc
      unfold Slot.full; rw [hx c.1 (by rw [ht]; rfl)]
    have e2 : draws O A (fun j => shareOf ((sh j).getD 0) j a.S) a x' = draws O A (fun j => shareOf ((sh j).getD 0) j a.S) a x := by
      funext u p j; unfold draws
      cases hm : a.mates j with
      | none => rfl
      | some n => rw [Option.elim, Option.elim, hx n (by rw [ok.mate c.1 a j n hc hm]; rfl)]
    unfold rest fresh; rw [e1, e2]
theorem keep (H : Next O G F F') {m m' : Mid ρ W} (ok : Inv O m') (hb : bodyAt O m' = bodyAt O m)
    (hp : planAt O G m' = planAt O G m) (y : β) :
    mean (piPMF (bodyAt O m)) (fun v => F (y, fillL m' v)) ≤ mean (piPMF (planAt O G m)) fun v => F' (y, fillR m' v) := by
  rw [← hb, ← hp]; exact H y m' ok
theorem activate_toks {b : Book ρ W} {tk total lists} : (b.activate tk total lists).2.toks = b.toks := by
  unfold Book.activate; split
  · split_ifs <;> rfl
  · rfl
theorem activate_said {b : Book ρ W} {tk total lists} : (b.activate tk total lists).2.said = b.said := by
  unfold Book.activate; split
  · split_ifs <;> rfl
  · rfl
theorem activate_asked {b : Book ρ W} {tk total lists} : (b.activate tk total lists).2.asked = b.asked := by
  unfold Book.activate; split
  · split_ifs <;> rfl
  · rfl
theorem activate_slots {b : Book ρ W} {tk total lists} (c : Fin W.qC) (h : c ≠ tk ∨ (b.slots tk).isSome) :
    (b.activate tk total lists).2.slots c = b.slots c := by
  unfold Book.activate; split
  · split_ifs with k
    · exact update_of_ne (h.resolve_right (by simp [k.2])) ..
    · rfl
  · rfl
theorem load_shares {s : Front ρ W κ} {i E} (j) (h : (s.shares j).isSome) : (s.load C' i E).2.shares j = s.shares j := by
  have ne : s.shares i = none → j ≠ i := fun k e => by subst e; simp [k] at h
  unfold Front.load; split
  · dsimp only; split_ifs with k <;> first | rfl | exact update_of_ne (ne k.2) _ _
  · rfl

theorem step_common (x : Call ρ W) {m : Mid ρ W} (ok : Inv O m) {F : x.Reply × Front ρ W (Kept ρ W) → ℝ≥0∞}
    {F' : x.Reply × Front ρ W (Staged ρ W) → ℝ≥0∞} (H : Next O G F F')
    (hl : ∀ s, holding (W := W) C' true (lateHead O) O.serves x s = common C' x s)
    (hr : ∀ s, staging C' O .real x s = common C' x s)
    (hx : let m' : Mid ρ W := put (Hop.eval G (common C' x m)).2 m.x
      Inv O m' ∧ bodyAt O m' = bodyAt O m ∧ planAt O G m' = planAt O G m) :
    mean (left O m) (fun s => mean (fixed G (holding C' true (lateHead O) O.serves x s)) F) ≤
    mean (right O G m) fun t => mean (fixed G (staging C' O .real x t)) F' := by
  simp only [left, right, mean_map, hl, hr]
  have a (v) : fixed G (common C' x (fillL m v)) = PMF.pure ((Hop.eval G (common C' x m)).1,
      fillL (put (Hop.eval G (common C' x m)).2 m.x) v) := common_put x m _
  have b (v) : fixed G (common C' x (fillR m v)) = PMF.pure ((Hop.eval G (common C' x m)).1,
      fillR (put (Hop.eval G (common C' x m)).2 m.x) v) := common_put x m _
  simp only [a, b, mean_pure]
  exact keep H hx.1 hx.2.1 hx.2.2 _
variable (C' O G) in
def Step (x : Call ρ W) : Prop := ∀ m : Mid ρ W, Inv O m → Wide ρ → ∀ F : x.Reply × Front ρ W (Kept ρ W) → ℝ≥0∞,
  ∀ F' : x.Reply × Front ρ W (Staged ρ W) → ℝ≥0∞, Next O G F F' →
  mean (left O m) (fun s => mean (fixed G (holding C' true (lateHead O) O.serves x s)) F) ≤
    mean (right O G m) fun t => mean (fixed G (staging C' O .real x t)) F'
end Rime.Mldsa87.Box.Late
