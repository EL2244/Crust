import Frm.AdV
import Frm.RunCall
namespace Frm.Ad
open Skel.Prog Skel.Dist Comp Classical Frm.Run
variable {Pt Pb L X O A C : Type}

noncomputable def pick (l : List (Pt × Req Pt L X O × O)) (r : Req Pt L X O) : Option O :=
  (l.find? fun x => x.2.1 = r).map (·.2.2)

variable (B : BoxPar Pt X O) (S : Src Pt Pb X A C)
def Good (b : BSt Pt Pb L X O) : Prop := ∀ x ∈ b.log, B.adm x.2.1.G x.2.1.fn ∧ (∀ g ∈ x.2.1.G, (b.c g).isSome) ∧
  x.2.2 = x.2.1.fn (b.c.val B.x0)
theorem good_ext (hB : BoxPar.Reads B) {b : BSt Pt Pb L X O} (h : Good B b) {c'} (e : CExt b.c c') : Good B { b with c := c' } := fun x m => by
  obtain ⟨a, k, v⟩ := h x m
  have s : ∀ g ∈ x.2.1.G, c' g = b.c g := fun g hg => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (k g hg); rw [hy, e _ _ hy]
  exact ⟨a, fun g hg => by show (c' g).isSome = true; rw [s g hg]; exact k g hg,
    v.trans (hB _ _ a _ _ fun g hg => by simp only [Cache.val, s g hg])⟩
theorem all_supp (i : Pt) : ∀ (l : List Nat) (c : Cache Pb X) (σ : S.σ) (F F' : _ → Rat),
    (∀ b c' σ', CExt c c' → (b = true → ∀ g ∈ l, (c' g).isSome) → F ((b, c'), σ') ≤ F' ((b, c'), σ')) →
    ((readAll i l c).run S.hon σ).E F ≤ ((readAll i l c).run S.hon σ).E F'
  | [], c, σ, F, F', h => by simp only [readAll, E_ret]; exact h _ _ _ (CExt.refl _) fun _ _ m => nomatch m
  | g :: l, c, σ, F, F', h => by
    simp only [readAll, E_run_bind, E_read1]
    refine E_mono _ fun r => ?_
    cases e : (rd c g r.1).1 with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, if_false, E_ret]; exact h _ _ _ (rd_ext _ _ _) fun k => nomatch k
    | some p =>
      simp only [Option.isSome_some, if_true]
      refine all_supp i l _ _ _ _ fun b c' σ' x k => h _ _ _ ((rd_ext _ _ _).trans x) fun t g' m => ?_
      rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨y, hy⟩ := rd_some e; rw [x _ _ hy]; rfl
      · exact k t g' m
abbrev VS (S : Src Pt Pb X A C) (L O : Type) := List Pt × (BSt Pt Pb L X O × S.σ)
noncomputable def bh (c : List Pt) (b : BSt Pt Pb L X O) (q : BH Pt L X O) : SP Pt Pb X (BB Pb O × BSt Pt Pb L X O) :=
  (box (par B c)).hon b q
noncomputable def vn (c : List Pt) (b : BSt Pt Pb L X O) (q : VN Pt L X O) : SP Pt Pb X (VD Pt L X O × BSt Pt Pb L X O) :=
  (vbox (par B c)).net b q
theorem pick_eq {b : BSt Pt Pb L X O} (h : Good B b) {cor r} (a : All cor b.log r) : pick b.log r = some (r.fn (b.c.val B.x0)) := by
  obtain ⟨j, hj, n⟩ := a.2
  obtain ⟨v, m⟩ := a.1 j hj n
  unfold pick
  cases e : b.log.find? fun x => x.2.1 = r with
  | none => exact absurd (List.find?_eq_none.1 e _ m) (by simp)
  | some y =>
    have z := List.find?_some e
    simp only [decide_eq_true_eq] at z
    rw [← z]; exact congrArg some (h y (List.mem_of_find?_eq_some e)).2.2

end Frm.Ad
