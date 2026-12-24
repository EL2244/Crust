import Rime.Counted.Proof.Answers.View
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Classical Cost.Val Rime.Keygen Cost.Circuit.Lazy
open Cost.Circuit
open Rime
variable {L : Lent} {a g j w Y k : ℕ} {t : Shape} {P Q : Shape → Prop} {c : Code} {Φ : ℕ → ℕ}

def Firm : Shape → Prop | .node x y => Firm x ∧ Firm y | .cell .. => False | _ => True
def walk : Shape → List Bool → Shape | t, [] => t | t, b :: p => walk (if b then t.right else t.left) p
def sub : Shape → List Bool → Shape | t, [] => t | .node x y, b :: p => sub (if b then y else x) p | _, _ => nought
theorem firm_fill : ∀ (φ : Shape) v, Firm (φ.fill v)
  | .node x y, v => ⟨firm_fill x _, firm_fill y _⟩ | .known _, _ | .cell .., _ | .table .., _ => trivial
theorem walk_known : ∀ p v, walk (.known v) p = .known (v.get p) | [], _ => rfl | true :: p, v => walk_known p v.snd | false :: p, v => walk_known p v.fst
theorem walk_fill : ∀ p (φ : Shape) v, walk (φ.fill v) p = (sub φ p).fill (v.get p)
  | [], _, _ => rfl | true :: p, .node _ y, v => walk_fill p y v.snd | false :: p, .node x _, v => walk_fill p x v.fst
  | true :: p, .known _, v | true :: p, .cell .., v | true :: p, .table .., v => walk_known p v.snd
  | false :: p, .known _, v | false :: p, .cell .., v | false :: p, .table .., v => walk_known p v.fst
theorem gp_path : ∀ (p : List Bool) t, Firm t → Gp L a g (pathC p) (· = t) (· = walk t p) (2 * p.length + 1)
  | [], _, _ => gp_id
  | b :: p, t, h => by
    have e (u : Shape) : t.part u = (u, 0) := by cases t; exacts [rfl, rfl, h.elim, rfl]
    have x : Gp L a g (if b then .snd else .fst) (· = t) (· = if b then t.right else t.left) 1 := by
      rintro _ rfl; cases b <;> simp only [if_true, Bool.false_eq_true, if_false, lay, e] <;>
        exact fine_laid rfl (fun _ => le_rfl) fun _ _ l z _ => ⟨le_rfl, ask_le l z (Need.le_all _)⟩
    exact (x.then (gp_path p _ (by cases t <;> cases b <;> first | exact h.1 | exact h.2 | exact h.elim | trivial))).gp fun _ => by
      simp only [List.length_cons]; omega
theorem gp_at (φ : Shape) (v : Val) (p : List Bool) : Gp L a g (atC p) (Tail j w Y (· = φ.fill v)) (· = (sub φ p).fill (v.get p)) (2 * p.length + 9) :=
  (((((gp_snd.then gp_snd).then gp_snd).then gp_snd).then (gp_path p _ (firm_fill φ v))).into fun _ e => e.trans (walk_fill ..)).gp fun _ => by omega
theorem Pz.gp (h : Pz L a g c P Q w Φ) : Gp L a g c P Q (Φ (w + 1)) := let ⟨_, _, h1, h2⟩ := h; h1.gp fun d => (h2 d _ (lev_top ..)).1
theorem gp_get (φ : Shape) (v : Val) (p : List Bool) {W : ℕ} {u} (e : sub φ p = .table u (.bits W)) (hk : k < 2 ^ 14) :
    Gp L a g (getC p) (Nd (Tail j w Y (· = φ.fill v)) (Reg 1 (k + 3))) (Num W 0) (2 * p.length + 22 + reads a (k + W + 10, 1)) := by
  have x := (gp_fst (Q := Reg 1 (k + 3))).then ((gp_at (L := L) (a := a) (g := g) (j := j) (w := w) (Y := Y) φ v p).into (Q' := Tb W) fun _ q => ⟨v.get p, by rw [q, e]; rfl⟩)
  refine ((x.with gp_snd).then (Pz.gp (pz_get (r := k + 8) (k := 3) fun t u => ?_))).gp fun _ => ?_
  · have := (Reg.num (s := 0) u).whole; have := (Reg.num (s := 0) u).text
    obtain ⟨i, -, -, rfl⟩ := u
    exact ⟨rfl, by omega, by omega, by omega⟩
  · rw [if_neg (by omega), reads, min_self, show k + 8 + (W + 1) + 1 + 2 * a = k + W + 10 + 2 * 1 * a by omega]; dsimp only; omega
variable {x : Caps} {d : Keygen.Data x.G} {gid : Option Dig} {set : Core.Cover} {up : Bool} {v : Val}
def form (x : Caps) (up : Bool) : Shape := if up then latForm x else dataForm
theorem known_wide (i : ℕ) (h : 2 ≤ i) : ((parts w).aw i).2 = ((parts w).aw i).1 := by
  simp only [parts]; split <;> first | omega | rfl | (split_ifs <;> rfl)
theorem view_lays (h : View up d gid set v) : Lays L a g (cx up) (parts Y) keyBitsOf (Tail j w Y (· = (form x up).fill v)) := by
  refine ⟨fun i => ?_, ⟨gp_fst.gp fun _ => (by decide : 1 ≤ 48), (by decide : 512 < 2 ^ 30)⟩, fun t => ?_⟩
  · change Gp L a g (atom up i) _ _ 48
    have num' (i p) (hi : 2 ≤ i) (e : sub (form x up) p = nought) (e' : v.get p = num (parted d gid 0 0 0 i)) (l : p.length ≤ 13) :
        Gp L a g (atC p) (Tail j w Y (· = (form x up).fill v)) (Num ((parts Y).aw i).1 ((parts Y).aw i).2) 48 :=
      ((gp_at _ v p).into fun _ q => .inl ⟨_, by rw [q, e, e']; rfl, known_wide i hi ▸ parted_size (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) i,
        parted_size (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) i⟩).gp fun _ => by omega
    unfold atom; split_ifs with c0 c1 c2 c3 c4
    · subst c0; exact (gp_fst.into fun _ => Reg.num).gp fun _ => by omega
    · subst c1; exact (gp_snd.then gp_fst).gp fun _ => by omega
    · subst c2; exact ((gp_snd.then gp_snd).then gp_fst).gp fun _ => by omega
    · refine num' i _ (by have := c3.1; omega) ?_ (part_get h c3) (place_le c3)
      obtain ⟨h1, h2, h3⟩ := c3
      interval_cases i <;> cases up <;> first | rfl | omega
    · obtain ⟨rfl, rfl⟩ := c4; exact num' 22 _ (by omega) rfl (gid_get h) (by decide)
    · exact (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => by omega
  change Gp L a g (readAt up t) _ _ _
  unfold readAt; split_ifs with c0 c1
  · subst c0
    exact (gp_get (k := 256) (W := 257) (u := num 0) _ v _ (by cases up <;> rfl) (by decide)).gp fun _ => Nat.add_le_add_right (show _ ≤ 40 by cases up <;> decide) _
  · obtain ⟨rfl, rfl⟩ := c1
    have x1 := gp_get (L := L) (a := a) (g := g) (j := j) (w := w) (Y := Y) (k := 6656) (W := 2050) (u := num 0) (form x true) v [true, true, false, true] rfl (by decide)
    have x2 := (lp_ite (gp_by (gp_id (L := L) (a := a) (g := g) (P := Num 2050 0)) (gt_lowBy (i := 1))) gp_id (gp_num.into (Q' := Num 0 0) fun _ e => e ▸ num_zero)).gp
      (n := 2110) fun d => by have := cut_most d (max 2050 0 + 1); simp only [Nat.size_one]; omega
    exact ((x1.then x2).into fun _ q => q.mono le_rfl (by simp)).gp fun _ => by
      change _ ≤ 2150 + reads a (6656 + 2050 + 10, 1); simp only [List.length_cons, List.length_nil]; omega
  · exact (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => by
      have : 1 ≤ (parts Y).tk t := by simp only [parts]; split <;> omega
      omega
end Rime.Counted.Answers
