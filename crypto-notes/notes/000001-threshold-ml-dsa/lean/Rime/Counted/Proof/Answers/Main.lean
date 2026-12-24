import Rime.Counted.Proof.Answers.Rz
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Cost.Val Shared.Games Shared.GamesRime Cost.Flat Cost.Circuit.Lazy
open Cost.Circuit

structure Ms where (fS small fK fB fC fA fM d tag ka km kb ci cs : ℕ) (cuts : List (ℕ × ℕ))
def var (D l : ℕ) : Code := .comp .fst (down (D - 1 - l))
abbrev var' (D l : ℕ) : Code := .comp (var D l) .fst
variable (M : Ms) (D : ℕ)
abbrev keyC : Code := .pair (.num 0) (.pair (var D M.tag) (.pair (var D M.ka) (.pair (var D M.km) (var D M.kb))))
abbrev cellC : Code := .comp (.ite (var' D M.fA) (ap .add (var' D M.d) (hi 512)) .snd) (.pair .id (.comp (.keep 3) (keyC M D)))
abbrev restC (img below : Code) : Code :=
  .ite (var D M.fS) (var D M.small) (.ite (var D M.fK) img (.ite (var D M.fB) below (.ite (var D M.fC) (cellC M D) (.num 0))))
abbrev readC (reg cells : Code) : Code := ap .get cells (.pair (var D M.ci) (live reg (var D M.cs)))
abbrev altC (rest reg cells : Code) : Code :=
  .comp (.ite (.ite (var' D M.fM) (by' .low .snd 1) (.num 0)) (by' .shr .snd 1) (.comp rest .fst)) (.pair .id (readC M D reg cells))
def lows : List (ℕ × ℕ) → Code | [] => .num 0 | x :: l => .ite (var' D x.1) (by' .low .snd x.2) (lows l)
def highs : List (ℕ × ℕ) → Code | [] => .snd | x :: l => .ite (var' D x.1) (hi x.2) (highs l)
abbrev mainC (alt : Code) : Code := ap .add (.comp (.comp (lows D M.cuts) (.pair .id alt)) .fst) (highs D M.cuts)
def opt (k x : ℕ) : ℕ := if k = 0 then 0 else x
variable {M D} {Γ : ℕ → ℕ × ℕ} {W l : ℕ}
structure Ms.Ok (M : Ms) (D : ℕ) (Γ : ℕ → ℕ × ℕ) (W : ℕ) : Prop where
  lt : ∀ l ∈ [M.fS, M.small, M.fK, M.fB, M.fC, M.fA, M.fM, M.d, M.tag, M.ka, M.km, M.kb, M.ci, M.cs], l < D
  bit : ∀ l ∈ [M.fS, M.fK, M.fB, M.fC, M.fA, M.fM], (Γ l).1 ≤ 1
  known : (Γ M.fS).2 = 0 ∧ (Γ M.fK).2 = 0 ∧ (Γ M.d).2 = 0 ∧ (Γ M.fM).2 = 0
  wide : (Γ M.small).1 ≤ W ∧ (Γ M.d).1 ≤ 512 ∧ 2048 < W ∧ W < 2 ^ 30 ∧ (Γ M.ci).1 ≤ 16 ∧ (Γ M.cs).1 ≤ 400
  cut : ∀ x ∈ M.cuts, x.1 < D ∧ (Γ x.1).1 ≤ 1 ∧ x.2 < W
def keyZ (M : Ms) (Γ : ℕ → ℕ × ℕ) : ℕ := max ((Γ M.tag).1 + 1) 3 + max ((Γ M.ka).1 + 1) 3 + max ((Γ M.km).1 + 1) 3 + max ((Γ M.kb).1 + 1) 3 + 5
def liveCuts (Γ : ℕ → ℕ × ℕ) (l : List (ℕ × ℕ)) : ℕ := l.countP fun x => (Γ x.1).1 ≠ 0

section
variable {L : Lent} {a g : ℕ} {T P Q S : Shape → Prop} {b c c' img below rest reg cells alt : Code} {k m r s s' w w₀ z : ℕ} {Φ Φ' Ψ h h' e : ℕ → ℕ}
theorem gp_var (h : l < D) : Gp L a g (var D l) (stackP Γ T D) (Num (Γ l).1 (Γ l).2) (2 * D + 1) := by
  have := gp_down (L := L) (a := a) (g := g) (Γ := Γ) (T := T) (D - 1 - l) (l + 1)
  rw [show l + 1 + (D - 1 - l) = D by omega] at this
  exact (this.then (lp_fst.gp fun _ => le_rfl)).gp fun _ => by omega
theorem rz_var (h : l < D) : Rz L a g (var' D l) (Nd (stackP Γ T D) S) (Num (Γ l).1 (Γ l).2) w (fun _ => 2 * D + 3) w₀ fun _ => 0 := (gp_var h).pz.side
theorem rz_flag (B : Rz L a g b P (Num k r) k (fun _ => m) w₀ e) (hk : k ≤ 1) (H : k ≠ 0 → Rz L a g c P (Num w s) w Φ w₀ h)
    (H' : Rz L a g c' P (Num w s') w Φ' w₀ h') (hw : w < 2 ^ 38) : Rz L a g (.ite b c c') P (Num w (if r = 0 then s' else max s s')) w
      (fun n => m + Φ' n + 1 + opt k (Φ n + min n (w + 1) + 2 * min s s' + 10)) w₀ fun n => if k = 0 then h' n else max (e 2) (max (h n) (h' n)) := by
  by_cases c₀ : k = 0
  · subst c₀
    exact ((rz_no (Ψ := fun _ => m) B H').into fun _ y => y.mono le_rfl (by split_ifs <;> omega)).le le_rfl fun _ => ⟨by simp [opt], by simp⟩
  · obtain rfl : k = 1 := by omega
    exact (rz_ite B (H c₀) H' hw).le le_rfl fun _ => ⟨by simp only [opt, if_neg c₀]; omega, by simp⟩
theorem Nd.whole {t : Shape} (h : Nd P Q t) : t.whole ≤ t.left.whole + t.right.whole + 2 ∧ t.size ≤ t.left.size + t.right.size + 1 ∧
    t.text ≤ t.left.text + t.right.text + 1 := by
  match t, h with
  | .node .., _ | .known (pair ..), _ => simp only [Shape.whole, Shape.reads, Shape.text, Shape.size, Val.size, Need.fst, Need.snd, Shape.left, Shape.right, Val.fst, Val.snd]; omega
  | .known (num _), h | .cell .., h | .table .., h => exact h.1.elim
variable (L a g W) in
def Streams : Prop := ∀ (K : Shape → Prop) r z, (∀ t, K t → t.whole ≤ r ∧ t.size ≤ z) →
  Pz L a g (.keep 3) K (Reg W W) W fun n => r + min n (W + 1) + 2 + spent g z 1088 W n
theorem Rz.after (B : Gp L a g b P Q m) (H : Pz L a g c Q S w Φ) : Pz L a g (.comp c b) P S w fun n => Φ n + m + 1 :=
  let ⟨_, _, h1, h2⟩ := H; ⟨_, _, Lp.comp B h1, fun d n l => ⟨by have := (h2 d n l).1; beta_reduce; omega, lev_top ..⟩⟩
variable (o : M.Ok D Γ W)
include o
theorem pz_cell (hk : Streams W L a g) (hz : keyZ M Γ < 2 ^ 30) : Pz L a g (cellC M D) (stackP Γ T D) (Num (W + 1) 0) (W + 1) fun n =>
    12 * D + keyZ M Γ + 60 + min n (W + 1) + spent g (keyZ M Γ) 1088 W n + opt (Γ M.fA).1 (2 * D + 610 + 2 * min n (W + 2)) := by
  have lt := o.lt; have wd := o.wide; simp only [List.forall_mem_cons] at lt
  have key : Gp L a g (keyC M D) (stackP Γ T D) _ _ :=
    gp_num.with ((gp_var lt.2.2.2.2.2.2.2.2.1).with ((gp_var lt.2.2.2.2.2.2.2.2.2.1).with ((gp_var lt.2.2.2.2.2.2.2.2.2.2.1).with (gp_var lt.2.2.2.2.2.2.2.2.2.2.2.1))))
  have call := Rz.after key (hk _ (keyZ M Γ + 30) (keyZ M Γ) fun t u => by
    have := u.whole; have := u.2.2.whole; have := u.2.2.2.2.whole; have := u.2.2.2.2.2.2.whole; have := u.2.2.2.1.whole; have := u.2.2.2.2.2.1.whole
    have := u.2.2.2.2.2.2.2.1.whole; have := u.2.2.2.2.2.2.2.2.whole
    have : t.left.whole = 1 ∧ t.left.size = 1 := by rw [show t.left = _ from u.2.1]; exact ⟨rfl, rfl⟩
    unfold keyZ at *; omega)
  have d : Rz L a g (var' D M.d) (Nd (stackP Γ T D) (Reg W W)) (Num 512 0) 512 _ W _ := (rz_var lt.2.2.2.2.2.2.2.1).into fun _ y => y.mono wd.2.1 o.known.2.2.1.le
  have body := rz_flag (rz_var lt.2.2.2.2.2.1) (o.bit _ (by simp)) (w := W + 1) (s := 0) (s' := 0)
    (fun _ => ((rz_add d (rz_hi (k := 512) (by omega) (by omega) (by omega)) (by omega) (by omega)).into fun _ y => y.mono (by omega) le_rfl).le (by omega) fun _ => ⟨le_rfl, le_rfl⟩)
    (((rz_snd (w := W)).into fun _ y => (Reg.num y).mono (by omega) le_rfl).le (by omega) fun _ => ⟨le_rfl, le_rfl⟩) (by omega)
  refine ((rz_with (body.le le_rfl (h' := id) fun n => ⟨le_rfl, by split_ifs <;> simp⟩) (lp_id.gp fun _ => le_rfl) call).into
    fun _ y => y.mono le_rfl (by simp)).le le_rfl fun n => ⟨?_, le_rfl⟩
  simp only [opt, id]; split_ifs <;> omega
theorem pz_rest (hI : (Γ M.fK).1 ≠ 0 → Gp L a g img (stackP Γ T D) (Num W W) m) (hB : (Γ M.fB).1 ≠ 0 → Pz L a g below (stackP Γ T D) (Num W 0) W Φ)
    (hC : (Γ M.fC).1 ≠ 0 → Pz L a g (cellC M D) (stackP Γ T D) (Num (W + 1) 0) (W + 1) Φ') :
    Pz L a g (restC M D img below) (stackP Γ T D) (Num (W + 1) 0) (W + 1) fun n => 8 * D + 9 + opt (Γ M.fS).1 (2 * D + 11 + min n (W + 2)) +
      opt (Γ M.fK).1 (m + 10 + min n (W + 2)) + opt (Γ M.fB).1 (Φ n + 10 + min n (W + 2)) + opt (Γ M.fC).1 (Φ' n + 10 + min n (W + 2)) := by
  have lt := o.lt; have wd := o.wide; simp only [List.forall_mem_cons] at lt
  have x1 := rz_flag (gp_var lt.2.2.2.2.1).pz (o.bit _ (by simp)) hC (rz_zero (w₀ := 0)).pz (by omega)
  have x2 := rz_flag (s := 0) (gp_var lt.2.2.2.1).pz (o.bit _ (by simp))
    (fun c => ((hB c).into fun _ y => y.mono (Nat.le_succ _) le_rfl).le (Nat.le_succ _) fun _ => ⟨le_rfl, le_rfl⟩) (x1.pz.into (Q' := Num _ 0) fun _ y => y.mono le_rfl (by simp)) (by omega)
  have x3 := rz_flag (s := W) (gp_var lt.2.2.1).pz (o.bit _ (by simp))
    (fun c => ((hI c).into fun _ y => y.mono (Nat.le_succ _) le_rfl).pz) (x2.pz.into (Q' := Num _ 0) fun _ y => y.mono le_rfl (by simp)) (by omega)
  have x4 := rz_flag (s := (Γ M.small).2) (gp_var lt.1).pz (o.bit _ (by simp))
    (fun c => ((gp_var lt.2.1).into fun _ y => y.mono (by omega) le_rfl).pz) (x3.pz.into (Q' := Num _ 0) fun _ y => y.mono le_rfl (by rw [if_pos o.known.2.1])) (by omega)
  refine (x4.pz.into fun _ y => y.mono le_rfl (by rw [if_pos o.known.1])).le le_rfl fun n => ⟨?_, le_rfl⟩
  simp only [opt]; split_ifs <;> omega
theorem pz_alt {V : ℕ} (hV : V ≤ W + 2) (hR : Pz L a g rest (stackP Γ T D) (Num (W + 1) 0) (W + 1) Φ) (h1 : Gp L a g reg (stackP Γ T D) (Reg 1 512) m)
    (h2 : Gp L a g cells (stackP Γ T D) (Tb V) m) : Pz L a g (altC M D rest reg cells) (stackP Γ T D) (Num (W + 1) 0) (W + 1) fun n =>
      Φ n + 6 * D + 2 * m + 1300 + opt (Γ M.fM).1 (100 + min n (W + 2) + (440 + min (max 2 (n + 1)) (V + 1) + 2 * a) * a) := by
  have lt := o.lt; have wd := o.wide; simp only [List.forall_mem_cons] at lt
  have k1 := (gp_var (L := L) (a := a) (g := g) (Γ := Γ) (T := T) lt.2.2.2.2.2.2.2.2.2.2.2.2.1).into (Q' := Num 16 16) fun _ y =>
    y.imp (fun ⟨n, e, _, u⟩ => ⟨n, e, by omega, by omega⟩) fun ⟨n, u, v, e⟩ => ⟨n, u, by omega, e⟩
  have k2 := (gp_var (L := L) (a := a) (g := g) (Γ := Γ) (T := T) lt.2.2.2.2.2.2.2.2.2.2.2.2.2.1).into (Q' := Num 400 400) fun _ y =>
    y.imp (fun ⟨n, e, _, u⟩ => ⟨n, e, by omega, by omega⟩) fun ⟨n, u, v, e⟩ => ⟨n, u, by omega, e⟩
  have get := Rz.after (Lp.with h2 (k1.with (gp_live k2 h1 (by omega) (by omega)))) (pz_get (r := 430) (k := 30) fun t u => by
    have := u.whole; have := u.2.1.whole; have := (Reg.num (s := 0) u.2.2).whole; have := (Reg.num (s := 0) u.2.2).text
    refine ⟨?_, by omega, by omega, by omega⟩
    obtain ⟨j, -, -, e⟩ := u.2.2
    match t, u.1, e with | .node .., _, _ => rfl)
  have t1 : Rz L a g (by' .low .snd 1) (Nd (stackP Γ T D) (Num V 0)) (Num 1 0) 1 _ V _ :=
    ((rz_low rz_snd (by omega) (by omega)).into fun _ y => y.mono (min_le_right ..) le_rfl).le (min_le_right ..) fun _ => ⟨le_rfl, le_rfl⟩
  have rest' := hR.side (S := Num V 0) (w₀ := V)
  by_cases c : (Γ M.fM).1 = 0
  · have t2 := rz_no (c := by' .low .snd 1) (c ▸ rz_var (L := L) (a := a) (g := g) (Γ := Γ) (T := T) (S := Num V 0) (w := 0) (w₀ := V) lt.2.2.2.2.2.2.1) (rz_zero (w := 0) (w₀ := V))
    refine (rz_with (rz_no (c := by' .shr .snd 1) t2 rest') (lp_id.gp fun _ => le_rfl) get).le le_rfl fun n => ⟨?_, le_rfl⟩
    simp only [opt, c, if_true]; omega
  · have t2 := (rz_ite (rz_var (Γ := Γ) lt.2.2.2.2.2.2.1) t1 rz_zero (by omega)).into (Q' := Num 1 0) fun _ y => y.mono le_rfl (by simp)
    have t3 := rz_ite t2 (((rz_shr (k := 1) rz_snd (by omega) (by omega)).into fun _ y => y.mono (w' := W + 1) (by omega) le_rfl).le (by omega) fun _ => ⟨le_rfl, le_rfl⟩) rest' (by omega)
    refine ((rz_with (t3.le le_rfl (h' := fun n => max 2 (n + 1)) fun n => ⟨le_rfl, by simp only [id]; omega⟩) (lp_id.gp fun _ => le_rfl) get).into
      fun _ y => y.mono le_rfl (by simp)).le le_rfl fun n => ⟨?_, le_rfl⟩
    have := o.bit M.fM (by simp)
    have := Nat.mul_le_mul_right a (show 430 + min (max 2 (n + 1)) (V + 1) + 1 + 2 * a ≤ 440 + min (max 2 (n + 1)) (V + 1) + 2 * a by omega)
    simp only [opt, c, if_false, if_neg (show max 2 (n + 1) ≠ 0 by omega)]; omega
omit o
theorem rz_cuts (hW : W < 2 ^ 30) : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1 < D ∧ (Γ x.1).1 ≤ 1 ∧ x.2 < W) →
    Rz L a g (lows D l) (Nd (stackP Γ T D) (Num (W + 1) 0)) (Num W 0) W (fun n => 1 + l.length * (2 * D + 4) + liveCuts Γ l * (46 + min n (W + 1))) (W + 1) id ∧
    Rz L a g (highs D l) (Nd (stackP Γ T D) (Reg W W)) (Num W 0) W (fun n => 1 + l.length * (2 * D + 4) + liveCuts Γ l * (85 + min n (W + 1))) W id
  | [], _ => ⟨rz_zero.le le_rfl fun _ => ⟨by simp, Nat.zero_le _⟩, (rz_snd.into fun _ => Reg.num).le le_rfl fun _ => ⟨by simp, le_rfl⟩⟩
  | x :: l, h => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := List.forall_mem_cons.1 h
    obtain ⟨u, v⟩ := rz_cuts hW l h4
    refine ⟨((rz_flag (rz_var h1) h2 (fun _ => ((rz_low rz_snd (by omega) (by omega)).into fun _ y => y.mono (by omega) le_rfl).le (by omega)
      fun _ => ⟨le_rfl, le_rfl⟩) u (by omega)).into fun _ y => y.mono le_rfl (by simp)).le le_rfl fun n => ⟨?_, by split_ifs <;> simp⟩,
      ((rz_flag (rz_var h1) h2 (fun _ => rz_hi (by omega) h3 (by omega)) v (by omega)).into fun _ y => y.mono le_rfl (by simp)).le le_rfl
        fun n => ⟨?_, by split_ifs <;> simp⟩⟩
    all_goals simp only [opt, liveCuts, List.countP_cons, List.length_cons, Nat.add_mul, decide_eq_true_eq, ne_eq]; split_ifs <;> omega
theorem rz_main (o : M.Ok D Γ W) (hA : Pz L a g alt (stackP Γ T D) (Num (W + 1) 0) (W + 1) Φ) :
    Rz L a g (mainC M D alt) (Nd (stackP Γ T D) (Reg W W)) (Num (W + 1) 0) (W + 1)
      (fun n => Φ n + 11 + M.cuts.length * (4 * D + 8) + liveCuts Γ M.cuts * (131 + 2 * min n (W + 1)) + 2 * min n W) W id := by
  have wd := o.wide
  obtain ⟨u, v⟩ := rz_cuts (L := L) (a := a) (g := g) (T := T) wd.2.2.2.1 _ o.cut
  refine ((rz_add (rz_with u (lp_id.gp fun _ => le_rfl) hA).side v (by omega) (by omega)).into fun _ y => y.mono (by omega) le_rfl).le (by omega) fun n => ⟨?_, by simp⟩
  simp only [id, Nat.mul_add]; ring_nf; omega
end
end Rime.Counted.Answers
