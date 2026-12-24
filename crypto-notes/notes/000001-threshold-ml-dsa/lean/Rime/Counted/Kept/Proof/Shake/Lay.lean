import Rime.Counted.Kept.Proof.Lib
import Rime.Counted.Kept.Proof.Shake.Front
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Kept
open Cost.Val Rime.Counted Rime.Counted.Answers Rime.Keygen Cost.Circuit.Lazy
open Cost.Circuit
open Rime hiding Line

def lines (n : ℕ) (up sis : Bool) (P : Pars) (b : Bool) : List Answers.Line := (if b then off else (prog n up sis P).headD off) :: (prog n up sis P).tail
def tierL (n : ℕ) (up : Bool) (l₀ : List Answers.Line) (nc Y : ℕ) : Tier :=
  let Γ := gam (parts Y) l₀; let l := l₀.map Line.erase; let M := spec n up .zero; let b := bit Γ; let z := keyZ M Γ
  let k := 3 + 2 * liveCuts Γ M.cuts + b 42 + b 38 + b 32 + 2 * b 36 + b 41 * (2 + 2 * b 40); let c := if l.all (·.dead (parts Y) Γ) then 0 else nc
  { u := progU (parts Y) Γ 0 l + c * perDig + 2440 + 212 * M.cuts.length + 131 * liveCuts Γ M.cuts + 100 * b 42 + 113 * b 38 + 150 * b 32 + 150 * b 36 +
      b 41 * (682 + z + 712 * b 40) + 1091 * k
    r := (progR (parts Y) Γ l).1 + 1533 * b 42, rr := 2 * (progR (parts Y) Γ l).2 + 2 * b 42
    g := 1 + b 41 * ((z - 1) / 1088 + 1) + b 36 + 2 * c, s := 1088 * k, sa := 1088 * b 42, sg := 1 + b 41 + b 36 }
def goodL (n : ℕ) (up sis : Bool) (l₀ : List Answers.Line) (Y : ℕ) : Bool :=
  let Γ := gam (parts Y) l₀; let M := spec n up .zero
  fits (parts Y) Γ 0 (l₀.map Line.erase) && [38, 32, 36, 41, 40, 42].all (fun l => (Γ l).1 ≤ 1) && [38, 32, 43, 42].all (fun l => (Γ l).2 = 0) &&
    (Γ 39).1 ≤ 2048 && (Γ 43).1 ≤ 512 && (Γ 48).1 ≤ 16 && (Γ 49).1 ≤ 400 && M.cuts.all (fun c => c.1 < 51 && (Γ c.1).1 ≤ 1) && keyZ M Γ < 2 ^ 14 &&
    (sis || (Γ 36).1 = 0) && (up || (Γ 42).1 = 0)
variable {n : ℕ} {up sis b : Bool} {x : Caps} {P : Pars} {Y W i j a g w m r : ℕ} {l₀ : List Answers.Line} {L : Lent} {C : Chain} {c test : Code}
  {S Q : Shape → Prop} {d : Keygen.Data x.G} {gid : Option Dig} {set : Core.Cover} {v : Val}
theorem lines_erase (h : 2 ≤ n ∧ n ≤ 5) : (lines n up sis P b).map Line.erase = (lines n up sis .zero b).map Line.erase := by
  cases b; · exact prog_erase h
  rw [lines, lines, List.map_cons, List.map_cons, List.map_tail, List.map_tail, prog_erase h]; rfl
theorem lines_ok (o : P.Ok n) : ProgOk keyBitsOf 0 (lines n up sis P b) := by
  cases b; exacts [prog_ok o, ⟨Nat.one_pos, (prog_ok (up := up) (sis := sis) o).2⟩]
theorem lines_calls : progN (lines n up sis P b) = progN (prog n up sis P) := by cases b <;> rfl
theorem spec_okL (h : x.ρ ∈ Rime.rows) (g : goodL x.ρ.n up sis l₀ Y) : (spec x.ρ.n up (pars x)).Ok 51 (gam (parts Y) l₀) (8 * x.L + 1) := by
  simp only [goodL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, -⟩, -⟩, -⟩ := g
  have l := long_facts h
  refine ⟨show ∀ l ∈ [38, 39, 32, 36, 41, 40, 42, 43, 44, 45, 46, 47, 48, 49], l < 51 by decide, g1, ⟨g2 38 (by decide), g2 32 (by decide), g2 43 (by decide), g2 42 (by decide)⟩,
    ⟨g3.trans (by omega), g4, by omega, by omega, g5, g6⟩, fun c hc => ?_⟩
  obtain ⟨c', h1, h2⟩ := List.mem_map.1 (cuts_fst ▸ List.mem_map_of_mem (f := fun c : ℕ × ℕ => c.1) hc)
  refine ⟨h2 ▸ (g7 c' h1).1, h2 ▸ (g7 c' h1).2, ?_⟩
  have := l.2.2.2
  clear h1 g7 g1 g2 g3 g4 g5 g6
  cases up <;> simp only [spec, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false, if_true, Bool.false_eq_true, if_false] at hc
  · rcases hc with (rfl | rfl | rfl | rfl | rfl) | rfl <;> first | omega | exact l.2.2.1.trans (Nat.lt_succ_self _) | exact (this _).trans (Nat.lt_succ_self _)
  · rcases hc with (rfl | rfl | rfl | rfl | rfl) | ⟨j, -, rfl⟩ <;> first | omega | exact l.2.2.1.trans (Nat.lt_succ_self _) | exact (this _).trans (Nat.lt_succ_self _)
theorem lp_laned {F N} (h : Lp (lends x i) a g c S Q F N) : Lp (laned x i j C) a g c S Q F N := fun t p =>
  let ⟨y, h1, h2⟩ := h t p; ⟨y, lay_laned h1, h2⟩
theorem gp_ctrl {K Γ V} (H : Lays L a g (cx up) K keyBitsOf (Tail j w Y V)) (h : Gp L a g digC (Answers.Num 1490 1490) (Answers.Num 512 0) (2100 + 2 * g))
    (e : b ↔ j ≠ 0) (o : ProgOk keyBitsOf 0 (lines n up sis P b)) (z : fits K Γ 0 (lines n up sis P b)) :
    Gp L a g (ctrlC n up sis P) (Tail j w Y V) (stackP Γ (Tail j w Y V) 51) (progU K Γ 0 (lines n up sis P b) + reads a (progR K Γ (lines n up sis P b)) +
      (if (lines n up sis P b).all (·.dead K Γ) then 0 else (2 * g + perDig) * progN (lines n up sis P b)) + 12) := by
  simp only [lines, fits, Bool.and_eq_true, decide_eq_true_eq] at z
  have y := (Line.lay H h _ o.1 z.1.1.1).into fun _ y => y.mono z.1.1.2 z.1.2
  have B : Gp L a g (.comp kindC callC) (Tail j w Y V) (Answers.Is j) 11 := ((gp_snd.then gp_snd).then gp_snd).then ((gp_fst.then gp_snd).then gp_fst)
  have x := (gp_if (Q := Answers.Num (Γ 0).1 (Γ 0).2) (n := let s := if b then off else (prog n up sis P).headD off
    s.u K Γ 0 + reads a (s.r K Γ) + if s.dead K Γ then 0 else (2 * g + perDig) * s.calls) (c := .num 0) (c' := ((prog n up sis P).headD off).code (cx up) 0) B (fun q => by rw [if_pos (e.2 q)] at y ⊢; exact y)
    fun q => by rw [if_neg fun c => e.1 c q] at y ⊢; exact y).with (lp_id.gp fun _ => le_rfl)
  refine (Lp.then (Q := stackP Γ (Tail j w Y V) 1) x (prog_lay H h _ 1 o.2 z.2)).gp fun _ => ?_
  simp only [lines, progU, progR, progN, List.map_cons, List.sum_cons, reads_add, List.all_cons, Bool.and_eq_true, Nat.mul_add, Nat.zero_add]
  generalize (if b = true then off else _) = s, (prog n up sis P).tail = l
  split_ifs <;> simp_all <;> omega
theorem pz_altBy {Γ Φ} (r : x.ρ ∈ Rime.rows) (o : (spec x.ρ.n up (pars x)).Ok 51 Γ (8 * x.L + 1)) (rest : Pz L a g c
      (stackP Γ (Tail j w Y (· = (form x up).fill v)) 51) (Answers.Num (8 * x.L + 1 + 1) 0) (8 * x.L + 1 + 1) Φ) :
    Pz L a g (altBy x.ρ.n up (pars x) c) (stackP Γ (Tail j w Y (· = (form x up).fill v)) 51) (Answers.Num (8 * x.L + 1 + 1) 0) (8 * x.L + 1 + 1) fun k =>
      Φ k + 1866 + opt (Γ 42).1 (100 + min k (8 * x.L + 3) + (440 + min (max 2 (k + 1)) (cmBits x + 1) + 2 * a) * a) := by
  have tl := gp_tail (L := L) (a := a) (g := g) (Γ := Γ) (T := Tail j w Y (· = (form x up).fill v)) (D := 51)
  have l := long_facts r
  unfold altBy; cases up
  · exact rest.le le_rfl fun _ => ⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..), le_rfl⟩
  · exact (pz_alt (V := cmBits x) (m := 130) o (by have := l.2.2.1; unfold cmCut at this; unfold cmBits; omega) rest ((tl.then gp_fst).gp fun _ => by omega)
      (((tl.then (gp_at (form x true) v [true, false, true, true])).into fun _ q => ⟨_, q⟩).gp fun _ => by decide)).le le_rfl fun _ =>
        ⟨le_of_eq (by rw [show (spec x.ρ.n true (pars x)).fM = 42 from rfl]), le_rfl⟩
theorem fin_le {a₁ a₂ a₃ a₄ a₅ a₆ y z c M s R σ t μ u : ℕ} (f : a₁ + z + a₂ + 1866 + a₃ + 11 + a₄ + a₅ + a₆ + c + 140 + M + s ≤ R) (f' : y ≤ σ) :
    a₁ + (y + z) + a₂ + 1866 + a₃ + 11 + a₄ + a₅ + a₆ + (c + 12) + 5 + 30 + (t + 55) + (8 * r + 1 + 1607 + min M W + s + 7 + 1) + 2 +
      (14 * μ + 8 * r + 375 + u) + 1 ≤ t + 14 * μ + 16 * r + σ + u + 1956 + R := by omega
theorem pz_fin (R : x.ρ ∈ Rime.rows) (h : Answers.View up d gid set v) (hs : sis → i = 4) (own : C.own) (below : sis → C.below) (hr : r < 136)
    (e : b ↔ setBit up (136 * m + r) ≠ 0) (G : goodL x.ρ.n up sis (lines x.ρ.n up sis .zero b) Y) (hY : readBits x.ρ.n up (136 * m + r) ≤ Y) {t : ℕ}
    (hT : Gp (laned x i 1 C) a g (if sis then test else .num 0) (Nd (Last m r) (Nd (Got sis) S)) (Answers.Num 1 1) t) {nc : ℕ} (hn : progN (prog x.ρ.n up sis (pars x)) ≤ nc) :
    ∃ Φ, Pz (laned x i 1 C) a g (shaFin x.ρ.n up sis (pars x) test) (Nd (Last m r) (Nd (Sp (Firsts up m) S) (· = (form x up).fill v)))
      (Answers.Num (8 * x.L + 2) 0) (8 * x.L + 2) Φ ∧ ∀ k p, k ≤ 1088 * p + 3 → (min k (8 * x.L + 1) + 1088 - 2) / 1088 ≤ p →
        Φ k ≤ t + 14 * m.size + 16 * r + sis.toNat * (8 * r + 1601) + sumUnits x.ρ.n up sis m r + 1956 +
          (tierL x.ρ.n up (lines x.ρ.n up sis .zero b) nc Y).at a g (p - 1) := by
  have l := long_facts R; have o := spec_okL R G; have G' := G; have row := (pars_ok R).row
  simp only [goodL, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at G'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, g1⟩, g2⟩, g3⟩ := G'
  simp only [tierL]
  generalize gam (parts Y) (lines x.ρ.n up sis .zero b) = Γ at *
  have er := prog_erased (K := parts Y) (Γ := Γ) (lines x.ρ.n up sis (pars x) b) 0
  rw [lines_erase row] at er
  have ctrl := gp_ctrl (L := laned x i 1 C) (view_lays (w := 8 * r + 1) h) (lp_laned (gp_dig (a := a) (g := g) R)) e (lines_ok (pars_ok R)) (er.1 ▸ g0)
  rw [← er.2.1, ← er.2.2.1, ← er.2.2.2.2, lines_calls] at ctrl
  generalize (lines x.ρ.n up sis .zero b).map Line.erase = l₁ at *
  have tl := gp_tail (L := laned x i 1 C) (a := a) (g := g) (Γ := Γ) (T := Tail (setBit up (136 * m + r)) (8 * r + 1) Y (· = (form x up).fill v)) (D := 51)
  have img := (tl.then (gp_at (form x up) v (Answers.base up ++ nth 6 ++ [true]))).into (Q' := Answers.Num (8 * x.L + 1) (8 * x.L + 1)) fun _ q =>
    .inl ⟨_, by rw [q, (image_get R h).1, show sub (form x up) _ = nought by cases up <;> rfl]; rfl, (image_get R h).2, (image_get R h).2⟩
  have str : Streams (8 * x.L + 1) (laned x i 1 C) a g := fun K r z q => let ⟨F, N, h1, h2⟩ := Answers.streams (i := i) K r z q; ⟨F, N, lp_laned h1, h2⟩
  have rest := pz_rest (below := laneC sis) (m := 140) (Φ := fun k => 8 * r + 1601 + (140 + k + spent g (max (8 * r + 1 + 1) 3) 1088 2049 k)) o
    (fun _ => img.gp fun _ => by cases up <;> decide) (fun c => by
      obtain rfl : sis = true := g2.resolve_right c
      obtain rfl := hs rfl
      exact ((Rz.after (tl.then (((gp_snd.then gp_snd).then gp_snd).then (gp_str.into fun _ y => ⟨_, ⟨by omega, le_rfl⟩, le_rfl, y⟩))) (pz_below (below rfl) (by omega))).into
        fun _ y => (Reg.num y).mono (by omega) le_rfl).le (by omega) fun _ => ⟨by omega, le_rfl⟩)
    fun _ => pz_cell o str (g1.trans (by decide))
  refine ⟨_, Rz.after (gp_mid row hr) (rz_with (rz_headed (rz_first (rz_main o (pz_altBy R o rest)) ctrl) (by omega)) (gp_front row hY hT)
    (Rz.after gp_part (pz_own (.inr ⟨rfl, rfl, rfl⟩) own (by omega)))), fun k p h1 h2 => ?_⟩
  have s1 := spent_head (g := g) (z := max (8 * r + 1 + 1) 3) h2 (by decide); have s2 := spent_le (g := g) (z := keyZ (spec x.ρ.n up .zero) Γ) h2
  have s3 := spent_le (g := g) (z := max (8 * r + 1 + 1) 3) (W := 2049) (ρ := 1088) (n := k) (p := p) (by omega)
  rw [show (max (8 * r + 1 + 1) 3 - 1) / 1088 = 0 / 1088 by omega] at s1 s3
  have b36 : bit Γ 36 ≤ sis.toNat := by unfold bit; cases sis; exacts [by rw [if_pos (g2.resolve_left nofun)]; rfl, by split_ifs <;> decide]
  have hc : (if l₁.all (·.dead (parts Y) Γ) then 0 else (2 * g + perDig) * progN (prog x.ρ.n up sis (pars x))) ≤
      (2 * g + perDig) * if l₁.all (·.dead (parts Y) Γ) then 0 else nc := by
    split_ifs; exacts [Nat.zero_le _, Nat.mul_le_mul_left _ hn]
  simp only [opt_bit, cuts_same.1, (cuts_same (Γ := fun _ => 0)).2, Tier.at, reads, id, show keyZ (spec x.ρ.n up (pars x)) _ = keyZ (spec x.ρ.n up .zero) _ from rfl,
    show ∀ P, (spec x.ρ.n up P).fS = 38 ∧ (spec x.ρ.n up P).fK = 32 ∧ (spec x.ρ.n up P).fB = 36 ∧ (spec x.ρ.n up P).fC = 41 ∧ (spec x.ρ.n up P).fA = 40 from
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩] at *
  have f := sum_le (W := 8 * x.L + 1) (V := 8 * x.L + 3) (y₀ := cmBits x) (a := a) (m := 0) (b1 := bit Γ 42) (b2 := bit Γ 38) (b3 := bit Γ 32) (b5 := bit Γ 41) (b6 := bit Γ 40)
    (lc := liveCuts Γ (spec x.ρ.n up .zero).cuts) (len := (spec x.ρ.n up .zero).cuts.length) (U := progU (parts Y) Γ 0 l₁) (r₁ := (progR (parts Y) Γ l₁).1)
    (r₂ := (progR (parts Y) Γ l₁).2) h1 s1 s2 s3 b36 hc
  have f' := Nat.mul_le_mul_right (8 * r + 1601) b36
  rw [Nat.add_assoc (8 * r + 1601), Nat.add_assoc (8 * r + 1601), Nat.mul_add (bit Γ 36) (8 * r + 1601)]
  simp only [Nat.zero_div, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at f
  exact fin_le f f'
end Rime.Counted.Kept
