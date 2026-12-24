import Rime.Counted.Proof.Answers.Thin
import Rime.Counted.Proof.Answers.ViewLay
open Cost Rime.Encoding
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Cost.Val Rime.Keygen Cost.Circuit.Lazy
open Cost.Circuit
open Rime
open Cost.Data (code)

structure Tier where (u r rr g s sa sg : ℕ)
def Tier.at (T : Tier) (a g q : ℕ) : ℕ := T.u + (T.r + T.rr * a) * a + T.g * g + (T.s + T.sa * a + T.sg * g) * q
def bit (Γ : ℕ → ℕ × ℕ) (l : ℕ) : ℕ := if (Γ l).1 = 0 then 0 else 1
variable (n : ℕ) (up sis : Bool)
def gm (Y : ℕ) : ℕ → ℕ × ℕ := gam (parts Y) (prog n up sis .zero)
def tier (nc Y : ℕ) : Tier :=
  let Γ := gm n up sis Y; let l := (prog n up sis .zero).map Line.erase; let M := spec n up .zero; let b := bit Γ; let z := keyZ M Γ
  let k := 3 + 2 * liveCuts Γ M.cuts + b 42 + b 38 + b 32 + 2 * b 36 + b 41 * (2 + 2 * b 40); let c := if l.all (·.dead (parts Y) Γ) then 0 else nc
  { u := progU (parts Y) Γ 0 l + c * perDig + 2440 + 212 * M.cuts.length + 131 * liveCuts Γ M.cuts + 100 * b 42 + 113 * b 38 + 150 * b 32 + 150 * b 36 +
      b 41 * (682 + z + 712 * b 40) + 1091 * k
    r := (progR (parts Y) Γ l).1 + 1533 * b 42, rr := 2 * (progR (parts Y) Γ l).2 + 2 * b 42
    g := 1 + b 41 * ((z - 1) / 1088 + 1) + b 36 + 2 * c, s := 1088 * k, sa := 1088 * b 42, sg := 1 + b 41 + b 36 }
def good (Y : ℕ) : Bool :=
  let Γ := gm n up sis Y; let M := spec n up .zero
  fits (parts Y) Γ 0 ((prog n up sis .zero).map Line.erase) && [38, 32, 36, 41, 40, 42].all (fun l => (Γ l).1 ≤ 1) && [38, 32, 43, 42].all (fun l => (Γ l).2 = 0) &&
    (Γ 39).1 ≤ 2048 && (Γ 43).1 ≤ 512 && (Γ 48).1 ≤ 16 && (Γ 49).1 ≤ 400 && M.cuts.all (fun c => c.1 < 51 && (Γ c.1).1 ≤ 1) && keyZ M Γ < 2 ^ 14 &&
    (sis || (Γ 36).1 = 0) && (up || (Γ 42).1 = 0)
variable {n up sis} {x : Caps} {P : Pars} {Y W : ℕ}
theorem cuts_fst : (spec n up P).cuts.map (·.1) = (spec n up .zero).cuts.map (·.1) := by cases up <;> simp [spec, Function.comp_def]
theorem cuts_same {Γ} : liveCuts Γ (spec n up P).cuts = liveCuts Γ (spec n up .zero).cuts ∧ (spec n up P).cuts.length = (spec n up .zero).cuts.length := by
  have e (l : List (ℕ × ℕ)) : liveCuts Γ l = (l.map (·.1)).countP fun i => (Γ i).1 ≠ 0 := by rw [List.countP_map]; rfl
  exact ⟨by rw [e, e, cuts_fst], by simpa using congrArg List.length cuts_fst⟩
theorem long_facts (h : x.ρ ∈ Rime.rows) : 2100 < 8 * x.L ∧ 8 * x.L + 2 ≤ 2 ^ 23 ∧ cmCut x < 8 * x.L ∧ ∀ j, padBits (pars x) j < 8 * x.L := by
  have wr : 192 * bits 1 * x.ρ.K ≤ 192 * bits x.ρ.t * x.ρ.K :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((show bits 1 ≤ 11 by decide).trans (row_bits h).1))
  have := row_bits h
  have l : x.L = 100 + 4416 * (pieceSets x.G).length + 32 * x.G.width + 192 * bits x.ρ.t * (x.ρ.K + 4) := rfl
  have r := Strings.row_small h; have := Witness.reach_le x h
  have : 192 * 11 * 4 ≤ 192 * bits x.ρ.t * 4 := by omega
  rw [Nat.mul_add] at l
  refine ⟨by omega, by omega, by unfold cmCut; omega, fun j => ?_⟩
  simp only [padBits, pars, partyOf]; split_ifs with c
  · have : (dealtBy (G := x.G) ⟨j, c⟩).length ≤ (pieceSets x.G).length := List.length_filter_le ..
    omega
  · omega
theorem spec_ok (h : x.ρ ∈ Rime.rows) (g : good x.ρ.n up sis Y) : (spec x.ρ.n up (pars x)).Ok 51 (gm x.ρ.n up sis Y) (8 * x.L + 1) := by
  simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at g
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
variable {i a g w m : ℕ} {d : Keygen.Data x.G} {gid : Option Dig} {set : Core.Cover} {v : Val} {test : Code}
theorem streams : Streams (8 * x.L + 1) (lends x i) a g := fun K r z h => pz_called (j := some 3) (by omega) (fun _ => rfl) fun t u =>
  ⟨(h t u).1, (h t u).2, rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem gp_dig (h : x.ρ ∈ Rime.rows) : Gp (lends x i) a g digC (Num 1490 1490) (Num 512 0) (2100 + 2 * g) := by
  have l := long_facts h
  have e : min (8 * x.L + 1) 512 = 512 := by omega
  have c := rz_low (k := 512) ((streams (x := x) (i := i) (a := a) (g := g) (Num 1490 1490) 1495 1491 fun t u => by have := u.whole; omega).into fun _ => Reg.num) (by omega) (by decide)
  rw [e] at c
  refine (Pz.gp c).gp fun _ => ?_
  rw [spent, if_neg (by omega), show min (512 + 1) (8 * x.L + 1) = 513 by omega, show (1491 - 1) / 1088 + max 1 ((513 + 1088 - 2) / 1088) = 2 from rfl]; omega
theorem image_len (z) : (imageBytes x z).length = 64 + 4416 * (dealtBy (G := x.G) x.dl).length := by
  simp only [imageBytes, Whole.packPt, List.length_append, bytes_length, flat_len _ 4416 wide_len, List.length_ofFn]
theorem image_get (r : x.ρ ∈ Rime.rows) (h : View up d gid set v) : v.get (base up ++ nth 6 ++ [true]) = num (imageOf d) ∧ (imageOf d).size ≤ 8 * x.L + 1 := by
  obtain ⟨⟨j, t, e, -⟩, -⟩ := h
  refine ⟨by rw [List.append_assoc, get_append, e]; exact (tuple_get _ 6).trans (opt_get (p := []) _ fun _ => rfl), ?_⟩
  have := (long_facts r).2.2.2 x.dl
  simp only [padBits, pars, partyOf, dif_pos x.dl.2] at this
  unfold imageOf; cases d.image with
  | none => exact Nat.zero_le _
  | some z => change (pack _).size ≤ _; rw [size_pack, image_len]; exact Nat.succ_le_succ (by change 512 + 35328 * (dealtBy (G := x.G) x.dl).length < _ at this; omega)
theorem opt_bit {Γ l y} : opt (Γ l).1 y = bit Γ l * y := by unfold opt bit; split_ifs <;> simp
theorem sum_le {k p W V y₀ a g w m b1 b2 b3 b4 b5 b6 σ lc len z U r₁ r₂ c s₁ s₂ s₃ y : ℕ} (h1 : k ≤ 1088 * p + 3) (e1 : s₁ ≤ g * (w / 1088 + 1 + (p - 1)))
    (e2 : s₂ ≤ g * ((z - 1) / 1088 + 1 + (p - 1))) (e3 : s₃ ≤ g * (w / 1088 + 1 + (p - 1))) (e4 : b4 ≤ σ) (e5 : y ≤ (2 * g + perDig) * c) :
    8 * 51 + 9 + b2 * (2 * 51 + 11 + min k (W + 2)) + b3 * (140 + 10 + min k (W + 2)) + b4 * (w + w / 2 ^ 64 + 140 + k + s₃ + 10 + min k (W + 2)) +
      b5 * (12 * 51 + z + 60 + min k (W + 1) + s₂ + b6 * (2 * 51 + 610 + 2 * min k (W + 2)) + 10 + min k (W + 2)) + 1866 +
      b1 * (100 + min k V + (440 + min (max 2 (k + 1)) (y₀ + 1) + 2 * a) * a) + 11 + len * (4 * 51 + 8) + lc * (131 + 2 * min k (W + 1)) + 2 * min k W + m +
      (U + (r₁ + 2 * r₂ * a) * a + y) + 2 * w + w / 2 ^ 60 + 140 + max k 513 + s₁ ≤
    m + (3 + 2 * σ) * w + (1 + σ) * g * (w / 1088) + (U + c * perDig + 2440 + 212 * len + 131 * lc + 100 * b1 + 113 * b2 + 150 * b3 + 150 * b4 +
      b5 * (682 + z + 712 * b6) + 1091 * (3 + 2 * lc + b1 + b2 + b3 + 2 * b4 + b5 * (2 + 2 * b6)) + (r₁ + 1533 * b1 + (2 * r₂ + 2 * b1) * a) * a +
      (1 + b5 * ((z - 1) / 1088 + 1) + b4 + 2 * c) * g +
      (1088 * (3 + 2 * lc + b1 + b2 + b3 + 2 * b4 + b5 * (2 + 2 * b6)) + 1088 * b1 * a + (1 + b5 + b4) * g) * (p - 1)) := by
  have k1 : max k 513 ≤ 1088 * (p - 1) + 1091 := by omega
  generalize p - 1 = q at *; generalize (z - 1) / 1088 = z' at *; generalize hω : w / 1088 = ω at *
  have μ (X) : min k X ≤ 1088 * q + 1091 := by omega
  have f4 : b4 * (w + w + g * ω) ≤ σ * (w + w + g * ω) := Nat.mul_le_mul_right _ e4
  calc _ ≤ 8 * 51 + 9 + b2 * (2 * 51 + 11 + (1088 * q + 1091)) + b3 * (140 + 10 + (1088 * q + 1091)) +
        b4 * (w + w + 140 + (1088 * q + 1091) + g * (ω + 1 + q) + 10 + (1088 * q + 1091)) +
        b5 * (12 * 51 + z + 60 + (1088 * q + 1091) + g * (z' + 1 + q) + b6 * (2 * 51 + 610 + 2 * (1088 * q + 1091)) + 10 + (1088 * q + 1091)) + 1866 +
        b1 * (100 + (1088 * q + 1091) + (440 + (1088 * q + 1093) + 2 * a) * a) + 11 + len * (4 * 51 + 8) + lc * (131 + 2 * (1088 * q + 1091)) +
        2 * (1088 * q + 1091) + m + (U + (r₁ + 2 * r₂ * a) * a + (2 * g + perDig) * c) + 2 * w + w + 140 + (1088 * q + 1091) + g * (ω + 1 + q) := by
        gcongr <;> first | exact μ _ | omega
    _ ≤ _ := by ring_nf at f4 ⊢; omega
theorem pz_altOf {Γ Φ} (r : x.ρ ∈ Rime.rows) (o : (spec x.ρ.n up (pars x)).Ok 51 Γ (8 * x.L + 1)) (rest : Pz (lends x i) a g (restOf x.ρ.n up sis (pars x))
      (stackP Γ (Tail 1 w Y (· = (form x up).fill v)) 51) (Num (8 * x.L + 1 + 1) 0) (8 * x.L + 1 + 1) Φ) :
    Pz (lends x i) a g (altOf x.ρ.n up sis (pars x)) (stackP Γ (Tail 1 w Y (· = (form x up).fill v)) 51) (Num (8 * x.L + 1 + 1) 0) (8 * x.L + 1 + 1) fun k =>
      Φ k + 1866 + opt (Γ 42).1 (100 + min k (8 * x.L + 3) + (440 + min (max 2 (k + 1)) (cmBits x + 1) + 2 * a) * a) := by
  have tl := gp_tail (L := lends x i) (a := a) (g := g) (Γ := Γ) (T := Tail 1 w Y (· = (form x up).fill v)) (D := 51)
  have l := long_facts r
  unfold altOf; cases up
  · exact rest.le le_rfl fun _ => ⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..), le_rfl⟩
  · exact (pz_alt (V := cmBits x) (m := 130) o (by have := l.2.2.1; unfold cmCut at this; unfold cmBits; omega) rest ((tl.then gp_fst).gp fun _ => by omega)
      (((tl.then (gp_at (form x true) v [true, false, true, true])).into fun _ q => ⟨_, q⟩).gp fun _ => by decide)).le le_rfl fun _ =>
        ⟨le_of_eq (by rw [show (spec x.ρ.n true (pars x)).fM = 42 from rfl]), le_rfl⟩
theorem pz_sha (r : x.ρ ∈ Rime.rows) (h : View up d gid set v) (hs : sis → i = 4) (G : good x.ρ.n up sis Y) (hY : min w 6657 ≤ Y)
    (hT : Gp (lends x i) a g test (In 1 w (· = (form x up).fill v)) (Num 1 1) m) {nc : ℕ} (hn : progN (prog x.ρ.n up sis (pars x)) ≤ nc) :
    ∃ Φ, Pz (lends x i) a g (shaC x.ρ.n up sis (pars x) test) (In 1 w (· = (form x up).fill v)) (Num (8 * x.L + 2) 0) (8 * x.L + 2) Φ ∧
      ∀ k p, k ≤ 1088 * p + 3 → (min k (8 * x.L + 1) + 1088 - 2) / 1088 ≤ p →
        Φ k ≤ m + (3 + 2 * sis.toNat) * w + (1 + sis.toNat) * g * (w / 1088) + (tier x.ρ.n up sis nc Y).at a g (p - 1) := by
  have l := long_facts r; have o := spec_ok r G; have G' := G
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at G'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, g1⟩, g2⟩, g3⟩ := G'
  have er {D} := prog_erased (K := parts Y) (Γ := gm x.ρ.n up sis Y) (prog x.ρ.n up sis (pars x)) D
  rw [prog_erase (pars_ok r).row] at er
  have ctrl := prog_lay (view_lays (j := 1) (w := w) h) (gp_dig (i := i) (a := a) (g := g) r) _ 0 (prog_ok (pars_ok r)) (er.1 ▸ g0)
  rw [prog_length, ← er.2.1, ← (er (D := 0)).2.2.1, ← (er (D := 0)).2.2.2.2] at ctrl
  have tl := gp_tail (L := lends x i) (a := a) (g := g) (Γ := gm x.ρ.n up sis Y) (T := Tail 1 w Y (· = (form x up).fill v)) (D := 51)
  have img := (tl.then (gp_at (form x up) v (base up ++ nth 6 ++ [true]))).into (Q' := Num (8 * x.L + 1) (8 * x.L + 1)) fun _ q =>
    .inl ⟨_, by rw [q, (image_get r h).1, show sub (form x up) _ = nought by cases up <;> rfl]; rfl, (image_get r h).2, (image_get r h).2⟩
  have rest := pz_rest (below := if sis then askC else .num 0) (m := 140) (Φ := fun k => w + w / 2 ^ 64 + 140 + k + spent g (max (w + 1) 3) 1088 2049 k) o
    (fun _ => img.gp fun _ => by cases up <;> decide) (fun c => by
      obtain rfl : sis = true := g2.resolve_right c
      obtain rfl := hs rfl
      exact ((Rz.after (tl.then (((gp_snd.then gp_snd).then gp_snd).then gp_str)) (pz_called (j := none) (ρ := 1088) (W := 2049) (by omega) (fun _ => rfl) fun t u =>
        ⟨u.whole.1, u.whole.2, rfl, fun _ => ⟨rfl, rfl⟩⟩)).into fun _ y => (Reg.num y).mono (by omega) le_rfl).le (by omega) fun _ => ⟨by omega, le_rfl⟩)
    fun _ => pz_cell o streams (g1.trans (by decide))
  have alt := pz_altOf r o rest
  refine ⟨_, pz_top (ρ := 1088) (by decide) hY (by omega) hT (streams _ _ _ fun _ => Str.whole) ctrl (rz_main o alt), fun k p h1 h2 => ?_⟩
  have s1 := spent_head (g := g) (z := max (w + 1) 3) h2 (by decide); have s2 := spent_le (g := g) (z := keyZ (spec x.ρ.n up .zero) (gm x.ρ.n up sis Y)) h2
  have s3 := spent_le (g := g) (z := max (w + 1) 3) (W := 2049) (ρ := 1088) (n := k) (p := p) (by omega)
  rw [show (max (w + 1) 3 - 1) / 1088 = w / 1088 by omega] at s1 s3
  have b36 : bit (gm x.ρ.n up sis Y) 36 ≤ sis.toNat := by unfold bit; cases sis; exacts [by rw [if_pos (g2.resolve_left nofun)]; rfl, by split_ifs <;> decide]
  have hc : (if ((prog x.ρ.n up sis .zero).map Line.erase).all (·.dead (parts Y) (gm x.ρ.n up sis Y)) then 0 else (2 * g + perDig) * progN (prog x.ρ.n up sis (pars x))) ≤
      (2 * g + perDig) * if ((prog x.ρ.n up sis .zero).map Line.erase).all (·.dead (parts Y) (gm x.ρ.n up sis Y)) then 0 else nc := by
    split_ifs; exacts [Nat.zero_le _, Nat.mul_le_mul_left _ hn]
  simp only [opt_bit, cuts_same.1, (cuts_same (Γ := fun _ => 0)).2, tier, Tier.at, reads, show keyZ (spec x.ρ.n up (pars x)) _ = keyZ (spec x.ρ.n up .zero) _ from rfl,
    show ∀ P, (spec x.ρ.n up P).fS = 38 ∧ (spec x.ρ.n up P).fK = 32 ∧ (spec x.ρ.n up P).fB = 36 ∧ (spec x.ρ.n up P).fC = 41 ∧ (spec x.ρ.n up P).fA = 40 from
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩] at *
  exact sum_le h1 s1 s2 s3 b36 hc
end Rime.Counted.Answers
