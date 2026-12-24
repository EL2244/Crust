import Rime.Counted.Proof.Answers.XLay
import Rime.Counted.Proof.Library.Answers.LayLive
import Rime.Counted.Proof.Library.Answers.Lazy
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Cost.Val Cost.Circuit Cost.Circuit.Shape Cost.Circuit.Lazy
open Cost.Circuit.Ab (nat kn)
open Rime.Counted.Library.Tables.Ans (lev skip cut_lev lev_mono lev_up lev_low lev_lowIf gate_lev)
variable {L : Lent} {a g : ℕ} {b c c' : Code} {P P' Q Q' S T : Shape → Prop} {i k m n p q r s s' w w' w₀ : ℕ} {Φ Φ' Ψ h h' e : ℕ → ℕ}

variable (L a g) in
def Rz (c : Code) (P Q : Shape → Prop) (w : ℕ) (Φ : ℕ → ℕ) (w₀ : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ F N, Lp L a g c P Q F N ∧ ∀ d n, lev d w ≤ n → F d ≤ Φ n ∧ lev (N d).snd w₀ ≤ h n
variable (L a g) in
abbrev Pz (c : Code) (P Q : Shape → Prop) (w : ℕ) (Φ : ℕ → ℕ) : Prop := Rz L a g c P Q w Φ 0 fun _ => 1
theorem lev_top (d : Need) (w : ℕ) : lev d w ≤ w + 1 := by cases d <;> simp only [lev] <;> omega
theorem lev_union (d d' : Need) (w : ℕ) : lev (d.union d').snd w ≤ max (lev d.snd w) (lev d'.snd w) := by
  have u (x y : Need) : lev (x.union y) w ≤ max (lev x w) (lev y w) := by cases x <;> cases y <;> simp only [Need.union, lev] <;> omega
  cases d <;> cases d' <;> first | exact u _ _ | (simp only [Need.union, Need.snd, lev]; omega)
theorem lev_ask (d x y : Need) (w : ℕ) : lev (ask d (.part m x y)).snd w ≤ lev y w := by cases d; exacts [Nat.zero_le _, le_rfl, le_rfl]
theorem Rz.le (H : Rz L a g c P Q w Φ w₀ h) (e : w ≤ w') (u : ∀ n, Φ n ≤ Φ' n ∧ h n ≤ h' n) : Rz L a g c P Q w' Φ' w₀ h' :=
  let ⟨F, N, h1, h2⟩ := H
  ⟨F, N, h1, fun d n l => have v := h2 d n ((lev_mono d e).trans l); ⟨v.1.trans (u n).1, v.2.trans (u n).2⟩⟩
theorem Rz.into (H : Rz L a g c P Q w Φ w₀ h) (e : ∀ t, Q t → Q' t) : Rz L a g c P Q' w Φ w₀ h := let ⟨F, N, h1, h2⟩ := H; ⟨F, N, h1.into e, h2⟩
theorem Rz.pz (H : Rz L a g c P Q w Φ w₀ h) : Pz L a g c P Q w Φ := let ⟨F, N, h1, h2⟩ := H; ⟨F, N, h1, fun d n l => ⟨(h2 d n l).1, lev_top ..⟩⟩
theorem Lp.pz (H : Gp L a g c P Q m) : Pz L a g c P Q w fun _ => m := ⟨_, _, H, fun _ _ _ => ⟨le_rfl, lev_top ..⟩⟩
theorem Rz.side (H : Pz L a g c P Q w Φ) : Rz L a g (.comp c .fst) (Nd P S) Q w (fun n => Φ n + 2) w₀ fun _ => 0 :=
  let ⟨F, N, h1, h2⟩ := H; ⟨_, _, lp_fst.comp h1, fun d n l => ⟨by have := (h2 d n l).1; beta_reduce; omega, lev_ask ..⟩⟩
theorem rz_snd : Rz L a g .snd (Nd P S) S w (fun _ => 1) w id := ⟨_, _, lp_snd, fun d n l => ⟨le_rfl, (lev_ask ..).trans l⟩⟩
theorem rz_zero : Rz L a g (.num 0) P (Num w 0) w (fun _ => 1) w₀ fun _ => 0 := ⟨_, _, lp_num.into fun _ e => e ▸ num_zero, fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩
theorem rz_low (H : Rz L a g c P (Num w 0) w Φ w₀ h) (hw : w < 2 ^ 38) (hk : k < 2 ^ 30) :
    Rz L a g (by' .low c k) P (Num (min w k) 0) (min w k) (fun n => Φ n + 35) w₀ h := by
  obtain ⟨F, N, h1, h2⟩ := H
  have sz : k.size ≤ 30 := Nat.size_le.2 hk
  refine ⟨_, _, ((h1.pair lp_num).comp (Lp.opBy (lz_low (k := k)))).into fun _ y => y.mono le_rfl (by omega), fun d n l => ?_⟩
  beta_reduce
  simp only [two_fst, union_none]
  have := cut_lev d (min w k)
  have u := h2 _ n ((lev_lowIf (d.cut (min w k + 1)) (d.cut (min w k + 1)) w).trans (by unfold skip; split_ifs <;> omega))
  exact ⟨by have := u.1; omega, u.2⟩
theorem rz_shr (H : Rz L a g c P (Num w 0) w Φ w₀ h) (hw : w < 2 ^ 38) (hk : k < 2 ^ 30) :
    Rz L a g (by' .shr c k) P (Num (w - k) 0) (w - k) (fun n => Φ (n + k) + 35) w₀ fun n => h (n + k) := by
  obtain ⟨F, N, h1, h2⟩ := H
  have sz : k.size ≤ 30 := Nat.size_le.2 hk
  refine ⟨_, _, ((h1.pair lp_num).comp (Lp.opBy (lz_shr (k := k)))).into fun _ y => y.mono le_rfl (by omega), fun d n l => ?_⟩
  beta_reduce
  simp only [two_fst, union_none]
  have := cut_lev d (w - k)
  have u := h2 _ (n + k) ((lev_lowIf (d.cut (w - k + 1)) (d.cut (w - k + 1) + k) w).trans (by unfold skip; split_ifs <;> omega))
  exact ⟨by have := u.1; omega, u.2⟩
abbrev hi (k : ℕ) : Code := by' .shl (by' .shr .snd k) k
theorem rz_hi (hw : w < 2 ^ 38) (hk : k < w) (hk' : k < 2 ^ 30) : Rz L a g (hi k) (Nd P (Reg w w)) (Num w 0) w (fun _ => 75) w id := by
  have sz : k.size ≤ 30 := Nat.size_le.2 hk'
  have x := ((lp_snd (L := L) (a := a) (g := g) (P := P) (Q := Reg w w)).pair lp_num).comp (by_reg .shr (· - k) (l' := 1) (w' := w - k) (fun _ _ e => by cases e; rfl)
    (fun _ _ _ _ => by omega) ((Lp.opBy (s := 0) (lz_shr (k := k))).from fun _ => nd_reg))
  have y : Lp L a g (.op .shl) (Nd (Reg 1 (w - k)) (Is k)) _ _ _ := .of Library.Tables.Ans.lz_shlReg
    (fun _ u => ⟨u.1, let ⟨j, j1, j2, j3⟩ := u.2.1; ⟨j, j1.1, j2, j3⟩, u.2.2⟩) fun _ _ _ e => op_num e nofun nofun
  refine ⟨_, _, ((x.pair lp_num).comp y).into fun _ y => y.mono (by omega) le_rfl, fun d n l => ⟨by beta_reduce; omega, ?_⟩⟩
  beta_reduce
  simp only [two_fst, union_none]
  refine (lev_ask ..).trans ((lev_lowIf ..).trans ?_)
  have := cut_lev d w; rw [show w - k + k = w by omega]
  generalize d.cut (w + 1) = y at *
  unfold lowIf skip Need.low; split_ifs <;> simp only [Need.cut, id] at * <;> omega
theorem rz_add (H : Rz L a g c P (Num w 0) w Φ w₀ h) (H' : Rz L a g c' P (Num w' 0) w' Φ' w₀ h') (hw : w < 2 ^ 38) (hw' : w' < 2 ^ 38) :
    Rz L a g (ap .add c c') P (Num (max w w' + 1) 0) (max w w' + 1) (fun n => Φ n + Φ' n + min n w + min n w' + 4) w₀ fun n => max (h n) (h' n) := by
  obtain ⟨F, N, h1, h2⟩ := H; obtain ⟨F', N', k1, k2⟩ := H'
  refine ⟨_, _, (h1.pair k1).comp (Lp.op (r := sumS 0 0) lz_addNat), fun d n l => ?_⟩
  beta_reduce
  simp only [addF, addN, two_fst, two_snd]
  have := cut_lev d (max w w' + 1)
  generalize d.cut (max w w' + 1 + 1) = x at *
  have u := h2 _ n ((lev_lowIf x x w).trans (by unfold skip; split_ifs <;> omega))
  have v := k2 _ n ((lev_lowIf x x w').trans (by unfold skip; split_ifs <;> omega))
  exact ⟨by have := u.1; have := v.1; omega, (lev_union ..).trans (max_le_max u.2 v.2)⟩
theorem rz_ite (B : Rz L a g b P (Num k r) k Ψ w₀ e) (H : Rz L a g c P (Num w s) w Φ w₀ h) (H' : Rz L a g c' P (Num w s') w Φ' w₀ h') (hw : w < 2 ^ 38) :
    Rz L a g (.ite b c c') P (Num w (if r = 0 then s' else max s s')) w (fun n => Ψ (k + 1) + Φ n + Φ' n + k + min n (w + 1) + 2 * min s s' + 9) w₀
      fun n => max (e (k + 1)) (max (h n) (h' n)) := by
  obtain ⟨G, M, b1, b2⟩ := B; obtain ⟨F, N, h1, h2⟩ := H; obtain ⟨F', N', k1, k2⟩ := H'
  refine ⟨_, _, (lp_ite b1 h1 k1).into fun _ y => y.mono (by omega) le_rfl, fun d n l => ?_⟩
  beta_reduce
  have u := h2 _ n ((lev_up d w).trans l); have v := k2 _ n ((lev_up d w).trans l)
  have t := b2 (ask d (.part (k + 1) .none .none)) (k + 1) (lev_top ..)
  have := cut_lev d w; have := cut_most d (w + 1)
  rw [max_self]
  exact ⟨by have := u.1; have := v.1; have := t.1; omega, (lev_union ..).trans (max_le_max t.2 ((lev_union ..).trans (max_le_max u.2 v.2)))⟩
theorem rz_no (B : Rz L a g b P (Num 0 r) k Ψ w' e) (H' : Rz L a g c' P Q w Φ w₀ h) : Rz L a g (.ite b c c') P Q w (fun n => Ψ 0 + Φ n + 1) w₀ h := by
  obtain ⟨G, M, b1, b2⟩ := B; obtain ⟨F, N, h1, h2⟩ := H'
  exact ⟨_, _, lp_no b1 h1, fun d n l => ⟨by have := (b2 .none 0 le_rfl).1; have := (h2 d n l).1; beta_reduce; omega, (h2 d n l).2⟩⟩
theorem rz_with (H : Rz L a g c (Nd T S) Q w Φ w₀ h) (B : Gp L a g b P T m) (H' : Pz L a g c' P S w₀ Φ') :
    Pz L a g (.comp c (.pair b c')) P Q w fun n => Φ n + m + Φ' (h n) + 2 := by
  obtain ⟨F, N, h1, h2⟩ := H; obtain ⟨F', N', k1, k2⟩ := H'
  refine ⟨_, _, (Lp.pair B k1).comp h1, fun d n l => ⟨?_, lev_top ..⟩⟩
  have u := h2 d n l; have := u.1; have := (k2 _ _ u.2).1; beta_reduce; omega
theorem rz_first (H : Rz L a g c (Nd T S) Q w Φ w₀ h) (B : Gp L a g b P T m) :
    Rz L a g (.comp c (.pair (.comp b .fst) .snd)) (Nd P S) Q w (fun n => Φ n + m + 5) w₀ h := by
  obtain ⟨F, N, h1, h2⟩ := H
  refine ⟨_, _, ((lp_fst.comp B).pair lp_snd).comp h1, fun d n l => ⟨by have := (h2 d n l).1; beta_reduce; omega, (lev_union ..).trans ?_⟩⟩
  exact max_le ((lev_ask ..).trans (Nat.zero_le _)) ((lev_ask ..).trans (h2 d n l).2)
abbrev headed : Code := .pair (.pair (by' .low .snd 512) .fst) .snd
theorem rz_headed (H : Rz L a g c (Nd (Nd (Reg 1 512) T) (Reg w₀ w₀)) Q w Φ w₀ h) (hw : w₀ < 2 ^ 38) :
    Rz L a g (.comp c headed) (Nd T (Reg w₀ w₀)) Q w (fun n => Φ n + 30) w₀ fun n => max (h n) 513 := by
  obtain ⟨F, N, h1, h2⟩ := H
  have x := ((lp_snd (L := L) (a := a) (g := g) (P := T) (Q := Reg w₀ w₀)).pair lp_num).comp (by_reg .low (min · 512) (l' := 1) (w' := 512) (fun _ _ e => by cases e; rfl)
    (fun _ _ _ _ => by omega) ((Lp.opBy (s := 0) (lz_low (k := 512))).from fun _ => nd_reg))
  have sz : Nat.size 512 = 10 := by decide +kernel
  refine ⟨_, _, ((x.pair lp_fst).pair lp_snd).comp h1, fun d n l => ⟨by have := (h2 d n l).1; beta_reduce; omega, (lev_union ..).trans ?_⟩⟩
  refine max_le ((lev_union ..).trans (max_le ?_ ((lev_ask ..).trans (Nat.zero_le _)))) ((lev_ask ..).trans ((h2 d n l).2.trans (le_max_left ..)))
  simp only [two_fst, union_none]
  refine (lev_ask ..).trans ((lev_lowIf ..).trans ?_)
  have := cut_most (N d).fst.fst (min w₀ 512 + 1)
  unfold skip; split_ifs <;> omega
def spent (g z ρ W n : ℕ) : ℕ := if n = 0 then 0 else g * ((z - 1) / 1088 + max 1 ((min n W + ρ - 2) / ρ))
theorem pz_called {j : Option ℕ} {ρ W z : ℕ} (hW : 1 ≤ W) (e : ∀ t, lay L a g c t = called L g j t) (o : ∀ t, P t → t.whole ≤ r ∧ t.size ≤ z ∧
      L.out j t = some (bits W) ∧ ∀ d, L.fee j t (bits W) d = (bits W).reads d ∧ L.squeeze j t (bits W) d = (d.cut W + ρ - 2) / ρ) :
    Pz L a g c P (Reg W W) W fun n => r + min n (W + 1) + 2 + spent g z ρ W n := by
  refine ⟨fun D => D.gate (r + (D.cut (W + 1) + 1) + g * ((z - 1) / 1088 + max 1 ((D.cut W + ρ - 2) / ρ))) + 1, (ask · .all), fun t p => ?_, fun d n l => ⟨?_, lev_top ..⟩⟩
  · obtain ⟨o1, o2, o3, o4⟩ := o t p
    rw [e, called, o3]
    refine fine_laid (reg_bits' hW le_rfl le_rfl) (fun _ => by omega) fun d D le nz _ => ⟨?_, ask_le le nz trivial⟩
    have a2 := (has_reads (has_bits (s := 0) (_root_.le_refl W)) le).trans (rd_nat D)
    have a4 : (d.cut W + ρ - 2) / ρ ≤ (D.cut W + ρ - 2) / ρ := Nat.div_le_div_right (by have := Lazy.cut_le le (_root_.le_refl W); omega)
    have := Lazy.gate_le le nz (show t.whole + (bits W).reads d + g * ((t.size - 1) / 1088 + max 1 ((d.cut W + ρ - 2) / ρ)) ≤
      r + (D.cut (W + 1) + 1) + g * ((z - 1) / 1088 + max 1 ((D.cut W + ρ - 2) / ρ)) from
        add_le_add (add_le_add o1 a2) (Nat.mul_le_mul_left g (by omega)))
    dsimp only; rw [(o4 d).1, (o4 d).2]; omega
  · have := gate_lev l (r + (d.cut (W + 1) + 1) + g * ((z - 1) / 1088 + max 1 ((d.cut W + ρ - 2) / ρ)))
    have := cut_lev d W; have := cut_most d (W + 1); have := cut_most d W; have : d.cut W ≤ d.cut (W + 1) := Lazy.cut_le (Lazy.le_refl d) (Nat.le_succ W)
    have a4 : (d.cut W + ρ - 2) / ρ ≤ (min n W + ρ - 2) / ρ := Nat.div_le_div_right (by omega)
    have := Nat.mul_le_mul_left g (show (z - 1) / 1088 + max 1 ((d.cut W + ρ - 2) / ρ) ≤ (z - 1) / 1088 + max 1 ((min n W + ρ - 2) / ρ) by omega)
    unfold spent; beta_reduce; split_ifs at * <;> omega
def Tb (W : ℕ) (t : Shape) : Prop := ∃ T, t = .table T (bits W)
theorem pz_get {W : ℕ} (o : ∀ t, S t → t.value = none ∧ t.whole ≤ r ∧ t.text ≤ k ∧ t.size ≤ 32768) :
    Pz L a g (.op .get) (Nd (Tb W) S) (Num W 0) W fun n => k + 1 + if n = 0 then 0 else (r + min n (W + 1) + 1 + 2 * a) * a := by
  refine ⟨fun D => D.gate ((r + (D.cut (W + 1) + 1) + 2 * a) * a) + k + 1, (ask · .all), fun t p => ?_, fun d n l => ⟨?_, lev_top ..⟩⟩
  · obtain ⟨o1, o2, o3, o4⟩ := o _ p.2.2; obtain ⟨T, e⟩ := p.2.1
    rw [lay_wired p (.inr o1), e]; unfold wired; rw [o1]; dsimp only; rw [if_neg (show ¬ keyBits < _ from not_lt.2 o4)]
    refine fine_laid (num_bits le_rfl) (fun _ => by omega) fun d D le nz _ => ⟨?_, ask_le le nz trivial⟩
    have a2 := (has_reads (has_bits (s := 0) (_root_.le_refl W)) le).trans (rd_nat D)
    have := Lazy.gate_le le nz (Nat.mul_le_mul_right a (show t.right.whole + (bits W).reads d + 2 * a ≤ r + (D.cut (W + 1) + 1) + 2 * a by omega))
    dsimp only; omega
  · have := gate_lev l ((r + (d.cut (W + 1) + 1) + 2 * a) * a)
    have := cut_lev d W; have := cut_most d (W + 1)
    have := Nat.mul_le_mul_right a (show r + (d.cut (W + 1) + 1) + 2 * a ≤ r + min n (W + 1) + 1 + 2 * a by omega)
    beta_reduce; split_ifs at * <;> omega
end Rime.Counted.Answers
