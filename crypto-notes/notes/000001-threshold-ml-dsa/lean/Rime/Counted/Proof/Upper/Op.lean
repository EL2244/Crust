import Cost.Proof.EachServe
import Rime.Counted.Proof.Port
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' : Code} {a b m n n' : ℕ} {α : Type}
  {J : Port (Keygen.Op x.T) Keygen.Op.Reply}

class Under (J : Port (Keygen.Op x.T) Keygen.Op.Reply) (θ : outParam (Ghost x)) (φ : outParam Fees) : Prop where
  call : ∀ z u, (opPort θ φ).call z u → J.call z u
  reply : ∀ z r w, J.reply z r w → (opPort θ φ).reply z r w
  ora : ∀ z, J.fee (.pub z) + (code (back θ z)).size + 160 ≤ oraFee θ φ z
  light : ∀ z, ¬ z.isOra → ¬ opHeavy z → J.fee z + 22000 ≤ φ.op
  heavy : ∀ z, opHeavy z → J.fee z ≤ φ.req
variable [U : Under J θ φ]

theorem yes {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {y : Val} (h : ∃ j ≤ m, run E c v = pure (y, j))
    (hy : y ≠ num 0) (H : _root_.Cost.Ex E δ J v p r c' n) : _root_.Cost.Ex E δ J v p r (.ite c c' c'') (m + n + 1) := ⟨by
  obtain ⟨j, hj, h⟩ := h
  rw [run, h]
  change Sim _ _ _ _ (Prog.bind (if y = num 0 then _ else _) _)
  rw [if_neg hy]
  exact H.out.right _ fun _ _ _ ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
theorem no {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {y : Val} (h : ∃ j ≤ m, run E c v = pure (y, j))
    (hy : y = num 0) (H : _root_.Cost.Ex E δ J v p r c'' n) : _root_.Cost.Ex E δ J v p r (.ite c c' c'') (m + n + 1) := ⟨by
  obtain ⟨j, hj, h⟩ := h
  rw [run, h]
  change Sim _ _ _ _ (Prog.bind (if y = num 0 then _ else _) _)
  rw [if_pos hy]
  exact H.out.right _ fun _ _ _ ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
theorem orElse {Q : Type} {R : Q → Type} {J : Port Q R} [_root_.Cost.Data α] {p : Prog Q R (Option α)} (h : _root_.Cost.Ex E δ J v p exact c n) (d : α)
    (hd : ∀ w, Ev E w d exact c' n') : _root_.Cost.Ex E δ J v ((·.getD d) <$> p) exact (.comp (.ite .id .snd c') c) (n + n' + 4) := ⟨by
  refine h.out.bind fun o y g ⟨h1, h2⟩ => ?_
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if y.1 = num 0 then _ else _) _) _)
  cases o with
  | none =>
    obtain ⟨w, j, e, h3, h4⟩ := (hd y.1).out
    rw [if_pos (show y.1 = num 0 from h1), e]; exact .ret ⟨h3, by simp only; omega⟩
  | some a => rw [if_neg (by rw [h1]; exact Val.noConfusion)]; exact .ret ⟨by rw [h1]; rfl, by simp only; omega⟩⟩

theorem ex_op {z : Keygen.Op x.T} (h : Ev E v z (sized b) c n) (no : ¬ z.isOra)
    (hb : b ≤ if z matches .request .. then φ.β + 2 ^ 10 else 2 ^ 21) (ok : OpOk z) :
    _root_.Cost.Ex E δ J v (call z) ((opPort θ φ).reply z) (.comp .ask c) (n + b + J.fee z + 1) :=
  (Ex.call (r := sized b) (h := h) (a := ⟨fun w g => ⟨U.call _ _ ⟨w, rfl, by
    cases z <;> first | exact absurd rfl no | exact ⟨sized_le hb g, ok⟩, by
    rw [g.1]; cases z <;> first | exact absurd rfl no | exact iff_of_false (fun e => Nat.succ_ne_zero _ (Val.num.inj e)) Bool.false_ne_true⟩,
    g.2, le_rfl⟩⟩)).mono (U.reply z) le_rfl
abbrev pubC : Code := .comp .ask (.pair (.num 0) .snd)
theorem ex_pub {z : Ora x.T} {t u : Val} (h : oraCall θ φ z u) : _root_.Cost.Ex E δ J (pair t u) (pub z) exact pubC (oraFee θ φ z - 150) := by
  refine (Ex.call (J := J) (x := Keygen.Op.pub z) (r := fun _ w => w = pair (num 0) u) (h := ⟨_, _, rfl, rfl, le_rfl⟩)
    (s := u.size + 2) (f := J.fee (.pub z)) (a := ⟨?_⟩)).mono (U.reply _) ?_
  · rintro _ rfl
    exact ⟨U.call _ _ ⟨_, rfl, ⟨rfl, h⟩, by simp [Val.fst, Keygen.Op.isOra]⟩, by simp [Val.size]; omega, le_rfl⟩
  · have := U.ora z; rw [← h.1.1] at this; simp only [Nat.size_zero]; omega

abbrev ptTag : Code := .comp .fst (.comp .snd .snd)
abbrev ptRest : Code := .comp .snd (.comp .snd (.comp .snd .snd))
abbrev zeroC (k : ℕ) : Code := ap .shl (.num 1) (.num (8 * k))
abbrev ownC (k : ℕ) (c : Code) (z : ℕ) : Code :=
  .comp (.ite .id .snd (zeroC z)) (.comp .ask (.pair (.num 1) (.pair (.comp .fst .fst) (.pair (.num k) c))))
abbrev atC (k z : ℕ) : Code := .comp (.ite .id .snd (zeroC z)) (.comp .ask (.pair (.num k) (.pair (.comp .snd .fst) ptRest)))
abbrev beyond (c : Code) (k : ℕ) : Code := ap .sub c (.num k)
def routeC (w : ℕ) : Code := .ite (.comp .fst .snd) pubC <| .ite (ap .low (ap .shr (.num 1097753) ptTag) (.num 1))
  (.ite (beyond ptTag 4)
    (.ite (beyond ptTag 15) (.ite (beyond (.comp .fst ptRest) 2) (atC 5 48) (atC 5 32))
      (.ite (beyond ptTag 14) (ownC 3 ptRest (32 * w)) (ownC 2 ptRest 64)))
    (.ite (beyond ptTag 3) (.ite (beyond (.comp .fst (.comp .snd ptRest)) 2) (atC 4 32) pubC)
      (.ite ptTag (ownC 1 ptRest 64) (ownC 0 (.num 0) 32)))) pubC
theorem ev_zero (k : ℕ) (w : Val) (h : k < 2 ^ 9 := by omega) : Ev E w (0 : B k) exact (zeroC k) (8 * k + 40) := by
  have := Nat.size_le.2 (show 8 * k < 2 ^ 12 by omega)
  refine ⟨num (1 * 2 ^ (8 * k)), _, rfl, ?_, ?_⟩
  · change _ = num (pack (List.ofFn (0 : B k)))
    rw [show (0 : B k) = fun _ => 0 from rfl, List.ofFn_const, pack_zeros, Nat.mul_comm k]; rfl
  · change Nat.size 1 + 1 + ((8 * k).size + 1) + 1 + (Nat.size 1 + (8 * k).size + 1 + 8 * k) + 1 ≤ _
    rw [Nat.size_one]; omega
theorem size_route {w : ℕ} (h : w ≤ 15) : (routeC w).size ≤ 600 := by
  have := Nat.size_le.2 (show 8 * (32 * w) < 2 ^ 12 by omega)
  have h2 : Nat.size 1097753 = 21 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 ∧ Nat.size 14 = 4 ∧ Nat.size 15 = 4 ∧
      Nat.size (8 * 32) = 9 ∧ Nat.size (8 * 48) = 9 ∧ Nat.size (8 * 64) = 10 := by decide +kernel
  simp only [routeC, Code.size, h2, Nat.size_zero, Nat.size_one]; omega
theorem width_le (h : x.ρ ∈ Rime.rows) : x.G.width ≤ 15 := by
  have : ∀ ρ ∈ Rime.rows, ρ.n + (sets ρ.n (ρ.t - 1)).length ≤ 15 := by decide +kernel
  exact this _ h
theorem ex_routed {z : Keygen.Op x.T} {y : Val} (e : run E c v = pure (y, m)) (hy : y = code z) (hs : y.size ≤ 2 ^ 14 + 320)
    (no : ¬ z.isOra) (li : ¬ opHeavy z) (ok : OpOk z) (hm : m ≤ 30) :
    _root_.Cost.Ex E δ J v (call z) ((opPort θ φ).reply z) (.comp .ask c) (φ.op - 5000) :=
  (ex_op (b := 2 ^ 14 + 320) ⟨y, m, e, ⟨hy, hs⟩, hm⟩ no (by split_ifs with h; (cases z <;> simp [opHeavy] at h li); norm_num) ok).mono
    (fun _ _ => id) (by have := U.light z no li; omega)
theorem run_beyond {t : Code} {j k : ℕ} (h : run E t v = pure (num a, j)) (ha : a < 32) (hj : j ≤ 11) (hk : k < 32 := by decide) :
    ∃ m ≤ 32, run E (beyond t k) v = pure (num (a - k), m) := by
  have := Nat.size_le.2 (show a < 2 ^ 5 from ha); have := Nat.size_le.2 (show k < 2 ^ 5 from hk)
  exact ⟨j + (k.size + 1) + 1 + (a.size + k.size + 1) + 1, by omega, by simp only [run, h]; rfl⟩
theorem run_mask {t y z : Val} {k : ℕ} (hk : k < 32) : ∃ m ≤ 90, run E (ap .low (ap .shr (.num 1097753) ptTag) (.num 1))
    (pair t (pair y (pair (num k) z))) = pure (num (1097753 / 2 ^ k % 2 ^ 1), m) := by
  have := Nat.size_le.2 (show k < 2 ^ 5 from hk); have h2 : Nat.size 1097753 = 21 := by decide +kernel
  have := Nat.size_le_size (Nat.div_le_self 1097753 (2 ^ k))
  refine ⟨_, ?_, rfl⟩
  change Nat.size 1097753 + 1 + 5 + 1 + (Nat.size 1097753 + k.size + 1) + 1 + (Nat.size 1 + 1) + 1 +
    ((1097753 / 2 ^ k).size + Nat.size 1 + 1) + 1 ≤ 90
  rw [Nat.size_one]; omega
theorem size_party (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (code i).size ≤ 4 := by
  have : ∀ ρ ∈ Rime.rows, ρ.n ≤ 5 := by decide +kernel
  have := Nat.size_le.2 (show i.val < 2 ^ 3 from i.2.trans_le ((this _ h).trans (by norm_num)))
  exact Nat.succ_le_succ this
set_option maxHeartbeats 800000 in
theorem vias_route (row : x.ρ ∈ Rime.rows) (i : Party x.G) (hm : m < 2 ^ 300) :
    Vias E δ (textPort θ φ) J (pair (code i) (num m)) (route i m) (routeC x.G.width) := by
  refine Vias.of (fun _ _ ⟨⟨_, e, _⟩, _⟩ => by cases e) fun z u ⟨⟨_, e, h⟩, hr⟩ => ?_
  cases e
  have hf := U.ora z; have hi := size_party row i; have hw := width_le row; have hm' := Nat.size_le.2 hm
  have hl := U.light .quit Bool.false_ne_true Bool.false_ne_true
  have s2 : Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 := by decide +kernel
  have hp := ex_pub (E := E) (δ := δ) (J := J) (t := pair (code i) (num m)) h
  have hu := h.1.1
  have top : ∀ {t u}, ∃ j ≤ 3, run E (.comp .fst .snd) (pair t u) = pure (u.fst, j) := ⟨_, le_rfl, rfl⟩
  have tag (a : ℕ) {k : ℕ} {t y z} (ha : a < 32 := by decide) (hk : k < 32 := by decide) :
    ∃ m ≤ 32, run E (beyond ptTag k) (pair t (pair y (pair (num a) z))) = pure (num (a - k), m) := run_beyond rfl ha (by decide) hk
  rcases z with z | _ | _ | _
  rotate_left
  iterate 3 exact ⟨_, yes top (by rw [hu]; exact fun e => Nat.succ_ne_zero _ (Val.num.inj e)) hp, by
    simp only [textPort, Routed, Bool.false_eq_true, if_false]; omega⟩
  have nz : ∀ {k}, num (k + 1) ≠ num 0 := fun e => Nat.succ_ne_zero _ (Val.num.inj e)
  have fin {z : Ora x.T} (n : ℕ) (e : Routed z) (h : n + 7 ≤ φ.op) : n + 7 ≤ (textPort θ φ).fee z := by
    simp only [textPort, e, if_true]; omega
  have ft := Bool.false_ne_true
  have cut {a b c d : Val} (h : (pair a (pair b (pair c d))).size ≤ 2 ^ 14) : d.size ≤ 2 ^ 14 - 4 := by
    have : ∀ y : Val, 0 < y.size := fun y => by cases y <;> simp [Val.size]
    have := this a; simp only [Val.size] at h; omega
  have own (k : ℕ) {d : Val} (h : d.size ≤ 2 ^ 14 - 4) (hk : k < 4 := by decide) :
      (pair (num 1) (pair (code i) (pair (num k) d))).size ≤ 2 ^ 14 + 320 ∧ (pair (num k) d).size ≤ 2 ^ 14 := by
    have := Nat.size_le.2 (show k < 2 ^ 2 from hk); simp only [Val.size, Nat.size_one]; omega
  have at' (k : ℕ) {d : Val} (h : d.size ≤ 2 ^ 14 - 4) (hk : k < 8 := by decide) : (pair (num k) (pair (num m) d)).size ≤ 2 ^ 14 + 320 := by
    have := Nat.size_le.2 (show k < 2 ^ 3 from hk); simp only [Val.size]; omega
  have free (e : Routed (Ora.h z : Ora x.T) = false) : 3 + (90 + (oraFee θ φ (.h z) - 150) + 1) + 1 + 7 ≤ (textPort θ φ).fee (.h z) := by
    simp only [textPort, e, Bool.false_eq_true, if_false]; omega
  subst hu
  cases z
  case identity s _ =>
    exact ⟨_, no top rfl (yes (run_mask (k := 0) (by decide)) (nz (k := 0)) (no (tag 0) rfl (no (tag 0) rfl (no (m := 5) ⟨_, le_rfl, rfl⟩ rfl
      (orElse (ex_routed (z := .own i .host) rfl rfl (own 0 (d := num 0) (by decide)).1 ft ft
        (own 0 (d := num 0) (by decide)).2 (by decide +kernel)) _ (ev_zero 32 ·)))))), fin _ rfl (by omega)⟩
  case run s V r _ =>
    exact ⟨_, no top rfl (yes (run_mask (k := 3) (by decide)) (nz (k := 0)) (no (tag 3) rfl (no (tag 3) rfl (yes (m := 5) ⟨_, le_rfl, rfl⟩ nz
      (orElse (ex_routed (z := .own i (.run V r)) rfl rfl (own 1 (cut (hr rfl))).1 ft ft
        (own 1 (cut (hr rfl))).2 (by decide +kernel)) _ (ev_zero 64 ·)))))), fin _ rfl (by omega)⟩
  case mac s gid j y _ =>
    exact ⟨_, no top rfl (yes (run_mask (k := 14) (by decide)) (nz (k := 0)) (yes (tag 14) nz (no (tag 14) rfl (no (tag 14) rfl
      (orElse (ex_routed (z := .own i (.mac gid j y)) rfl rfl (own 2 (cut (hr rfl))).1 ft ft
        (own 2 (cut (hr rfl))).2 (by decide +kernel)) _ (ev_zero 64 ·)))))), fin _ rfl (by omega)⟩
  case box s y _ =>
    exact ⟨_, no top rfl (yes (run_mask (k := 15) (by decide)) (nz (k := 0)) (yes (tag 15) nz (no (tag 15) rfl (yes (tag 15) nz
      (orElse (ex_routed (z := .own i (.box y)) rfl rfl (own 3 (cut (hr rfl))).1 ft ft
        (own 3 (cut (hr rfl))).2 (by decide +kernel)) _ (ev_zero (32 * x.G.width) ·)))))), fin _ rfl (by omega)⟩
  case dealDraw s y _ =>
    have go (k) (e : (code y).fst = num k) (hk : k < 32 := by decide) : ∃ j ≤ 32, run E (beyond (.comp .fst ptRest) 2)
      (pair (pair (code i) (num m)) (code (back θ (.h (.dealDraw s y))))) = pure (num (k - 2), j) := run_beyond (j := 9) (e ▸ rfl) hk (by decide)
    rcases y with _ | _ | C | V
    · exact ⟨_, no top rfl (yes (run_mask (k := 20) (by decide)) (nz (k := 0)) (yes (tag 20) nz (yes (tag 20) nz (no (go 0 rfl) rfl
      (orElse (ex_routed (z := .deal m _) rfl rfl (at' 5 (cut (hr rfl))) ft ft hm (by decide +kernel)) _ (ev_zero 32 ·)))))), fin _ rfl (by omega)⟩
    · exact ⟨_, no top rfl (yes (run_mask (k := 20) (by decide)) (nz (k := 0)) (yes (tag 20) nz (yes (tag 20) nz (no (go 1 rfl) rfl
      (orElse (ex_routed (z := .deal m _) rfl rfl (at' 5 (cut (hr rfl))) ft ft hm (by decide +kernel)) _ (ev_zero 32 ·)))))), fin _ rfl (by omega)⟩
    · exact ⟨_, no top rfl (yes (run_mask (k := 20) (by decide)) (nz (k := 0)) (yes (tag 20) nz (yes (tag 20) nz (no (go 2 rfl) rfl
      (orElse (ex_routed (z := .deal m _) rfl rfl (at' 5 (cut (hr rfl))) ft ft hm (by decide +kernel)) _ (ev_zero 32 ·)))))), fin _ rfl (by omega)⟩
    · exact ⟨_, no top rfl (yes (run_mask (k := 20) (by decide)) (nz (k := 0)) (yes (tag 20) nz (yes (tag 20) nz (yes (go 3 rfl) nz
      (orElse (ex_routed (z := .deal m _) rfl rfl (at' 5 (cut (hr rfl))) ft ft hm (by decide +kernel)) _ (ev_zero 48 ·)))))), fin _ rfl (by omega)⟩
  case draw s V y _ =>
    have go (k) (e : (code y).fst = num k) (hk : k < 32 := by decide) : ∃ j ≤ 32, run E (beyond (.comp .fst (.comp .snd ptRest)) 2)
      (pair (pair (code i) (num m)) (code (back θ (.h (.draw s V y))))) = pure (num (k - 2), j) := run_beyond (j := 11) (e ▸ rfl) hk (by decide)
    have hy : (code y).size ≤ 2 ^ 14 := (le_pair (x := code V) ((cut (hr rfl)).trans (Nat.sub_le ..))).2
    rcases y with _ | _ | _ | _ | ⟨j, ek⟩
    · exact ⟨_, no top rfl (yes (run_mask (k := 4) (by decide)) (nz (k := 0)) (no (tag 4) rfl (yes (tag 4) nz (no (go 0 rfl) rfl hp)))), by
        simp only [textPort, Routed, if_true]; omega⟩
    · exact ⟨_, no top rfl (yes (run_mask (k := 4) (by decide)) (nz (k := 0)) (no (tag 4) rfl (yes (tag 4) nz (no (go 1 rfl) rfl hp)))), by
        simp only [textPort, Routed, if_true]; omega⟩
    · exact ⟨_, no top rfl (yes (run_mask (k := 4) (by decide)) (nz (k := 0)) (no (tag 4) rfl (yes (tag 4) nz (no (go 2 rfl) rfl hp)))), by
        simp only [textPort, Routed, if_true]; omega⟩
    · exact ⟨_, no top rfl (yes (run_mask (k := 4) (by decide)) (nz (k := 0)) (no (tag 4) rfl (yes (tag 4) nz (yes (go 3 rfl) nz
      (orElse (ex_routed (z := .draw m V _) rfl rfl (at' 4 (cut (hr rfl))) ft ft ⟨hm, hy⟩ (by decide +kernel)) _ (ev_zero 32 ·)))))),
      fin _ rfl (by omega)⟩
    · exact ⟨_, no top rfl (yes (run_mask (k := 4) (by decide)) (nz (k := 0)) (no (tag 4) rfl (yes (tag 4) nz (yes (go 4 rfl) nz
      (orElse (ex_routed (z := .draw m V _) rfl rfl (at' 4 (cut (hr rfl))) ft ft ⟨hm, hy⟩ (by decide +kernel)) _ (ev_zero 32 ·)))))),
      fin _ rfl (by omega)⟩
  case description => exact ⟨_, no top rfl (no (run_mask (k := 1) (by decide)) rfl hp), free rfl⟩
  case other => exact ⟨_, no top rfl (no (run_mask (k := 2) (by decide)) rfl hp), free rfl⟩
  case entry => exact ⟨_, no top rfl (no (run_mask (k := 5) (by decide)) rfl hp), free rfl⟩
  case round => exact ⟨_, no top rfl (no (run_mask (k := 6) (by decide)) rfl hp), free rfl⟩
  case view => exact ⟨_, no top rfl (no (run_mask (k := 7) (by decide)) rfl hp), free rfl⟩
  case pair => exact ⟨_, no top rfl (no (run_mask (k := 8) (by decide)) rfl hp), free rfl⟩
  case pad => exact ⟨_, no top rfl (no (run_mask (k := 9) (by decide)) rfl hp), free rfl⟩
  case tag => exact ⟨_, no top rfl (no (run_mask (k := 10) (by decide)) rfl hp), free rfl⟩
  case give => exact ⟨_, no top rfl (no (run_mask (k := 11) (by decide)) rfl hp), free rfl⟩
  case group => exact ⟨_, no top rfl (no (run_mask (k := 12) (by decide)) rfl hp), free rfl⟩
  case publicValues => exact ⟨_, no top rfl (no (run_mask (k := 13) (by decide)) rfl hp), free rfl⟩
  case certify => exact ⟨_, no top rfl (no (run_mask (k := 16) (by decide)) rfl hp), free rfl⟩
  case id => exact ⟨_, no top rfl (no (run_mask (k := 17) (by decide)) rfl hp), free rfl⟩
  case piece => exact ⟨_, no top rfl (no (run_mask (k := 18) (by decide)) rfl hp), free rfl⟩
  case pieceKey => exact ⟨_, no top rfl (no (run_mask (k := 19) (by decide)) rfl hp), free rfl⟩
  case rootKey => exact ⟨_, no top rfl (no (run_mask (k := 21) (by decide)) rfl hp), free rfl⟩
  case coin => exact ⟨_, no top rfl (no (run_mask (k := 22) (by decide)) rfl hp), free rfl⟩
  case dealDigest => exact ⟨_, no top rfl (no (run_mask (k := 23) (by decide)) rfl hp), free rfl⟩
  case rho => exact ⟨_, no top rfl (no (run_mask (k := 24) (by decide)) rfl hp), free rfl⟩
  case pairKey => exact ⟨_, no top rfl (no (run_mask (k := 25) (by decide)) rfl hp), free rfl⟩
  case image => exact ⟨_, no top rfl (no (run_mask (k := 26) (by decide)) rfl hp), free rfl⟩
end Rime.Counted.Upper
