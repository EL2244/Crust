import MoulinMajority.Counted.Proof.Programs.GameBare
import MoulinMajority.Counted.Proof.Programs.PlanMore
import MoulinMajority.Counted.Proof.Programs.SeatAskCall
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinMajority.Counted.Programs.Game MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
variable {G : Setup} {α : Type} (k : Kit G)

def shows : SecretCall G → Bool | .disclose .. => true | _ => false
theorem sec_size [Fair G] {β w} {x : SecretCall G} (φ : Fees) (h : secCall β x w) :
    w.size ≤ 2 ^ 29 + 2 ^ 16 + 16 * β + if shows x then 2 ^ 39 else 0 := by
  have key {x : SecretCall G} {s f : ℕ} [a : AsksAt (secPort β φ) x (secCall β x) s f] (h : secCall β x w) : w.size ≤ s := (a.out w h).2.1
  cases x <;> (have := key h; simp only [big, shows, if_true, Bool.false_eq_true, if_false] at this ⊢; omega)
abbrev underCore (β : ℕ) (φ : Fees) (o : ℕ) : Port (SecretCall G ⊕ Ora) (Two SecretCall.Reply Ora.Ans) := asking (secPort β φ) (oraPort β o)
abbrev ownAsk : Code := .comp .ask (.pair (.num 1) .snd)
abbrev secAsk : Code := .comp .ask (.pair (.num 0) (.comp .snd (.comp .snd .fst)))
variable {k} {E : Library} {β π : ℕ} {δ : ℝ≥0∞} {φ : Fees} {o : ℕ}
theorem own_vias [L : Lends E G k β π] (t : Val) : Vias E δ (oraPort β (o + 2 ^ 30 + 2 ^ 4 * π)) (underCore (G := G) β φ o) t
    (fun y => .ask (.inr y) .ret) ownAsk := Vias.of (fun _ _ g => by cases g.1) fun y w g =>
  ⟨_, Safe.asked (J := underCore β φ o) (x := .inr y) (s := big β + 3) (f := o) (n := 4) (c := .pair (.num 1) .snd) (r := same (pair (num 1) w)) (y := ())
    ⟨_, _, rfl, rfl, le_rfl⟩ fun _ q => (show _ = _ from q) ▸ ⟨⟨w, rfl, g⟩, by have := g.2; rw [Sum.inl.inj g.1]; simp only [Val.size, sizes]; omega, le_rfl⟩,
    by have := L.large; change _ ≤ o + 2 ^ 30 + 2 ^ 4 * π; rw [big]; omega⟩
theorem sec_asked [Fair G] {x : SecretCall G} {v t j} (h : secCall β x v) (e : v.fst = num 0 ↔ Linking.Sec.isOra x) :
    _root_.Cost.Ex E δ (underCore β φ o) (pair (pair j (pair (num 1) v)) t) (call (.inl x)) (secReply x) secAsk
                  (2 ^ 29 + 2 ^ 17 + 16 * β + (if shows x then 2 ^ 39 else 0) + secFee φ x) :=
  exLe (Safe.asked (J := underCore β φ o) (x := .inl x) (n := 7) (c := .pair (.num 0) (.comp .snd (.comp .snd .fst))) (f := secFee φ x)
    (s := 1 + (2 ^ 29 + 2 ^ 16 + 16 * β + if shows x then 2 ^ 39 else 0) + 1) (r := same (pair (num 0) v)) (y := ()) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ q =>
    (show _ = _ from q) ▸ ⟨⟨v, rfl, v, rfl, h, e⟩, (Nat.add_le_add_right (Nat.add_le_add_left (sec_size φ h) 1) 1 :), le_rfl⟩) (by omega)
theorem exTag {Q : Type} {R : Q → Type} {J : Port Q R} {j y t} {i : Bool} {p : Prog Q R α} {r c c' n}
    (h : _root_.Cost.Ex E δ J (pair (pair j (pair (code i) y)) t) p r (if i then c else c') n) :
    _root_.Cost.Ex E δ J (pair (pair j (pair (code i) y)) t) p r (.ite (.comp .fst (.comp .snd .fst)) c c') (n + 6) :=
  ⟨Sim.test (P := i = true) (b := 2) (n := 5) ⟨_, _, rfl, ⟨code_bool i, Small.out (α := Bool) i⟩, le_rfl⟩
    (fun m e g => (if_pos g ▸ h).out.mono fun _ _ _ q => ⟨q.1, by have := q.2; simp only; omega⟩)
    fun m e g => (if_neg g ▸ h).out.mono fun _ _ _ q => ⟨q.1, by have := q.2; simp only; omega⟩⟩
variable (k)
def coreSolver (g : Code) : Reduction where
  first := .pair .id (.num 0)
  ans := .ite (.comp .fst (.comp .snd .fst)) secAsk (.comp ownAsk (.comp .snd (.comp .snd .fst)))
  host := .ite (.comp .fst (.comp .snd .fst)) (.pair secAsk .snd)
    (.comp (viaCode (bare_made k).code .id ownAsk) (.pair (.comp .snd (.comp .snd .fst)) .snd))
  last := .comp (viaCode g .id ownAsk) (.pair .fst (.comp .snd .snd))
theorem size_core (g : Code) : (coreSolver k g).size ≤ 2 ^ 31 + 2 ^ 10 + g.size := by
  have := (bare_made k).choose_spec.2
  simp only [coreSolver, Reduction.size, Code.size, Made.code, sizes] at *; omega
theorem core_cert (g : Code) (E β π) [L : Lends E G k β π] (δ φ o N u) (hN : N < 2 ^ 290) (last : α → State G → X Bool) (r : _root_.Cost.Rep α) (A B : ℕ)
    (h : ∀ n x y wx wy, n ≤ 2 ^ 292 → r x wx → state β n y wy →
      _root_.Cost.Ex E δ (oraPort β (o + 2 ^ 30 + 2 ^ 4 * π)) (pair wx wy) (last x y) (sized 2) g (A + n * B))
    (P : Fees) (start out : ℕ) (e₀ : bareSteps + bareBoxes * π + 2 ^ 41 + 2 ^ 10 + 2 ^ 15 * π + 2 ^ 11 * o + 4 * B ≤ P.move)
    (e₁ : 2 ^ 40 + 2 ^ 5 * π + φ.show ≤ P.show) (e₂ : 2 ^ 30 + 2 ^ 5 * π + φ.sec ≤ P.sec) (e₃ : 2 ^ 30 + 2 ^ 5 * π + φ.ora ≤ P.ora)
    (e₃' : 2 ^ 30 + 2 ^ 5 * π + o ≤ P.ora) (e₄ : 16 ≤ start) (e₅ : A + 2 ^ 10 + u ≤ out) :
    CertTo' E δ (coreSolver k g) Beneath.isOra N (core last) (beneathPort β P false) (underCore β φ o)
      (fun j κ z w => ∃ n ≤ 4 * j, wholly β false n z w ∧ n * B ≤ κ) hostKeys r hostKeys (sized 2) start (fun _ => out) fun _ => u where
  first i w hw := .ret ⟨hw, 0, ⟨0, le_rfl, init_held β false, by simp⟩, by simp only [sizes]; omega⟩
  ans j _ x v s t κ ho := by
    have := L.large
    rintro ⟨_, ⟨⟩, hc, e⟩ -
    rcases x with x | x
    · obtain ⟨y, hy, rfl⟩ := hc
      rcases x with (_ | _ | _ | _ | z | _ | _ | _) | _ | _ <;> try cases ho
      have g : run E (.comp .snd (.comp .snd .fst)) (pair (pair y.fst (pair (num 0) y)) t) = pure (pair (num 0) (code z), 5) := by
        cases y with
        | num => exact absurd hy.1.2.1 (by cases z <;> exact Val.noConfusion)
        | pair a b => obtain rfl : a = _ := hy.1.1; obtain rfl : b = _ := hy.1.2.1; rfl
      have := exTag (i := false) (c := secAsk) ((⟨((own_vias (φ := φ) (o := o) (δ := 0) (num 0)).call z (code z) ⟨rfl, hy.1.2.1 ▸ hy.1.2.2⟩).mono
        fun _ _ _ q => ⟨q.1, (Nat.le_add_right _ 7).trans q.2⟩⟩ : _root_.Cost.Ex E 0 _ (pair (num 0) (code z)) _ _ ownAsk _).after g)
      exact this.out.left (·, s) fun _ _ _ q => ⟨q.1, rfl, q.2.trans (by change o + _ + _ + _ + _ + _ ≤ P.ora; omega)⟩
    · obtain ⟨y, hy, rfl⟩ := hc
      cases x <;> try cases ho
      exact (exTag (i := true) (sec_asked hy e)).out.left (·, s) fun _ _ _ q => ⟨q.1, rfl, q.2.trans (by
        simp only [secFee, shows, Bool.false_eq_true, if_false]; change _ ≤ P.sec; omega)⟩
  host j hj x v s t κ ho := by
    have := L.large
    rintro ⟨_, ⟨⟩, hc, e⟩ ⟨n, hn, hs, hκ⟩
    rcases x with x | x
    · obtain ⟨y, hy, rfl⟩ := hc
      have g : run E (.pair (.comp .snd (.comp .snd .fst)) .snd) (pair (pair y.fst (pair (num 0) y)) t) = pure (pair y t, 7) := rfl
      have := exTag (i := false) (c := .pair secAsk .snd) ((Ex.via (ct := .id) (H := ⟨_, 1, rfl, le_rfl, own_vias (φ := φ) (o := o) (pair y t)⟩)
        (h := (bare_made k).spec E β π δ _ n x s y t (by omega) hy ho hs)).after g)
      refine this.out.mono fun a z c q => ⟨q.1.1, _, ⟨_, ?_, q.1.2, le_rfl⟩, ?_⟩
      · split_ifs <;> omega
      · have := q.2
        have fee : (beneathPort β P false).fee (.inl x) = if bareLook x then P.ora else P.move := by
          rcases x with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ <;> first | rfl | exact absurd rfl ho
        rw [fee]; split_ifs at this ⊢ <;> [skip; rw [Nat.add_mul]] <;> omega
    · obtain ⟨y, hy, rfl⟩ := hc
      have g : _root_.Cost.Ex E δ (underCore β φ o) (pair (pair y.fst (pair (num 1) y)) t) ((·, s) <$> call (.inl x)) (fun a w => secReply x a.1 w.fst ∧ a.2 = s ∧ w.snd = t)
          (.pair secAsk .snd) _ := ⟨(sec_asked hy e).out.map _ _ fun _ _ _ q => ⟨⟨q.1, rfl, rfl⟩, Nat.add_le_add_right q.2 2 |>.trans' (by simp only; omega)⟩⟩
      refine (exTag (i := true) g).out.mono fun a z c q => ⟨q.1.1, κ, ⟨n, by omega, q.1.2.1 ▸ q.1.2.2 ▸ hs, hκ⟩, ?_⟩
      have := q.2
      change _ ≤ secFee P x + κ
      cases x <;> simp only [secFee, shows, if_true, Bool.false_eq_true, if_false] at this ⊢ <;> omega
  last j hj a w s t κ ha := by
    rintro ⟨n, hn, hs, hκ⟩
    have g : run E (.pair .fst (.comp .snd .snd)) (pair w t) = pure (pair w t.snd, 5) := rfl
    exact ((Ex.via (ct := .id) (H := ⟨_, 1, rfl, le_rfl, own_vias (φ := φ) (o := o) (pair w t.snd)⟩) (h := h n a s.2 w t.snd (by omega) ha hs.2)).after g).out.mono
      fun _ _ _ q => ⟨q.1, by have := q.2; omega⟩
def corePrices : Prices4 :=
  ⟨⟨bareSteps + 2 ^ 41 + 2 ^ 10, bareBoxes + 2 ^ 15, 2 ^ 11, 0, 0, 0⟩, ⟨2 ^ 40, 2 ^ 6, 0, 1, 0, 0⟩, ⟨2 ^ 30, 2 ^ 6, 0, 0, 1, 0⟩, ⟨2 ^ 30, 2 ^ 6, 1, 0, 0, 1⟩⟩
theorem core_with (g : Code) : ∃ M : Reduction, M.size ≤ 2 ^ 31 + 2 ^ 10 + g.size ∧ ∀ E β π [Lends E G k β π] δ φ N u, N < 2 ^ 290 →
    ∀ (α : Type) (last : α → State G → X Bool) (r : _root_.Cost.Rep α) (A B : ℕ), (∀ n x y wx wy, n ≤ 2 ^ 292 → r x wx → state β n y wy →
      _root_.Cost.Ex E δ (oraPort β (φ.move + 2 ^ 30 + 2 ^ 4 * π)) (pair wx wy) (last x y) (sized 2) g (A + n * B)) →
    ∃ S, CertTo' E δ M Beneath.isOra N (core last)
      (beneathPort β { corePrices.at π φ with move := (corePrices.at π φ).move + 4 * B } false)
      (asking (secPort β φ) (oraPort β φ.move)) S hostKeys r hostKeys (sized 2) 16 (fun _ => A + 2 ^ 10 + u) fun _ => u :=
  ⟨_, size_core k g, fun E β π _ δ φ N u hN α last r A B h => by
    have e : ∀ a b : ℕ, a + b * π + 2 ^ 41 + 2 ^ 10 + 2 ^ 15 * π + 2 ^ 11 * φ.move + 4 * B ≤
        (⟨a + 2 ^ 41 + 2 ^ 10, b + 2 ^ 15, 2 ^ 11, 0, 0, 0⟩ : Price).at π φ + 4 * B := fun a b => by simp only [Price.at, Nat.add_mul]; omega
    have g₁ : 2 ^ 40 + 2 ^ 5 * π + φ.show ≤ (⟨2 ^ 40, 2 ^ 6, 0, 1, 0, 0⟩ : Price).at π φ := by simp only [Price.at]; omega
    have g₂ : 2 ^ 30 + 2 ^ 5 * π + φ.sec ≤ (⟨2 ^ 30, 2 ^ 6, 0, 0, 1, 0⟩ : Price).at π φ := by simp only [Price.at]; omega
    have g₃ : 2 ^ 30 + 2 ^ 5 * π + φ.ora ≤ (⟨2 ^ 30, 2 ^ 6, 1, 0, 0, 1⟩ : Price).at π φ ∧
      2 ^ 30 + 2 ^ 5 * π + φ.move ≤ (⟨2 ^ 30, 2 ^ 6, 1, 0, 0, 1⟩ : Price).at π φ := by simp only [Price.at]; omega
    exact ⟨_, core_cert k g E β π δ φ φ.move N u hN last r A B h _ _ _ (e _ _) g₁ g₂ g₃.1 g₃.2 le_rfl le_rfl⟩⟩
theorem core_any (last : α → State G → X Bool) (r : ℕ → _root_.Cost.Rep α) (s : ℕ) (a b : Price)
    (h : Made s fun c => ∀ E β π [Lends E G k β π] δ f n (x : α) (y : State G) wx wy, n < 2 ^ 299 → r β x wx → state β n y wy →
      _root_.Cost.Ex E δ (oraPort β f) (pair wx wy) (last x y) (sized 2) c (a.a + a.b * π + a.move * f + n * (b.a + b.b * π + b.move * f))) :
    CoreCut k last r (2 ^ 31 + 2 ^ 10 + s)
      ⟨⟨bareSteps + 2 ^ 41 + 2 ^ 10 + 4 * b.a + 2 ^ 32 * b.move, bareBoxes + 2 ^ 15 + 4 * b.b + 2 ^ 6 * b.move, 2 ^ 11 + 4 * b.move, 0, 0, 0⟩,
        ⟨2 ^ 40, 2 ^ 6, 0, 1, 0, 0⟩, ⟨2 ^ 30, 2 ^ 6, 0, 0, 1, 0⟩, ⟨2 ^ 30, 2 ^ 6, 1, 0, 0, 1⟩⟩
      ⟨2 ^ 10 + a.a + 2 ^ 30 * a.move, a.b + 2 ^ 4 * a.move, a.move, 0, 0, 0⟩ :=
  ⟨_, (size_core k h.code).trans (Nat.add_le_add_left Sized.out _), fun E β π _ δ _ φ N u hN => ⟨_, core_cert k _ E β π δ φ φ.move N u hN last (r β) _ _
    (fun n x y wx wy e => h.spec E β π δ _ n x y wx wy (by omega)) _ _ _ (le_of_eq (by simp only [Prices4.at, Price.at]; ring))
    (by simp only [Prices4.at, Price.at]; omega) (by simp only [Prices4.at, Price.at]; omega) (by simp only [Prices4.at, Price.at]; omega)
    (by simp only [Prices4.at, Price.at]; omega) (by simp only [Price.at]; omega) (le_of_eq (by simp only [Price.at]; ring))⟩⟩
end MoulinMajority.Counted.Programs
