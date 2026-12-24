import MoulinHelped.Adaptive.Counted.Proof.TopClose
import MoulinHelped.Counted.Proof.KeyOnly.End
import MoulinHelped.Counted.Proof.Programs.BoxOne
import MoulinHelped.Adaptive.Counted.Proof.LowerLend
/-! # The chain below a simulator: one key, key generation without the key, and the attempts -/
noncomputable section
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Join
open Classical Function Common Cost Cost.Val Cost.Circuit Moulin.Proof MoulinHelped.Counted.Programs
open MoulinMajority.Reduction (keyFree oneKey)
open Cost.Data (code)
open MoulinMajority.IdealSigner (Call)
open Moulin.Proof.Box (Ora)
open MoulinHelped.Counted.Forgery (Piece oraWay pieceAt pieceOf setAt Since Tab cells hashTo upForm)
open MoulinHelped.Counted.Forgery.Close (seen upView upHeld up_holds up_later)
open MoulinHelped.Counted.Forgery.Lattice (prices)
open MoulinHelped.Counted.Programs.Box (onePrices oneLast innerPrices)
open scoped ENNReal
variable {Q α J I' Q' α' I'' Q'' α'' γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

section
variable (C : Box.Caps) (κ N : ℕ)
/-- The layers for key generation and for the attempts, each with its first step given. -/
@[reducible] def coreAt (first : J → Prog (MoulinMajority.Reduction.Ask ⊕ Ora) (Two MoulinMajority.Reduction.Ask.Reply Ora.Ans) (Unit × (keyFree C).σ)) :
    Layer Unit Call.Reply Box.Output J MoulinMajority.Reduction.Ask.Reply Chain.Claim := { keyFree C with first := first }
@[reducible] def endAt (out : Chain.Claim → Chain.State → γ)
    (first : I' → Prog (Bytes ⊕ Empty) (Two (fun _ => Out) Nothing) (J × Chain.State)) : Layer J MoulinMajority.Reduction.Ask.Reply Chain.Claim I' (fun _ : Bytes => Out) γ :=
  { KeyOnly.solver C out with first := first }
abbrev coreL (first) := limited' (Programs.split (coreAt (J := J) C first) Piece.law oraWay) Call.isOra N noBox
/-- The simulator T and the three layers below it, each of which serves at most N moves. -/
abbrev chain (T : Layer Unit R α Unit Call.Reply Box.Output) (first) (out : Chain.Claim → Chain.State → γ) (first') :=
  ((T.comp (limited' (oneKey C κ) Call.isOra N noBox)).comp (coreL (J := J) C N first)).comp
    (limited' (endAt (I' := I') C out first') MoulinMajority.Reduction.Ask.isOra N noAsk)
end
/-- The places of the private oracles, and what is read there. -/
abbrev spots {Z : Type} (e : Z → ℕ × Val) : ((Z ⊕ Empty) ⊕ Piece) ⊕ Empty → ℕ × Val := Sum.elim (Sum.elim (Sum.elim e Empty.elim) pieceAt) Empty.elim
abbrev values {Z : Type} {V : Z → Type} (n : (z : Z) → Val → V z) :=
  joint (V' := Nothing) (joint (joint (V' := Nothing) n fun e => e.elim) pieceOf) fun e => e.elim

/-! ## Fees from the bottom up, where h pays a call of H and r a call of a private oracle -/
section
variable (π h r : ℕ)
def askFees : Fees := (prices.at π ⟨0, 0, 0, h⟩).up
def coreFees : Fees := ⟨(askFees π h).move + 2 ^ 29 + 8 * π, 0, 0, (askFees π h).ora + 2 ^ 29 + 8 * π + r⟩
def innerFees : Fees := (innerPrices.at π (coreFees π h r)).up
def boxFees : Fees := (onePrices.at π (innerFees π h r)).up
end

variable {E : Library} {δ : ℝ≥0∞} {M M' : Reduction} {o : Q → Bool} {U : Port Q R} {L : Layer Unit R α I' R' α'} {rα : Rep α} {rI' : Rep I'}
  {rα' : Rep α'} {f start out next l : ℕ} {p q : List Bool}
/-- A chain whose state holds rho and A at the path p, and at q the table of the programmed points of H, with at most l cells. -/
structure Ready (E : Library) (δ : ℝ≥0∞) (M : Reduction) (o : Q → Bool) (U : Port Q R) (L : Layer Unit R α I' R' α')
    (J : Port (Q' ⊕ L.Z) (Two R' L.V)) (S : ℕ → Rep L.σ) (rα : Rep α) (rI' : Rep I') (rα' : Rep α') (f start out next : ℕ)
    (key : L.σ → Shared.Gauss.Key × Mat) (set : L.σ → Chain.Cover) (l : ℕ) (p q : List Bool) : Prop where
  cert : Top E δ M o U L J S rα rI' rα' f start out next
  reads : ∀ j s t, S j s t → t.get p = code (key s) ∧ ∃ i ≤ l, setAt i (set s) (t.get q)
  later : ∀ a, ∃ S', Top E δ M o U L J S' rα never rα' f start out next ∧ ∀ j s t, S' j s t ↔ S j s t ∧ Since (2 ^ 13) a (t.get q)
theorem Ready.below {L' : Layer I' R' α' I'' R'' α''} {W : Port Q' R'} {W' : Port Q'' R''} {o' e n e' n' m S S' rI'' rα'' start' out' next' key set}
    (C : Ready E δ M o U L (ontoPort E W 64 e n) S rα rI' rα' f start out next key set l p q)
    (C' : Cert' E δ M' o' L' W (ontoPort E W' m e' n') S' rI' rα' rI'' rα'' start' (fun _ => out') fun _ => next') (tag : Programs.Tagged W o') (ho : out' ≤ next) :
    Ready E δ (Programs.below M M') o U (L.comp L') (ontoPort E W' m (Sum.elim e e') (joint n n')) (twice' S S') rα rI'' rα'' (f + 21)
      (start + start' + 12) (out + 12) next' (fun s => key s.1) (fun s => set s.1) l (false :: p) (false :: q) where
  cert := C.cert.below C' tag ho
  reads _ _ _ := fun ⟨_, _, _, h, _⟩ => C.reads _ _ _ h
  later a := let ⟨_, c, h⟩ := C.later a
    ⟨_, c.below (C'.void never) tag ho, fun _ _ _ => ⟨fun ⟨i, j, e, u, v⟩ => ⟨⟨i, j, e, ((h _ _ _).1 u).1, v⟩, ((h _ _ _).1 u).2⟩,
      fun ⟨⟨i, j, e, u, v⟩, w⟩ => ⟨i, j, e, (h _ _ _).2 ⟨u, w⟩, v⟩⟩⟩

/-- The code of the chain. -/
def chained (N : ℕ) (M₀ M₅ M₆ M₇ : Reduction) (c : Code) : Reduction :=
  Programs.below (Programs.below (Programs.below M₀ (M₅.limited' N no_box.code)) ((Programs.pieces M₆ .id c).limited' N no_box.code)) (M₇.limited' N no_ask.code)
theorem size_chained {N : ℕ} (hN : N < 2 ^ 290) (M₀ M₅ M₆ M₇ : Reduction) {c : Code} (hc : c.size ≤ 2 ^ 14) :
    (chained N M₀ M₅ M₆ M₇ c).size ≤ M₀.size + 3 * (M₅.size + M₆.size + M₇.size) + 2 ^ 23 := by
  have a₅ := size_cap (M := M₅) hN ((Sized.out (c := no_box.code)).trans (by norm_num))
  have a₆ := size_cap (M := Programs.pieces M₆ .id c) hN ((Sized.out (c := no_box.code)).trans (by norm_num))
  have a₇ := size_cap (M := M₇) hN ((Sized.out (c := no_ask.code)).trans (by norm_num))
  have b₆ := size_cut (M := M₆) (c := .id) (by decide) hc
  have step {X Y : Reduction} {n : ℕ} (h : X.size ≤ n) : (Programs.below X Y).size ≤ n + 3 * Y.size + 100 := (size_below ..).trans (by omega)
  exact (step (step (step le_rfl))).trans (by omega)
theorem ready {C κ N β π h r a₆ a₇ u st} {T : Layer Unit R α Unit Call.Reply Box.Output} {e₀ n₀ first} {out' : Chain.Claim → Chain.State → γ} {first'}
    {M₀ M₅ M₆ M₇ c} {rJ : Rep J} {rγ : Rep γ} (hN : N < 2 ^ 290) (hπ : β ≤ π)
    (h₀ : ∀ u, ∃ S, Top E δ M₀ o U T (ontoPort E (boxPort β (boxFees π h r)) 64 e₀ n₀) S rα any (output β) f st (out + u) u)
    (h₅ : ∀ φ u, ∃ S, CertTo' E δ M₅ Call.isOra N (oneKey C κ) (boxPort β (onePrices.at π φ)) (atop E (boxPort β φ)) S any (output β) any (output β)
      (oneLast.at π φ) (fun _ => oneLast.at π φ + u) fun _ => u)
    (h₆ : ∀ u, let φ := coreFees π h r; ∃ S, CertTo' E δ M₆ Call.isOra N (coreAt C first) (boxPort β (innerPrices.at π φ))
      (asking (askPort β φ) (oraPort β φ.ora)) S any (output β) rJ (claimed β) a₆ (fun _ => a₆ + u) (fun _ => u) ∧
      ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1))
    (h₇ : ∃ S,
      let K (S) (i : Rep J) (i' : Rep I') := CertTo' E δ M₇ MoulinMajority.Reduction.Ask.isOra N (endAt C out' first') (askPort β (prices.at π ⟨0, 0, 0, h⟩))
        (atop E (hashTo (big β) h)) S i (claimed β) i' rγ (2 ^ 26) (fun _ => a₇ + u) fun _ => u
      K S rJ rI' ∧ (∀ j c x t, S j c x t → setAt (16 * j) x.set (cells t)) ∧ ∀ a, K (fun j c x t => S j c x t ∧ Since (2 ^ 13) a (cells t)) never never)
    (hr : ∀ f, r ≤ f → Routes E (oraPort β f) oraWay pieceAt pieceOf c) : ∃ S,
    Ready E δ (chained N M₀ M₅ M₆ M₇ c) o U (chain C κ N T first out' first') (ontoPort E (hashTo (big β) h) 64 (spots e₀) (values n₀)) S rα rI' rγ
      (f + 63) (st + a₆ + 2 ^ 27) (out + a₆ + a₇ + u + 2 ^ 21) u (fun s => (rhoOf s.1.2.2.2.1, s.1.2.2.1)) (·.2.2.set) (16 * N)
      [false, true, true, false] [true, true, false, true] := by
  obtain ⟨S₇, K, d₇, K₂⟩ := h₇
  obtain ⟨S₆, B₆, d₆⟩ := h₆ (a₇ + u + 6)
  obtain ⟨S₅, B₅⟩ := h₅ (innerFees π h r) (a₆ + (a₇ + u + 6) + 14)
  obtain ⟨S₀, B₀⟩ := h₀ (a₆ + a₇ + u + 2 ^ 20 + 26)
  rw [show oneLast.at π (innerFees π h r) = 2 ^ 20 by simp only [Price.at, Nat.zero_mul, Nat.add_zero]] at B₅
  have f₆ (x) : (askPort β (askFees π h)).fee x + 2 ^ 29 + 2 ^ 3 * β ≤ (askPort β (coreFees π h r)).fee x := by
    simp only [askPort, port, coreFees]; split_ifs <;> omega
  have r₆ := hr (coreFees π h r).ora (Nat.le_add_left ..)
  have g₅ : ∀ x, _ ≤ (boxPort β (boxFees π h r)).fee x := box_up β (onePrices.at π (innerFees π h r))
  have g₆ : ∀ x, _ ≤ (boxPort β (innerFees π h r)).fee x := box_up β (innerPrices.at π (coreFees π h r))
  have g₇ : ∀ x, _ ≤ (askPort β (askFees π h)).fee x := ask_up β (prices.at π ⟨0, 0, 0, h⟩)
  obtain ⟨ψ₅, ψ₆, φ₆, ψ₇, χ₅, χ₆, χ₇, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ : ∃ a b c d e f g, boxFees π h r = a ∧ innerFees π h r = b ∧ coreFees π h r = c ∧
      askFees π h = d ∧ onePrices.at π b = e ∧ innerPrices.at π c = f ∧ prices.at π ⟨0, 0, 0, h⟩ = g := ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇] at B₀ B₅ B₆ K K₂ f₆ r₆ g₅ g₆ g₇
  have B₅' := Programs.counted (U := boxPort β ψ₅) (d := noBox) (fee := (boxPort β χ₅).fee) B₅ hN (no_box.spec E β _)
    fun x => le_trans (by omega) (g₅ x)
  have B₆ := Programs.CertTo.split (L := coreAt C first) (route := oraWay) (ν := Piece.law) (U := askPort β ψ₇) B₆ (Below.resends_ask f₆) r₆
  have B₆' := Programs.counted (U := boxPort β ψ₆) (d := noBox) (fee := fun x => (boxPort β χ₆).fee x + 8) B₆ hN
    (no_box.spec E β _) g₆
  have up := (B₀.below B₅' port_tagged (by omega)).below B₆' port_tagged (by omega)
  have low {S i i'} (K : CertTo' E δ M₇ MoulinMajority.Reduction.Ask.isOra N (endAt C out' first') (askPort β χ₇)
      (atop E (hashTo (big β) h)) S i (claimed β) i' rγ (2 ^ 26) (fun _ => a₇ + u) fun _ => u) :=
    Programs.counted (U := askPort β ψ₇) (d := noAsk) (fee := (askPort β χ₇).fee) K hN (no_ask.spec E β _)
      fun x => le_trans (by omega) (g₇ x)
  refine ⟨_, (up.below (low K) port_tagged le_rfl).more le_rfl (by omega) (by omega), ?_, fun a =>
    ⟨_, (up.void.below (low (K₂ a)) port_tagged le_rfl).more le_rfl (by omega) (by omega), fun j s t => ?_⟩⟩
  · rintro j s t ⟨_, _, -, ⟨_, _, -, -, g₆⟩, g₇⟩
    exact ⟨d₆ _ _ _ _ g₆.2.2, _, Nat.mul_le_mul_left _ g₇.1, d₇ _ _ _ _ g₇.2.2⟩
  exact ⟨fun ⟨i, j, e, v, w, w', x, y⟩ => ⟨⟨i, j, e, v, w, w', x⟩, y⟩, fun ⟨⟨i, j, e, v, w, w', x⟩, y⟩ => ⟨i, j, e, v, w, w', x, y⟩⟩

/-! ## The closing step -/
/-- The code that follows a path. -/
def along : List Bool → Code | [] => .id | b :: p => .comp (along p) (if b then .snd else .fst)
theorem run_along (E : Library) : ∀ p t, run E (along p) t = pure (t.get p, 2 * p.length + 1) ∧ (along p).size = 2 * p.length + 1
  | [], _ => ⟨rfl, rfl⟩
  | b :: p, t => by
    have h := run_along E p (if b then t.snd else t.fst)
    cases b <;> refine ⟨(congrArg (Prog.bind · _) h.1).trans (congrArg (fun n => Prog.ret (_, n)) ?_), ?_⟩ <;>
      simp only [along, Code.size, h.2, List.length_cons, Bool.false_eq_true, if_false, if_true] <;> omega
/-- What the answers to queries read of the state: rho, A and the cells of the table. -/
def viewing (p q : List Bool) : Code := .pair (.num 0) (.pair (.num 0) (.pair (along p) (.comp .snd (along q))))
abbrev viewAt (p q : List Bool) (t : Val) : Val := upView (num 0) (num 0) (t.get p) (t.get q)
theorem run_viewing (E : Library) (t : Val) : run E (viewing p q) t = pure (viewAt p q t, 2 * (p.length + q.length) + 9) ∧
    (viewing p q).size = 2 * (p.length + q.length) + 9 := by
  have a := run_along E p t; have b := run_along E q t
  refine ⟨?_, by simp only [viewing, Code.size, a.2, b.2, Nat.size_zero]; omega⟩
  simp only [viewing, run, a.1, b.1, pure_bind, Nat.size_zero]
  exact congrArg (fun n => Prog.ret (_, n)) (by omega)
/-- The bits that the copy of the table holds. -/
def held (q : List Bool) (w : Val) : ℕ := upHeld 1 0 0 (2 ^ 13) (num 0) (num 0) (w.fst.get q) + 1
variable [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [∀ x, Inj (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α']
  [Inj Q'] [Inj α']
theorem Ready.close {e n J S key set ans good} {ρ b b₀ b' w ι B T N : ℕ} {a : Code} {τ : Q → ℕ} {A : Unit → Prog Q R α}
    (C : Ready E δ M o U L J S rα (fun i w => w = code i) (sized b') f start out 0 key set l p q) (hJ : Lands J (Port.low E R' ρ e n))
    (he : Injective e) (hm : ∀ z, (E.law (e z).1 (e z).2).map (n z) = L.ν z) (hU : Meets o U good w b)
    (hα : ∀ x, (code x).size ≤ B → rα x (code x)) (hb : 1 ≤ b₀ ∧ b₀ ≤ b) (hp : p.length + q.length ≤ 10)
    (ha : ∀ s i t, setAt i (set s) t → ∀ z, o z → Sim 0 (Port.low E R' ρ e n)
      (fun r (u : Val × ℕ) g => sized b₀ r u.1 ∧ u.2 + (code z).size + g + 6 ≤ τ z) (ans s z)
      (run E a (.pair (code z) (upView (num 0) (num 0) (code (key s)) t))))
    (hA : ∀ i, Within o good (fun x => (code x).size ≤ B) (A i) N) (hT : start + 41 + ι + N * (f + 42 + w) + (out + 6 + B + b') ≤ T) :
    let M' := sealed M (viewing p q) a; let φ := beside' (upForm 1)
    (∀ ok : Val → Prop, (∀ v, M'.Quick R R' E o ρ b₀ τ v → φ.Writes keyBits (num 0) v (held q v) → held q v ≤ l * 34825 + 4 →
      (∀ z, ¬ o z → good z → Cost.Ends R' E ρ (fun r _ => (∃ y, U.reply z y r.1.fst) ∧
        ∃ m, φ.Writes keyBits v r.1.snd m ∧ m + held q v ≤ 4 + held q r.1.snd) (run E M'.host (.pair (code z) v)) 0) → (φ.fill v).Holds v →
      (∃ s i t u, setAt i (set s) t ∧ v = .pair u (upView (num 0) (num 0) (code (key s)) t)) → ok v) → M'.Costs I' α' R' E o ρ b A ι T ok) ∧
    ∀ i : I', (code i).size ≤ ι → Cost.Close ρ (δ * T) ((flat L o ans).run A i) ((M'.layer E o).run A i) := by
  have hv (j s t) (_ : S j s t) : ∃ i ≤ 29, run E (viewing p q) t = pure (viewAt p q t, i) := ⟨_, by omega, (run_viewing E t).1⟩
  have h (ok) := (bounded (ι := ι) (ans := ans) (a := a) (τ := τ) C.cert hJ hU hα hb hv fun j s t h => by
    obtain ⟨k, i, -, c⟩ := C.reads j s t h
    rw [viewAt, k]; exact ha s i _ c).sound (A := A) (T := T) (ok := ok) Lands.rfl he hm hA (by omega)
  refine ⟨fun ok hok => (h ok).1 ?_, (h fun _ => True).2⟩
  rintro j s _ ⟨t, hS, rfl⟩ hq
  obtain ⟨k, i, hi, c⟩ := C.reads j s t hS
  have z {b} : Tab 0 b 0 (num 0) := .empty rfl rfl
  have H := up_holds (u := t.get p) z z c.1 (b := 1) (by norm_num)
  obtain ⟨S', C', hS'⟩ := C.later (t.get q)
  refine hok _ hq ⟨0, Nat.succ_pos _, trivial, H.2⟩ ?_ (kept (Φ := fun t => upHeld 1 0 0 (2 ^ 13) (num 0) (num 0) (t.get q)) (d := 3) C.cert C' hJ hU hv hS
    ((hS' j s t).2 ⟨hS, .refl ..⟩) fun j' s' t' h => ?_) ⟨rfl, H.1⟩ ⟨s, i, _, t, c, by rw [viewAt, k]⟩
  · obtain ⟨m, hm, e⟩ := c.1.1
    have := Nat.mul_le_mul_right 34825 (hm.trans hi)
    change _ + _ + (t.get q).fst.nat * 34825 + 3 + 1 ≤ _
    rw [e]; simp only [Val.fst, Val.nat]; omega
  · obtain ⟨-, i', -, c'⟩ := C.reads j' s' t' ((hS' ..).1 h).1
    exact up_later z z c.1 z z c'.1 (.refl ..) (.refl ..) ((hS' ..).1 h).2 (by norm_num)
end MoulinHelped.Counted.Join
