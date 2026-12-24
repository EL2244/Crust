import Aggregate.Flat.Witness.Accepts
import Aggregate.Flat3.Proof.Frame
import Aggregate.Flat3.Proof.Front
open Aggregate.Flat3.Proof Aggregate.Iop.Compile Aggregate.Iop.Fields

/-! # Category 3: the check accepts on some values of the hash -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Flat Aggregate.Outer
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut)

namespace Live
variable {A B Row : Type} [Zero Row]

/-! ## Paths -/

/-- Some messages and draws lead to an output that meets Q. Each opening reads row 0, which is zero. -/
def Can (Q : A → Prop) : Iop Row A → Prop
  | .done o => ∃ x ∈ o, Q x
  | .send _ k => ∃ m, Can Q (k m)
  | .commit _ _ k => ∀ m, Can Q (k m)
  | .chal _ μ k => ∃ c ∈ μ.support, Can Q (k c)
  | .read _ t xs k => 0 < t ∧ xs = 0 ∧ Can Q (k 0)
/-- The same for a tree with no opening. -/
def May (Q : A → Prop) (p : Prot A) : Prop := Can (Row := ℕ) Q (.after p fun a => .done (some a))

variable {Q : A → Prop}
theorem can_after {R : B → Prop} {k : A → Iop Row B} (hk : ∀ x, Q x → Can R (k x)) :
    ∀ {p : Prot A}, May Q p → Can R (.after p k)
  | .done none, ⟨_, h, _⟩ => nomatch h
  | .done (some x), ⟨_, h, h'⟩ => hk x (Option.some.inj h ▸ h')
  | .send _ _, ⟨m, h⟩ => ⟨m, can_after hk h⟩
  | .chal _ _ _, ⟨c, hc, h⟩ => ⟨c, hc, can_after hk h⟩
theorem m_ret {x : A} (h : Q x) : May Q (ret x) := ⟨x, rfl, h⟩
theorem m_send {M : Type} {k : M → Prot A} (m : M) (h : May Q (k m)) : May Q (.send M k) := ⟨m, h⟩
theorem m_draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot A} (c : C) (h : May Q (k c)) : May Q (draw C k) :=
  ⟨c, PMF.mem_support_uniformOfFintype c, h⟩
theorem m_check {b : Prop} [Decidable b] {p : Prot A} (hb : b) (h : May Q p) : May Q (Prot.check b p) := by
  rwa [Prot.check, if_pos hb]
theorem m_ground {g : ℕ} (hg : g < 64) {C : Type} [Fintype C] [Nonempty C] {k : C → Prot A} (c : C) (h : May Q (k c)) :
    May Q (ground g C k) :=
  m_draw (0, c) (m_check (by simp [passes, Nat.div_eq_of_lt hg, eighths]) h)
theorem m_bind {R : B → Prop} {q : A → Prot B} (hq : ∀ x, Q x → May R (q x)) : ∀ {p : Prot A}, May Q p → May R (p.bind q)
  | .done none, ⟨_, h, _⟩ => nomatch h
  | .done (some x), ⟨_, h, h'⟩ => hq x (Option.some.inj h ▸ h')
  | .send _ _, ⟨m, h⟩ => ⟨m, m_bind hq h⟩
  | .chal _ _ _, ⟨c, hc, h⟩ => ⟨c, hc, m_bind hq h⟩

/-! ## The rounds before the opening -/

section
variable {E : Type} [Field E] [Fintype E] [CharP E 2]
set_option linter.unusedSectionVars false
theorem two : (1 + 1 : E) = 0 := CharTwo.add_self_eq_zero 1
theorem up0 (k : ℕ) : Function.update (0 : ℕ → E) k 0 = 0 := Function.update_eq_self k 0
theorem point0 (a : ℕ) : point (0 : Fin a → E) = 0 := funext fun k => by unfold point; split <;> rfl

theorem m_mono {R : A → Prop} (h : ∀ x, Q x → R x) {p : Prot A} (hp : May Q p) : May R p :=
  can_after (k := fun a => .done (some a)) (fun x hx => ⟨x, rfl, h x hx⟩) hp
/-- Rounds that zero messages and zero draws pass with the claim kept, and a zero point kept. -/
theorem m_over {round : E → E → Prot (E × E)} (h : ∀ p c, May (· = (c, 0)) (round p c)) :
    ∀ (ks : List ℕ) (st : E × (ℕ → E)), May (fun o => o.1 = st.1 ∧ (st.2 = 0 → o.2 = 0)) (overCoords round ks st)
  | [], _ => m_ret ⟨rfl, id⟩
  | k :: ks, st => m_bind (fun o ho => by
      subst ho
      exact m_mono (fun x hx => ⟨hx.1, fun e => hx.2 (by rw [e, up0])⟩) (m_over h ks _)) (h _ _)
theorem m_eq (d : ℕ) (p c : E) : May (· = (c, 0)) (eqRound d p c) := m_send 0 (m_draw 0 (m_ret (by simp)))
theorem m_diff (p c : E) : May (· = (c, 0)) (eqRoundDiff p c) := m_send 0 (m_draw 0 (m_ret (by simp)))
theorem m_plain : ∀ (ks : List ℕ) (c : E), (ks = [] → c = 0) →
    May (· = (0, 0)) (overCoords (fun _ => plainRound) ks (c, 0))
  | [], _, h => m_ret (by rw [h rfl])
  | k :: ks, c, _ => m_bind (Q := (· = (0, 0))) (fun o ho => by subst ho; rw [up0]; exact m_plain ks 0 fun _ => rfl)
      (m_send 0 (m_draw 0 (m_ret (by simp))))
theorem shift0 (nr a : ℕ) : shiftIn nr a (0 : ℕ → E) 0 = 0 := funext fun k => by unfold shiftIn; split_ifs <;> rfl
theorem m_layers (nr : ℕ) : ∀ (as : List ℕ) (np : ℕ) (st : E × (ℕ → E)), st.2 = 0 → May (·.2 = 0) (layersFrom nr as np st)
  | [], _, _, h => m_ret h
  | a :: as, np, st, h => by
    refine m_bind (Q := (·.2 = 0)) (m_layers nr as _) (m_bind (fun o ho => ?_) (m_over (m_eq _) _ _))
    rw [ho.2 h]
    split
    · refine m_bind (Q := (·.2 = 0)) (fun e he => m_ret (by rw [he]; exact shift0 _ _)) (m_send (o.1, 1) (m_draw 0 ?_))
      exact m_check (mul_one _) (m_ret rfl)
    · refine m_bind (Q := (·.2 = 0)) (fun e he => m_ret (by rw [he, point0]; exact shift0 _ _))
        (m_send ![o.1, 1, 1, 1] (m_draw 0 ?_))
      exact m_check (by simp) (m_ret rfl)
end
theorem m_bottom (nr w : ℕ) (st : E4 × (ℕ → E4)) (h : st.2 = 0) :
    May (fun o => o.rb = 0 ∧ o.tp = 0 ∧ o.rt = 0 ∧ o.dv = 1) (bottom nr w st) := by
  refine m_bind (fun o ho => ?_) (m_plain _ _ (by simp))
  subst ho
  refine m_send ((1, 0), 0, 0) ?_
  refine m_check (by simp) (m_draw 0 (m_bind (fun a ha => ?_) (m_over m_diff _ _)))
  refine m_bind (Q := (· = (1, 0))) (fun e he => ?_) (m_send (1, 1) (m_draw 0 ?_))
  · subst he
    refine m_bind (fun c hc => ?_) (m_over m_diff _ _)
    refine m_send 0 ?_
    refine m_check (by rw [hc.1]; simp [two]) (m_draw 0 (m_ret ⟨rfl, by rw [h]; rfl, funext fun k => ?_, rfl⟩))
    simp [cat]
  · exact m_check (by rw [ha.1]; simp) (m_ret (by simp))
theorem m_leaves (w : ℕ) (H₁ H₂ : ℕ → E4) (C : Type) [Fintype C] [Nonempty C] {o : BotOut E4}
    (h : o.rb = 0 ∧ o.tp = 0 ∧ o.rt = 0 ∧ o.dv = 1) : May (fun _ => True) (leaves w H₁ H₂ C o) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine m_check (by simp [h2, h3]) (m_bind (fun s hs => ?_) (m_over (m_eq _) _ _))
  refine m_send 0 ?_
  refine m_check (by rw [hs.1]; simp [h1, h2, h3, h4]) (m_draw 0 (m_bind (fun t _ => ?_) (m_over (m_eq _) _ _)))
  let q := Function.update t.2 (w + 5) (t.2 (w + 5) + 1)
  refine m_send ![ext (w + 6) H₁ q * ext (w + 6) H₂ q + t.1, 0] ?_
  refine m_draw (t.2 (w + 5) + 1, Classical.arbitrary C) ?_
  refine m_check ?_ (m_ret trivial)
  show _ = ext (w + 6) H₁ q * ext (w + 6) H₂ q
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero]
  linear_combination (t.1 + t.2 (w + 5) * (ext (w + 6) H₁ q * ext (w + 6) H₂ q + t.1)) * two (E := E4)
theorem m_link (S : Digested) (o : Sums F9 G5) : May (fun _ => True) (link nine five S o) := by
  refine m_ground (by norm_num) (0, 0) ?_
  exact m_bind (fun c h => m_bind (fun b hb => m_bind (fun _ _ => m_ret trivial) (m_leaves _ _ _ _ hb)) (m_bottom _ _ c h))
    (m_layers _ _ _ _ (point0 _))

theorem m_both (step) : ∀ (ks : List ℕ) (st), May (fun _ => True) (bothRounds nine five none step ks st)
  | [], _ => m_ret trivial
  | _ :: ks, _ => m_send 0 (m_draw 0 (m_both step ks _))
theorem five_zero : five.read 0 = 0 ∧ five.draw 0 = 0 := by
  have z : ∑ t : Fin 5, (((0 : Fin 5 → Word) t).val : G5) * AdjoinRoot.root _ ^ t.val = 0 :=
    sum_eq_zero fun t _ => mul_eq_zero_of_left Nat.cast_zero _
  exact ⟨z, z⟩
theorem m_digit : ∀ (ks : List ℕ) (st : G5 × (ℕ → G5)), (ks = [] → st.1 = 0) → May (·.1 = 0) (digitRounds five ks st)
  | [], _, h => m_ret (h rfl)
  | _ :: ks, st, _ => m_send 0 (m_draw 0 (m_digit ks _ fun _ => by
      show Flat.after st.1 (five.read 0) (five.read 0) (five.draw 0) = 0
      rw [five_zero.1, five_zero.2, Flat.after, zero_mul, add_zero]))
theorem sum_eqR {R : Type} [CommRing R] (y : ℕ → R) : ∀ n, ∑ x ∈ range (2 ^ n), eqR n y x = 1
  | 0 => by simp [eqR]
  | n + 1 => by
    have low : ∀ x ∈ range (2 ^ n), eqR (n + 1) y x = eqR n y x * (1 - y n) := fun x hx => by
      rw [eqR, prod_range_succ, Nat.testBit_lt_two_pow (mem_range.1 hx)]; rfl
    have high : ∀ x ∈ range (2 ^ n), eqR (n + 1) y (2 ^ n + x) = eqR n y x * y n := fun x hx => by
      rw [eqR, prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (mem_range.1 hx)]
      exact congrArg (· * _) (prod_congr rfl fun b hb => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hb)])
    rw [pow_succ, mul_two, sum_range_add, sum_congr rfl low, sum_congr rfl high, ← sum_mul, ← sum_mul, sum_eqR y n]
    ring
theorem m_rows (r : ℕ) (T : F9) : ∃ v : Fin (2 ^ r) → Fin (nine.d + five.d) → Word,
    (∀ p, ∑ y ∈ range (2 ^ r), eqR r p y * nine.of (fun t => (point (point v y) t).val) = T) ∧
    ∀ p, ∑ y ∈ range (2 ^ r), eqR r p y * five.of (fun t => (point (point v y) (nine.d + t)).val) = 0 := by
  have lt : ∀ t, nine.coord T t < 2 ^ 64 := fun t => (nine_ok.2.1 T t).trans (by norm_num)
  let v : Fin (nine.d + five.d) → Word := fun t => if t.val < 9 then ⟨_, lt t⟩ else 0
  have row : ∀ y ∈ range (2 ^ r), point (fun _ : Fin (2 ^ r) => v) y = v := fun y hy => dif_pos (mem_range.1 hy)
  refine ⟨fun _ => v, fun p => ?_, fun p => sum_eq_zero fun y hy => ?_⟩
  · rw [sum_congr rfl fun y hy => by rw [row y hy], ← sum_mul, sum_eqR, one_mul]
    refine Eq.trans (sum_congr rfl fun t ht => ?_) (nine_ok.2.2.1 T)
    have : t < 9 := mem_range.1 ht
    have e : point v t = ⟨_, lt t⟩ := (dif_pos (show t < nine.d + five.d from this.trans (by decide))).trans (if_pos this)
    simp only [e]
  · rw [row y hy]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun t _ => mul_eq_zero_of_left ?_ _)
    have : ¬ nine.d + t < 9 := by show ¬ 9 + t < 9; omega
    have e : point v (nine.d + t) = 0 := by
      unfold point
      split
      exacts [if_neg this, rfl]
    simp [e]
theorem m_ring (S : Digested) : May (fun _ => True) (S.ringOne nine five 11 none) := by
  refine m_ground (by norm_num) 0 (m_bind (fun a _ => m_bind (fun b _ => m_bind (fun c hc => ?_)
    (m_digit _ _ (by simp))) (m_both _ _ _)) (m_both _ _ _))
  obtain ⟨v, hv⟩ := m_rows S.r (b.1.1 + 524091 * (∑ j ∈ range S.s, eqR S.n a.1.2 j) * ∑ m ∈ range 5,
    S.weight nine (point (nine.draw ∘ (0 : Fin 8 → Fin nine.draws → Word))) a.1.2 b.1.2 m - (∑ j ∈ range S.s, eqR S.n a.1.2 j) *
      ∑ k ∈ range 6, S.weight nine (point (nine.draw ∘ (0 : Fin 8 → Fin nine.draws → Word))) a.1.2 b.1.2 (6 + k))
  refine m_send v ?_
  exact m_check (hv.1 _) (m_check (by rw [hc, hv.2, mul_zero]) (m_ret trivial))
theorem m_first (S : Digested) : May (fun _ => True) (first nine five S) :=
  m_draw 0 (m_send 0 (m_bind (fun o _ => m_bind (fun _ _ => m_ret trivial) (m_link S o)) (m_ring S)))

theorem m_many {E M σ : Type} [Field E] [Fintype E] (step : ℕ → σ → M → E → σ) (m : M) {I J : σ → Prop} (hJ : ∀ c, J c → I c)
    (h : ∀ k c, I c → J (step k c m 0)) : ∀ (ks : List ℕ) (st : σ × (ℕ → E)), I st.1 → (ks = [] → J st.1) →
    May (fun o => J o.1) (boolRounds step ks st)
  | [], _, _, e => m_ret (e rfl)
  | _ :: ks, _, hI, _ => m_send m (m_draw 0 (m_many step m hJ h ks _ (hJ _ (h _ _ hI)) fun _ => h _ _ hI))
section
variable {E S : Type} [Field E] [Fintype E]
theorem m_any {M : Type} (step : ℕ → E → M → E → E) (m : M) (ks st) : May (fun _ => True) (boolRounds step ks st) :=
  m_many step m (I := fun _ => True) (J := fun _ => True) (fun _ => id) (fun _ _ => id) ks st trivial fun _ => trivial
theorem m_zero {M : Type} (step : ℕ → E → M → E → E) (m : M) (h : ∀ k c, step k c m 0 = 0) (ks st) (e : ks ≠ []) :
    May (·.1 = 0) (boolRounds step ks st) :=
  m_many step m (I := fun _ => True) (J := (· = 0)) (fun _ _ => trivial) (fun k c _ => h k c) ks st trivial
    fun x => (e x).elim
variable [Algebra K E] {B : Bool8 K E} {n : ℕ}
theorem m_middle {M : Type} [Zero M] {ro skip sum} {moved : (ℕ → E) → M → E} {next} (h : sum = 0) (h' : ∀ q, moved q 0 = 0)
    (hn : ∀ rt zo zt zy, May (fun _ : S => True) (next rt zo zt zy 0 0 0)) :
    May (fun _ => True) (middle B n ro skip sum moved next) := by
  refine m_bind (Q := (·.1.2 = 0)) (fun s₁ h₁ => ?_)
    (m_many _ 0 (I := fun h : E × E => h.2 = 0) (J := fun h : E × E => h.2 = 0) (fun _ => id)
      (fun _ _ h => by simp [plainStep]) _ _ h fun _ => h)
  refine m_send 0 (m_check (h₁.trans (h' _).symm) (m_draw 0 (m_bind (fun s₂ _ => ?_) (m_any _ 0 _ _))))
  refine m_bind (fun s₃ h₃ => m_send 0 ?_) (m_zero _ 0 (fun _ _ => by simp [laneStep]) _ _ (by simp))
  exact m_check (by rw [h₃]; simp) (hn _ _ _ _)
theorem m_ending {D zo sum wt msg} {out : (ℕ → E) → E → S} (h : ∀ q, ∃ x, msg q x = 0) :
    May (fun _ => True) (ending B n D zo sum wt msg (Prod.fst : E × E → E) out) := by
  refine m_bind (fun s _ => ?_) (m_any _ 0 _ _)
  refine m_send 0 (m_draw 0 (m_bind (fun t ht => ?_) (m_zero _ 0 (fun _ _ => by simp [plainStep]) _ _ (by simp))))
  obtain ⟨x, hx⟩ := h t.2
  refine m_send (?_, x) ?_
  swap
  · refine m_check (by rw [ht, hx]; simp) (m_draw 0 (m_check ?_ (m_ret trivial)))
    simp only [Prod.fst_zero, add_zero, one_mul, zero_mul]
    exact Eq.refl _
end
theorem m_second (P : Pub) (lo : ℕ) (c : Carried) : May (fun _ => True) (second P lo c) :=
  m_draw 0 (m_send 0 (m_draw 0 (m_middle (by simp) (by simp) fun _ _ _ _ => m_draw 0 (m_ending fun _ => ⟨0, rfl⟩))))

/-! ## The opening -/

section
variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2]
omit [Algebra K E] in
theorem m_ones (a : E) (low top : ℕ) (f : (ℕ → E) → E) : ∀ (m : ℕ) (h : E) (pt : ℕ → E),
    (∀ b, low + m ≤ b → b < top → pt b = a) → (m = 0 → h = f pt) →
    May (fun o => o.1 = f o.2 ∧ ∀ b, low ≤ b → b < top → o.2 b = a) (bind low m h pt)
  | 0, _, _, h1, h2 => m_ret ⟨h2 rfl, h1⟩
  | m + 1, h, pt, h1, _ => m_send (f (Function.update pt (low + m) a) + a * h, 0) (m_draw a (m_ones a low top f m _ _
      (fun b hb ht => by
        rcases hb.eq_or_lt with rfl | hb
        · exact Function.update_self ..
        · rw [Function.update_of_ne hb.ne']; exact h1 b hb ht)
      fun _ => by simp only; linear_combination a * h * two (E := E)))
theorem can_boundaries : ∀ (pows : List ℕ) (lvs : List Open.Level) (i : ℕ) (R : Word' E), pows.length = lvs.length + 1 →
    (∀ g ∈ pows, g < 64) → (∀ c ∈ codes R.code lvs, 0 < c.queries ∧ 5 ≤ c.n) → (∀ l ∈ lvs, 0 < l.fold ∧ l.fold ≤ 5) →
    Can (fun _ => True) (boundaries cm i pows lvs R)
  | [], _, _, _, h, _, _, _ => nomatch h
  | g :: _, [], i, R, _, hg, hc, _ => by
    obtain ⟨c1, c2⟩ := hc _ List.mem_cons_self
    have one : ∀ p, Open.ext R.code.n (pt0 fun _ : Fin (2 ^ R.code.n) => (1 : E)) p = 1 := fun p => by
      refine Eq.trans (sum_congr rfl fun j hj => ?_) (Keccak.sum_eqv R.code.n p)
      rw [pt0, dif_pos (mem_range.1 hj), mul_one]
    refine ⟨fun _ => 1, can_after (Q := (· = (0, 0))) (fun d hd => ?_) (m_ground (hg g List.mem_cons_self) _ (m_ret rfl))⟩
    subst hd
    refine ⟨c1, rfl, can_after (fun o ho => ?_) (m_ones 1 0 R.code.n (fun p => R.w p +
      rowsTerm cm R.code.n R.code.queries (fun _ => 0) 0 p) _ _ _ (fun b h h' => by omega) fun e => by omega)⟩
    refine can_after (Q := fun _ => True) (k := fun u => .done (some u)) (fun u _ => ⟨u, rfl, trivial⟩) ?_
    exact m_check ⟨fun b hb => by rw [ho.2 b (Nat.zero_le _) hb]; exact one_ne_zero, by rw [one]; exact one_ne_zero,
      by rw [one, mul_one]; exact ho.1.symm⟩ (m_ret trivial)
  | g :: gs, lv :: rest, i, R, hl, hg, hc, hf => by
    obtain ⟨c1, c2⟩ := hc _ List.mem_cons_self
    obtain ⟨f1, f2⟩ := hf _ List.mem_cons_self
    intro _
    refine can_after (Q := fun _ => True) (fun zd _ => ?_) (m_draw 0 (m_ret trivial))
    refine ⟨0, can_after (Q := (· = (0, 0))) (fun d hd => ?_) (m_ground (hg g List.mem_cons_self) _ (m_ret rfl))⟩
    subst hd
    refine ⟨c1, rfl, can_after (fun o ho => ?_) (m_ones 1 _ R.code.n 0 _ _ _ (fun b h h' => by omega) fun e => by omega)⟩
    refine can_after (Q := fun _ => True) (fun _ _ => can_boundaries gs rest _ _ (Nat.succ.inj hl)
      (fun g h => hg g (List.mem_cons_of_mem _ h)) (fun c h => hc c (List.mem_cons_of_mem _ h))
      fun l h => hf l (List.mem_cons_of_mem _ h)) ?_
    exact m_check (fun b h1 h2 => by rw [ho.2 b h1 h2]; exact one_ne_zero) (m_ret trivial)
end
theorem can_opening {x} (hx : x ∈ systems) (s : ℕ) (c : PointClaim E4) : Can (fun _ => True) (opening x.2 s c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (by decide +kernel : ∀ x ∈ systems, x.2.pow.length = x.2.levels.length + 1 ∧
    (∀ g ∈ x.2.pow, g < 64) ∧ (∀ c ∈ codes x.2.code x.2.levels, 0 < c.queries ∧ 5 ≤ c.n) ∧
    (∀ l ∈ x.2.levels, 0 < l.fold ∧ l.fold ≤ 5) ∧ 0 < x.2.group.kappa) x hx
  refine ⟨fun _ => c.val, can_after (Q := fun _ => True) (fun ch _ => can_after (fun o _ =>
    can_boundaries _ _ _ _ h1 h2 h3 h4) (m_ones 1 _ 0 0 _ _ _ (fun b _ h => by omega) fun e => by omega))
    (m_check ?_ (m_draw 0 (m_ret trivial)))⟩
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun b => eqv 6 c.pbit b) 64, show 64 = 2 ^ 6 from rfl, Keccak.sum_eqv, one_mul]

/-! ## The interpreter -/

theorem zeros_getD (n j : ℕ) : (List.replicate n (0 : Word)).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
section
variable [F : Frame]
/-- Round i has the value U i, and each other call has the value zero. -/
def hash (U : ℕ → Val) : Cell Srt → Val
  | .round _ i _ _ => U i
  | _ => 0
/-- From round r to round r', the step takes the words ws and gives a value that meets P. -/
def Takes (U : ℕ → Val) (a : Act A) (ws : List Word) (r r' : ℕ) (P : A → Prop) : Prop :=
  ∀ t rest, t.rest = ws ++ rest → t.link.next.num.val = r →
    ∃ x t', Yields (fun c => some (hash U c)) a t x t' ∧ P x ∧ t'.rest = rest ∧ t'.link.next.num.val = r'
variable {U : ℕ → Val}
theorem Takes.bind {a : Act A} {k : A → Act B} {ws ws' r r' r''} {R : B → Prop} (ha : Takes U a ws r r' Q)
    (hk : ∀ x, Q x → Takes U (k x) ws' r' r'' R) : Takes U (a >>= k) (ws ++ ws') r r'' R := fun t rest ht hr => by
  obtain ⟨x, t1, h1, h2, h3, h4⟩ := ha t _ (ht.trans (List.append_assoc ..)) hr
  obtain ⟨z, t2, h5, h6⟩ := hk x h2 t1 rest h3 h4
  exact ⟨z, t2, yields_bind.2 ⟨x, t1, h1, h5⟩, h6⟩
theorem t_pure {x : A} (h : Q x) {r} : Takes U (pure x) [] r r Q := fun t _ ht hr => ⟨x, t, yields_pure.2 ⟨rfl, rfl⟩, h, ht, hr⟩
theorem t_hint (w : List Word) {n r} (hn : w.length = n) : Takes U (hint n) w r r (· = w) := fun t rest ht hr =>
  ⟨w, { t with rest := rest }, yields_hint.2 ⟨by simp [ht, hn], by rw [ht, List.take_left' hn], by
    rw [ht, List.drop_left' hn]⟩, rfl, rfl, hr⟩
theorem t_absorb (w : List Word) {r} : Takes U (absorb w) [] r r fun _ => True := fun t _ ht hr =>
  ⟨(), _, yields_absorb.2 rfl, trivial, ht, by
    obtain ⟨⟨_, _ | _, _, _⟩, _⟩ := t <;> exact hr⟩
theorem t_recv (w : List Word) {n r} (hn : w.length = n) : Takes U (recv n) w r r (· = w) := by
  have := (t_hint (U := U) (r := r) w hn).bind fun x hx => (t_absorb x).bind fun _ _ => t_pure (Q := (· = w)) hx
  rwa [List.append_nil, List.append_nil] at this
theorem t_draws {C : Type} (g : ℕ) (d : Decode C) (hd : d.w ≤ 208) {r} (hr : r + 1 < 2 ^ 16) :
    Takes U (draws g d) (List.replicate (min g 1) 0) r (r + 1) (· = d.pad 208 hd (stream (U r))) := by
  rw [← List.append_nil (List.replicate _ _)]
  refine (t_recv _ List.length_replicate).bind fun _ _ t rest ht h => ⟨_, { t with link := t.link.closed (U r) }, ?_, rfl,
    ht, ?_⟩
  · unfold Yields
    simp only [dif_pos hd]
    refine ⟨U r, congrArg some ?_, rfl⟩
    revert h
    cases t.link.next <;> rintro rfl <;> rfl
  · show (t.link.next.num + 1).val = _
    rw [Fin.val_add, h]; exact Nat.mod_eq_of_lt hr
theorem t_up (tree : Compile.Tree) {r} : ∀ (n s : ℕ), Takes U ((List.range' s n).foldlM
    (fun known h => paired known >>= fun out => out.mapM (hashNode tree h)) [(0, 0)]) (List.replicate (n * F.hw) 0) r r
      (· = [(0, 0)])
  | 0, _ => by rw [Nat.zero_mul]; exact t_pure (Q := (· = [(0, 0)])) rfl
  | n + 1, s => by
    rw [List.range'_succ, List.foldlM_cons, Nat.succ_mul, Nat.add_comm (n * F.hw), List.replicate_add]
    refine Takes.bind (Q := (· = [(0, 0)])) (fun t rest ht hr => ⟨_, _, yields_bind.2 ⟨[(0, 0, 0)], { t with rest := rest },
      ?_, yields_mapM_cons.2 ⟨_, _, [], ⟨0, rfl, rfl⟩, yields_mapM_nil.2 ⟨rfl, rfl⟩, rfl⟩⟩, rfl, rfl, hr⟩)
      fun x hx => hx ▸ t_up tree n (s + 1)
    rw [paired]
    refine yields_bind.2 ⟨_, _, yields_bind.2 ⟨List.replicate F.hw 0, _, yields_hint.2 ⟨by simp [ht], by
      rw [ht]; exact (List.take_left' List.length_replicate).symm, rfl⟩, yields_pure.2 ⟨rfl, rfl⟩⟩, yields_pure.2 ⟨?_, ?_⟩⟩
    · simp only [Nat.zero_mod, if_true, Nat.zero_div]
      congr; funext i; exact (zeros_getD _ _).symm
    · rw [ht, show List.drop Frame.hw (List.replicate F.hw 0 ++ rest) = rest from List.drop_left' List.length_replicate]
theorem t_climb (tree : Compile.Tree) (depth : ℕ) (w : List Word) {r} :
    Takes U (climb tree depth [(0, w)] 0) (List.replicate (depth * F.hw) 0) r r fun _ => True := by
  refine Takes.bind (ws := []) (Q := (· = [(0, 0)])) (fun t rest ht hr => ⟨_, _,
    yields_mapM_cons.2 ⟨_, _, [], ⟨0, rfl, rfl⟩, yields_mapM_nil.2 ⟨rfl, rfl⟩, rfl⟩, rfl, ht, hr⟩) fun x hx => ?_
  subst hx
  rw [← List.append_nil (List.replicate _ _)]
  exact (t_up tree depth 1).bind fun x hx t _ ht hr => ⟨(), t, yields_need.2 ⟨by rw [hx]; rfl, rfl⟩, trivial, ht, hr⟩
end
variable {U : ℕ → Val}
theorem row_zero (i n : ℕ) : whole.row i (List.replicate n 0) = (0 : ℕ → E4) := funext fun j : ℕ => by
  show (if _ then _ else _) = (0 : E4)
  simp only [zeros_getD]
  split
  · simp [Fields.word]
  · exact Reader.Wit.e4_zero

/-- A path is a run on some words and some values of its rounds. -/
theorem t_play {p : Plan} : ∀ {q : Iop (ℕ → E4) A} {ss : List Step} {gs : List ℕ} {r : ℕ}, FollowsQ q ss → Can Q q →
    AllFit 8192 208 ss → gs.length = WordReading.rounds ss → r + WordReading.rounds ss < 2 ^ 16 → ∃ (ws : List Word) (U₀ : ℕ → Val) (x : A), ∀ U : ℕ → Val,
      (∀ i, r ≤ i → i < r + WordReading.rounds ss → U i = U₀ i) → Takes U (play p q ss gs 0) ws r (r + WordReading.rounds ss) (· = x)
  | .done none, _, _, _, _, ⟨_, h, _⟩, _, _, _ => nomatch h
  | .done (some x), ss, _, _, hf, _, _, _, _ => by
    obtain rfl : ss = [] := by cases ss <;> exact hf
    exact ⟨[], 0, x, fun _ _ => by rw [play_done]; exact t_pure (Q := (· = x)) rfl⟩
  | .send _ k, _, gs, r, hf, ⟨m, hc⟩, ha, hl, hr => by
    obtain ⟨d, ss, rfl, on, hf⟩ := fq_send hf
    obtain ⟨v, rfl⟩ := on m
    obtain ⟨ws, U₀, z, h⟩ := t_play (p := p) (gs := gs) (r := r) (hf _) hc (allFit_cons.1 ha).2 hl hr
    refine ⟨List.ofFn v ++ ws, U₀, z, fun U hU => ?_⟩
    rw [play_send]
    refine (t_recv _ List.length_ofFn).bind fun x hx => ?_
    rw [hx, show (fun i : Fin d.w => (List.ofFn v).getD i 0) = v from funext fun i => by simp]
    exact h U hU
  | .commit i _ k, _, gs, r, hf, hc, ha, hl, hr => by
    obtain ⟨d, ss, rfl, -, -, hf⟩ := fq_commit hf
    obtain ⟨ws, U₀, z, h⟩ := t_play (p := p) (gs := gs) (r := r) (hf (d.run 0)) (hc _) (allFit_cons.1 ha).2 hl hr
    refine ⟨List.replicate d.w 0 ++ ws, U₀, z, fun U hU => ?_⟩
    rw [play_commit]
    refine (t_recv _ List.length_replicate).bind fun x hx => ?_
    simp only [hx, zeros_getD]
    exact (Function.update_eq_self i (0 : ℕ → Dig)).symm ▸ h U hU
  | .chal _ _ k, _, gs, r, hf, ⟨c, hc, hk⟩, ha, hl, hr => by
    obtain ⟨d, ss, rfl, eμ, hf⟩ := fq_chal hf
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (eμ ▸ hc)
    obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨hd, ha⟩ := allFit_cons.1 ha
    have e : WordReading.rounds (.draw d :: ss) = WordReading.rounds ss + 1 := rfl
    rw [e] at hr ⊢
    obtain ⟨ws, U₀, z, h⟩ := t_play (p := p) (gs := gs) (r := r + 1) (hf _) hk ha (Nat.succ.inj hl) (by omega)
    refine ⟨List.replicate (min g 1) 0 ++ ws, Function.update U₀ r fun j => if h : 8 ≤ j.val ∧ j.val - 8 < d.w then v ⟨_, h.2⟩ else 0, z,
      fun U hU => ?_⟩
    rw [play_chal]
    refine (t_draws g d hd (by omega)).bind fun x hx => ?_
    have ev : x = d.run v := by
      rw [hx, hU r le_rfl (by omega), Function.update_self]
      exact congrArg d.run (funext fun i => (dif_pos ⟨Nat.le_add_right _ _, (Nat.add_sub_cancel_left ..).trans_lt i.2⟩).trans
        (congrArg v (Fin.ext (Nat.add_sub_cancel_left ..))))
    rw [ev, show r + (WordReading.rounds ss + 1) = r + 1 + WordReading.rounds ss by omega]
    exact h U fun i h1 h2 => (hU i (by omega) (by omega)).trans (Function.update_of_ne (by omega) ..)
  | .read i t xs k, ss, gs, r, hf, ⟨ht, hx, hc⟩, ha, hl, hr => by
    obtain ⟨ws, U₀, z, h⟩ := t_play (p := p) (gs := gs) (r := r) (fq_read hf _) hc ha hl hr
    refine ⟨List.replicate (p.width i) 0 ++ (List.replicate (p.depth i * 6) 0 ++ ws), U₀, z, fun U hU => ?_⟩
    haveI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    rw [hx, play_read, show (univ.image (0 : Fin t → ℕ)) = {0} from image_const univ_nonempty 0, sort_singleton]
    refine Takes.bind (r' := r) (Q := (· = [(0, List.replicate (p.width i) (0 : Word))])) (fun t rest ht hr => ?_)
      fun x hx => ?_
    · obtain ⟨w, t', y1, rfl, y2⟩ := t_hint (U := U) _ List.length_replicate t rest ht hr
      exact ⟨_, t', yields_mapM_cons.2 ⟨_, t', [], yields_bind.2 ⟨_, t', y1, yields_pure.2 ⟨rfl, rfl⟩⟩,
        yields_mapM_nil.2 ⟨rfl, rfl⟩, rfl⟩, rfl, y2⟩
    · subst hx
      refine (t_climb _ _ _).bind fun _ _ => ?_
      rw [show (fun h : Fin t => whole.row i (([(0, List.replicate (p.width i) (0 : Word))].lookup ((0 : Fin t → ℕ) h)).getD []))
        = (0 : Fin t → ℕ → E4) from funext fun _ => row_zero _ _]
      exact h U hU

theorem ends_keyed {O : Type} (g : Cell Srt → Val) (k : Fin 8 → Word) {o : O} : ∀ {p : Calls O},
    Ends (fun c => some (g c)) p o →
      Ends (fun c => some (g c.2)) (p.via fun c => Common.call (R := fun _ => Val) (keyCell k c)) o
  | .ret _, h => h
  | .draw _ _, ⟨b, h⟩ => ⟨b, ends_keyed g k h⟩
  | .ask c _, ⟨u, h0, h⟩ => ⟨u, by cases c <;> exact h0, ends_keyed g k h⟩

theorem two_accept {p : Plan} {q : Iop (ℕ → E4) A} {k : A → Iop (ℕ → E4) Unit} {ss ss' gs gs'} (f : A → List Word)
    (h1 : FollowsQ q ss) (h2 : ∀ a, FollowsQ (k a) ss') (c1 : Can Q q) (c2 : ∀ a, Can (fun _ => True) (k a))
    (ha : AllFit 8192 208 (ss ++ ss')) (g1 : gs.length = WordReading.rounds ss) (g2 : gs'.length = WordReading.rounds ss')
    (hr : WordReading.rounds (ss ++ ss') ≤ 400) : ∃ ws U, ∀ t : Tx, t.rest = ws → t.link.past = none →
      ∃ t', Yields (fun c => some (hash U c)) (recv 10 >>= fun w => play p q ss gs (fun _ j => w.getD (4 + j) 0) >>= fun c =>
        absorb (f c) >>= fun _ => play p (k c) ss' gs' (fun _ j => w.getD (4 + j) 0) >>= fun _ t => need (t.rest = []) t)
        t () t' := by
  obtain ⟨f1, f2⟩ := allFit_append.1 ha
  rw [rounds_append] at hr
  obtain ⟨w1, U1, c, h1⟩ := t_play (p := p) (r := 0) h1 c1 f1 g1 (by omega)
  obtain ⟨w2, U2, _, h2⟩ := t_play (p := p) (r := WordReading.rounds ss) (h2 c) (c2 c) f2 g2 (by omega)
  let U (i : ℕ) := if i < WordReading.rounds ss then U1 i else U2 i
  refine ⟨List.replicate 10 0 ++ (w1 ++ ([] ++ w2)), U, fun t ht hp => ?_⟩
  obtain ⟨_, t1, a1, rfl, b1, c1⟩ := t_recv (U := U) (r := 0) (List.replicate 10 0) List.length_replicate t _ ht
    (by rw [Link.next, hp]; rfl)
  obtain ⟨x, t2, a2, ex, b2, c2⟩ := h1 U (fun i _ hi => if_pos (by omega)) t1 _ b1 c1
  subst ex
  obtain ⟨_, t3, a3, -, b3, c3⟩ := t_absorb (U := U) (f x) t2 _ b2 c2
  obtain ⟨_, t4, a4, -, b4, -⟩ := h2 U (fun i hi _ => if_neg (by omega)) t3 [] (by simpa using b3) (by simpa using c3)
  refine ⟨t4, yields_bind.2 ⟨_, t1, a1, ?_⟩⟩
  simp only [zeros_getD]
  exact yields_bind.2 ⟨x, t2, a2, yields_bind.2 ⟨_, t3, a3, yields_bind.2 ⟨_, t4, a4, yields_need.2 ⟨b4, rfl⟩⟩⟩⟩

theorem run_accepts {b y} (hm : (b, y) ∈ systems) {T s key mu ct} (ok : (digestOf y T s key mu ct).Ok) :
    ∃ ws U, ∀ t : Tx, t.rest = ws → t.link.past = none →
      ∃ t', Yields (fun c => some (hash U c)) (run y (digestOf y T s key mu ct)) t () t' := by
  obtain ⟨-, q1, q2, -⟩ := shapes _ hm
  obtain ⟨g1, g2⟩ := (by decide +kernel : ∀ x ∈ systems,
    (firstGrinds nine five (digestOf x.2 0 0 (fun _ => []) 0 [])).length = rounds x.2.before ∧
    (secondGrinds (pub (x.2.n, x.2.r, []) 0 (fun _ => []) 0) ++ openGrinds x.2).length = rounds x.2.after) _ hm
  have hf : Follows (first nine five (digestOf y T s key mu ct)) y.before := (frontShaped _ y.lo ok).1
  have fq := fq_after (rest := []) (k := fun c => (.done (some c) : Iop (ℕ → E4) Carried)) (fun _ => rfl) hf
  rw [List.append_nil] at fq
  have e1 : (firstGrinds nine five (digestOf y T s key mu ct)).length = WordReading.rounds y.before := g1
  have e2 : (secondGrinds (digestOf y T s key mu ct).toPub ++ openGrinds y).length = WordReading.rounds y.after := g2
  exact two_accept _ fq (follows_rest frontShaped hm ok) (can_after (R := fun _ => True)
      (k := fun a => .done (some a)) (fun x _ => ⟨x, rfl, trivial⟩) (m_first _))
    (fun c => can_after (fun c _ => can_opening hm _ c) (m_second _ _ c)) (fit_of _ q1) e1 e2 q2

end Live

open Aggregate.Flat3.Live Aggregate.Flat.Live in
theorem accepts : Accepts := by
  refine ⟨?_, fun T x ⟨h1, h2, h3⟩ => ?_⟩
  · refine ⟨⟨⟨[List.replicate 1952 0], {0}, fun _ => [], true⟩, List.replicate 1920 0⟩, ⟨by decide, singleton_nonempty 0,
      singleton_subset_iff.2 (mem_range.2 one_pos), fun pk h => ?_⟩,
      fun a ha b hb _ => (mem_singleton.1 ha).trans (mem_singleton.1 hb).symm, List.length_replicate⟩
    obtain rfl := List.mem_singleton.1 h
    obtain ⟨A, hA, -⟩ := Fips204.Twin.matrix_spec Flat.Live.matrix_ends
    exact ⟨List.length_replicate, _, by
      rw [show (Fips204.pkDecode Fips204.ml65 (List.replicate 1952 0)).1 = List.replicate 32 0 by rw [Fips204.pkDecode]; decide +kernel, hA]; rfl⟩
  · obtain ⟨y, hy⟩ : ∃ y, systems.lookup (byte x).val = some y := by
      unfold byte; split_ifs <;> exact ⟨_, rfl⟩
    have hc : x.ct.length = y.digestWords := by
      rw [h3, (byte_facts h1 hy).2, Sys.digestWords]
      by_cases h : y.spare = 0 <;> simp [h]
    obtain ⟨π, U, h⟩ := Flat3.Live.run_accepts (mem_of_lookup hy) (digest_ok (T := T) h1 hy (fun j => x.key (x.index j))
      (fun j i => (x.mu (x.index j)).getD i 0) x.ct)
    obtain ⟨t', h⟩ := h ⟨⟨byte x, none, 0, known x 0⟩, π, fun _ _ => none, fun _ => none⟩ rfl rfl
    refine (ends_named core (·.2.hashes) cv (x := (T, x)) (π := π) ⟨fun c => some (Flat3.Live.hash U c.2), (0 : Val), rfl, U 0, rfl,
      ends_keyed _ _ ?_⟩).imp fun _ h => ⟨π, h⟩
    show Ends _ (verify T x π 0) True
    rw [verify, hy, Option.elim_some, if_pos ⟨h1, h2, hc⟩]
    exact ends_bind'.2 ⟨_, h, by simp [Ends, pure]⟩

end Aggregate.Flat3
