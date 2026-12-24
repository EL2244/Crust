import MoulinHelped.Adaptive.Counted.Proof.RoundBase
/-! # A message of a round reads the first values of each output alone -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common Simulator Safe
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
open MoulinHelped.MacField
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

def Near (n : ℕ) (x y : Vals) : Prop := ∀ i < n, x i = y i
def Close (o o' : OutputShares) : Prop := ∀ x, Near (2 ^ 17) (o x) (o' x)
def trim (o : OutputShares) : OutputShares := fun x i => if i < 2 ^ 17 then o x i else 0
section
variable {x y : Vals} {o o' : OutputShares} {t : Task G} {τ : ℕ}
theorem Near.mono (h : Near n x y) (e : m ≤ n) : Near m x y := fun i l => h i (by omega)
theorem Near.skip {p : ℕ × ℕ} (h : Near n x y) (e : p.1 + m ≤ n) (e' : p.2 + m ≤ n) : Near m (MoulinMajority.skip p x) (MoulinMajority.skip p y) := fun i l => by
  simp only [MoulinMajority.skip]; rw [h _ (by omega), h (p.2 + i) (by omega)]
theorem Near.wide (h : Near 8 x y) : MacField.wide x = MacField.wide y := by
  unfold MacField.wide; congr 2 <;> funext c <;> rw [h _ (by omega)]
theorem Near.element {e : ℕ} (h : Near n x y) (l : 8 * e + 8 ≤ n) : MacField.element x e = MacField.element y e := (h.skip (by omega) (by omega)).wide
theorem Near.slot {b k : ℕ} (h : Near n x y) (l : 256 * b + 256 ≤ n) : MoulinHelped.Adaptive.slot (fun g => (x g).1) b k = MoulinHelped.Adaptive.slot (fun g => (y g).1) b k := by
  unfold MoulinHelped.Adaptive.slot; congr 1; funext i; exact congrArg Prod.fst (h _ (by omega))
theorem Close.imaged (h : Close o o') (A : Mat) : MoulinHelped.Adaptive.imaged A τ o = MoulinHelped.Adaptive.imaged A τ o' := by
  have : both (fun k => (o (.nonce τ) k).2) = both fun k => (o' (.nonce τ) k).2 :=
    Prod.ext (funext fun k => by simp only [both]; rw [h _ _ (by omega)]) (funext fun k => by simp only [both]; rw [h _ _ (by omega)])
  simp only [MoulinHelped.Adaptive.imaged, imageOf, this]
theorem Close.gvPoint (h : Close o o') (d c) : testShare t d c τ o = testShare t d c τ o' := by
  unfold testShare; dsimp only
  rw [h _ 0 (by decide)]
  refine congrArg (· + _) (congrArg₂ (· + ·) (sum_congr rfl fun k l => ?_) (sum_congr rfl fun k l => ?_)) <;> have := mem_range.1 l
  · rw [h _ k (by omega)]
    rw [sum_congr (s₁ := range 11) rfl fun b q => by have := mem_range.1 q; rw [(h (.nonce τ)).slot (b := b) (k := k) (by omega)]]
  · rw [h _ _ (by omega)]
theorem Close.inner (h : Close o o') (w : Vals) : MoulinHelped.Adaptive.inner (o .macKeys) w = MoulinHelped.Adaptive.inner (o' .macKeys) w := by
  unfold MoulinHelped.Adaptive.inner
  exact congrArg (fun z => MacField.narrow (0, z)) (sum_congr rfl fun e l => by have := mem_range.1 l; rw [(h _).element (by omega)])
variable (few : #t.signers ≤ 128) (lt : τ < 32)
include few lt
theorem Close.guardOf (h : Close o o') : Near 4096 (macOf t τ o) (macOf t τ o') :=
  have := Nat.mul_le_mul (show 8 + 8 * #t.signers ≤ 1032 by omega) (show τ ≤ 31 by omega)
  (h _).skip (by dsimp only; omega) (by dsimp only; omega)
theorem Close.termOf (h : Close o o') : Near 4096 (depositOf t τ o) (depositOf t τ o') :=
  have := Nat.mul_le_mul (show 8 + 8 * #t.signers ≤ 1032 by omega) (show τ ≤ 31 by omega)
  (h _).skip (by dsimp only; omega) (by dsimp only; omega)
theorem Close.guarded (h : Close o o') (z) : Near (8 * #t.signers) (macTimes t τ o z) (macTimes t τ o' z) ∧
    ∀ k, (macTimes t τ o z k).1 = (macTimes t τ o' z k).1 := by
  have A (k) : (macTimes t τ o z k).1 = (macTimes t τ o' z k).1 := by
    have := Nat.mod_lt k (show 0 < 320 by decide)
    simp only [macTimes, MacField.byCoef, cut]; rw [(h.guardOf few lt).element (by omega)]
  refine ⟨fun k l => Prod.ext (A k) ?_, A⟩
  have := Nat.mod_lt k (show 0 < #t.signers by omega)
  simp only [macTimes, MacField.byCoef, cut]; rw [(h.guardOf few lt).element (e := k % #t.signers + 1) (by omega)]
theorem Close.gateGap (h : Close o o') (c gv) : testGap t c gv τ o = testGap t c gv τ o' := by
  have X (k) (l : k < 377) : (ofCoords fun a => (depositOf t τ o (377 * a + k)).1) =
      ofCoords fun a => (depositOf t τ o' (377 * a + k)).1 :=
    congrArg _ (funext fun a => by rw [h.termOf few lt _ (by omega)])
  unfold testGap; dsimp only
  rw [((h .macKeys).mono (by decide)).wide, X 256 (by decide), sum_congr rfl fun k l => by rw [X k (by have := mem_range.1 l; omega)],
    sum_congr (s₁ := range 128) rfl fun k l => congrArg (_ • ofCoords ·) (funext fun a => by
      rw [h .part _ (by have := mem_range.1 l; omega)]),
    sum_congr (s₁ := filter _ _) rfl fun k l => X (257 + k) (by have := mem_range.1 (mem_filter.1 l).1; omega)]
omit few lt in
theorem Close.lifted (h : Close o o') (c) : MoulinHelped.Adaptive.lifted c τ o = MoulinHelped.Adaptive.lifted c τ o' := by
  unfold MoulinHelped.Adaptive.lifted
  rw [show (fun k : Fin (5 * 256) => (o .key k).2) = fun k : Fin (5 * 256) => (o' .key k).2 from funext fun k => by rw [h _ _ (by omega)]]
  exact congrArg (fun z : Fin (5 * 256) → Moulin.Fp => ofP (nth z)) (funext fun k => by rw [h _ _ (by omega)])
end

def Blind : PostCommit G α → Prop
  | .send f k => (∀ o o', Close o o' → (f.body o).sum = (f.body o').sum) ∧ ∀ r l, Blind (k r l)
  | .ask _ k => ∀ y, Blind (k y) | _ => True
theorem Blind.play : ∀ (h : List (Event G Answer)) {p : PostCommit G α}, Blind p → Blind (Code.play Answer.get h p).1
  | [], p, g => by cases p <;> exact g
  | .reply r l :: h, p, g => by cases p; exacts [g, g, Blind.play h (g.2 r l), g]
  | .answer a :: h, p, g => by cases p; exacts [g, g, g, Blind.play h (g _)]
theorem reads_summed {l : List ℕ} {n : ℕ × ℕ} {x : OutputShares → ℕ → Vals} {st own holds} {k : Vals → PostCommit G α}
    (h : ∀ o o', Close o o' → ∀ τ ∈ l, (∀ g < n.1, (x o τ g).1 = (x o' τ g).1) ∧ ∀ g < n.2, (x o τ g).2 = (x o' τ g).2)
    (h' : ∀ y, Blind (k y)) : Blind (summed l n x st own holds >>= k) := by
  refine ⟨fun o o' e => funext fun i => ?_, fun r _ => h' r.sum⟩
  have A {V : Type} [Zero V] {m : ℕ} {f f' : ℕ → ℕ → V} (q : ∀ τ ∈ l, ∀ g < m, f τ g = f' τ g) (p : i < m * l.length) :
      byAttempt l m f i = byAttempt l m f' i := by
    unfold byAttempt
    cases u : l[i / m]? with
    | none => rfl
    | some τ => exact q τ (List.mem_of_getElem? u) _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt p)))
  exact Prod.ext (ite_congr rfl (A fun τ q => (h o o' e τ q).1) fun _ => rfl) (ite_congr rfl (A fun τ q => (h o o' e τ q).2) fun _ => rfl)
theorem reads_short {t : Task G} (few : #t.signers ≤ 128) (i p m) {ts : List ℕ} (lt : ∀ τ ∈ ts, τ < 32) : Blind (fastSigning t i p ts m) := by
  intro mu
  refine reads_summed (fun o o' e τ _ => by rw [e.imaged]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) fun w pick => ?_
  change Blind (require _ >>= _)
  unfold require; split_ifs
  swap; · trivial
  have lt' {q : ℕ → Bool} (τ) (e : τ ∈ ts.filter q) := lt τ (List.mem_filter.1 e).1
  refine reads_summed (fun o o' e τ q => ⟨fun g _ => ?_, fun g l => ?_⟩) fun x => reads_summed (fun o o' e τ q => ⟨fun g _ => ?_, fun g l => ?_⟩)
    fun y => reads_summed (fun o o' e τ q => ⟨fun g l => ?_, fun g l => absurd l (Nat.not_lt_zero _)⟩) fun _ => trivial
  · simp only [Pi.add_apply, Prod.fst_add, ofP, ofQ, e.gvPoint]
  · simp only [Pi.add_apply, Prod.snd_add, ofP, ofQ, e.inner]
    rw [e.termOf few (lt' τ q) g (by omega), e.guardOf few (lt' τ q) g (by omega)]
  · simp only [Pi.add_apply, Prod.fst_add, ofQ, e.gateGap few (lt' τ q), ((e.guardOf few (lt' τ q)).mono (by decide)).wide]
  · simp only [Pi.add_apply, Prod.snd_add, ofQ, e.gateGap few (lt' τ q), ((e.guardOf few (lt' τ q)).mono (by decide)).wide]
    rw [e.termOf few (lt' τ q) _ (by omega), (e.guarded few (lt' τ q) _).1 g l]
  · simp only [Pi.add_apply, Prod.fst_add, e.lifted, skip]
    rw [e.termOf few (lt' τ q) _ (by omega), (e.guarded few (lt' τ q) _).2 g]
theorem reads_speaks [Fair G] {β} {d : Transcript G} {j f w} (ok : d.task.Ok) (h : speaks β d j f w) {o o' : OutputShares} (e : Close o o') :
    (f.body o).sum = (f.body o').sum := by
  obtain ⟨_, -, -, _, _, _, l, _, _, ⟨pl, ts, y, _, _, _, rfl, -, -, q, -⟩, -, e₂, -⟩ := h
  have := (reads_short (card_signers' ok).2 j pl y q.2).play l
  rw [show play Answer.get l _ = _ from e₂] at this
  exact this.1 o o' e
theorem trimMac_made : Made (2 ^ 12) fun g => ∀ E (z : Held (Cost.both keep (Cost.both twin keep))),
    Ev E z.w (trim (z.a.1 + z.a.2.1 • z.a.2.2)) keep g (2 ^ 37) :=
  ⟨_, fun E z => (ev_keep fun x => Ev.once (x := (z.a.1 x.a, z.a.2.1, z.a.2.2 x.a)) (r := Cost.both vals (Cost.both twin vals))
    (f := fun y i => if i < 2 ^ 17 then y.1 i + y.2.1 * y.2.2 i else 0) (ev_pair Ev.want (ev_pair Ev.want Ev.want)) fun y =>
      ev_vals (ev_upto (N := 2 ^ 17) (by decide)) (by decide) (fun i l => (Ev.want (e := y.a.1 i.a + y.a.2.1 * y.a.2.2 i.a) (r := twin)).as
        fun _ g => by rw [if_pos l]; exact g) fun i l => if_neg (by omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_trimMac {o o' : OutputShares} {y : Twin} {c'' m''} (h : Ev E v o keep c m) (h' : Ev E v y twin c' m') (h'' : Ev E v o' keep c'' m'') :
    Ev E v (trim (o + y • o')) keep (.comp trimMac_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 2 ^ 37 + 1) :=
  (ev_pair h (ev_pair h' h'')).comp fun u p => trimMac_made.spec E ⟨_, u, p⟩
def trimShares (y : Twin) (o : OutputShares) : OutputShares := Function.update (trim (0 + y • o)) .part (o .part)
theorem close_shares (t : Task G) (j : Party G) (o : OutputShares) : Close (additiveShares t j o) (trimShares (weightIn t.signers j) (trim o)) := fun x i e => by
  by_cases q : x = .part
  · subst q; simp only [additiveShares, trimShares, if_true, Function.update_self, trim, if_pos e]
  · simp only [additiveShares, trimShares, if_neg q, Function.update_of_ne q, trim, if_pos e, zero_add, Pi.smul_apply]
theorem trimShares_made : Made (2 ^ 13) fun g => ∀ E (z : Held (Cost.both twin keep)), Ev E z.w (trimShares z.a.1 z.a.2) keep g (2 ^ 37 + 2 ^ 15) :=
  ⟨_, fun E z => by
    have := ev_trimMac (E := E) (v := z.w) (Ev.blank (x := (0 : OutputShares))) (y := z.a.1) (o' := z.a.2) inferInstance inferInstance
    unfold trimShares; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
