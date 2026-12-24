import MoulinHelped.Counted.Proof.Programs.GameRel
import MoulinHelped.Counted.Proof.Programs.SimForms
open Cost MoulinMajority MoulinHelped.MacField
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

def Near (n : ℕ) (x y : Vals) : Prop := ∀ i < n, x i = y i
def Close (o o' : OutputShares) : Prop := ∀ x, Near (2 ^ 17) (o x) (o' x)
def trim (o : OutputShares) : OutputShares := fun x i => if i < 2 ^ 17 then o x i else 0
theorem close_trim (o : OutputShares) : Close o (trim o) := fun x i e => (if_pos e).symm
section
variable {x y : Vals} {o o' : OutputShares} {t : Task G} {τ : ℕ}
theorem Near.mono (h : Near n x y) (e : m ≤ n) : Near m x y := fun i l => h i (by omega)
theorem Near.skip {p : ℕ × ℕ} (h : Near n x y) (e : p.1 + m ≤ n) (e' : p.2 + m ≤ n) : Near m (MoulinMajority.skip p x) (MoulinMajority.skip p y) := fun i l => by
  simp only [MoulinMajority.skip]; rw [h _ (by omega), h (p.2 + i) (by omega)]
theorem Near.wide (h : Near 8 x y) : MacField.wide x = MacField.wide y := by
  unfold MacField.wide; congr 2 <;> funext c <;> rw [h _ (by omega)]
theorem Near.element {e : ℕ} (h : Near n x y) (l : 8 * e + 8 ≤ n) : MacField.element x e = MacField.element y e := (h.skip (by omega) (by omega)).wide
theorem Near.slot {b k : ℕ} (h : Near n x y) (l : 256 * b + 256 ≤ n) : MoulinHelped.slot (fun g => (x g).1) b k = MoulinHelped.slot (fun g => (y g).1) b k := by
  unfold MoulinHelped.slot; congr 1; funext i; exact congrArg Prod.fst (h _ (by omega))
theorem Close.add (h : Close o o') (y : OutputShares) : Close (o + y) (o' + y) := fun x i e => by simp only [Pi.add_apply, h x i e]
theorem Close.unpart (h : Close o o') : Close (Function.update o .part 0) (Function.update o' .part 0) := fun x i e => by
  by_cases q : x = .part
  · subst q; simp
  · simp only [Function.update_of_ne q, h x i e]
theorem Close.imaged (h : Close o o') (A : Mat) : MoulinHelped.imaged A τ o = MoulinHelped.imaged A τ o' := by
  have : both (fun k => (o (.nonce τ) k).2) = both fun k => (o' (.nonce τ) k).2 :=
    Prod.ext (funext fun k => by simp only [both]; rw [h _ _ (by omega)]) (funext fun k => by simp only [both]; rw [h _ _ (by omega)])
  simp only [MoulinHelped.imaged, imageOf, this]
theorem Close.gvPoint (h : Close o o') (d c) : testShare t d c τ o = testShare t d c τ o' := by
  unfold testShare; dsimp only
  rw [h _ 0 (by decide)]
  refine congrArg (· + _) (congrArg₂ (· + ·) (sum_congr rfl fun k l => ?_) (sum_congr rfl fun k l => ?_)) <;> have := mem_range.1 l
  · rw [h _ k (by omega)]
    rw [sum_congr (s₁ := range 11) rfl fun b q => by have := mem_range.1 q; rw [(h (.nonce τ)).slot (b := b) (k := k) (by omega)]]
  · rw [h _ _ (by omega)]
theorem Close.inner (h : Close o o') (w : Vals) : MoulinHelped.inner (o .macKeys) w = MoulinHelped.inner (o' .macKeys) w := by
  unfold MoulinHelped.inner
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
theorem Close.lifted (h : Close o o') (c) : MoulinHelped.lifted c τ o = MoulinHelped.lifted c τ o' := by
  unfold MoulinHelped.lifted
  rw [show (fun k : Fin (5 * 256) => (o .key k).2) = fun k : Fin (5 * 256) => (o' .key k).2 from funext fun k => by rw [h _ _ (by omega)]]
  exact congrArg (fun z : Fin (5 * 256) → Moulin.Fp => ofP (nth z)) (funext fun k => by rw [h _ _ (by omega)])
end

def Reads : PostCommit G α → Prop
  | .send f k => (∀ o o', Close o o' → (f.body o).sum = (f.body o').sum) ∧ ∀ r l, Reads (k r l)
  | .ask _ k => ∀ y, Reads (k y) | _ => True
theorem Reads.play : ∀ (h : List (Event G Answer)) {p : PostCommit G α}, Reads p → Reads (Programs.play Answer.get h p).1
  | [], p, g => by cases p <;> exact g
  | .reply r l :: h, p, g => by cases p; exacts [g, g, Reads.play h (g.2 r l), g]
  | .answer a :: h, p, g => by cases p; exacts [g, g, g, Reads.play h (g _)]
theorem reads_summed {l : List ℕ} {n : ℕ × ℕ} {x : OutputShares → ℕ → Vals} {st own holds} {k : Vals → PostCommit G α}
    (h : ∀ o o', Close o o' → ∀ τ ∈ l, (∀ g < n.1, (x o τ g).1 = (x o' τ g).1) ∧ ∀ g < n.2, (x o τ g).2 = (x o' τ g).2)
    (h' : ∀ y, Reads (k y)) : Reads (summed l n x st own holds >>= k) := by
  refine ⟨fun o o' e => funext fun i => ?_, fun r _ => h' r.sum⟩
  have A {V : Type} [Zero V] {m : ℕ} {f f' : ℕ → ℕ → V} (q : ∀ τ ∈ l, ∀ g < m, f τ g = f' τ g) (p : i < m * l.length) :
      byAttempt l m f i = byAttempt l m f' i := by
    unfold byAttempt
    cases u : l[i / m]? with
    | none => rfl
    | some τ => exact q τ (List.mem_of_getElem? u) _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt p)))
  exact Prod.ext (ite_congr rfl (A fun τ q => (h o o' e τ q).1) fun _ => rfl) (ite_congr rfl (A fun τ q => (h o o' e τ q).2) fun _ => rfl)
theorem reads_short {t : Task G} (few : #t.signers ≤ 128) (i p m) {ts : List ℕ} (lt : ∀ τ ∈ ts, τ < 32) : Reads (fastSigning t i p ts m) := by
  intro mu
  refine reads_summed (fun o o' e τ _ => by rw [e.imaged]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) fun w pick => ?_
  change Reads (require _ >>= _)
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
theorem reads_going [Fair G] {β} {a : OnlineRun G} {f p i w u} (ha : lateRun β a u) (h : going β (shortKind β G) a.transcript a.party i (.send f p) w)
    {o o' : OutputShares} (e : Close o o') : (f.body o).sum = (f.body o').sum := by
  obtain ⟨_, l, _, _, ⟨pl, ts, y, _, _, _, rfl, -, -, q, -⟩, -, e₂, -⟩ := h
  have := (reads_short ((card_le_card (signers_sub _)).trans (card_old ha.2.2.1.1.2.1)) a.party pl y q.2).play l
  rw [show play Answer.get l _ = _ from e₂] at this
  exact this.1 o o' e
theorem Close.tries {o o' : OutputShares} (h : Close o o') (i j l m r x) : summedTries (i, j, l, m, o, r) x = summedTries (i, j, l, m, o', r) x := by
  have : tryAt (i, j, l, m, o, r) x = tryAt (i, j, l, m, o', r) x := by
    funext τ
    rcases x with _ | _ | ⟨A, img⟩ | _ | _ | _ | _
    case w =>
      have : both (fun k => (o (.nonce τ) k).2) = both fun k => (o' (.nonce τ) k).2 :=
        Prod.ext (funext fun k => by simp only [both]; rw [h _ _ (by omega)]) (funext fun k => by simp only [both]; rw [h _ _ (by omega)])
      simp only [tryAt, imageOf]; rw [this]
    all_goals simp only [tryAt]
  rw [summedTries, this]; rfl
theorem Close.veil {o o' : OutputShares} (h : Close o o') (s : State G) (a u x) : veilAt (shadeOf s a o u) x = veilAt (shadeOf s a o' u) x := by
  have A (y τ) : accs (y, o, τ) = accs (y, o', τ) := by
    unfold accs hot; dsimp only
    rw [sum_congr rfl fun j l => by rw [h _ _ (by have := mem_range.1 (mem_filter.1 l).1; omega)]]
  cases x with
  | release gv => simp only [veilAt, shadeOf]; congr 3; funext b; simp only [shutFlags, A]
  | _ => rfl

theorem trim_foldl {ι : Type} (g : ι → OutputShares) : ∀ (l : List ι) (o : OutputShares),
    trim (l.foldl (fun y j => y + g j) o) = l.foldl (fun y j => trim (y + g j)) (trim o)
  | [], _ => rfl
  | j :: l, o => by
    rw [List.foldl_cons, List.foldl_cons, trim_foldl g l]; congr 1; funext x i; by_cases e : i < 131072 <;> simp [trim, e]
theorem trimMac_made : Made (2 ^ 12) fun g => ∀ E (z : Held (_root_.Cost.both keep (_root_.Cost.both twin keep))),
    Ev E z.w (trim (z.a.1 + z.a.2.1 • z.a.2.2)) keep g (2 ^ 37) :=
  ⟨_, fun E z => (ev_keep fun x => Ev.once (x := (z.a.1 x.a, z.a.2.1, z.a.2.2 x.a)) (r := _root_.Cost.both vals (_root_.Cost.both twin vals))
    (f := fun y i => if i < 2 ^ 17 then y.1 i + y.2.1 * y.2.2 i else 0) (ev_pair Ev.want (ev_pair Ev.want Ev.want)) fun y =>
      ev_vals (ev_upto (N := 2 ^ 17) (by decide)) (by decide) (fun i l => (Ev.want (e := y.a.1 i.a + y.a.2.1 * y.a.2.2 i.a) (r := twin)).as
        fun _ g => by rw [if_pos l]; exact g) fun i l => if_neg (by omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_trimMac {o o' : OutputShares} {y : Twin} {c'' m''} (h : Ev E v o keep c m) (h' : Ev E v y twin c' m') (h'' : Ev E v o' keep c'' m'') :
    Ev E v (trim (o + y • o')) keep (.comp trimMac_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 2 ^ 37 + 1) :=
  (ev_pair h (ev_pair h' h'')).comp fun u p => trimMac_made.spec E ⟨_, u, p⟩
theorem trimTotal_made (g : Code) (b : ℕ) [Sized g b] : Made (b + 2 ^ 14) fun c => ∀ (G : Setup) k E β π [Lends E G k β π] u n
    (z : Held (_root_.Cost.both (seatSet (G := G)) (upto 63))) (x : Party G → OutputShares), (∀ j ∈ z.a.1, Ev E (pair u (code j)) (x j) keep g n) →
    Ev E (pair u z.w) (trim (secretOf z.a.1 z.a.2 x)) keep c (64 * n + 2 ^ 43 + 2 ^ 35 + (2 ^ 14 + 2 ^ 8) * π) :=
  ⟨_, fun G k E β π _ u n z x H => by
    rw [total_eq, trim_foldl, show trim 0 = 0 by funext x i; simp [trim]]
    have L := call1 (f := fun y => least y.1 y.2) (least_made.spec G k E β π) (ev_snd (v := u) z.ok)
    have S {l} (hl : many seat 64 (least z.a.1 z.a.2) l) : seatSet (least z.a.1 z.a.2).toFinset l :=
      ⟨by rw [(code_of_many hl).1]; exact congrArg code (sort_eq_of (sortedLT_sort _).pairwise.take fun _ => List.mem_toFinset).symm,
        (List.toFinset_card_le _).trans (hl.1.trans (by decide))⟩
    have step := fun l (hl : many seat 64 (least z.a.1 z.a.2) l) (y : Held (_root_.Cost.both keep fun j w => seat j w ∧ j ∈ z.a.1)) =>
      ev_trimMac (v := pair (pair (pair u z.w) l) y.w) (evAt (.comp .fst .snd) y.ok.1 rfl)
        (ev_weight (ev_pair (evAt (.comp .snd .fst) (S hl) rfl) (evAt (.comp .snd .snd) y.ok.2.1 rfl)) ((List.toFinset_card_le _).trans hl.1))
        (evAfter (c' := .pair (.comp .fst (.comp .fst .fst)) (.comp .snd .snd)) (y.ok.2.1.1 ▸ H _ y.ok.2.2) rfl)
    refine (L.keep fun l hl => Ev.foldl keep (k := 64) (ev_snd (many.le (k := (least z.a.1 z.a.2).length) ?_ hl.1)) inferInstance (step l hl)).le ?_
    · exact many_mem hl fun j e => (mem_sdiff.1 (mem_sort _ |>.1 (List.mem_of_mem_take e))).1
    · norm_num [nsz]; omega, Sized.out.trans (by norm_num; omega)⟩
def trimShares (y : Twin) (o : OutputShares) : OutputShares := Function.update (trim (0 + y • o)) .part (o .part)
theorem close_shares (t : Task G) (j : Party G) (o : OutputShares) : Close (additiveShares t j o) (trimShares (weightIn t.signers j) (trim o)) := fun x i e => by
  by_cases q : x = .part
  · subst q; simp only [additiveShares, trimShares, if_true, Function.update_self, trim, if_pos e]
  · simp only [additiveShares, trimShares, if_neg q, Function.update_of_ne q, trim, if_pos e, zero_add, Pi.smul_apply]
theorem trimShares_made : Made (2 ^ 13) fun g => ∀ E (z : Held (_root_.Cost.both twin keep)), Ev E z.w (trimShares z.a.1 z.a.2) keep g (2 ^ 37 + 2 ^ 15) :=
  ⟨_, fun E z => by
    have := ev_trimMac (E := E) (v := z.w) (Ev.blank (x := (0 : OutputShares))) (y := z.a.1) (o' := z.a.2) inferInstance inferInstance
    unfold trimShares; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem closing_close [Fair G] {β} {a : OnlineRun G} {f p i w u} (ha : lateRun β a u) (h : going β (shortKind β G) a.transcript a.party i (.send f p) w)
    {T T' : OutputShares} (e : Close T T') (s x) : closing s a f x T = closing s a f x T' := by
  funext y; unfold closing lastAs
  simp only [(e.add y).veil, reads_going ha h (e.add y).unpart]
end MoulinHelped.Counted.Programs.Simulator
