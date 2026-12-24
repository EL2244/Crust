-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateField`.
import MoulinHelped.Adaptive.Counted.Proof.Code.LateTerm
open Common Cost Shared.Gauss Moulin MoulinMajority MoulinHelped.MacField MoulinHelped.Adaptive.MacField
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {t : Task G} {o : OutputShares}

def inRow (l : List ℕ) (n : ℕ × ℕ) (x : ℕ → Vals) : Vals := cut (n.1 * l.length, n.2 * l.length)
  fun k => (byAttempt l n.1 (fun τ g => (x τ g).1) k, byAttempt l n.2 (fun τ g => (x τ g).2) k)
theorem inRow_cut (l : List ℕ) (n : ℕ × ℕ) (x : ℕ → Vals) : inRow l n x = inRow l n fun τ => cut n (x τ) := by
  funext k
  simp only [inRow, cut, byAttempt]
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs with g g' <;> first | rfl | skip
  all_goals exact absurd (Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => by simp [e] at g)) g'
theorem inRow_made : Made (2 ^ 11) fun c => ∀ E (l : List ℕ) (n : ℕ × ℕ) (x : ℕ → Vals) w,
    _root_.Cost.both tried (_root_.Cost.both (_root_.Cost.both (upto 1536) (upto 1536)) (_root_.Cost.both (lower 32 cellsT) any)) (l, n, x, ()) w → Ev E w (inRow l n x) vals c (2 ^ 31) := by
  apply Exists.intro
  refine ⟨fun E l n x w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · unfold inRow byAttempt
      exact ev_valsTo most (fun _ => ev_cell) fun j e =>
        cut_zero ((Nat.mul_le_mul h.2.1.1.2 h.1.1).trans e) ((Nat.mul_le_mul h.2.1.2.2 h.1.1).trans e)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem gate_made : Made (2 ^ 9) fun c => ∀ E (l : List ℕ) (n : ℕ × ℕ) (N N' a b : ℕ) (y : Vals) (own : ℕ → Prop) (holds : Vals → Prop),
    (∀ k, own k ↔ ownAt N a b k) → (∀ v, holds v ↔ ∀ k, ownAt N' a b k → (y k).2 + (v k).2 = 0) → ∀ w,
    _root_.Cost.both tried (_root_.Cost.both (_root_.Cost.both (upto 1536) (upto 1536)) (_root_.Cost.both (upto (2 ^ 16)) (_root_.Cost.both (upto (2 ^ 16)) (_root_.Cost.both (upto 128) (_root_.Cost.both (upto 128) (_root_.Cost.both vals any))))))
      (l, n, N, N', a, b, y, ()) w →
    Ev E w () (fun _ => gated holds fun v => cut (n.1 * l.length, n.2 * l.length) fun k => ((v k).1, if own k then 0 else (v k).2)) c (2 ^ 13) := by
  apply Exists.intro
  refine ⟨fun E l n N N' a b y own holds e e' w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1
    have h5 := var 5 h.2.2.2.2.2.1; have h6 := var 6 h.2.2.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4 h5 h6
    have g1 := Nat.mul_le_mul h.2.1.1.2 h.1.1; have g2 := Nat.mul_le_mul h.2.1.2.2 h.1.1
    apply Ev.le
    · refine ((Ev.wantCode (e := ((n.1 * l.length, n.2 * l.length), N, N', a, b))).two (h6.out E)).as ?_
      rintro _ ⟨_, u, rfl, ⟨rfl, -⟩, g⟩
      exact .inr ⟨_, N, N', a, b, y, u, rfl, ⟨g1.trans (by decide), g2.trans (by decide), h.2.2.1.2, h.2.2.2.1.2, h.2.2.2.2.1.2, h.2.2.2.2.2.1.2⟩, g, e',
        fun v => by simp only [e]⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem playSummed {l : List ℕ} {s : ℕ × ℕ} {x : OutputShares → ℕ → Vals} {st : Step} {own : ℕ → Prop} {holds : Vals → Prop} {f : Vals → PostCommit G γ} {r : _root_.Cost.Rep γ}
    (h : Ev E v (inRow l s (x o)) vals c m) (h' : Ev E v st step c' m') (h'' : Ev E v () (fun _ => gated holds fun v =>
      cut (s.1 * l.length, s.2 * l.length) fun k => ((v k).1, if own k then 0 else (v k).2)) c'' m'')
    (g : ∀ z : _root_.Cost.Held (_root_.Cost.both (common β) (sparse 0 vals) : _root_.Cost.Rep (Broadcast G × (Party G → Vals))), PlaysLate β E t o (pair v z.w) (f z.a.1.sum) r d n) :
    PlaysLate β E t o v (summed l s x st own holds >>= f) r (.ite (Plays.head 1 0) (Plays.next d) (Plays.stay 2
      (.pair (bodyCode c (.num 0) (.pair (.num 0) (.num 0)) (.pair (.num 0) (.num 0)) (.num 0) (.num 0)) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair c' c'')))))))
      (max (m + m' + m'' + 26) n + 23) :=
  Plays.fly (f := fun r _ => f r.sum) ((ev_gatedSent (ev_summed h ev_vals0) ev_echo0 (by simp) (ev_bool false) (ev_bool false) h' h'').le (by omega)) g
theorem step_shut {x : ℕ → Option Fp} [h : Want E v x (fits (2 ^ 24) (table (maybe fp))) c m] :
    Ev E v (Step.release x) step (.pair (.num 5) c) (m + 5) :=
  (h.out.tag 5 fun _ g => ⟨by have := g.2; simp only [Val.size, show Nat.size 5 = 3 by decide]; omega, rfl, g.1⟩).le
    (by rw [show Nat.size 5 = 3 by decide]; omega)
theorem ev_lens (a b : ℕ) (e : a ≤ 1536 ∧ b ≤ 1536 := by decide) : Ev E v (a, b) (_root_.Cost.both (upto 1536) (upto 1536)) (.pair (.num a) (.num b)) 49 :=
  (ev_pair (ev_upto (e.1.trans (by decide))) (ev_upto (e.2.trans (by decide)))).as fun _ q => ⟨⟨q.1.1, e.1⟩, q.2.1, e.2⟩

theorem second_field : Made (2 ^ 13) fun c => ∀ E (A : Mat) (o : OutputShares) w,
    _root_.Cost.both mat (_root_.Cost.both keep any) (A, o, ()) w →
    Ev E w (fun τ => ofQ (imaged A τ o)) (lower 32 cellsT) c (2 ^ 39 + 2 ^ 25) := by
  apply Exists.intro
  refine ⟨fun E A o w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · simp only [imaged]
      apply (calls (nonces_made.spec E A o)).keep; intro u q
      generalize hf : (fun τ => imageOf A fun k => (o (.nonce τ) k).2) = f at q
      simp only [show ∀ τ, (imageOf A fun k => (o (.nonce τ) k).2) = f τ from fun τ => congrFun hf τ]
      have : Has _ f u := ⟨q⟩
      exact ev_low32 fun _ => ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def thirdAt (n τ : ℕ) (o : OutputShares) (s : Fp) (y : Vals) : Vals := cut (1, 8) (ofP (fun _ => s) + ofQ fun k =>
  (skip (512 + 2788 * τ, (8 + 8 * n) * τ) (o .part) k - y k - skip (4 + 1284 * τ, 1536 + (8 + 8 * n) * τ) (o .macKeys) k).2)
theorem thirdAt_made : Made (2 ^ 12) fun c => ∀ E (n τ : ℕ) (o : OutputShares) (s : Fp) (y : Vals) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both (upto 31) (_root_.Cost.both keep (_root_.Cost.both fp (_root_.Cost.both cellsT any)))) (n, τ, o, s, y, ()) w →
    Ev E w (thirdAt n τ o s y) vals c (2 ^ 17) := by
  apply Exists.intro
  refine ⟨fun E n τ o s y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · unfold thirdAt
      exact ev_valsTo 8 (fun _ => ev_cell) fun _ l => cut_zero (le_trans (by decide) l) l
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem third_field : Made (2 ^ 14) fun c => ∀ E (n : ℕ) (o : OutputShares) (s : ℕ → Fp) (l : List ℕ) (y : Vals) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both keep (_root_.Cost.both (lower 32 fp) (_root_.Cost.both tried (_root_.Cost.both cellsT any)))) (n, o, s, l, y, ()) w →
    Ev E w (fun τ => thirdAt n τ o (s τ) (inner (o .macKeys) (skip (0, 1536 * l.idxOf τ) y))) (lower 32 cellsT) c (2 ^ 32 + 2 ^ 23) := by
  apply Exists.intro
  refine ⟨fun E n o s l y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · apply ev_low32; intro j
      apply evHave (x := 1536 * l.idxOf j.a) (r := sized 20) ev_into; intro _
      apply evHave (calls (inner_made.spec E (o .macKeys) y (1536 * l.idxOf j.a))); intro _
      exact (calls (thirdAt_made.spec E n j.a o _ _)).as fun _ q => q.1.1
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)

theorem root_eq : (AdjoinRoot.root _ : K) = ofCoords fun c => if c = 1 then 1 else 0 := by
  rw [Run.Mac.elem4_eq]; simp [Fin.sum_univ_four]
def gapAt (r : Row) (x y : ℕ → Fp) (gv : Fp) (τ : ℕ) (p : Vals) (α : K) : K :=
  ∑ k ∈ range 256, (-12 * (256 : Fp)⁻¹ * slot x 0 (255 - k)) • (ofCoords fun a => (p (512 + 2788 * τ + (377 * a + k))).1) +
    ∑ k ∈ range 128, (-12 * (if k = 0 then 1 else 2) * y k) • (ofCoords fun a => (p (128 * a + k)).1) +
    (ofCoords fun a => (p (512 + 2788 * τ + (377 * a + 256))).1) - gv • α + (ofCoords fun c => if c = 1 then 1 else 0) *
    (∑ j ∈ range 120 with Admitted r gv j, (ofCoords fun a => (p (512 + 2788 * τ + (377 * a + (257 + j)))).1) - α)
theorem gateGap_eq (t : Task G) (x : Chal) (gv : Fp) (τ : ℕ) (o : OutputShares) : testGap t x gv τ o = gapAt t.row (nth fun j => (x j : Fp))
    (nth fun j => (Shared.Gauss.times x (conj x) j : Fp)) gv τ (o .part) (MacField.wide (o .macKeys)).1 := by
  have e : ∀ k ∈ range 128, ((-12 * (if k = 0 then 1 else 2) * nth (Shared.Gauss.times x (conj x)) k : ℤ) : Fp) • (ofCoords fun a => (o .part (128 * a + k)).1) =
      (-12 * (if k = 0 then 1 else 2) * nth (fun j => (Shared.Gauss.times x (conj x) j : Fp)) k) • (ofCoords fun a => (o .part (128 * a + k)).1) := fun k l => by
    have : k < 256 := by have := mem_range.1 l; omega
    refine congrArg (· • _) ?_
    simp only [nth, dif_pos this]; split_ifs <;> push_cast <;> ring
  rw [gapAt, ← root_eq, ← sum_congr rfl e]
  simp only [testGap, depositOf, skip]
theorem gapAt_made : Made (2 ^ 15) fun c => ∀ E (r : Row) (x y : ℕ → Fp) (gv : Fp) (τ : ℕ) (p : Vals) (α : K) w,
    _root_.Cost.both row (_root_.Cost.both cellsP (_root_.Cost.both cellsP (_root_.Cost.both fp (_root_.Cost.both (upto 31) (_root_.Cost.both cellsT (_root_.Cost.both Mac.four any)))))) (r, x, y, gv, τ, p, α, ()) w →
    Ev E w (gapAt r x y gv τ p α) Mac.four c (29 * 2 ^ 26) := by
  apply Exists.intro
  refine ⟨fun E r x y gv τ p α w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; have h5 := var 5 h.2.2.2.2.2.1; have h6 := var 6 h.2.2.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4 h5 h6
    apply Ev.le
    · unfold gapAt
      exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def fourthAt (n τ : ℕ) (o : OutputShares) (s : K) (y : Vals) : Vals := cut (4, 8 * n)
  (MacField.narrow (s - (MacField.wide (skip (4 + 1284 * τ, 1536 + (8 + 8 * n) * τ) (o .macKeys))).1, 0) +
    ofQ fun k => (skip (512 + 2788 * τ, (8 + 8 * n) * τ) (o .part) (8 + k) + y k).2)
theorem fourthAt_made : Made (2 ^ 13) fun c => ∀ E (n τ : ℕ) (o : OutputShares) (s : K) (y : Vals) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both (upto 31) (_root_.Cost.both keep (_root_.Cost.both Mac.four (_root_.Cost.both cellsT any)))) (n, τ, o, s, y, ()) w →
    Ev E w (fourthAt n τ o s y) vals c (2 ^ 23) := by
  apply Exists.intro
  refine ⟨fun E n τ o s y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · unfold fourthAt
      apply (ev_into (e := MacField.narrow (s - (MacField.wide (skip (4 + 1284 * τ, 1536 + (8 + 8 * n) * τ) (o .macKeys))).1, 0)) (r := cellsT)).keep; intro u q
      generalize MacField.narrow _ = z at q
      have : Has _ z u := ⟨q⟩
      have : n ≤ 128 := h.1.2
      refine ev_valsTo 1024 (fun j => (ev_cell (x := (if j.a < 4 then (z j.a).1 else 0,
        if j.a < 8 * n then (z j.a).2 + ((o .part ((8 + 8 * n) * τ + (8 + j.a))).2 + (y j.a).2) else 0))).as fun _ g => ?_)
        fun _ l => cut_zero (by simp only; omega) (by simp only; omega)
      simpa only [cut, ofQ, skip, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_zero] using g
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem fourth_field : Made (2 ^ 16) fun c => ∀ E (r : Row) (n : ℕ) (o : OutputShares) (ch : ℕ → Option Chal) (gs : ℕ → Option Fp) (l : List ℕ) (y : Vals) w,
    _root_.Cost.both row (_root_.Cost.both (upto 128) (_root_.Cost.both keep (_root_.Cost.both chals (_root_.Cost.both (table (maybe fp)) (_root_.Cost.both tried (_root_.Cost.both cellsT any)))))) (r, n, o, ch, gs, l, y, ()) w →
    Ev E w (fun τ => fourthAt n τ o (gapAt r (nth fun j => ((ch τ).getD 0 j : Fp)) (nth fun j => (Shared.Gauss.times ((ch τ).getD 0) (conj ((ch τ).getD 0)) j : Fp))
      ((gs τ).getD 0) τ (o .part) (MacField.wide (o .macKeys)).1) (guardedAt n τ (o .macKeys) (MacField.element y (l.idxOf τ)))) (lower 32 cellsT) c (2 ^ 36 + 2 ^ 34) := by
  apply Exists.intro
  refine ⟨fun E r n o ch gs l y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; have h5 := var 5 h.2.2.2.2.2.1; have h6 := var 6 h.2.2.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4 h5 h6
    apply Ev.le
    · apply ev_low32; intro j
      apply Ev.keep (calls (chosen_made.spec E ch j.a)); intro u p
      generalize (ch j.a).getD 0 = x at p
      have : Has _ x u := ⟨p⟩
      apply evHave (calls (square_made.spec E x)); intro _
      apply evHave (calls (lifted_made.spec E x)); intro _
      apply evHave (calls (lifted_made.spec E (Shared.Gauss.times x (conj x)))); intro _
      apply evHave (calls (gapAt_made.spec E r (nth fun j => (x j : Fp)) (nth fun j => (Shared.Gauss.times x (conj x) j : Fp)) ((gs j.a).getD 0) j.a (o .part)
        (MacField.wide (o .macKeys)).1)); intro _
      apply evHave (calls (guarded_made.spec E n j.a (o .macKeys) (MacField.element y (l.idxOf j.a)))); intro _
      exact (calls (fourthAt_made.spec E n j.a o _ _)).as fun _ q => q.1.1
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def fifthAt (n τ : ℕ) (o : OutputShares) (z : Vec 5 Fq) (y : Vals) : Vals := cut (1280, 0)
  (ofP (nth fun k => ((z k).val : Fp)) + skip (1508, 0) (skip (512 + 2788 * τ, (8 + 8 * n) * τ) (o .part)) + y)
theorem fifthAt_eq (n τ : ℕ) (o : OutputShares) (z : Vec 5 Fq) (y : Vals) : fifthAt n τ o z y = cut (1280, 0)
    (ofP fun k => ((nth z k).val : Fp) + (o .part (512 + 2788 * τ + (1508 + k))).1 + (y k).1) := by
  funext k; simp only [fifthAt, cut, ofP, skip, nth, Pi.add_apply, Prod.fst_add, Nat.not_lt_zero, if_false]
  split_ifs <;> rfl
theorem fifth_field : Made (2 ^ 15) fun c => ∀ E (n : ℕ) (o : OutputShares) (z : ℕ → Vec 5 Fq) (l : List ℕ) (y : Vals) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both keep (_root_.Cost.both (lower 32 (table fq)) (_root_.Cost.both tried (_root_.Cost.both cellsT any)))) (n, o, z, l, y, ()) w →
    Ev E w (fun τ => fifthAt n τ o (z τ) (guardedAt n τ (o .macKeys) (MacField.element y (l.idxOf τ)))) (lower 32 cellsT) c (2 ^ 34) := by
  apply Exists.intro
  refine ⟨fun E n o z l y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · apply ev_low32; intro j
      apply (calls (guarded_made.spec E n j.a (o .macKeys) (MacField.element y (l.idxOf j.a)))).keep; intro u q
      generalize guardedAt n j.a (o .macKeys) (MacField.element y (l.idxOf j.a)) = x at q
      have : Has _ x u := ⟨q⟩
      rw [fifthAt_eq]
      exact (ev_valsTo 1280 (fun _ => ev_cell) fun _ l => cut_zero l (Nat.zero_le _)).as fun _ q => q.1.1
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Late
