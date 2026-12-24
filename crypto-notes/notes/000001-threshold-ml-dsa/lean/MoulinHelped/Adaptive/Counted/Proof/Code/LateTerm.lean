-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateTerm`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgMac
import MoulinHelped.Adaptive.Counted.Proof.Code.LateAsk
import MoulinHelped.Adaptive.Counted.Proof.Code.LateGate
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstBatchTry
open Cost Moulin MoulinMajority MoulinHelped.MacField MoulinHelped.Adaptive.MacField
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
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}

theorem element_skip (a b e : ℕ) (x : Vals) : MacField.element (skip (a, b) x) e = MacField.wide (skip (a + 4 * e, b + 8 * e) x) := by
  simp only [MacField.element, MacField.wide, skip, Nat.add_assoc]
def guardedAt (n τ : ℕ) (g : Vals) (x : MacField.K × MacField.Kq) : Vals :=
  MacField.byCoef (320, n) fun e => MacField.wide (skip (4 + 1284 * τ + 4 * (e + 1), 1536 + (8 + 8 * n) * τ + 8 * (e + 1)) g) * x
theorem guarded_eq (t : Task G) (τ : ℕ) (o : OutputShares) (x : MacField.K × MacField.Kq) : macTimes t τ o x = guardedAt #t.signers τ (o .macKeys) x := by
  simp only [macTimes, macOf, element_skip, guardedAt]
theorem guarded_made : Made (2 ^ 12) fun c => ∀ E (n τ : ℕ) (g : Vals) (x : MacField.K × MacField.Kq) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both (upto 31) (_root_.Cost.both cellsT (_root_.Cost.both Mac.broad any))) (n, τ, g, x, ()) w →
    Ev E w (guardedAt n τ g x) (short 2948) c (21 * 2 ^ 24) := by
  apply Exists.intro
  refine ⟨fun E n τ g x w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; dsimp only at h0 h1 h2 h3
    apply Ev.le
    · have e : n ≤ 128 := h.1.2
      exact Mac.ev_byCoef 320 (ev_pair ((ev_upto (N := 320) (by decide)).as fun _ q => ⟨q.1, by decide⟩) ((h0.out E).as fun _ q => ⟨q.1, by omega⟩))
        le_rfl (by omega) fun _ _ => Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem inner_eq (a : ℕ) (x y : Vals) :
    inner x (skip (0, a) y) = MacField.narrow (0, ∑ e ∈ range 192, (MacField.element x e).2 * (MacField.wide (skip (0 + 4 * e, a + 8 * e) y)).2) := by
  simp only [inner, element_skip]
theorem skip_zero (y : Vals) : skip (0, 0) y = y := by funext j; simp [skip]
theorem inner_made : Made (2 ^ 13) fun c => ∀ E (x y : Vals) (a : ℕ) w,
    _root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both (sized 20) any)) (x, y, a, ()) w →
    Ev E w (inner x (skip (0, a) y)) (short 8) c (2 ^ 27) := by
  apply Exists.intro
  refine ⟨fun E x y a w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · rw [inner_eq]
      exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)

def slotted (r : Row) (d : ℕ → Fp) (nx u : Vals) : ℕ → Fp := below 256 fun k =>
  (u k).1 + ∑ b ∈ range 11, (if b < 5 then (r.sc1 : Fp) else r.sc2) * slot d b (255 - k) * slot (fun g => (nx g).1) b k
theorem slotted_made : Made (2 ^ 14) fun c => ∀ E (r : Row) (d : ℕ → Fp) (nx u : Vals) w,
    _root_.Cost.both row (_root_.Cost.both cellsP (_root_.Cost.both cellsT (_root_.Cost.both cellsT any))) (r, d, nx, u, ()) w →
    Ev E w (slotted r d nx u) cellsP c (34 * 2 ^ 30) := by
  apply Exists.intro
  refine ⟨fun E r d nx u w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; dsimp only at h0 h1 h2 h3
    apply Ev.le
    · exact ev_table (N := 256) (n := 256) Ev.want (fun i l => by rw [slotted, below, if_pos l]; exact ev_fp Ev.wantCode)
        fun i l => by rw [slotted, below, if_neg (not_lt.2 l)]; exact Blank.out
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def productsOf (g : Vals) (s : ℕ → Fp) (coin x y : Vals) : Vals := cat (1508, 8)
  (ofP (fun k => (g (k / 377)).1 * if k % 377 < 256 then s (k % 377) else (coin (k % 377 - 256)).1) + x) y
theorem tryProducts_eq (t : Task G) (p : ReadyBatch) (o : OutputShares) (τ : ℕ) : attemptProducts t p o τ = productsOf (o .macKeys) (slotted t.row p.maskedKey (o (.nonce τ)) (o (.cross τ)))
    (o (.noise τ)) (inner (o .macKeys) (skip (0, 0) (ofQ (imaged p.A τ o))))
    (guardedAt #t.signers τ (o .macKeys) (MacField.wide (skip (4 + 1284 * τ, 1536 + (8 + 8 * #t.signers) * τ) (o .macKeys)))) := by
  have e (k : ℕ) : authenticated t p.maskedKey τ o (k % 377) = if k % 377 < 256 then slotted t.row p.maskedKey (o (.nonce τ)) (o (.cross τ)) (k % 377) else (o (.noise τ) (k % 377 - 256)).1 := by
    simp only [authenticated, slotted, below]; split_ifs <;> rfl
  rw [skip_zero, ← guarded_eq]
  simp only [attemptProducts, productsOf, e, macOf]
theorem productsOf_made : Made (2 ^ 12) fun c => ∀ E (g : Vals) (s : ℕ → Fp) (coin x y : Vals) w,
    _root_.Cost.both cellsT (_root_.Cost.both cellsP (_root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both (short 2948) any)))) (g, s, coin, x, y, ()) w →
    Ev E w (productsOf g s coin x y) vals c (2 ^ 26) := by
  apply Exists.intro
  refine ⟨fun E g s coin x y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · unfold productsOf
      exact ev_valsTo 4456 (fun _ => ev_cell) fun j l => by
        have e : ∀ i, 2948 ≤ i → y i = 0 := h.2.2.2.2.1.2
        simp only [cat]; rw [if_neg (by omega), if_neg (by omega), e _ (by omega), e _ (by omega)]
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem ev_below32 {S : Type} [AddCommGroup S] {f : ℕ → S} {r : _root_.Cost.Rep S} [z : Blank r 0] (h : ∀ i : Held (upto 31), Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v (below 32 f) (table r) (fill (.num 32) c) (32 * (m + 52) + 17) :=
  (ev_table (N := 32) (j := 7) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ (fun i e => (h ⟨i.a, i.w, i.ok.1, Nat.le_of_lt_succ e⟩).as fun _ q => by
    rwa [below, if_pos e]) fun i e => by rw [below, if_neg (not_lt.2 e)]; exact z.out).le (by rw [show Nat.size 32 = 6 by decide])
theorem products_made : Made (2 ^ 15 + 2 ^ 14) fun c => ∀ E (G : Setup) (t : Task G) (p : ReadyBatch) (o : OutputShares) w,
    _root_.Cost.both row (_root_.Cost.both (upto 128) (_root_.Cost.both pool (_root_.Cost.both keep any))) (t.row, #t.signers, p, o, ()) w →
    Ev E w (below 32 (attemptProducts t p o)) (table cellsT) c (13 * 2 ^ 37) := by
  apply Exists.intro
  refine ⟨fun E G t p o w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; dsimp only at h0 h1 h2 h3
    rw [funext (tryProducts_eq t p o)]
    simp only [imaged]
    generalize t.row = r at h0
    generalize #t.signers = n at h1
    apply Ev.le
    · apply (calls (nonces_made.spec E p.A o)).keep; intro u q
      generalize hf : (fun τ => imageOf p.A fun k => (o (.nonce τ) k).2) = f at q
      simp only [show ∀ τ, (imageOf p.A fun k => (o (.nonce τ) k).2) = f τ from fun τ => congrFun hf τ]
      have : Has _ f u := ⟨q⟩
      apply ev_below32; intro j
      apply evHave (calls (slotted_made.spec E r p.maskedKey (o (.nonce j.a)) (o (.cross j.a)))); intro _
      apply evHave (x := ofQ (nth (f j.a))) (r := cellsT) ev_into; intro _
      apply evHave (ev_num 0 20); intro _
      apply evHave (calls (inner_made.spec E (o .macKeys) (ofQ (nth (f j.a))) 0)); intro _
      apply evHave (calls (guarded_made.spec E n j.a (o .macKeys) (MacField.wide (skip (4 + 1284 * j.a, 1536 + (8 + 8 * n) * j.a) (o .macKeys))))); intro _
      exact (calls (productsOf_made.spec E _ _ _ _ _)).as fun _ q => q.1.1
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def termAt (n K : ℕ) (s : Twin) (o : OutputShares) (y : ℕ → Vals) : Vals := cut (512 + 2788 * K, (8 + 8 * n) * K)
  (s • cat (512, 0) (ofP fun k => (o .macKeys (k / 128)).1 * (o .key (2816 + k % 128)).1)
    (fun k => ((y (k / 2788) (k % 2788)).1, (y (k / (8 + 8 * n)) (k % (8 + 8 * n))).2)) + o .pad)
theorem term_eq (t : Task G) (i : Party G) (p : ReadyBatch) (o : OutputShares) (e : t.attempts ≤ 32) :
    depositShare t i p o = termAt #t.signers t.attempts (weightIn t.dealers.toFinset i) o (below 32 (attemptProducts t p o)) := by
  funext j
  simp only [depositShare, termAt, depositProducts, cut, cat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul,
    Prod.snd_mul, below, Nat.not_lt_zero, if_false, Nat.sub_zero]
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs with g g' g'' <;> first | rfl | omega | skip
  exact absurd (Nat.div_lt_of_lt_mul (g.trans_le (Nat.mul_le_mul_left _ e))) g'
theorem termAt_made : Made (2 ^ 13) fun c => ∀ E (n K : ℕ) (s : Twin) (o : OutputShares) (y : ℕ → Vals) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both (upto 32) (_root_.Cost.both twin (_root_.Cost.both keep (_root_.Cost.both (table cellsT) any)))) (n, K, s, o, y, ()) w →
    Ev E w (termAt n K s o y) vals c (2 ^ 32) := by
  apply Exists.intro
  refine ⟨fun E n K s o y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1
    dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · unfold termAt
      exact ev_valsTo 89728 (fun _ => ev_cell) fun j l => by
        have : n ≤ 128 := h.1.2; have : K ≤ 32 := h.2.1.2
        exact cut_zero (by simp only; omega) ((Nat.mul_le_mul (show 8 + 8 * n ≤ 1032 by omega) this).trans (by omega))
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Late
