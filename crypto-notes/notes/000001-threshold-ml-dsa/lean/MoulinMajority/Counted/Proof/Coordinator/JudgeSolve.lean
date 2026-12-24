import MoulinMajority.Counted.Proof.Programs.AlgVals
import MoulinMajority.Proof.RunCopyDecode
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Judge
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
variable {α β K : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N : ℕ}

theorem ev_rounds {f : ℕ → β} (S : ℕ → _root_.Cost.Rep β) (hn : Ev E v n (upto N) d j) (h₀ : Ev E v (f 0) (S 0) c' m')
    (h : ∀ i : Held (upto N), i.a < n → ∀ u, S i.a (f i.a) u → Ev E (pair (pair v i.w) u) (f (i.a + 1)) (S (i.a + 1)) c m) :
    Ev E v (f n) (S n) (upToBy d c' c) (N * (m + 2 * N.size + 17) + m' + j + 9) :=
  Ev.upToBy (fun i => S i (f i)) hn h₀ (fun _ => id) (fun i e u p => (h ⟨i, num i, rfl, e.le.trans hn.most⟩ e u p).as fun _ => id) fun _ => id

class Arith (K : Type) [_root_.Field K] [Data K] (add mul sub inv : outParam Code) : Prop extends Inj K where
  (zero : code (0 : K) = num 0) (one : code (1 : K) = num 1)
  evAdd : ∀ E (z : Held (_root_.Cost.both (sized 45) (sized 45) : _root_.Cost.Rep (K × K))), Ev E z.w (z.a.1 + z.a.2) (sized 45) add (2 ^ 13)
  evMul : ∀ E (z : Held (_root_.Cost.both (sized 45) (sized 45) : _root_.Cost.Rep (K × K))), Ev E z.w (z.a.1 * z.a.2) (sized 45) mul (2 ^ 13)
  evSub : ∀ E (z : Held (_root_.Cost.both (sized 45) (sized 45) : _root_.Cost.Rep (K × K))), Ev E z.w (z.a.1 - z.a.2) (sized 45) sub (2 ^ 13)
  evInv : ∀ E (z : Held (sized 45 : _root_.Cost.Rep K)), Ev E z.w z.a⁻¹ (sized 45) inv (2 ^ 20)
variable [_root_.Field K] [Data K] {cA cM cS cI : Code} [A : Arith K cA cM cS cI]
abbrev el : _root_.Cost.Rep K := sized 45
def arr : _root_.Cost.Rep (Array K) := fun x => table el (rd x)
include A in
theorem el_zero : el (0 : K) (num 0) := ⟨A.zero.symm, by decide⟩
section
variable {x y : K} {z : Array K}
local instance : Ev E v (0 : K) el (.num 0) 1 := ⟨_, _, rfl, el_zero, le_rfl⟩
local instance : Ev E v (1 : K) el (.num 1) 2 := ⟨_, _, rfl, ⟨A.one.symm, by decide⟩, by decide⟩
local instance [h : Ev E v x el c m] [h' : Ev E v y el c' m'] :
    Ev E v (x + y) el (.comp cA (.pair c c')) (m + m' + 1 + 2 ^ 13 + 1) := call2 (f := (· + ·)) (A.evAdd E) h h'
local instance [h : Ev E v x el c m] [h' : Ev E v y el c' m'] :
    Ev E v (x * y) el (.comp cM (.pair c c')) (m + m' + 1 + 2 ^ 13 + 1) := call2 (f := (· * ·)) (A.evMul E) h h'
local instance [h : Ev E v x el c m] [h' : Ev E v y el c' m'] :
    Ev E v (x - y) el (.comp cS (.pair c c')) (m + m' + 1 + 2 ^ 13 + 1) := call2 (f := (· - ·)) (A.evSub E) h h'
local instance [h : Ev E v x el c m] : Ev E v x⁻¹ el (.comp cI c) (m + 2 ^ 20 + 1) := call1 (f := (·⁻¹)) (A.evInv E) h
local instance [h : Ev E v (0 - x) el c m] : Ev E v (-x) el c m := zero_sub x ▸ h
local instance : Muls (el (K := K)) el (.num 1) 2 cM (2 ^ 13) := ⟨inferInstance, fun _ _ => inferInstance, A.evMul⟩
instance evRd [h : Ev E v z arr c m] [h' : Ev E v n (sized b) c' m'] : Ev E v (rd z n) el (ap .get c c') (m + m' + 1 + 2 * b + 1) :=
  h.op .get h' fun _ _ u u' => ⟨u'.1 ▸ u n, Nat.mul_le_mul_left 2 u'.2⟩
instance evTab {f : ℕ → K} [hn : Up E v n N d j] [h : ∀ i : Held (upto N), Ev E (pair v i.w) (f i.a) el c m] :
    Ev E v (tab n f) arr (fill d c) (N * (m + 4 * N.size + 28) + j + 10) :=
  (ev_table (f := rd (tab n f)) (r := el) hn.ev (fun i l => (h i).as fun _ u => by rw [rd_tab, if_pos l]; exact u) fun i l => by
    rw [rd_tab, if_neg (not_lt.2 l)]; exact el_zero).as fun _ => id

variable [Sized cA 400] [Sized cM 400] [Sized cS 400] [Sized cI 400]
include A
def scaled (N : ℕ) (u : K) (x : Array K) : Array K := tab (N + 1) fun c => u * rd x c
def lessRow (N k : ℕ) (row x : Array K) : Array K := tab (N + 1) fun c => rd x c - rd x k * rd row c
abbrev col : _root_.Cost.Rep ℕ := upto 128
theorem scaled_made : Made 1000 fun g => ∀ E (z : Held (_root_.Cost.both col (_root_.Cost.both el arr) : _root_.Cost.Rep (ℕ × K × Array K))),
    Ev E z.w (scaled z.a.1 z.a.2.1 z.a.2.2) arr g (2 ^ 21) :=
  ⟨_, fun _ _ => Ev.le (by unfold scaled; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem lessRow_made : Made 1500 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both col col) (_root_.Cost.both arr arr) : _root_.Cost.Rep ((ℕ × ℕ) × Array K × Array K))),
    Ev E z.w (lessRow z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) arr g (2 ^ 22) :=
  ⟨_, fun _ _ => Ev.le (by unfold lessRow; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev Rows (K : Type) := List (Array K) × List (ℕ × Array K)
abbrev rowsOf (i : ℕ) : _root_.Cost.Rep (Rows K) := _root_.Cost.both (many arr 128) (many (_root_.Cost.both col arr) i)
def clear (N k : ℕ) (st : Rows K) (row : Array K) : Rows K :=
  (st.1.map (lessRow N k row), st.2.map (fun d => (d.1, lessRow N k row d.2)) ++ [(k, row)])
theorem step_eq [DecidableEq K] (st : Rows K) : solveStepC (·⁻¹) N k st =
    (st.1.find? fun row => ¬ rd row k = 0).elim st fun row => clear N k st (scaled N (rd row k)⁻¹ row) := by
  unfold solveStepC; cases st.1.find? fun row => ¬ rd row k = 0 <;> rfl
theorem clear_made : Made 4000 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both col col) (_root_.Cost.both (rowsOf 128) arr) : _root_.Cost.Rep ((ℕ × ℕ) × Rows K × Array K))),
    Ev E z.w (clear z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (rowsOf 129) g (2 ^ 31) :=
  ⟨_, fun E _ => by
    have less {v N k z y c m} [h : Want E v ((N, k), z, y) (_root_.Cost.both (_root_.Cost.both col col) (_root_.Cost.both arr arr)) c m] :=
      h.out.once (f := fun z : (ℕ × ℕ) × Array K × Array K => lessRow z.1.1 z.1.2 z.2.1 z.2.2) (lessRow_made.spec E)
    dsimp only at less
    exact Ev.le (Ev.into' (by unfold clear; infer_instance)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable [DecidableEq K]
theorem step_made : Made 7000 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both col col) (rowsOf 128) : _root_.Cost.Rep ((ℕ × ℕ) × Rows K))),
    Ev E z.w (solveStepC (·⁻¹) z.a.1.1 z.a.1.2 z.a.2) (rowsOf 129) g (2 ^ 31 + 2 ^ 23) :=
  ⟨_, fun E z => by
    rw [step_eq]
    have h := fun y : Held (arr : _root_.Cost.Rep (Array K)) =>
      have h := (Ev.want : Ev E (pair z.w y.w) (z.a.1.1, (rd y.a z.a.1.2)⁻¹, y.a) (_root_.Cost.both col (_root_.Cost.both el arr)) _ _).once
        (f := fun z => scaled z.1 z.2.1 z.2.2) (scaled_made.spec E)
      (Ev.want : Ev E (pair z.w y.w) (z.a.1, z.a.2, scaled z.a.1.1 (rd y.a z.a.1.2)⁻¹ y.a) _ _ _).once
        (f := fun z => clear z.1.1 z.1.2 z.2.1 z.2.2) (clear_made.spec E)
    exact (Ev.caseOption (fun o : Option (Array K) => o.elim z.a.2 fun row => clear z.a.1.1 z.a.1.2 z.a.2 (scaled z.a.1.1 (rd row z.a.1.2)⁻¹ row))
      Ev.want (Ev.into' (inferInstance : Ev E z.w z.a.2 _ _ _)) h).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem step_length (st : Rows K) : (solveStepC (·⁻¹) N k st).2.length ≤ st.2.length + 1 := by
  rw [step_eq]; cases st.1.find? fun row => ¬ rd row k = 0 <;> simp [clear]
def reduced (N : ℕ) (rows : List (Array K)) (i : ℕ) : Rows K := (List.range i).foldl (fun st k => solveStepC (·⁻¹) N k st) (rows, [])
theorem reduced_made : Made 8000 fun g => ∀ E (z : Held (_root_.Cost.both col (many arr 128) : _root_.Cost.Rep (ℕ × List (Array K)))),
    Ev E z.w (reduced z.a.1 z.a.2 z.a.1) (rowsOf 128) g (2 ^ 38 + 2 ^ 31) :=
  ⟨_, fun E z => by
    have hn : Ev E z.w z.a.1 col _ _ := Ev.want
    have h := fun (i : Held col) (y : Held (rowsOf 128 : _root_.Cost.Rep (Rows K))) =>
      (Ev.want : Ev E (pair (pair z.w i.w) y.w) ((z.a.1, i.a), y.a) _ _ _).once
        (f := fun z => solveStepC (·⁻¹) z.1.1 z.1.2 z.2) (step_made.spec E)
    exact ((ev_rounds (f := reduced z.a.1 z.a.2) rowsOf hn (Ev.into' (inferInstance : Ev E z.w (z.a.2, ([] : List (ℕ × Array K))) _ _ _))
      fun i e u p => (h i ⟨_, u, p.1, p.2.le (p.2.1.trans i.ok.2)⟩).as fun _ q => by
        rw [reduced, List.range_succ, List.foldl_append]
        exact ⟨q.1, q.2.le ((step_length _).trans (Nat.succ_le_succ p.2.1))⟩).as
      fun _ p => And.intro p.1 (p.2.le (p.2.1.trans hn.most))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def solved (N : ℕ) (st : Rows K) : Option (Array K) :=
  if ∀ row ∈ st.1, ∀ c, c < N + 1 → rd row c = 0 then some (tab N fun k => (st.2.find? fun d => d.1 = k).elim 0 fun d => rd d.2 N) else none
theorem solve_eq (rows : List (Array K)) : solveC (·⁻¹) N rows = solved N (reduced N rows N) := by
  unfold solveC solved reduced
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  congr 3; funext k; cases List.find? _ _ <;> rfl
theorem solved_made : Made 1000 fun g => ∀ E (z : Held (_root_.Cost.both col (rowsOf 128) : _root_.Cost.Rep (ℕ × Rows K))),
    Ev E z.w (solved z.a.1 z.a.2) (maybe arr) g (2 ^ 23) :=
  ⟨_, fun _ _ => Ev.le (Ev.into' (by unfold solved; infer_instance)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem solve_made : Made 10000 fun g => ∀ E (z : Held (_root_.Cost.both col (many arr 128) : _root_.Cost.Rep (ℕ × List (Array K)))),
    Ev E z.w (solveC (·⁻¹) z.a.1 z.a.2) (maybe arr) g (2 ^ 38 + 2 ^ 32) :=
  ⟨_, fun E z => by
    have h := reduced_made.spec E z
    rw [solve_eq]
    have g := (Ev.want : Ev E z.w (z.a.1, reduced z.a.1 z.a.2 z.a.1) _ _ _).once (f := fun z => solved z.1 z.2) (solved_made.spec E)
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

abbrev low : _root_.Cost.Rep ℕ := upto 64
abbrev dots : _root_.Cost.Rep (List (K × K)) := many (_root_.Cost.both el el) 128
def keyRow (f e N : ℕ) (p : K × K) : Array K := tab (N + 1) fun c =>
  if c < f + e + 1 then p.1 ^ c else if c < N then -p.2 * p.1 ^ (c - (f + e + 1)) else p.2 * p.1 ^ e
theorem keyRows_made : Made 9000 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both low (_root_.Cost.both low col)) dots : _root_.Cost.Rep ((ℕ × ℕ × ℕ) × List (K × K)))),
    Ev E z.w (z.a.2.map (keyRow z.a.1.1 z.a.1.2.1 z.a.1.2.2)) (many arr 128) g (2 ^ 32) :=
  ⟨_, fun _ _ => Ev.le (by unfold keyRow; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem times_made : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both low arr) (_root_.Cost.both el el) : _root_.Cost.Rep ((ℕ × Array K) × K × K))),
    Ev E z.w (stepC z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) arr g (2 ^ 21) :=
  ⟨_, fun _ _ => Ev.le (by unfold stepC; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem basis_made : Made 4000 fun g => ∀ E (z : Held (_root_.Cost.both low (_root_.Cost.both (many el 128) el) : _root_.Cost.Rep (ℕ × List K × K))),
    Ev E z.w (basisC z.a.1 (·⁻¹) id z.a.2.1 z.a.2.2) arr g (2 ^ 29) :=
  ⟨_, fun E z => by
    have h := fun y : Held (_root_.Cost.both arr el : _root_.Cost.Rep (Array K × K)) =>
      (Ev.want : Ev E (pair z.w y.w) ((z.a.1, y.a.1), (z.a.2.2 - y.a.2)⁻¹, y.a.2) _ _ _).once
        (f := fun z => stepC z.1.1 z.1.2 z.2.1 z.2.2) (times_made.spec E)
    have g := (Ev.want : Ev E z.w z.a.2.1 (many el 128) _ _).foldl (f := fun c b => stepC z.a.1 c (z.a.2.2 - b)⁻¹ b) arr
      (Ev.want : Ev E z.w (tab z.a.1 fun k => if k = 0 then (1 : K) else 0) arr _ _) h
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def mixed (n : ℕ) (B : List (K × Array K)) : Array K := tab n fun k => B.foldl (fun s y => s + y.1 * rd y.2 k) 0
theorem mixed_made : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both low (many (_root_.Cost.both el arr) 128) : _root_.Cost.Rep (ℕ × List (K × Array K)))),
    Ev E z.w (mixed z.a.1 z.a.2) arr g (2 ^ 28) :=
  ⟨_, fun _ _ => Ev.le (by unfold mixed; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem coef_made : Made 7000 fun g => ∀ E (z : Held (_root_.Cost.both low dots : _root_.Cost.Rep (ℕ × List (K × K)))),
    Ev E z.w (coefK (·⁻¹) z.a.1 z.a.2) arr g (2 ^ 36 + 2 ^ 30) :=
  ⟨_, fun E z => by
    have basis {v n l x c m} [h : Want E v (n, l, x) (_root_.Cost.both low (_root_.Cost.both (many el 128) el)) c m] :=
      h.out.once (f := fun z : ℕ × List K × K => basisC z.1 (·⁻¹) id z.2.1 z.2.2) (basis_made.spec E)
    dsimp only at basis
    have g := (Ev.want : Ev E z.w (z.a.1, z.a.2.map fun p => (p.2, basisC z.a.1 (·⁻¹) id ((z.a.2.map (·.1)).filter (· ≠ p.1)) p.1)) _ _ _).once
      (f := fun z => mixed z.1 z.2) (mixed_made.spec E)
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def kept (f e : ℕ) (pts : List (K × K)) (z : Array K) : List (K × K) :=
  (pts.filter fun p => p.1 ^ e + (List.range e).foldl (fun s r => s + rd z (f + e + 1 + r) * p.1 ^ r) 0 ≠ 0).take (f + 1)
theorem kept_made : Made 7000 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both low low) (_root_.Cost.both dots arr) : _root_.Cost.Rep ((ℕ × ℕ) × List (K × K) × Array K))),
    Ev E z.w (kept z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) dots g (2 ^ 31) :=
  ⟨_, fun _ _ => Ev.le (by unfold kept; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem candidate_made : Made 34000 fun g => ∀ E (z : Held (_root_.Cost.both low dots : _root_.Cost.Rep (ℕ × List (K × K)))), z.a.1 < 64 → z.a.1 < z.a.2.length →
    Ev E z.w (candidateC (·⁻¹) z.a.2 z.a.1) (maybe arr) g (2 ^ 38 + 2 ^ 37) :=
  ⟨_, fun E z e e' => by
    have := z.ok.2.1
    have h0 := (Ev.wantCode : Ev E z.w ((z.a.2.length - z.a.1 - 1) / 2) _ _ _).upto (N := 64) (by omega)
    have h := fun (u : Val) (q : low ((z.a.2.length - z.a.1 - 1) / 2) u) =>
      have : Has low ((z.a.2.length - z.a.1 - 1) / 2) u := ⟨q⟩
      have h1 := (Ev.wantCode : Ev E (pair z.w u) (z.a.1 + 2 * ((z.a.2.length - z.a.1 - 1) / 2) + 1) _ _ _).upto (N := 128) (by omega)
      have h2 := (Ev.want : Ev E (pair z.w u) ((z.a.1, (z.a.2.length - z.a.1 - 1) / 2, z.a.1 + 2 * ((z.a.2.length - z.a.1 - 1) / 2) + 1), z.a.2)
        _ _ _).once (f := fun z => z.2.map (keyRow z.1.1 z.1.2.1 z.1.2.2)) (keyRows_made.spec E)
      have h3 := (ev_pair h1 h2).once (f := fun z => solveC (·⁻¹) z.1 z.2) (solve_made.spec E)
      have h4 := fun y : Held (arr : _root_.Cost.Rep (Array K)) =>
        have h5 := (Ev.want : Ev E (pair (pair z.w u) y.w) ((z.a.1, (z.a.2.length - z.a.1 - 1) / 2), z.a.2, y.a) _ _ _).once
          (f := fun z => kept z.1.1 z.1.2 z.2.1 z.2.2) (kept_made.spec E)
        have h6 := (Ev.wantCode : Ev E (pair (pair z.w u) y.w) (z.a.1 + 1) _ _ _).upto (N := 64) e
        have h7 := (ev_pair h6 h5).once (f := fun z => coefK (·⁻¹) z.1 z.2) (coef_made.spec E)
        h7.tag 1 (y := some _) (r' := maybe arr) fun _ => holds_some
      Ev.caseOption (Option.map fun y => coefK (·⁻¹) (z.a.1 + 1) (kept z.a.1 ((z.a.2.length - z.a.1 - 1) / 2) z.a.2 y)) h3 evNone h4
    exact (h0.keep h).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end
end MoulinMajority.Counted.Cheaters.Judge
