import Common.Hops.Proof.Table
import Rime.Proof.Tools.PrimPairTop
/-! # Rime: the distinguisher of ML-KEM-1024 with seeds drawn when first read

toPair draws a seed for each key in its first step, and in key generation there is one key for each run up to the cap.
toPairLate reads each seed from a private table when a call first needs it, and has the same advantage (cca_late). -/
open Common.Hop
noncomputable section
namespace Rime.Tool.Hyb
open Classical Function Shared.Games Common
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- toPair, with the seed of each other key read from a private table when a call needs it. -/
def toPairLate (K : Kem) (c j : ℕ) (i : ι) : Layer Unit (Pairing.Reply K (ι := ι)) Bool (K.EK × K.CT × Key)
    (fun _ : K.CT => Option Key) Bool where
  σ := (K.EK × K.CT × Key) × List (ι × K.CT) × List ι × Bool
  Z := ι
  V _ := Dig
  ν _ := unif Dig
  first y := pure ((), y, [], [], false)
  host
    | .key n, (y, l, u, b) => if n = i then pure (y.1, y, l, u, b)
        else .ask (.inr n) fun d => .ret ((K.gen d).1, y, l, u, b)
    | .enc n, (y, l, u, b) => if l.length < c ∧ n ∉ u then
        if l.length = j ∧ n = i then pure (some y.2, y, (n, y.2.1) :: l, u, true)
        else if n = i then .draw (unif (Key × Key)) fun m => let e := K.enc y.1 m.1
          .ret (some (e.1, if l.length < j then m.2 else e.2), y, (n, e.1) :: l, u, b)
        else .ask (.inr n) fun d => .draw (unif (Key × Key)) fun m => let e := K.enc (K.gen d).1 m.1
          .ret (some (e.1, if l.length < j then m.2 else e.2), y, (n, e.1) :: l, u, b)
      else pure (none, y, l, u, b)
    | .dec n ct, (y, l, u, b) => if (n, ct) ∈ l then pure (none, y, l, n :: u, b)
        else if n = i then .ask (.inl ct) fun r => .ret (r, y, l, n :: u, b)
        else .ask (.inr n) fun d => .ret (some (K.dec (K.gen d).2 ct), y, l, n :: u, b)
  last r s := pure (r && s.2.2.2)

section
variable {Q Z β : Type} {R : Q → Type} {V : Z → Type}
def answerBy (d : (x : Q) → R x) : (c : Q ⊕ Z) → Prog Z V (Two R V c)
  | .inl x => pure (d x)
  | .inr z => call z
def hostBy (d : (x : Q) → R x) (g : (z : Z) → V z) : (c : Q ⊕ Z) → Unit → PMF (Two R V c × Unit)
  | .inl x, u => .pure (d x, u)
  | .inr z, u => .pure (g z, u)
theorem val_both (ν : (z : Z) → PMF (V z)) (d : (x : Q) → R x) (φ : β → ℝ≥0∞) (p : Prog (Q ⊕ Z) (Two R V) β) (T : Tab V) :
    val (both (fun x (u : Unit) => PMF.pure (d x, u)) ν) (fun a _ => φ a) p ((), T) =
      avg (lazy ν (p.via (answerBy d)) T) φ := by
  rw [lazy_val]
  induction p generalizing T with
  | ret a => simp [Prog.via]
  | draw q k ih => simp [Prog.via, ih]
  | ask c k ih =>
    rcases c with x | z
    · simp [Prog.via, answerBy, both, avg_map, avg_pure, val_bind', ih]
    · simp only [Prog.via, answerBy, val_ask, both, avg_map, call, Prog.bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
theorem lazy_full (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (p : Prog Z V β) :
    lazy ν p (fun z => some (g z)) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => simp [lazy_draw, fixed, ih]
  | ask z k ih => rw [lazy_ask_some k rfl, ih]; rfl
theorem fixed_both (d : (x : Q) → R x) (g : (z : Z) → V z) (φ : β → ℝ≥0∞) (p : Prog (Q ⊕ Z) (Two R V) β) :
    avg (fixed g (p.via (answerBy d))) φ = val (hostBy d g) (fun a _ => φ a) p () := by
  induction p with
  | ret a => simp [Prog.via, fixed, avg_pure]
  | draw q k ih => simp [Prog.via, fixed, avg_bind', ih]
  | ask c k ih =>
    rcases c with x | z
    · simp only [Prog.via, answerBy, val_ask, hostBy, avg_pure]; exact ih (d x)
    · simp [Prog.via, answerBy, hostBy, avg_pure, ih, Prog.bind, call, fixed]
end

variable (K : Kem) (c j : ℕ) (i : ι) (B : Caller (Pairing.Reply K (ι := ι)))
theorem run_toPairLate (y : K.EK × K.CT × Key) (d : K.CT → Option Key) :
    val nil (fun b _ => indB b) (((toPairLate K c j i).run B y).via fun ct => pure (d ct)) () =
      avg (unif (ι → Dig)) fun x => val (solving K c j i d) (flagged K) (B ()) (y, x, [], [], false) := by
  rw [val_via, Layer.run, val_aside, val_both]
  refine Eq.trans (congrArg (fun q => avg q indB) (Moment.fill_all (Z := ι) (e := id) (F := ι)
    (V := fun _ : ι => Dig) (ν := fun _ => unif Dig) (T := fun _ => none) injective_id (fun _ => rfl) (fun _ => rfl)
    (fun g z => some (g z)) (fun _ _ => rfl) (fun _ z h => (h z rfl).elim) _).symm) ?_
  rw [avg_bind']
  refine congrArg _ (funext fun x => ?_)
  refine Eq.trans (congrArg (fun q => avg q indB) (lazy_full (Z := ι) (V := fun _ => Dig) (fun _ => unif Dig) x _)) ?_
  refine Eq.trans (fixed_both (Z := ι) (V := fun _ => Dig) d x indB _) ?_
  refine (val_bind ..).trans ?_
  simp only [toPairLate, val_pure]
  refine Eq.trans ?_ (val_project (h := (toPairLate K c j i).host) (g := hostBy d x) (h' := solving K c j i d)
    (fun s _ => (s.1, x, s.2)) (fun z ⟨y, l, u, b⟩ t G => ?_) (flagged K) (B ()) (y, [], [], false) ())
  · refine (val_bind ..).trans ?_; simp only [val_pure]; rfl
  · rcases z with n | n | ⟨n, ct⟩ <;> simp only [toPairLate, solving]
    · split_ifs <;> simp [hostBy, avg_pure]
    · split_ifs <;> simp [hostBy, avg_pure, avg_map]
    · split_ifs <;> simp [hostBy, avg_pure]
theorem cca_late : cca K ((toPairLate K c j i).run B) = cca K ((toPair K c j i).run B) := by
  simp only [cca, odds_val, val_bind, val_sample, run_toPairLate, run_toPair]
end Rime.Tool.Hyb
