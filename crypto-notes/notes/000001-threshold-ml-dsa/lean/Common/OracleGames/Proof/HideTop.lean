import Common.OracleGames.Statement.Hide
import Common.OracleGames.Proof.Law
import Common.OracleGames.Statement.Tools
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # The bound of Hide for programs with a count of calls

Both worlds run alike until a call of the oracle meets the set. The proof bounds each world by the other, from any state
and table, by induction on the player. -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {Q X Z α β : Type} {R : Q → Type} {Y : X → Type} {V : Z → Type}

/-- The mean of f under p. -/
def meanOf (p : PMF β) (f : β → ℝ≥0∞) : ℝ≥0∞ := ∑' b, p b * f b
theorem meanOf_bind (p : PMF β) (f : β → PMF α) (a : α) : p.bind f a = meanOf p fun b => f b a := PMF.bind_apply ..
theorem meanOf_add (p : PMF β) (f g : β → ℝ≥0∞) : meanOf p (fun b => f b + g b) = meanOf p f + meanOf p g := by
  simp only [meanOf, mul_add, ENNReal.tsum_add]
theorem meanOf_sum (p : PMF β) (f : ℕ → β → ℝ≥0∞) (m : ℕ) :
    meanOf p (fun b => ∑ i ∈ range m, f i b) = ∑ i ∈ range m, meanOf p (f i) := by
  induction m with
  | zero => simp [meanOf]
  | succ m ih => simp only [sum_range_succ, meanOf_add, ih]
theorem meanOf_mono {p : PMF β} {f g : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b ≤ g b) : meanOf p f ≤ meanOf p g :=
  ENNReal.tsum_le_tsum fun b => by
    by_cases hb : b ∈ p.support
    · exact mul_le_mul_right (h b hb) _
    · simp [(PMF.apply_eq_zero_iff p b).2 hb]
theorem meanOf_step {p : PMF β} {f g : β → ℝ≥0∞} {c : ℕ → β → ℝ≥0∞} {m : ℕ}
    (h : ∀ b ∈ p.support, f b ≤ g b + ∑ i ∈ range m, c i b) : meanOf p f ≤ meanOf p g + ∑ i ∈ range m, meanOf p (c i) := by
  rw [← meanOf_sum, ← meanOf_add]; exact meanOf_mono h
theorem prog_assoc {γ : Type} (p : Prog Z V α) (f : α → Prog Z V β) (g : β → Prog Z V γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw q k ih => simp only [Prog.bind, ih]
  | ask z k ih => simp only [Prog.bind, ih]
variable {ν : (z : Z) → PMF (V z)}
theorem lazy_avg (t : Prog Z V β) (K : β → Prog Z V α) (T : Tab V) (a : α) :
    lazy ν (t >>= K) T a = meanOf (lazyT ν t T) fun r => lazy ν (K r.1) r.2 a := by rw [lazy_bind, meanOf_bind]
theorem extra_avg (t : Prog Z V β) (p : Prog Z V α) (T : Tab V) (a : α) :
    lazy ν p T a = meanOf (lazyT ν t T) fun r => lazy ν p r.2 a := by rw [← extraT t p T, meanOf_bind]
theorem true_avg (t : Prog Z V Bool) (T : Tab V) :
    lazy ν t T true = meanOf (lazyT ν t T) fun r => if r.1 then 1 else 0 := by
  rw [lazy_eq_map, PMF.map, meanOf_bind]
  refine congrArg _ (funext fun r => ?_)
  cases h : r.1 <;> simp [h]

namespace Hide
variable (C : Host R Y V)
/-- The chance that out passes in world b, from the state s and the table T. -/
def val (b : Bool) (D : Player R Y α) (out : α → C.σ → Prog Z V Bool) (s : C.σ) (T : Tab V) : ℝ≥0∞ :=
  lazy C.ν (D.serve (C.answer b) s >>= fun r => out r.1 r.2) T true
/-- The last test of names. -/
abbrev named (o : Option X) (s : C.σ) : Prog Z V Bool := o.elim (pure false) (C.hit s)
variable {C}
theorem val_draw (b : Bool) {γ : Type} (p : PMF γ) (k : γ → Player R Y α) (out s T) :
    val C b (.draw p k) out s T = meanOf p fun c => val C b (k c) out s T := meanOf_bind ..
theorem val_ask (b : Bool) (x : Call Q X) (k : x.Reply R Y → Player R Y α) (out s T) :
    val C b (.ask x k) out s T = lazy C.ν (C.answer b x s >>= fun r =>
      (k r.1).serve (C.answer b) r.2 >>= fun r => out r.1 r.2) T true :=
  congrArg (fun p => lazy C.ν p T true) (prog_assoc ..)
theorem val_send (b : Bool) (x : Q) (k : R x → Player R Y α) (out s T) :
    val C b (.ask (.send x) k) out s T = meanOf (lazyT C.ν (C.send x s) T) fun r => val C b (k r.1.1) out r.1.2 r.2 := by
  rw [val_ask]; exact lazy_avg ..
theorem val_point (b : Bool) (p : X) (k : Y p → Player R Y α) (out s T) :
    val C b (.ask (.ask p) k) out s T = lazy C.ν (C.read b s p >>= fun y =>
      (k y).serve (C.answer b) s >>= fun r => out r.1 r.2) T true ∧
    val C b (.ask (.look p) k) out s T = lazy C.ν (C.read b s p >>= fun y =>
      (k y).serve (C.answer b) s >>= fun r => out r.1 r.2) T true :=
  ⟨(val_ask ..).trans (congrArg (fun p => lazy C.ν p T true) (prog_assoc ..)),
    (val_ask ..).trans (congrArg (fun p => lazy C.ν p T true) (prog_assoc ..))⟩
/-- One call of the oracle: the worlds part only if the point lies in the set. -/
theorem step (ok : C.Ok) (b : Bool) (s : C.σ) (p : X) {A B : Y p → Prog Z V Bool} {N : ℕ → Y p → Prog Z V Bool} {m : ℕ}
    (h : ∀ y T, lazy C.ν (A y) T true ≤ lazy C.ν (B y) T true + ∑ i ∈ range m, lazy C.ν (N i y) T true) (T : Tab V) :
    lazy C.ν (C.read b s p >>= A) T true ≤ lazy C.ν (C.read (!b) s p >>= B) T true +
      (∑ i ∈ range m, lazy C.ν (C.read false s p >>= N i) T true + lazy C.ν (C.hit s p) T true) := by
  rw [extra_avg (C.hit s p) (_ >>= A), extra_avg (C.hit s p) (_ >>= B), true_avg]
  simp only [fun i => extra_avg (ν := C.ν) (C.hit s p) (C.read false s p >>= N i) T true]
  rw [← meanOf_sum, ← meanOf_add, ← meanOf_add]
  refine meanOf_mono fun r hr => ?_
  cases e : r.1
  · have same (c : Bool) (K : Y p → Prog Z V Bool) :
        lazy C.ν (C.read c s p >>= K) r.2 = lazy C.ν (C.read false s p >>= K) r.2 := by
      cases c
      · rfl
      · exact swap (ok.1 ..) (ok.1 ..) (fun g hg => ok.2.2 g s p (e ▸ fixed_of_path (ok.2.1 s p) hr hg)) K
    simp only [same b, same (!b), lazy_avg (C.read false s p), Bool.false_eq_true, if_false, add_zero]
    exact meanOf_step fun y _ => h y.1 y.2
  · exact (PMF.coe_le_one ..).trans (by simp only [if_true]; exact le_add_left le_add_self)
theorem val_le (ok : C.Ok) (b : Bool) (out : α → C.σ → Prog Z V Bool) (D : Player R Y α) : ∀ s T n,
    Law.Calls (fun x => !x matches .send _) D n →
    val C b D out s T ≤ val C (!b) D out s T + ∑ i ∈ range n, val C false (cut D i) (named C) s T := by
  induction D with
  | ret a => intro s T n _; exact le_self_add
  | draw p k ih =>
    intro s T n hn
    simp only [cut, val_draw]
    exact meanOf_step fun c hc => ih c s T n (hn c hc)
  | ask x k ih =>
    intro s T n hn
    cases x with
    | send x =>
      simp only [cut, val_send]
      exact meanOf_step fun r _ => ih _ _ _ n (hn.2 _)
    | ask p =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; simp at this; omega⟩
      simp only [sum_range_succ', cut, (val_point ..).1]
      exact step ok b s p (fun y T => ih y s T m (hn.2 y)) T
    | look p =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; simp at this; omega⟩
      simp only [sum_range_succ', cut, (val_point ..).2]
      exact step ok b s p (fun y T => ih y s T m (hn.2 y)) T
variable (C) in
/-- chance before it is read as a real number. -/
def whole (b : Bool) (D : Player R Y α) (out : α → C.σ → Prog Z V Bool) : ℝ≥0∞ :=
  meanOf (lazyT C.ν C.start fun _ => none) fun r => val C b D out r.1 r.2
theorem chance_eq (b : Bool) (D : Player R Y α) (out) : chance C b D out = (whole C b D out).toReal :=
  congrArg ENNReal.toReal (lazy_avg ..)
theorem whole_ne_top (b : Bool) (D : Player R Y α) (out) : whole C b D out ≠ ⊤ := by
  have e := lazy_avg (ν := C.ν) C.start (fun s => D.serve (C.answer b) s >>= fun r => out r.1 r.2) (fun _ => none) true
  exact fun h => PMF.apply_ne_top _ _ (e.trans h)
theorem chance_le (ok : C.Ok) (b : Bool) (D : Player R Y α) (out) (n : ℕ)
    (hn : Law.Calls (fun x => !x matches .send _) D n) :
    chance C b D out ≤ chance C (!b) D out + ∑ i ∈ range n, names C (cut D i) := by
  have fin : ∑ i ∈ range n, whole C false (cut D i) (named C) ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => whole_ne_top _ _ _
  simp only [names, chance_eq]
  rw [← ENNReal.toReal_sum fun _ _ => whole_ne_top _ _ _, ← ENNReal.toReal_add (whole_ne_top _ _ _) fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨whole_ne_top _ _ _, fin⟩)
    (meanOf_step fun r _ => val_le ok b out D r.1 r.2 n hn)
theorem counted : Counted := fun _ _ _ _ _ _ _ _ D out n ok hn => by
  have h₁ := chance_le ok true D out n hn
  have h₂ := chance_le ok false D out n hn
  simp only [Bool.not_true, Bool.not_false] at h₁ h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
/-- With Hidden μ the bound is n μ. -/
def CountedHidden : Prop := ∀ (Q X Z α : Type) (R : Q → Type) (Y : X → Type) (V : Z → Type) (C : Host R Y V)
  (D : Player R Y α) out (n : ℕ) (μ : ℝ), C.Ok → Hidden C μ → Law.Calls (fun x => !x matches .send _) D n →
  |chance C true D out - chance C false D out| ≤ n * μ
theorem countedHidden : CountedHidden := fun _ _ _ _ _ _ _ C D out n μ ok hid hn =>
  (counted _ _ _ _ _ _ _ C D out n ok hn).trans ((sum_le_card_nsmul _ _ μ fun _ _ => hid _).trans (by simp))
end Hide
end Common
