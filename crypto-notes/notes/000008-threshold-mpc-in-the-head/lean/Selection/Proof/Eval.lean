import Faest.Proof.ProbSim
import Faest.Proof.AvgReg
import Selection.Spec.Laws.Deterministic
/-! The value of a program without coins, and the mean of a program with coins, for given functions. -/
namespace Selection.Eval
open Faest Faest.Enum
open Faest.Prog hiding pure bind
variable {S S' : Sig} {α β : Type}

def ev (F : (q : S.Q) → S.R q) : Prog S α → α
  | .pure a => a
  | .unif _ k => ev F (k 0)
  | .query q k => ev F (k (F q))

def ex (F : (q : S.Q) → S.R q) (p : Prog S α) (g : α → Rat) : Rat :=
  (p.lift (S' := Sig.empty) fun q => .pure (F q)).expect g

variable {F : (q : S.Q) → S.R q}

@[simp] theorem ev_pure (a : α) : ev F (pure a) = a := rfl
@[simp] theorem ev_pure' (a : α) : ev F (.pure a) = a := rfl
@[simp] theorem ev_bind' (p : Prog S α) (g : α → Prog S β) : ev F (p.bind g) = ev F (g (ev F p)) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact ih 0
  | query q k ih => exact ih _
@[simp] theorem ev_bind (p : Prog S α) (g : α → Prog S β) : ev F (p >>= g) = ev F (g (ev F p)) := ev_bind' p g
theorem ev_lift {F' : (q : S'.Q) → S'.R q} (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) :
    ev F' (p.lift g) = ev (fun q => ev F' (g q)) p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact ih 0
  | query q k ih => rw [Prog.lift, ev_bind', ih]; rfl

theorem lift_det {p : Prog S α} (hp : Deterministic p) :
    p.lift (S' := Sig.empty) (fun q => .pure (F q)) = .pure (ev F p) := by
  induction p with
  | pure a => rfl
  | unif => exact hp.elim
  | query q k ih => exact ih _ (hp _)

theorem det_pure (a : α) : Deterministic (pure a : Prog S α) := trivial
theorem det_lift {g : (q : S.Q) → Prog S' (S.R q)} (hg : ∀ q, Deterministic (g q)) {p : Prog S α}
    (hp : Deterministic p) : Deterministic (p.lift g) := by
  induction p with
  | pure a => trivial
  | unif => exact hp.elim
  | query q k ih => exact det_bind (hg q) fun r => ih r (hp r)

theorem ex_bind (p : Prog S α) (k : α → Prog S β) (g) : ex F (p >>= k) g = ex F p fun a => ex F (k a) g := by
  simp only [ex, bind_eq, lift_bind, expect_bind]
theorem ex_pure (a : α) (g) : ex F (pure a) g = g a := rfl
theorem ex_det {p : Prog S α} (hp : Deterministic p) (g) : ex F p g = g (ev F p) := by rw [ex, lift_det hp]; rfl
theorem ex_mono (p : Prog S α) {g g' : α → Rat} (h : ∀ a, g a ≤ g' a) : ex F p g ≤ ex F p g' := expect_mono _ h
theorem ex_const (p : Prog S α) (c : Rat) : ex F p (fun _ => c) = c := expect_const ..
theorem ex_lift {F' : (q : S'.Q) → S'.R q} (r : (q : S.Q) → Prog S' (S.R q))
    (h : ∀ q, (r q).lift (S' := Sig.empty) (fun q => .pure (F' q)) = .pure (F q)) (p : Prog S α) (g) :
    ex F' (p.lift r) g = ex F p g := by simp only [ex, lift_lift, h]

theorem ex_bits (n g) : ex F (bits n) g = avg g := expect_bits n g
theorem ex_vec [Enum α] {p : Prog S α} (hp : ∀ g, ex F p g = avg g) (m g) : ex F (vec p m) g = avg g := by
  induction m with
  | zero => rw [avg_vec_zero]; rfl
  | succ m ih =>
    rw [avg_vec_succ, ← ih]
    refine (ex_bind _ _ _).trans (congrArg _ (funext fun v => (ex_bind _ _ _).trans (hp _)))

theorem avg_pos [Enum α] {g : α → Rat} (h : ∀ a, 0 ≤ g a) (a : α) (ha : 0 < g a) : 0 < avg g := by
  have := le_lsum_of_mem (fun a _ => h a) (complete a)
  have hc : (0 : Rat) < card α := have : Nonempty α := ⟨a⟩; card_pos'
  rw [avg, Rat.div_def]
  exact Rat.mul_pos (by grind) (Rat.inv_pos.2 hc)

theorem avg_set {α : Type} [Enum α] [Nonempty α] {M j : Nat} (hj : j < M) (g : Vector α M → Rat) :
    avg g = avg fun v : Vector α M => avg fun b => g (v.set j b) := by
  rw [← avg_prod fun p : Vector α M × α => g (p.1.set j p.2), ← Reg.fst (β := α) g]
  refine (avg_inj (fun p : Vector α M × α => (p.1.set j p.2, p.1[j])) (fun p q h => ?_) _).symm
  exact Prod.ext_iff.2 (by simpa using congrArg (fun p : Vector α M × α => (p.1.set j p.2, p.1[j])) h)

end Selection.Eval
