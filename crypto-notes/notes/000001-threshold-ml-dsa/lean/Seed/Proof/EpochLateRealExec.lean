import Seed.Statement.EpochLate
import Seed.Proof.EpochGo
import Common.Tools.Calls
/-! # Programs that draw nothing, run by a host -/
noncomputable section
namespace Seed.Go
open Classical Common
open scoped ENNReal
variable {Q Q' α β St St' σ ι : Type} {R : Q → Type} {R' : Q' → Type}

/-- The program draws nothing, and makes calls that meet ok alone. -/
def Only (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw .. => False | .ask x k => ok x ∧ ∀ r, Only ok (k r)
def exec (h : (x : Q) → St → R x × St) : Prog Q R α → St → α × St
  | .ret a, s => (a, s) | .draw p k, s => exec h (k p.support_nonempty.choose) s
  | .ask x k, s => exec h (k (h x s).1) (h x s).2
variable {ok ok' : Q → Prop} {h : (x : Q) → St → R x × St} {h' : (x : Q) → St' → R x × St'}
@[simp] theorem exec_pure (a : α) (s) : exec h (pure a) s = (a, s) := rfl
@[simp] theorem exec_call (x : Q) (s) : exec h (call x) s = h x s := rfl
@[simp] theorem exec_bind (p : Prog Q R α) (f : α → Prog Q R β) (s) :
    exec h (p >>= f) s = exec h (f (exec h p s).1) (exec h p s).2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact ih _ s
  | ask x k ih => exact ih _ _
@[simp] theorem exec_map (f : α → β) (p : Prog Q R α) (s) :
    exec h (f <$> p) s = (f (exec h p s).1, (exec h p s).2) := exec_bind p (fun a => pure (f a)) s
theorem Only.pure (a : α) : Only ok (pure a : Prog Q R α) := trivial
theorem Only.call {x : Q} (e : ok x) : Only ok (call x : Prog Q R _) := ⟨e, fun _ => trivial⟩
theorem Only.bind {p : Prog Q R α} {f : α → Prog Q R β} (e : Only ok p) (e' : ∀ a, Only ok (f a)) :
    Only ok (p >>= f) := by
  induction p with
  | ret a => exact e' a
  | draw p k ih => exact e
  | ask x k ih => exact ⟨e.1, fun r => ih r (e.2 r)⟩
theorem Only.map (f : α → β) {p : Prog Q R α} (e : Only ok p) : Only ok (f <$> p) := e.bind fun _ => trivial
theorem Only.ite {c : Prop} [Decidable c] {p q : Prog Q R α} (e : c → Only ok p) (e' : ¬ c → Only ok q) :
    Only ok (if c then p else q) := by split_ifs with d; exacts [e d, e' d]
theorem Only.mono {p : Prog Q R α} (e : Only ok p) (m : ∀ x, ok x → ok' x) : Only ok' p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact e
  | ask x k ih => exact ⟨m x e.1, fun r => ih r (e.2 r)⟩
theorem Only.mapM {g : ι → Prog Q R β} (e : ∀ i, Only ok (g i)) (l : List ι) : Only ok (l.mapM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact (e i).bind fun _ => ih.bind fun _ => trivial
theorem Only.forM {g : ι → Prog Q R Unit} (l : List ι) (e : ∀ i ∈ l, Only ok (g i)) : Only ok (l.forM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact (e i List.mem_cons_self).bind fun _ => ih fun j hj => e j (List.mem_cons_of_mem _ hj)
/-- Hosts that answer the allowed calls alike along a relation run the program alike. -/
theorem exec_rel {Rel : St → St' → Prop}
    (hs : ∀ x s s', ok x → Rel s s' → (h x s).1 = (h' x s').1 ∧ Rel (h x s).2 (h' x s').2) {p : Prog Q R α}
    (e : Only ok p) {s s'} (r : Rel s s') :
    (exec h p s).1 = (exec h' p s').1 ∧ Rel (exec h p s).2 (exec h' p s').2 := by
  induction p generalizing s s' with
  | ret a => exact ⟨rfl, r⟩
  | draw p k ih => exact e.elim
  | ask x k ih =>
    have := hs x s s' e.1 r
    simp only [exec, ← this.1]
    exact ih _ (e.2 _) this.2
theorem exec_inv {I : St → Prop} (hs : ∀ x s, ok x → I s → I (h x s).2) {p : Prog Q R α} (e : Only ok p) {s}
    (r : I s) : I (exec h p s).2 :=
  (exec_rel (h' := h) (Rel := fun s s' => s = s' ∧ I s) (fun x s _ o r => r.1 ▸ ⟨rfl, rfl, hs x s o r.2⟩) e
    ⟨rfl, r⟩).2.2
theorem go_exec {p : Prog Q R α} (e : Only ok p) (g s) : go h g p s = g (exec h p s).1 (exec h p s).2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact e.elim
  | ask x k ih => exact ih _ (e.2 _) _
/-- The host that programs k make under the host H. -/
def atop (H : (y : Q') → St → R' y × St) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (u : σ × St) :
    R x × σ × St := let r := exec H (k x u.1) u.2; (r.1.1, r.1.2, r.2)
theorem go_over (H : (y : Q') → St → R' y × St) {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {o : Q' → Prop}
    (e : ∀ x s, Only o (k x s)) (g : α × σ → St → ℝ≥0∞) (p : Prog Q R α) (s t) :
    go H g (p.serve k s) t = go (atop H k) (fun a u => g (a, u.1) u.2) p (s, t) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw p k ih => exact tsum_congr fun b => congrArg _ (ih b s t)
  | ask x f ih => exact (go_bind g (k x s) _ t).trans ((go_exec (e x s) _ t).trans (ih _ _ _))
/-- Related states get one answer and stay related, or both move to dead states, which stay dead and pay nothing. -/
theorem go_dead {Rel : St → St' → Prop} {D : St → Prop} {D' : St' → Prop} {g : α → St → ℝ≥0∞} {g' : α → St' → ℝ≥0∞}
    (k : ∀ x s, D s → D (h x s).2) (k' : ∀ x s, D' s → D' (h' x s).2) (z : ∀ a s, D s → g a s = 0)
    (z' : ∀ a s, D' s → g' a s = 0) (pay : ∀ a s s', Rel s s' → g a s = g' a s')
    (hs : ∀ x s s', Rel s s' → (D (h x s).2 ∧ D' (h' x s').2) ∨
      ((h x s).1 = (h' x s').1 ∧ Rel (h x s).2 (h' x s').2)) (p : Prog Q R α) {s s'} (r : Rel s s') :
    go h g p s = go h' g' p s' := by
  induction p generalizing s s' with
  | ret a => exact pay a s s' r
  | draw p f ih => exact tsum_congr fun b => congrArg _ (ih b r)
  | ask x f ih =>
    rcases hs x s s' r with ⟨d, d'⟩ | ⟨e, r⟩
    · exact (go_zero k z _ _ d).trans (go_zero k' z' _ _ d').symm
    · simp only [go, ← e]; exact ih _ r
end Seed.Go

namespace Seed.EpochReal.Naming
open World
open Classical Finset Common Seed.Keys Seed.Go
variable {w : World} {β : Type}
/-- Calls that neither test, show, corrupt, vote nor begin, and read no challenge. -/
def Plain : w.Inner → Prop
  | .seed (.signed (.kem (.game (.testSeed ..)))) | .seed (.signed (.kem (.game (.testTail ..))))
  | .seed (.signed (.kem (.game (.tail ..)))) | .seed (.signed (.kem (.game (.corrupt _))))
  | .seed (.signed (.kem (.game (.vote ..)))) | .begin .. | .seal (.challenge ..) | .seal (.verdict ..) => False
  | _ => True
theorem only_gather {Q : Type} {A : Q → Type} {ok} {T d} {g : Zp → Prog Q A β} (e : ∀ j, Only ok (g j)) :
    Only ok (gather T d g) := (Only.mapM (fun j => (e j).map _) _).map _
theorem only_standing (r : w.Run) : Only Plain (standing r) := only_gather fun _ => (Only.call trivial).map _
theorem only_follow (r : w.Run) : Only Plain (follow r) :=
  (only_standing r).bind fun _ => Only.forM _ fun _ _ => (Only.call trivial).map _
theorem only_after (s : Option w.Run) : Only Plain ((s.map follow).getD (pure ())) := by
  cases s
  · trivial
  · exact only_follow _
/-- Rounds, roots, looks and phase seeds make plain calls alone, and keep the named run. -/
theorem only_rest {x : w.Call} (h1 : ∀ y, x ≠ .seed y) (h2 : ∀ r u, x ≠ .start r u) (h3 : ∀ y, x ≠ .seal y) (s) :
    Only Plain (front x s) := by
  rcases x with _ | _ | ⟨j, x, sg, c⟩ | ⟨t, sg⟩ | x | π | _
  · exact absurd rfl (h1 _)
  · exact absurd rfl (h2 _ _)
  · rcases s with ⟨_ | r, n⟩
    · trivial
    refine Only.bind (only_gather fun j => ?_) fun _ => (Only.call trivial).bind fun o => Only.bind ?_ fun _ => trivial
    · rcases r.2 j with _ | ⟨_, _ | _⟩ <;> first | trivial | exact (Only.call trivial).map _
    · rcases o.join.join with _ | y
      · trivial
      · change Only Plain (signPost r j y c)
        unfold signPost
        split
        · exact Only.call trivial
        · exact (Only.call trivial).map _
        · trivial
  · rcases s with ⟨_ | r, n⟩
    · trivial
    refine Only.bind (only_gather fun _ => Only.call trivial) fun _ =>
      Only.bind (only_gather fun _ => Only.call trivial) fun _ => Only.ite (fun _ => ?_) fun _ => .pure _
    exact ⟨trivial, fun _ => trivial⟩
  · exact Only.ite (fun _ => trivial) fun _ => (Only.call trivial).map _
  · exact (Only.call trivial).bind fun _ => Only.ite (fun _ => (Only.call trivial).map _) fun _ => trivial
  · exact absurd rfl (h3 _)
theorem only_seed {ok : w.Inner → Prop} (hp : ∀ y, Plain y → ok y) {x} (hx : ¬ Barred x → ok (.seed x)) (s) :
    Only ok (front (.seed x) s) :=
  Only.ite (fun _ => trivial) fun c => (Only.call (hx c)).bind fun _ => ((only_after _).mono hp).bind fun _ => trivial
theorem only_front (x : w.Call) (s) : Only (fun _ => True) (front x s) := by
  cases x with
  | seed x => exact only_seed (fun _ _ => trivial) (fun _ => trivial) s
  | start r u =>
    exact Only.ite (fun _ => trivial) fun _ => ((only_standing r).mono fun _ _ => trivial).bind fun _ =>
      Only.ite (fun _ => trivial) fun _ => (Only.call trivial).bind fun _ => Only.ite (fun _ => trivial) fun _ =>
        (Only.forM _ fun _ _ => (Only.call trivial).map _).bind fun _ => (Only.call trivial).bind fun _ =>
          ((only_follow r).mono fun _ _ => trivial).bind fun _ => trivial
  | «seal» x => exact (Only.call trivial).map _
  | _ =>
    exact (only_rest (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e) s).mono fun _ _ => trivial
theorem front_run {St} (h : (y : w.Inner) → St → y.Reply × St) {x : w.Call} (h2 : ∀ r u, x ≠ .start r u) (s t) :
    (exec h (front x s) t).1.2.1 = s.1 := by
  rcases s with ⟨_ | r, n⟩ <;> cases x <;> first | exact absurd rfl (h2 _ _) | skip
  all_goals
    simp only [front, exec_bind, exec_map, exec_pure]
    try split_ifs <;> simp only [exec_bind, exec_map, exec_pure]
end Seed.EpochReal.Naming
