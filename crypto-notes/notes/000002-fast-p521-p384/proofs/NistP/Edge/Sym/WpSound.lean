import NistP.Edge.Rules
import NistP.Edge.Sym.Exec
/-!
# Further rules
-/
namespace NistP.Edge
variable {P : Program} {X : Outside} {v : Array Val} {m : Mem} {Q : Val → Array Val → Mem → Prop}
  {J : Jump → Array Val → Mem → Prop}

namespace Wp

theorem assoc {a b c : Code} (h : Wp P X (.seq a (.seq b c)) v m Q J) : Wp P X (.seq (.seq a b) c) v m Q J := by
  unfold Wp at *; simp only [eval, bind_assoc] at *; exact h

theorem iteSeq {c a b : Code} (h : Wp P X (.ite c (.seq a b) b) v m Q J) : Wp P X (.seq (.ite c a .unset) b) v m Q J := by
  unfold Wp at *
  have : ∀ n, eval (run P X n) n (.seq (.ite c a .unset) b) = eval (run P X n) n (.ite c (.seq a b) b) := fun n => by
    simp only [eval, bind_assoc]
    refine bind_congr fun _ => bind_congr fun t => bind_congr fun _ => ?_
    cases t <;> simp
  simp only [this]; exact h

/-- One turn, then the loop again. -/
theorem unroll {body next : Code}
    (h : Wp P X body v m (fun _ v m => Wp P X next v m (fun _ v m => Wp P X (.loop body next) v m Q J) fun _ _ _ => False)
      fun j v m => j ≠ .cont ∧ Jump.leave Q J j v m) : Wp P X (.loop body next) v m Q J := by
  let x : Nat → M Val := fun n => do
    let _ ← catching (eval (run P X n) n body) (fun j => if j = .cont then some .unset else none)
    eval (run P X n) n next
  have hx : Tot x v m fun r v m => match r with
      | .ok _ => Wp P X (.loop body next) v m Q J
      | .error j => j ≠ .cont ∧ Jump.leave Q J j v m := by
    refine Tot.bind' (Tot.tryCatch' (Tot.mono h fun r v m hr => ?_))
    cases r with
    | ok w => exact Tot.mono hr fun r v m hr => by cases r; exact hr.elim; exact hr
    | error j =>
      cases j with
      | cont => exact (hr.1 rfl).elim
      | brk => exact Tot.throw' _ hr
      | ret w => exact Tot.throw' _ hr
  obtain ⟨r, v1, m1, ⟨n1, l1, e1⟩, hr⟩ := hx
  have ev : ∀ n, eval (run P X n) n (.loop body next) = turns (x n) n := fun n => by simp only [eval, x]
  unfold Wp at *
  simp only [ev] at *
  cases r with
  | ok w =>
    obtain ⟨r, v2, m2, ⟨n2, l2, e2⟩, hr⟩ := hr
    refine ⟨r, v2, m2, ⟨max n1 n2 + 1, l2 ++ l1, fun n hn s => ?_⟩, hr⟩
    obtain ⟨j, rfl⟩ : ∃ j', n = j' + 1 := ⟨n - 1, by omega⟩
    have sim : Sim [] (x j) (x (j + 1)) :=
      Sim.bind' (Sim.catching' (Sim.eval' (Sim.run' (Nat.le_succ j)) (Nat.le_succ j) _)) fun _ =>
        Sim.eval' (Sim.run' (Nat.le_succ j)) (Nat.le_succ j) _
    have e := Sim.turns' sim (Nat.le_refl j) _ _ _ _ _ _ _ (e2 j (by omega) (l1 ++ s))
    simp only [List.append_nil] at e
    show turns (x (j + 1)) (j + 1) _ = _
    rw [turns_succ, bind_run, tryCatch_run, bind_run, e1 (j + 1) (by omega) s]
    dsimp only
    rw [pure_run]; dsimp only; rw [ite_cond_eq_true _ _ (eq_self true), e, List.append_assoc]
  | error jj =>
    cases jj with
    | cont => exact (hr.1 rfl).elim
    | brk =>
      refine ⟨.ok .unset, _, _, ⟨n1 + 1, l1, fun n hn s => ?_⟩, hr.2⟩
      obtain ⟨j, rfl⟩ : ∃ j', n = j' + 1 := ⟨n - 1, by omega⟩
      show turns (x (j + 1)) (j + 1) _ = _
      rw [turns_succ, bind_run, tryCatch_run, bind_run, e1 (j + 1) (by omega) s]
      rfl
    | ret w =>
      refine ⟨.error (.ret w), _, _, ⟨n1 + 1, l1, fun n hn s => ?_⟩, hr.2⟩
      obtain ⟨j, rfl⟩ : ∃ j', n = j' + 1 := ⟨n - 1, by omega⟩
      show turns (x (j + 1)) (j + 1) _ = _
      rw [turns_succ, bind_run, tryCatch_run, bind_run, e1 (j + 1) (by omega) s]
      rfl

theorem turns_unset (x : M Val) : ∀ n s y s', turns x n s = some (.ok y, s') → y = .unset
  | 0, _, _, _, e => by cases e
  | n + 1, s, y, s', e => by
    rw [turns_succ, bind_run] at e
    split at e
    · cases e
    · rename_i go _ _
      cases go
      · cases e; rfl
      · exact turns_unset x n _ _ _ e
    · cases e

theorem loopEnd {a b : Code} (h : Wp P X (.loop a b) v m Q J) : Wp P X (.loop a b) v m (fun y v m => y = .unset ∧ Q y v m) J := by
  obtain ⟨r, v', m', ⟨n0, l, e⟩, k⟩ := h
  refine ⟨r, v', m', ⟨n0, l, e⟩, ?_⟩
  cases r
  · exact k
  · have := e n0 (Nat.le_refl _) []
    simp only [eval] at this
    exact ⟨turns_unset _ _ _ _ _ this, k⟩

/-- The step leaves variables and memory as they are. -/
def Still {α : Type} (x : M α) : Prop := ∀ s r s', x s = some (r, s') → s'.vars = s.vars ∧ s'.mem = s.mem

theorem Still.bind' {α β : Type} {x : M α} {f : α → M β} (h : Still x) (k : ∀ a, Still (f a)) : Still (x >>= f) := fun s r s' e => by
  rw [bind_run] at e
  split at e
  · cases e
  · have := h _ _ _ ‹_›; have := k _ _ _ _ e; simp_all
  · cases e; exact h _ _ _ ‹_›

theorem Still.must' {α : Type} (o : Option α) : Still (must o) := fun s r s' e => by cases o <;> cases e; exact ⟨rfl, rfl⟩
theorem Still.see' (l : List Event) : Still (see l) := fun s r s' e => by cases e; exact ⟨rfl, rfl⟩
theorem Still.pure' {α : Type} (a : α) : Still (pure a : M α) := fun s r s' e => by cases e; exact ⟨rfl, rfl⟩

theorem still (f : String → List Val → M Val) (n : Nat) : ∀ c, Sym.pureCode c = true → Still (eval f n c)
  | .num _, _ => by simp only [eval]; exact .pure' _
  | .get x, _ => by
    simp only [eval]
    intro s r s' e
    rw [act_run] at e
    obtain ⟨_, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e1
    cases e2; exact ⟨rfl, rfl⟩
  | .bin _ _ a b, h => by
    simp only [Sym.pureCode, Bool.and_eq_true] at h
    simp only [eval]
    exact (still f n a h.1).bind' fun _ => (Still.must' _).bind' fun _ => (still f n b h.2).bind' fun _ =>
      (Still.must' _).bind' fun _ => (Still.must' _).bind' fun _ => (Still.see' _).bind' fun _ => .pure' _
  | .cast _ _ a, h => by
    simp only [eval]
    exact (still f n a h).bind' fun _ => (Still.must' _).bind' fun _ => .pure' _
  | .ite c a b, h => by
    simp only [Sym.pureCode, Bool.and_eq_true] at h
    simp only [eval]
    refine (still f n c h.1.1).bind' fun _ => (Still.must' _).bind' fun t => (Still.see' _).bind' fun _ => ?_
    cases t
    · exact still f n b h.2
    · exact still f n a h.1.2

theorem keeps {c : Code} (p : Sym.pureCode c = true) (h : Wp P X c v m Q fun _ _ _ => False) :
    Wp P X c v m (fun y v' m' => v' = v ∧ m' = m ∧ Q y v m) fun _ _ _ => False := by
  obtain ⟨r, v', m', ⟨n0, l, e⟩, k⟩ := h
  have := still _ _ c p _ _ _ (e n0 (Nat.le_refl _) [])
  obtain ⟨rfl, rfl⟩ : v' = v ∧ m' = m := this
  refine ⟨r, _, _, ⟨n0, l, e⟩, ?_⟩
  cases r
  · exact k
  · exact ⟨rfl, rfl, k⟩

/-- Code that never jumps meets every condition on jumps. -/
theorem never {c : Code} (h : Wp P X c v m Q fun _ _ _ => False) : Wp P X c v m Q J := h.mono (fun _ _ _ h => h) fun _ _ _ h => h.elim

end Wp
end NistP.Edge
