import NistP.Edge.Sim
/-!
# Weakest preconditions

`Wp P X c v m Q J`: the code ends, from the variables `v` and the memory `m`, with a value and state that satisfy `Q`, or
with a jump that satisfies `J`; for all fuel from some bound on and after any trace.  The rules below are all that proofs
about read code need; fuel and trace don't appear in them.
-/
namespace NistP.Edge

/-- `x`, given enough fuel, ends from `v` and `m` in a way that satisfies `K`. -/
def Tot {α : Type} (x : Nat → M α) (v : Array Val) (m : Mem) (K : Except Jump α → Array Val → Mem → Prop) : Prop :=
  ∃ r v' m', (∃ n0 l, ∀ n, n0 ≤ n → ∀ s, x n ⟨v, m, s⟩ = some (r, ⟨v', m', l ++ s⟩)) ∧ K r v' m'

/-- The outcome as a value or a jump. -/
def Post (Q : Val → Array Val → Mem → Prop) (J : Jump → Array Val → Mem → Prop) : Except Jump Val → Array Val → Mem → Prop
  | .ok x => Q x
  | .error j => J j

def Wp (P : Program) (X : Outside) (c : Code) (v : Array Val) (m : Mem) (Q : Val → Array Val → Mem → Prop)
    (J : Jump → Array Val → Mem → Prop) : Prop :=
  Tot (fun n => eval (run P X n) n c) v m (Post Q J)

/-- The call ends with the value `r` and the memory `m'`. -/
def Ran (P : Program) (X : Outside) (f : String) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∃ seen, Runs P X f args m r m' seen

/-- Such a call ends under every bound from some bound on, after any trace, and gives the caller's variables back. -/
theorem ran_bounded {P X f args m r m'} : Ran P X f args m r m' ↔
    ∃ n0 l, ∀ n, n0 ≤ n → ∀ w s, run P X n f args ⟨w, m, s⟩ = some (.ok r, ⟨w, m', l ++ s⟩) := by
  refine ⟨fun ⟨seen, h⟩ => ?_, fun ⟨n0, l, e⟩ => ⟨l, runs_iff.2 ⟨n0, by simpa using e n0 (Nat.le_refl _) #[] []⟩⟩⟩
  obtain ⟨n, e⟩ := runs_iff.1 h
  refine ⟨n, seen, fun k hk w s => ?_⟩
  have := Sim.run' (t := s) (P := P) (X := X) hk f args _ _ _ _ _ _ _ e
  simp only [List.nil_append] at this
  exact (run_vars this).2 w

def Call (P : Program) (X : Outside) (f : String) (args : List Val) (m : Mem) (K : Val → Mem → Prop) : Prop :=
  ∃ r m', Ran P X f args m r m' ∧ K r m'

/-- Continuations that take values of one kind. -/
def Nat' (k : Nat → Array Val → Mem → Prop) : Val → Array Val → Mem → Prop
  | .int n => k n
  | _ => fun _ _ => False
def Ptr' (k : Ptr → Array Val → Mem → Prop) : Val → Array Val → Mem → Prop
  | .ptr p => k p
  | _ => fun _ _ => False
def Fn' (k : String → Array Val → Mem → Prop) : Val → Array Val → Mem → Prop
  | .fn f => k f
  | _ => fun _ _ => False
def Opt {α : Type} : Option α → (α → Prop) → Prop
  | some a, k => k a
  | none, _ => False

@[simp] theorem Nat'_int (k : Nat → Array Val → Mem → Prop) (n : Nat) : Nat' k (.int n) = k n := rfl
@[simp] theorem Ptr'_ptr (k : Ptr → Array Val → Mem → Prop) (p : Ptr) : Ptr' k (.ptr p) = k p := rfl
@[simp] theorem Fn'_fn (k : String → Array Val → Mem → Prop) (f : String) : Fn' k (.fn f) = k f := rfl
@[simp] theorem Opt_some {α : Type} (a : α) (k : α → Prop) : Opt (some a) k = k a := rfl
@[simp] theorem Opt_none {α : Type} (k : α → Prop) : Opt none k = False := rfl
@[simp] theorem Post_ok (Q : Val → Array Val → Mem → Prop) (J : Jump → Array Val → Mem → Prop) (x : Val) :
    Post Q J (.ok x) = Q x := rfl
@[simp] theorem Post_error (Q : Val → Array Val → Mem → Prop) (J : Jump → Array Val → Mem → Prop) (j : Jump) :
    Post Q J (.error j) = J j := rfl

namespace Tot
variable {α β : Type}

theorem mono {x : Nat → M α} {v m} {K K' : Except Jump α → Array Val → Mem → Prop} (h : Tot x v m K)
    (hk : ∀ r v m, K r v m → K' r v m) : Tot x v m K' :=
  let ⟨r, v', m', e, k⟩ := h; ⟨r, v', m', e, hk _ _ _ k⟩

theorem pure' (a : α) {v m} {K : Except Jump α → Array Val → Mem → Prop} (h : K (.ok a) v m) : Tot (fun _ => pure a) v m K :=
  ⟨_, _, _, ⟨0, [], fun _ _ _ => rfl⟩, h⟩

theorem throw' (j : Jump) {v m} {K : Except Jump α → Array Val → Mem → Prop} (h : K (.error j) v m) :
    Tot (fun _ => (throw j : M α)) v m K :=
  ⟨_, _, _, ⟨0, [], fun _ _ _ => rfl⟩, h⟩

theorem bind' {x : Nat → M α} {f : Nat → α → M β} {v m} {K : Except Jump β → Array Val → Mem → Prop}
    (h : Tot x v m fun r v m => match r with
      | .ok a => Tot (fun n => f n a) v m K
      | .error j => K (.error j) v m) : Tot (fun n => x n >>= f n) v m K := by
  obtain ⟨r, v1, m1, ⟨n1, l1, e1⟩, k⟩ := h
  cases r with
  | error j => exact ⟨_, _, _, ⟨n1, l1, fun n hn s => by dsimp only; rw [bind_run, e1 n hn s]⟩, k⟩
  | ok a =>
    obtain ⟨r, v2, m2, ⟨n2, l2, e2⟩, k⟩ := k
    exact ⟨r, v2, m2, ⟨max n1 n2, l2 ++ l1, fun n hn s => by
      have e := e2 n (by omega) (l1 ++ s); dsimp only at e ⊢; rw [bind_run, e1 n (by omega) s]; dsimp only; rw [e, List.append_assoc]⟩, k⟩

theorem tryCatch' {x : Nat → M α} {f : Nat → Jump → M α} {v m} {K : Except Jump α → Array Val → Mem → Prop}
    (h : Tot x v m fun r v m => match r with
      | .ok a => K (.ok a) v m
      | .error j => Tot (fun n => f n j) v m K) : Tot (fun n => tryCatch (x n) (f n)) v m K := by
  obtain ⟨r, v1, m1, ⟨n1, l1, e1⟩, k⟩ := h
  cases r with
  | ok a => exact ⟨_, _, _, ⟨n1, l1, fun n hn s => by dsimp only; rw [tryCatch_run, e1 n hn s]⟩, k⟩
  | error j =>
    obtain ⟨r, v2, m2, ⟨n2, l2, e2⟩, k⟩ := k
    exact ⟨r, v2, m2, ⟨max n1 n2, l2 ++ l1, fun n hn s => by
      have e := e2 n (by omega) (l1 ++ s); dsimp only at e ⊢; rw [tryCatch_run, e1 n (by omega) s]; dsimp only; rw [e, List.append_assoc]⟩, k⟩

/-- A step that does not depend on the trace and adds `l` to it. -/
theorem act' {f : State → Option (α × State)} {v m} {K : Except Jump α → Array Val → Mem → Prop} {a : α} {v' m' l}
    (hf : ∀ s, f ⟨v, m, s⟩ = some (a, ⟨v', m', l ++ s⟩)) (h : K (.ok a) v' m') : Tot (fun _ => act f) v m K :=
  ⟨_, _, _, ⟨0, l, fun _ _ s => by simp [act_run, hf s]⟩, h⟩

theorem must' {o : Option α} {v m} {K : Except Jump α → Array Val → Mem → Prop} (h : Opt o fun a => K (.ok a) v m) :
    Tot (fun _ => must o) v m K := by
  cases o with
  | none => exact h.elim
  | some a => exact act' (l := []) (fun _ => rfl) h

theorem need' {c : Mem → Bool} {v m} {K : Except Jump Unit → Array Val → Mem → Prop} (hc : c m = true)
    (h : K (.ok ()) v m) : Tot (fun _ => need c) v m K := act' (l := []) (fun _ => by simp [hc]) h

theorem look' {f : Mem → α} {v m} {K : Except Jump α → Array Val → Mem → Prop} (h : K (.ok (f m)) v m) :
    Tot (fun _ => look f) v m K := act' (l := []) (fun _ => rfl) h

theorem see' {e : List Event} {v m} {K : Except Jump Unit → Array Val → Mem → Prop} (h : K (.ok ()) v m) :
    Tot (fun _ => see e) v m K := act' (l := e.reverse) (fun _ => rfl) h

theorem change' {f : Mem → Mem} {v m} {K : Except Jump Unit → Array Val → Mem → Prop} (h : K (.ok ()) v (f m)) :
    Tot (fun _ => change f) v m K := act' (l := []) (fun _ => rfl) h

theorem assign' {x : Nat} {w : Val} {v m} {K : Except Jump Unit → Array Val → Mem → Prop} (hx : x < v.size)
    (h : K (.ok ()) (v.setIfInBounds x w) m) : Tot (fun _ => assign x w) v m K :=
  act' (l := []) (fun _ => by simp [hx]) h

theorem birth' {n al : Nat} {v m} {K : Except Jump Val → Array Val → Mem → Prop}
    (h : K (.ok (.ptr ⟨m.size, 0, n, 0⟩)) v (m.push ⟨.replicate n .unset, true, al, none⟩)) :
    Tot (fun _ => birth n al) v m K := act' (l := []) (fun _ => rfl) h

theorem closing' {b : Nat} {w : Array Val → Array Val} {x : Nat → M Val} {v m} {K : Except Jump Val → Array Val → Mem → Prop}
    (h : Tot x v m fun r v' m' => K (match r with
      | .ok a => .ok (a.outlive b)
      | .error (.ret a) => .error (.ret (a.outlive b))
      | e => e) (w v') (m'.shrink b)) : Tot (fun n => closing b w (x n)) v m K := by
  obtain ⟨r, v1, m1, ⟨n1, l1, e1⟩, k⟩ := h
  exact ⟨_, _, _, ⟨n1, l1, fun n hn s => by simp only [closing, e1 n hn s, Option.map]; rfl⟩, k⟩

end Tot

end NistP.Edge
