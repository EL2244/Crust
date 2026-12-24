import Common.Tools.Law
/-! # Results and calls of programs on all paths -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Label
open Classical Function Common

variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem leaves_pure {P : α → Prop} {a : α} : Leaves P (pure a : Prog Q R α) ↔ P a := Iff.rfl
theorem leaves_seq {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} :
    Leaves P (p >>= f) ↔ Leaves (fun a => Leaves P (f a)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => exact forall_congr' ih
theorem leaves_map {P : β → Prop} {p : Prog Q R α} {f : α → β} : Leaves P (f <$> p) ↔ Leaves (fun a => P (f a)) p := by
  rw [← bind_pure_comp, leaves_seq]; rfl
theorem leaves_call {x : Q} {P : R x → Prop} : Leaves P (call x : Prog Q R (R x)) ↔ ∀ r, P r := Iff.rfl
theorem leaves_sample {l : PMF α} {P : α → Prop} : Leaves P (sample l : Prog Q R α) ↔ ∀ a, P a := Iff.rfl
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (c : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a c
  | draw l k ih => exact fun b => ih b (c b)
  | ask x k ih => exact fun b => ih b (c b)
theorem leaves_all {P : α → Prop} (i : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact i a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_and {P P' : α → Prop} {p : Prog Q R α} (c : Leaves P p) (c' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨c, c'⟩
  | draw l k ih => exact fun b => ih b (c b) (c' b)
  | ask x k ih => exact fun b => ih b (c b) (c' b)
/-- A property of results holds under each host. -/
theorem leaves_serve_result {P : α → Prop} {p : Prog Q R α} (c : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact c
  | draw l k ih => exact fun b => ih b (c b) s
  | ask x k ih => exact leaves_seq.2 (leaves_all (fun r : R x × σ => ih r.1 (c r.1) r.2) _)
/-- Two continuations that agree on all results give one program. -/
theorem seq_congr {P : α → Prop} {p : Prog Q R α} (c : Leaves P p) {f g : α → Prog Q R β} (e : ∀ a, P a → f a = g a) :
    p >>= f = p >>= g := by
  induction p with
  | ret a => exact e a c
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (c b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (c b))

/-- Each call of the program meets `S`. -/
def Only (S : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only S (k b)
  | .ask x k => S x ∧ ∀ r, Only S (k r)
variable {S : Q → Prop} {S' : Q' → Prop}
theorem only_seq {p : Prog Q R α} {f : α → Prog Q R β} (c : Only S p) (c' : ∀ a, Only S (f a)) : Only S (p >>= f) := by
  induction p with
  | ret a => exact c' a
  | draw l k ih => exact fun b => ih b (c b)
  | ask x k ih => exact ⟨c.1, fun b => ih b (c.2 b)⟩
theorem only_map {p : Prog Q R α} {f : α → β} (c : Only S p) : Only S (f <$> p) := by
  rw [← bind_pure_comp]; exact only_seq c fun _ => trivial
theorem only_call {x : Q} (c : S x) : Only S (call x : Prog Q R (R x)) := ⟨c, fun _ => trivial⟩
theorem only_true (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_via {g : (x : Q) → Prog Q' R' (R x)} (c : ∀ x, Only S' (g x)) (p : Prog Q R α) : Only S' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact only_seq (c x) ih
theorem only_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (c : ∀ x s, S x → Only S' (h x s)) {p : Prog Q R α} (o : Only S p)
    (s : σ) : Only S' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (o b) s
  | ask x k ih => exact only_seq (c x s o.1) fun r => ih r.1 (o.2 r.1) r.2
/-- A property of the state that the host keeps at the calls of the program holds at its end. -/
theorem leaves_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (c : ∀ x s, S x → I s → Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (o : Only S p) {s : σ} (i : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw l k ih => exact fun b => ih b (o b) i
  | ask x k ih => exact leaves_seq.2 (leaves_mono (c x s o.1 i) fun r j => ih r.1 (o.2 r.1) j)
/-- A property of all results holds on the support of a closed program. -/
theorem leaves_closed {P : α → Prop} {p : Prog Empty (fun _ => Unit) α} (c : Leaves P p) :
    ∀ r ∈ (Env.closed.law p).support, P r := by
  intro r hr
  obtain ⟨s, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves c s y hy
end ExactSeeds.SlotBatch.Joined.Proof.Label
