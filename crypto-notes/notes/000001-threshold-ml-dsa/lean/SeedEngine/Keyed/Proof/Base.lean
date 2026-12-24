import SeedEngine.Keyed.Statement.Worlds
import Common.Tools.Same
import Common.Tools.StatDistBind
/-! Tools for served runs with an invariant, tables as answers, and the invariant of the honest parties. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal

namespace Ends
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem bind {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (h : Common.Leaves P c)
    (hf : ∀ a, P a → Common.Leaves P' (f a)) : Common.Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem triv (c : Prog Q R α) : Common.Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem seq {P' : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Common.Leaves P' (f a)) : Common.Leaves P' (c >>= f) :=
  bind (triv c) fun a _ => hf a
theorem map {P' : β → Prop} (c : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Common.Leaves P' (f <$> c) := seq c hf
theorem map' {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → β} (h : Common.Leaves P c) (hf : ∀ a, P a → P' (f a)) :
    Common.Leaves P' (f <$> c) := bind h hf
theorem pure {P : α → Prop} {a : α} (h : P a) : Common.Leaves P (Pure.pure a : Prog Q R α) := h
theorem via {P : α → Prop} {c : Prog Q R α} (h : Common.Leaves P c) (g : (x : Q) → Prog Q' R' (R x)) : Common.Leaves P (c.via g) := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact seq (g x) fun r => ih r (h r)
theorem mono {P P' : α → Prop} {c : Prog Q R α} (h : Common.Leaves P c) (i : ∀ a, P a → P' a) : Common.Leaves P' c := by
  induction c with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem and {P P' : α → Prop} {c : Prog Q R α} (h : Common.Leaves P c) (h' : Common.Leaves P' c) : Common.Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
/-- Steps after a program need to agree on its possible results only. -/
theorem congr {P : α → Prop} {c : Prog Q R α} {f f' : α → Prog Q R β} (h : Common.Leaves P c) (e : ∀ a, P a → f a = f' a) :
    c >>= f = c >>= f' := by
  induction c with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h r))
theorem calls {o : Q → Bool} {P : α → Prop} {c : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : Common.Leaves P c)
    (hc : c.Calls o a) (hf : ∀ x, P x → (f x).Calls o b) : (c >>= f).Calls o (a + b) := by
  induction c generalizing a with
  | ret x => exact (hf x h).mono (Nat.le_add_left _ _)
  | draw l k ih => exact fun y => ih y (h y) (hc y)
  | ask x k ih =>
    refine ⟨hc.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (h r) (hc.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hc.1; omega]
end Ends

section Served
variable {Q Q' α σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}

/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem serve_abs_inv (abs : σ → τ) {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : ∀ x s, I s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (keep : ∀ x s, I s → Common.Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : I s) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, map_bind, bind_map_left, ih _ hs]
  | hc x f ih =>
    simp only [serve_seq, serve_call, map_bind, ← e x s hs, bind_map_left]
    exact Ends.congr (keep x s hs) fun r hr => ih r.1 hr

/-- Counts of a served run, by classes with weights, on the states of an invariant. -/
theorem calls_serve_inv {o' : Q' → Bool} (J : Finset ι) (c : ι → Q → Bool) (k : ι → ℕ) {I : σ → Prop}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, I s → (h x s).Calls o' (∑ i ∈ J, k i * (c i x).toNat))
    (keep : ∀ x s, I s → Common.Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} {m : ι → ℕ} (hp : ∀ i ∈ J, p.Calls (c i) (m i))
    {s : σ} (hs : I s) : (p.serve h s).Calls o' (∑ i ∈ J, k i * m i) := by
  induction p generalizing s m with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (fun i hi => hp i hi b) hs
  | ask x f ih =>
    refine (Ends.calls (keep x s hs) (hh x s hs) fun r hr => ih r.1 (fun i hi => (hp i hi).2 r.1) hr).mono ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => by rw [← Nat.mul_add, Nat.add_sub_cancel' (hp i hi).1]

/-- A served run makes no call of a class if no answer on a state of the invariant makes one. -/
theorem calls_serve_zero {o' : Q' → Bool} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, I s → (h x s).Calls o' 0) (keep : ∀ x s, I s → Common.Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α)
    {s : σ} (hs : I s) : (p.serve h s).Calls o' 0 := by
  simpa using calls_serve_inv (∅ : Finset Unit) (fun _ _ => false) (fun _ => 0) (m := fun _ => 0) (p := p)
    (fun x s i => by simpa using hh x s i) keep (by simp) hs
end Served

variable {G : Setting} [G.Chosen] {X : G.Profile}

/-- The entries of a table, by label. -/
def entries (t : G.Table) : G.Answers
  | .seed n U => (t.src n U, t.side n U, t.blind n U)
  | .join n j v => t.join n j v
  | .pad r g a => t.pad r g a
  | .verdict g v a => t.verdict g v a
  | .cover r g B => t.cover r g B

@[simp] theorem entries_table (t : G.Answers) : entries t.table = t := by funext u; cases u <;> rfl
@[simp] theorem table_entries (t : G.Table) : (entries t).table = t := rfl

/-- Tables are answers to all labels of the engine. -/
def tableEquiv : G.Answers ≃ G.Table := ⟨Answers.table, entries, entries_table, table_entries⟩

/-- The key of a label that a holder has is hidden in the sense of `Table.mix`. -/
def Veiled : G.KeyName → Prop
  | .inl U => U = G.plus
  | .inr (.inl a) => Quiet a
  | .inr (.inr B) => Disjoint B G.corrupt

theorem entries_mix (h k : G.Table) (u : G.Use) :
    entries (h.mix k) u = if Veiled u.key then entries h u else entries k u := by
  cases u <;> simp only [entries, Table.mix, pick, Veiled, Use.key] <;> split_ifs with e <;> simp_all

/-- The state with these two tables. -/
def dressed (s : G.Real) (h : G.Table) (k : Option (G.Program → G.Table)) : G.Real := { s with hid := h, known := k }

/-- Salts, runs and joins belong to honest parties, come after the known streams are named, and hold requests of the profile. -/
structure Inv (X : G.Profile) (s : G.Real) : Prop where
  salt : ∀ i, (s.salt i).isSome → i ∉ G.corrupt ∧ s.known.isSome
  runs : ∀ i n L, s.runs i n = .joining L ∨ s.runs i n = .live L →
    i ∉ G.corrupt ∧ s.known.isSome ∧ ∃ x, X.parse x = some L.req
  joined : ∀ i n y, s.joined i n = some y → i ∉ G.corrupt ∧ s.known.isSome ∧ ∃ x r, X.parse x = some r ∧ r.prog = y.1

theorem Inv.first (t : G.Table) : Inv X (.first t) :=
  ⟨fun _ h => by simp [Real.first] at h, fun _ _ _ h => by simp [Real.first] at h, fun _ _ _ h => by simp [Real.first] at h⟩

theorem Inv.dressed {s : G.Real} (hs : Inv X s) (h : G.Table) {k : Option (G.Program → G.Table)} (hk : s.known.isSome → k.isSome) :
    Inv X (dressed s h k) :=
  ⟨fun i e => ⟨(hs.salt i e).1, hk (hs.salt i e).2⟩, fun i n L e => ⟨(hs.runs i n L e).1, hk (hs.runs i n L e).2.1,
    (hs.runs i n L e).2.2⟩, fun i n y e => ⟨(hs.joined i n y e).1, hk (hs.joined i n y e).2.1, (hs.joined i n y e).2.2⟩⟩

theorem shaped_of_ok {M : G.Program → G.Matching} (hX : X.Ok M) : X.Shaped := fun x y h => (hX.good x y h).1.shape

/-- The program belongs to a request of the profile. -/
def Parsed (X : G.Profile) (P : G.Program) : Prop := ∃ x r, X.parse x = some r ∧ r.prog = P

/-- The call names streams. -/
def IsFix (c : G.Call) : Prop := ∃ k, c = .fix k

end SeedEngine.Keyed.Proof
