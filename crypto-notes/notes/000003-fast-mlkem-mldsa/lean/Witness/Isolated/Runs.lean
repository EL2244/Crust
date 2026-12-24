import Witness.Isolated.Search
import Witness.Claims.Outer
/-! # Tests for runs of public functions and for the conditions of contracts -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated
open NistP.Edge Controls Api Api.Claims

/-- A target whose functions are all external. -/
def over (X : Outside) (Λ : Leak := fun _ _ _ => []) : Below := ⟨⟨[], []⟩, X, Λ, 0x1f80, id⟩

/-- The calls out of `api.c`, as `Answers` describes them. -/
def edges (B : Below) : Outside := fun g a m =>
  if g ∈ enters then some (.int B.mode, m)
  else if g ∈ leaves then some (match a with | [_, .int r] => .int (r % 2 ^ 32) | _ => .unset, m) else B.X g a m
def traces (B : Below) : Leak := fun g a m => if g ∈ enters then [] else if g ∈ leaves then [] else B.Λ g a m ++ [.call g a]

def ran (A : Arch) (B : Below) (f : String) (args : List Val) (m : Mem) : Out := big A.text (edges B) (traces B) 60 (.call f args) #[] m

variable {A : Arch} {B : Below} {X : Outside} {Λ : Leak} {cpu : Nat} {f : String} {μ : Meaning} {g : Sig} {args args' : List Val} {m m' : Mem}
  {v : Val} {l : List Event} {ins : List Bytes}

theorem external {a} (h : Ev (over X Λ).P (over X Λ).X (over X Λ).Λ (.call f a) #[] m (.ok [v]) #[] m' l) :
    X f a m = some (v, m') ∧ l = Λ f a m ++ [.call f a] := by
  cases h with
  | outside _ b => exact ⟨b, rfl⟩
  | inside a => cases a

theorem ran_of (h : Runs A (over X Λ) f args m v m' l) :
    ran A (over X Λ) f args m = .more ∨ ran A (over X Λ) f args m = .ends (.ok [v]) #[] m' l := by
  obtain ⟨Y, L, a, h⟩ := h
  refine big_of (Api.Claims.Ev.more (fun g x n r k => ?_) h) 60
  have := a g x n r.1 r.2 k
  simp only [Answers, edges, traces] at this ⊢
  split at this
  · obtain ⟨-, a, b, c⟩ := this; exact ⟨by rw [ite_eq_left ‹_›, ← a, ← b], by rw [ite_eq_left ‹_›, c]⟩
  · split at this
    · obtain ⟨⟨_, _, rfl, a⟩, b, c⟩ := this
      exact ⟨by rw [ite_eq_right ‹_›, ite_eq_left ‹_›, ← b]; exact congrArg (fun v => some (v, r.2)) a.symm, by rw [ite_eq_right ‹_›, ite_eq_left ‹_›, c]⟩
    · simpa [*, over] using external this

/-! ## Runs -/

deriving instance DecidableEq for Out

instance {P t vars e vars'} : Shown (Ev P X Λ t vars m e vars' m' l) :=
  ⟨big P X Λ 60 t vars m = .ends e vars' m' l, fun h => of_big (of_decide_eq_true h)⟩

instance {φ : Nat → Nat → Prop} [a : ∀ s r, Shown (φ s r)] : Shown (∃ s r, args = [.int s, .int r] ∧ φ s r) :=
  match args with
  | [.int s, .int r] => ⟨(a s r).test, fun h => ⟨s, r, rfl, (a s r).sound h⟩⟩
  | _ => .never

instance : Shown (Answers B f args m v m' l) := by delta Answers; infer_instance

def alter (names : String → Bool) (k : Val × Mem → Val × Mem) (X : Outside) : Outside := fun g a m => (X g a m).map fun r => if names g then k r else r
/-- Another value is returned. -/
def flip (r : Val × Mem) : Val × Mem := (match r.1 with | .int n => .int (n ^^^ 1) | v => v, r.2)
def writeSeven (r : Val × Mem) : Val × Mem := (r.1, r.2.write ⟨0, 0, 1, 0⟩ [.byte 7])

/-- `X`, and `X` where the entry code, the exit code or the target returns another value or writes 7 to the first byte of memory. -/
def variants (X : Outside) : List Outside :=
  X :: [flip, writeSeven].flatMap fun k => [enters.contains, leaves.contains, fun g => !(enters ++ leaves).contains g].map (alter · k X)

/-- The runs under those of the `Xs` whose answers pass the test for `Ψ`. -/
def endings {Ψ : Leak → String → List Val → Mem → Val → Mem → Prop} [a : ∀ Λ g x n w n', Shown (Ψ Λ g x n w n')] (Xs : List Outside) (Λ : Leak)
    (P : Program) (f : String) (args : List Val) (m : Mem) : List {o : Val × Mem × List Event //
      ∃ X Λ, (∀ g x n w n', X g x n = some (w, n') → Ψ Λ g x n w n') ∧ Ev P X Λ (.call f args) #[] m (.ok [o.1]) #[] o.2.1 o.2.2} :=
  Xs.filterMap fun X =>
    match h : big P (fun g x n => (X g x n).filter fun r => (a Λ g x n r.1 r.2).test) Λ 60 (.call f args) #[] m with
    | .ends (.ok [v]) ⟨[]⟩ m' l => some ⟨(v, m', l), _, Λ, fun _ _ _ _ _ e => (a ..).sound (Option.filter_eq_some_iff.1 e).2, of_big h⟩
    | _ => none

abbrev Outcome (A : Arch) (B : Below) (f : String) (args : List Val) (m : Mem) := {o : Val × Mem × List Event // Runs A B f args m o.1 o.2.1 o.2.2}

def outcomes (A : Arch) (B : Below) (f : String) (args : List Val) (m : Mem) : List (Outcome A B f args m) := by
  delta Outcome Api.Runs; exact endings (variants (edges B)) (traces B) A.text f args m

instance : Shown (Runs A B f args m v m' l) :=
  (Shown.among (φ := fun o : Outcome A B f args m => o.1 = (v, m', l)) (outcomes A B f args m)).of fun ⟨o, e⟩ => by have := o.2; rwa [e] at this

instance {φ : Val → Mem → List Event → Prop} [∀ v m' l, Shown (φ v m' l)] : Shown (∃ v m' l, Runs A B f args m v m' l ∧ φ v m' l) :=
  (Shown.among (φ := fun o : Outcome A B f args m => φ o.1.1 o.1.2.1 o.1.2.2) (outcomes A B f args m)).of fun ⟨o, e⟩ => ⟨_, _, _, o.2, e⟩

instance {V : Nat → Val} {φ : Nat → Mem → List Event → Prop} [∀ r m' l, Shown (φ r m' l)] :
    Shown (∃ r m' l, Runs A B f args m (V r) m' l ∧ φ r m' l) :=
  (Shown.among (φ := fun o : Outcome A B f args m => ∃ r : Nat, r ∈ ([0, 1, 2] : List Nat) ∧ V r = o.1.1 ∧ φ r o.1.2.1 o.1.2.2) (outcomes A B f args m)).of
    fun ⟨o, r, _, e, h⟩ => ⟨r, _, _, e ▸ o.2, h⟩

instance : Shown (∃ v, Runs A B f args m v m' l) :=
  (Shown.among (φ := fun o : Outcome A B f args m => o.1.2 = (m', l)) (outcomes A B f args m)).of fun ⟨o, e⟩ => ⟨o.1.1, by have := o.2; rwa [e] at this⟩

instance : Shown (∃ n, Runs A B f args m v n l) :=
  (Shown.among (φ := fun o : Outcome A B f args m => o.1.1 = v ∧ o.1.2.2 = l) (outcomes A B f args m)).of fun ⟨o, e, e'⟩ => ⟨o.1.2.1, e ▸ e' ▸ o.2⟩

instance {p : Prop} {φ : List Event → Prop} [Shown p] [∀ l, Shown (φ l)] : Shown (∃ l, p ∧ Runs A B f args m v m' l ∧ φ l) :=
  .among ((outcomes A B f args m).map (·.1.2.2))

/-! ## Contracts -/

instance {o : Option Val} {φ : Ptr → Prop} [DecidablePred φ] : Decidable (∃ p, o = some (.ptr p) ∧ φ p) :=
  match o with
  | some (.ptr p) => decidable_of_iff (φ p) (by simp)
  | none | some (.int _) | some (.fn _) | some .unset => isFalse (by simp)

instance {c} : Decidable (plainCell c) := decidable_of_iff _ plain_iff

instance {b o} : Shown (g.Writes args b o) where
  test := (g.params.zip args).any fun
    | (.buffer _ _ _ l j _, .ptr p) => (l ++ j).any fun s => b = p.blk && p.off + s.1 ≤ o && o < p.off + s.2
    | _ => false
  sound h := by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    split at h
    · obtain ⟨s, hs, h⟩ := List.any_eq_true.1 h
      exact ⟨_, _, _, _, _, _, _, s, hx, hs, by simpa [and_assoc] using h⟩
    · cases h

instance : Shown (g.Spared args m m') where
  test := (g.params.zip args).all fun
    | (.buffer n _ _ (_ :: _) [] false, .ptr p) => (List.range n).all fun k =>
      m'.cell p.blk (p.off + k) = m.cell p.blk (p.off + k) || m'.cell p.blk (p.off + k) = .byte 0
    | _ => true
  sound h n a i o p hx ne k hk := by
    have := List.all_eq_true.1 h _ hx
    cases o with
    | nil => exact absurd rfl ne
    | cons => simpa using List.all_eq_true.1 this k (List.mem_range.2 hk)

instance : Shown (∀ b, form m' b = form m b) :=
  Shown.of (p := m'.size = m.size ∧ ∀ b ∈ List.range m.size, form m' b = form m b) fun ⟨e, h⟩ b => by
    by_cases k : b < m.size
    · exact h b (List.mem_range.2 k)
    · simp [form, Array.getElem?_eq_none (Nat.le_of_not_lt k), Array.getElem?_eq_none (e ▸ Nat.le_of_not_lt k : m'.size ≤ b)]

theorem unset_past {b o} (h : m.extent b ≤ o) : m.cell b o = .unset := by
  unfold Mem.cell; unfold Mem.extent at h
  cases e : m[b]? <;> simp_all

instance {φ : Nat → Nat → Prop} [∀ b o, Shown (φ b o)] : Shown (∀ b o, m'.cell b o = m.cell b o ∨ φ b o) :=
  Shown.of (p := ∀ b ∈ List.range (m.size + m'.size), ∀ o ∈ List.range (m.extent b + m'.extent b), m'.cell b o = m.cell b o ∨ φ b o) fun h b o => by
    by_cases k : o < m.extent b + m'.extent b
    · refine h b (List.mem_range.2 (Nat.lt_of_not_le fun n => ?_)) o (List.mem_range.2 k)
      simp [Mem.extent, Array.getElem?_eq_none (show m.size ≤ b by omega), Array.getElem?_eq_none (show m'.size ≤ b by omega)] at k
    · exact .inl (by rw [unset_past (by omega), unset_past (by omega)])

instance {φ : List Bytes → Prop} {c q} [∀ o, Shown (φ o)] [Shown q] : Shown (∃ outs, φ outs ∧ c = outs.map cells ∧ q) := .among [c.map Controls.contents]
instance {φ : List Bytes → Prop} {q} [∀ o, Shown (φ o)] [Shown q] : Shown (∃ outs, φ outs ∧ True ∧ q) := .among [[[7], Top.word 1]]
instance {φ : Nat → Prop} [∀ n, Shown (φ n)] : Shown (∃ n, φ n ∧ v = .int n) := .among v.nat.toList

instance [∀ i o, Shown (μ.post i o)] [∀ i, Shown (μ.fails i)] : Shown (μ.Gives m args ins v m') := by delta Meaning.Gives; infer_instance
instance {P} [∀ i, Denied (μ.pre i)] : Denied (μ.Admits P m args ins) := by delta Meaning.Admits; infer_instance

end PQ.Isolated
