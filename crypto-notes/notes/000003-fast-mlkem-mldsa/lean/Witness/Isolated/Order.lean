import Witness.Isolated.Clauses
import TCB.Joined
/-! # The function that gives the trace in C is chosen before the call -/
namespace PQ.Isolated.Order
open NistP.Edge Controls Api Api.Claims Clauses
open Spec.Keccak (real)
set_option synthInstance.maxSize 100000

variable {A : Arch} {B : Below} {P : Program} {X : Outside} {Λ : Leak} {cpu : Nat} {f : String} {μ : Meaning} {c c' : Case} {l : List Event}

/-- One of the traces, whatever the arguments. -/
@[reducible] def fixed {α : Type} (const : List Event → α) (ls : List (List Event)) {φ : α → Prop} [∀ s, Shown (φ s)] : Shown (∃ s, φ s) :=
  .among (ls.map const)

/-! ## Public functions -/

instance [∀ i, Denied (μ.pre i)] [∀ i o, Shown (μ.post i o)] [∀ i, Shown (μ.fails i)] : Shown (PublicAtBoth A B cpu f μ c c') := by
  have := @fixed (Nat → List Val → List Bytes → Nat → List Event) (fun l _ _ _ _ => l)
    ([c, c'].flatMap fun d => tracesOf A B f (first cpu (way μ.sig) ++ d.args) d.mem)
  delta PublicAtBoth; infer_instance

instance {low low' top} : Shown (RefusesAtBoth A low low' top) := by
  have := @fixed (Bool → Nat → List Val → List Event) (fun l _ _ _ => l)
    ([toUse low top 0, toUse low' top 0].flatMap fun d => tracesOf A (over idle) use d.args d.mem)
  delta RefusesAtBoth; infer_instance

theorem shows : ¬PublicAtBoth (x86 joined) (over idle Isolated.showing) 0x80000001 use «using» (toUse 1 128 0) (toUse 1 128 1) := Isolated.shows
theorem tells : ¬RefusesAtBoth (x86 (posed use "tells")) 4 5 0 := Isolated.tells

/-! ## Functions of a target, on two keys that differ in the secret byte -/

abbrev zero := toUse 1 128 0
abbrev one := toUse 1 128 1

instance {t m x y} {φ : Val → Mem → List Event → Prop} [∀ v m' l, Shown (φ v m' l)] : Shown (∃ v m' l, Ev P X Λ t x m (.ok [v]) y m' l ∧ φ v m' l) :=
  let o := big P X Λ 60 t x m
  (Shown.among (φ := fun r : Val × Mem × List Event => Ev P X Λ t x m (.ok [r.1]) y r.2.1 r.2.2 ∧ φ r.1 r.2.1 r.2.2)
    ((value o).zip ((memory o).zip (trace o)))).of fun ⟨_, h⟩ => ⟨_, _, _, h⟩

instance {n a s} : Shown (∃ T : Nat → List Val → List Bytes → List Event, l = T n a s) := ⟨true, fun _ => ⟨fun _ _ _ => l, rfl⟩⟩
instance {g n a s w} : Shown (∃ T : String → Sig → Nat → List Val → List Bytes → View → List Event, l = T f g n a s w) :=
  ⟨true, fun _ => ⟨fun _ _ _ _ _ _ => l, rfl⟩⟩

abbrev SteadyAt (f : String) : Prop :=
  Steady code idle (fun _ _ _ => []) f «using» on [[zero.mem, zero.args, zero.ins], [one.mem, one.args, one.ins]]
abbrev CalmAt (f : String) : Prop :=
  Calm code idle (fun _ _ _ => 0) f «using» on [[zero.mem, zero.args, zero.ins], [one.mem, one.args, one.ins]]
abbrev BlindAt (f : String) : Prop :=
  Blind code (fun _ _ _ => False) (fun _ g μ => g = f ∧ μ = «using») on
    [[real, idle, fun _ _ _ => [], f, «using», «using».sig, zero.mem, zero.args, zero.ins],
     [real, idle, fun _ _ _ => [], f, «using», «using».sig, one.mem, one.args, one.ins]]

/-- The two runs have different traces, also as seen through `φ`. -/
theorem apart {φ : List Event → List Event} {T T' : List Event → Prop} {ψ ψ' : Val → Mem → Prop}
    (k : code.Loaded zero.mem → «using».sig.Fits zero.mem zero.args → «using».sig.Plain zero.mem zero.args →
      «using».sig.inCells zero.mem zero.args = zero.ins.map cells → True →
      ∃ v m l, Ev code X Λ (.call f zero.args) #[] zero.mem (.ok [v]) #[] m l ∧ T l ∧ ψ v m)
    (k' : code.Loaded one.mem → «using».sig.Fits one.mem one.args → «using».sig.Plain one.mem one.args →
      «using».sig.inCells one.mem one.args = one.ins.map cells → True →
      ∃ v m l, Ev code X Λ (.call f one.args) #[] one.mem (.ok [v]) #[] m l ∧ T' l ∧ ψ' v m)
    (d : (match call code X Λ f zero, call code X Λ f one with
      | .ends _ _ _ l, .ends _ _ _ l' => φ l != φ l'
      | _, _ => false) = true) : ∃ l l', T l ∧ T' l' ∧ φ l ≠ φ l' := by
  obtain ⟨a, b, c, e, -⟩ := valid_ok (P := code) (μ := «using») (c := zero) (by decide +kernel) trivial
  obtain ⟨_, _, l, r, t, -⟩ := k a b c e trivial
  obtain ⟨a, b, c, e, -⟩ := valid_ok (P := code) (μ := «using») (c := one) (by decide +kernel) trivial
  obtain ⟨_, _, l', r', t', -⟩ := k' a b c e trivial
  rcases big_of r 60 with r | r <;> rcases big_of r' 60 with r' | r' <;> rw [call, call, r, r'] at d <;> try cases d
  exact ⟨l, l', t, t', bne_iff_ne.1 d⟩

theorem unsteady : ¬SteadyAt "fastpq_turns" := fun ⟨_, k, k'⟩ =>
  let ⟨_, _, t, t', d⟩ := apart (φ := id) k k' (by decide +kernel); d (t.trans t'.symm)
theorem uncalm : ¬CalmAt "fastpq_turns" := fun ⟨_, k, k'⟩ =>
  let ⟨_, _, t, t', d⟩ := apart (φ := .map bare) k k' (by decide +kernel); d (t.trans t'.symm)
theorem seeing : ¬BlindAt "fastpq_turns" := fun ⟨_, k⟩ =>
  let ⟨k, k'⟩ := k nofun ⟨rfl, rfl⟩ (like_refl _)
  let ⟨_, _, t, t', d⟩ := apart (φ := id) k k' (by decide +kernel); d (t.trans t'.symm)

/-- The trace of the function that loads the byte and does not branch on it. -/
def looked : List Event := (trace (call code idle (fun _ _ _ => []) "fastpq_looks" zero)).headD []

theorem twins : PublicAtBoth (x86 joined) (over idle) 0x80000001 use «using» zero one ∧ RefusesAtBoth (x86 joined) 4 5 128 ∧
    SteadyAt "fastpq_looks" ∧ CalmAt "fastpq_looks" ∧ BlindAt "fastpq_looks" :=
  ⟨by shown, by shown, ⟨fun _ _ _ => looked, by shown⟩, ⟨fun _ _ _ => looked.map bare, by shown⟩,
    ⟨fun _ _ _ _ _ _ => looked, by shown⟩⟩

end PQ.Isolated.Order
