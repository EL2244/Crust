import Refine.NunatakCores.Proof.Party.Fit
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

/-- Attempt i gets another flight. -/
def Memory.refly {φ : Type} (m : Memory φ) (i : ℕ) (o : Option φ) : Memory φ :=
  { m with attempts := m.attempts.modify i fun a => { a with flight := o } }
theorem fly_eq (m : Memory Flying) (i : ℕ) (f : Flying) : Signer.fly m i f = m.refly i (some f) := rfl

variable {φ : Type}
theorem memory_at (ρ : pool.Flight → φ) {p : pool.Pool} {i : ℕ} {a : pool.Open} (h : p.attempts.val[i]? = some a) :
    (memory ρ p).attempts[i]? = some (opened ρ a) := by simp [memory, h]
theorem memory_length (ρ : pool.Flight → φ) (p : pool.Pool) : (memory ρ p).attempts.length = p.attempts.val.length := by simp [memory]
theorem memory_refly (ρ : pool.Flight → φ) {p : pool.Pool} {i : Usize} {a : pool.Open} (h : p.attempts.val[i.val]? = some a) (o : Option pool.Flight) :
    memory ρ { p with attempts := p.attempts.set i { a with flight := o } } = (memory ρ p).refly i.val (o.map ρ) := by
  simp only [memory, Memory.refly, alloc.vec.Vec.set_val_eq, List.map_set, Memory.mk.injEq, true_and]
  refine List.ext_getElem? fun j => ?_
  by_cases c : i.val = j
  · subst c
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
    simp [hi, e, opened]
  · simp [List.getElem?_set_ne c, c]
theorem set_self {p : pool.Pool} {i : Usize} {a : pool.Open} (h : p.attempts.val[i.val]? = some a) : p.attempts.set i a = p.attempts := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
  have : (p.attempts.set i a).val = p.attempts.val := by rw [alloc.vec.Vec.set_val_eq, ← e, List.set_getElem_self]
  exact alloc.vec.Vec.ext _ _ this

namespace Memory
variable (m : Memory φ) (i : ℕ) (o o' : Option φ)
theorem refly_at {a : Opened φ} (h : m.attempts[i]? = some a) : (m.refly i o).attempts[i]? = some { a with flight := o } := by
  simp [refly, h]
theorem refly_refly : (m.refly i o).refly i o' = m.refly i o' := by
  simp only [refly, Memory.mk.injEq, true_and]
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_modify]
  cases m.attempts[j]? <;> simp
  split <;> rfl
theorem out_modify {α : Type} (l : List α) (i : ℕ) (g : α → α) (h : i < l.length) : out (l.modify i g) i = out l i := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
  · simp at h
  · rw [List.concat_eq_append] at *
    by_cases c : i < l.length
    · rw [List.modify_eq_set_getElem?, List.getElem?_append_left c, List.getElem?_eq_getElem c]
      simp only [Option.map_eq_map, Option.map_some, Option.getD_some]
      rw [List.set_append_left _ _ c, out_concat, out_concat]; simp
    · have : i = l.length := by simp at h; omega
      subst this
      rw [List.modify_eq_set_getElem?]
      simp only [List.getElem?_concat_length, Option.map_eq_map, Option.map_some, Option.getD_some]
      rw [List.set_append_right _ _ le_rfl]
      simp [out_concat, List.set_eq_of_length_le]
theorem refly_close : (m.refly i o).close i = m.close i := by
  cases h : m.attempts[i]? with
  | none =>
    have : m.refly i o = m := by simp only [refly]; rw [List.modify_eq_self (by simpa using h)]
    rw [this]
  | some a =>
    rw [close_eq h, close_eq (refly_at m i o h)]
    simp only [refly, out_modify _ _ _ (List.getElem?_eq_some_iff.1 h).1]
theorem refly_spend (part : ℕ) : (m.refly i o).spend i part = (m.spend i part).map fun x => (x.1, x.2.refly i o) := by
  cases h : m.attempts[i]? with
  | none => simp [spend, refly, h]
  | some a =>
    simp only [spend, refly_at m i o h, h, Option.bind_eq_bind, Option.bind_some]
    cases a.names[part]? with
    | none => rfl
    | some x =>
      show ((m.find x).bind _) = ((m.find x).bind _).map _
      cases m.find x with
      | none => rfl
      | some j =>
        show (m.items[j]?.bind _) = (m.items[j]?.bind _).map _
        cases m.items[j]? with
        | none => rfl
        | some k => simp only [Option.bind_some]; split <;> rfl
theorem refly_blank {a : Opened φ} (h : m.attempts[i]? = some a) (hf : a.flight.isSome) (f : φ) :
    (m.refly i (some f)).map (fun _ => ()) = m.map fun _ => () := by
  simp only [refly, Memory.map, Memory.mk.injEq, true_and]
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_map, List.getElem?_modify]
  by_cases c : i = j
  · subst c
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hf
    simp [h, Opened.map, hg]
  · cases m.attempts[j]? <;> simp [c]
end Memory

theorem FitParty.refly {P : Party} (h : FitParty P) {i : Usize} {a : pool.Open} (ha : P.pool.attempts.val[i.val]? = some a) (o : Option pool.Flight)
    (ho : ∀ f ∈ o, FitFlight P.share.group.profile f) :
    FitParty { P with pool := { P.pool with attempts := P.pool.attempts.set i { a with flight := o } } } := by
  refine h.touch (fun j x => if i.val = j then { x with flight := o } else x) ?_ fun j x hx => ?_
  · rw [memory_refly id ha, Option.map_id_fun, id, Memory.refly]
    congr 1
    refine List.ext_getElem? fun j => ?_
    simp only [List.getElem?_modify, List.getElem?_mapIdx]
    cases (memory id P.pool).attempts[j]? <;> simp
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, ho⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, (h.pool.attempts x (List.mem_of_getElem? hx)).2.2.2.2.2⟩
theorem FitParty.opened {P : Party} (h : FitParty P) {i : ℕ} {a : pool.Open} (ha : P.pool.attempts.val[i]? = some a) :
    let p := P.share.group.profile
    Signs p P.share.me.val a.signers.val ∧ a.approvers.val < 2 ^ p.n.val ∧ FitAttempt p a.data ∧ a.names.val.length = 1 + p.stages.val ∧
      (∀ x ∈ (a.names.val.map nameId).zipIdx, (memory id P.pool).Serve a.signers.val x) ∧ ∀ f ∈ a.flight, FitFlight p f := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.pool.attempts _ (List.mem_of_getElem? (memory_at id ha))
  exact ⟨h1, h2.2.2, h3, by simpa [NunatakCores.opened] using h4, h5, by simpa [NunatakCores.opened] using h6⟩
theorem FitParty.close {P : Party} (h : FitParty P) (i : Usize) (hi : i.val < P.pool.attempts.val.length) :
    pool.Pool.close P.pool i ⦃ r => memory flying r = (memory flying P.pool).close i.val ∧ FitParty { P with pool := r } ⦄ := by
  refine spec_mono ((pools_holds _ id P.pool P.limits).2.2.1 i (by rwa [memory_length])).1 fun r e => ⟨?_, h.below (e ▸ Memory.close_below _ _)⟩
  rw [memory_eq_map, e, memory_eq_map flying, Memory.map_close]
theorem FitParty.closeFlights {P : Party} (h : FitParty P) :
    pool.Pool.close_flights P.pool ⦃ r => memory flying r = (memory flying P.pool).closeFlights ∧ FitParty { P with pool := r } ⦄ := by
  refine spec_mono (pools_holds _ id P.pool P.limits).2.2.2.2.1 fun r e => ⟨?_, h.below (e ▸ Memory.closeFlights_below _)⟩
  rw [memory_eq_map, e, memory_eq_map flying, Memory.map_closeFlights]
theorem FitParty.clear {P : Party} (h : FitParty P) :
    pool.Pool.clear P.pool ⦃ r => memory flying r = ⟨[], []⟩ ∧ FitParty { P with pool := r } ⦄ := by
  refine spec_mono (pools_holds _ id P.pool P.limits).2.2.2.2.2.2.1 fun r e => ⟨?_, h.shrinks ?_⟩
  · rw [memory_eq_map, e]; rfl
  · rw [e]; exact ⟨by simp [Memory.Apart, Memory.names, Memory.keys], by simp, by simp⟩

/-- A step of the code against an outcome of the machine. After a refusal only the flights may differ. -/
def Did (P : Party) (out : Bytes) (cap : ℕ) (o : Signer.Outcome) (r : Except Abort ℕ) (P' : Party) (out' : Bytes) : Prop :=
  P' = { P with pool := P'.pool } ∧ FitParty P' ∧ match o.1 with
    | .ok (len, more) => r = .ok len ∧ len ≤ cap ∧ out' = out ++ more ∧ more.length ≤ 4416 ∧ memory flying P'.pool = o.2
    | .error e => r = .error e ∧ (memory flying P'.pool).map (fun _ => ()) = o.2.map fun _ => ()
def counted : core.result.Result Usize Abort → Except Abort ℕ | .Ok n => .ok n.val | .Err e => .error e
def uncounted : core.result.Result Unit Abort → Except Abort ℕ | .Ok _ => .ok 0 | .Err e => .error e
theorem Did.refuse {P : Party} (h : FitParty P) (out cap e out') : Did P out cap (.error e, memory flying P.pool) (.error e) P out' := ⟨rfl, h, rfl, rfl⟩

end Refine.NunatakCores
