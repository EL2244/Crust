import Refine.NunatakCores.Proof.Rules.Base
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open Common (Bytes)

variable {φ ψ : Type}
def Opened.map (g : φ → ψ) (a : Opened φ) : Opened ψ := ⟨a.key, a.signers, a.approvers, a.approved, a.names, a.data, a.flight.map g⟩
def Memory.map (m : Memory φ) (g : φ → ψ) : Memory ψ := ⟨m.items, m.attempts.map (Opened.map g)⟩
@[simp] theorem Opened.map_key (g : φ → ψ) (a : Opened φ) : (a.map g).key = a.key := rfl
@[simp] theorem Opened.map_names (g : φ → ψ) (a : Opened φ) : (a.map g).names = a.names := rfl
@[simp] theorem Opened.map_flight (g : φ → ψ) (a : Opened φ) : (a.map g).flight = a.flight.map g := rfl
theorem opened_comp (g : φ → ψ) (ρ : pool.Flight → φ) (a : pool.Open) : opened (g ∘ ρ) a = (opened ρ a).map g := by
  simp [opened, Opened.map]
theorem memory_comp (g : φ → ψ) (ρ : pool.Flight → φ) (p : pool.Pool) : memory (g ∘ ρ) p = (memory ρ p).map g := by
  simp [memory, Memory.map, opened_comp]
theorem memory_eq_map (ρ : pool.Flight → φ) (p : pool.Pool) : memory ρ p = (memory id p).map ρ := memory_comp ρ id p

namespace Memory
variable (m : Memory φ) (g : φ → ψ)
@[simp] theorem map_items : (m.map g).items = m.items := rfl
@[simp] theorem map_attempts : (m.map g).attempts = m.attempts.map (Opened.map g) := rfl
@[simp] theorem map_names : (m.map g).names = m.names := rfl
@[simp] theorem map_keys : (m.map g).keys = m.keys := by simp [keys, Function.comp_def]
theorem map_apart : (m.map g).Apart ↔ m.Apart := by simp [Apart]
theorem map_find (x : Ident) : (m.map g).find x = m.find x := rfl
theorem map_attempt (s : Bytes) (k : ℕ) : (m.map g).attempt s k = m.attempt s k := by
  simp only [attempt, map_attempts, List.findIdx?_map]
  congr!
theorem map_close (i : ℕ) : (m.map g).close i = (m.close i).map g := by
  cases h : m.attempts[i]? with
  | none => rw [close_none h, close_none (by simp [h])]
  | some a => rw [close_eq h, close_eq (a := a.map g) (by simp [h])]; simp [map, out_map]
theorem map_closeHolder (s : Stand) : (m.map g).closeHolder s = (m.closeHolder s).map g := by
  cases s with
  | bound x =>
    simp only [closeHolder, map_attempt]
    cases m.attempt x.1 x.2 with
    | none => rfl
    | some i => exact map_close m g i
  | _ => rfl
theorem map_erase (i : ℕ) : (m.map g).erase i = (m.erase i).map g := rfl
theorem map_put (i : ℕ) (s : Stand) : (m.map g).put i s = (m.put i s).map g := rfl
theorem map_drop (i : ℕ) : (m.map g).drop i = (m.drop i).map g := by
  cases h : m.items[i]? with
  | none => rw [drop_none h, drop_none (m := m.map g) h]
  | some a => rw [drop_eq h, drop_eq (m := m.map g) h, map_erase, map_closeHolder]
theorem map_spend (i part : ℕ) : (m.map g).spend i part = (m.spend i part).map fun x => (x.1, x.2.map g) := by
  simp only [spend, map_attempts, List.getElem?_map, map_find, map_items, Option.bind_eq_bind]
  cases m.attempts[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some, Opened.map_names, Opened.map_key]
    cases a.names[part]? with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases m.find x with
      | none => rfl
      | some j =>
        simp only [Option.bind_some]
        cases m.items[j]? with
        | none => rfl
        | some h => by_cases c : h.state = .bound a.key <;> simp [c, map_erase]
theorem map_admits (o : items.Order) (n : ℕ) : (m.map g).admits o n = m.admits o n := rfl
theorem map_sweep {hit : Memory φ → ℕ → Prop} {act : Memory φ → ℕ → Memory φ} {hit' : Memory ψ → ℕ → Prop} {act' : Memory ψ → ℕ → Memory ψ}
    (h1 : ∀ m i, hit' (m.map g) i ↔ hit m i) (h2 : ∀ m i, act' (m.map g) i = (act m i).map g) :
    ∀ n i (m : Memory φ), sweep hit' act' n i (m.map g) = (sweep hit act n i m).map g
  | 0, _, _ => rfl
  | n + 1, i, m => by
    rw [sweep, sweep]
    by_cases c : hit m i
    · rw [if_pos c, if_pos ((h1 m i).2 c), h2, map_sweep h1 h2]
    · rw [if_neg c, if_neg fun x => c ((h1 m i).1 x), map_sweep h1 h2]
theorem map_closeFlights : (m.map g).closeFlights = m.closeFlights.map g := by
  rw [closeFlights, closeFlights, map_attempts, List.length_map]
  refine map_sweep g (fun m i => ?_) (fun m i => map_close m g i) _ _ _
  simp only [map_attempts, List.getElem?_map]
  cases m.attempts[i]? <;> simp
theorem map_fail : (m.map g).fail = m.fail.map g := map_sweep g (fun _ _ => Iff.rfl) (fun _ _ => rfl) _ _ _
theorem map_dropNamed (x : Ident) : (m.map g).dropNamed x = (m.dropNamed x).map g :=
  map_sweep g (fun _ _ => Iff.rfl) (fun m i => map_drop m g i) _ _ _
theorem map_lock (places : List ℕ) : (m.map g).lock places = (m.lock places).map g := by
  induction places generalizing m with
  | nil => rfl
  | cons i l ih =>
    simp only [lock, List.foldl_cons, map_items] at ih ⊢
    cases m.items[i]? with
    | none => exact ih m
    | some h => simp only [Option.elim_some]; rw [map_closeHolder, map_put]; exact ih _

/-- After closeFlights each attempt is ready. -/
theorem closeFlights_ready : ∀ a ∈ m.closeFlights.attempts, a.flight = none := by
  obtain ⟨j, h1, h2⟩ := sweep_ind (hit := fun (m : Memory φ) i => ∃ a ∈ m.attempts[i]?, a.flight.isSome) (act := close)
    (fun n i m => n + i = m.attempts.length ∧ ∀ j < i, ∀ a ∈ m.attempts[j]?, a.flight = none) (by
      rintro n i m ⟨h1, h2⟩ ⟨a, ha, -⟩
      rw [close_eq ha]
      refine ⟨by simp only [out_length]; omega, fun j hj => ?_⟩
      simp only [out_before (show i < m.attempts.length by omega) hj]
      exact h2 j hj) (by
      rintro n i m ⟨h1, h2⟩ c
      refine ⟨by omega, fun j hj a ha => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj a ha
      · by_contra hf
        exact c ⟨a, ha, Option.isSome_iff_ne_none.2 hf⟩) m.attempts.length 0 m ⟨rfl, by simp⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact h2 i (by rw [closeFlights] at hi; omega) _ (List.getElem?_eq_getElem hi)
variable {m} in
/-- closeFlights does not read what the flights hold. -/
theorem closeFlights_congr {m' : Memory φ} (h : m.map (fun _ => ()) = m'.map fun _ => ()) : m.closeFlights = m'.closeFlights := by
  have e : m.closeFlights.map (fun _ => ()) = m'.closeFlights.map fun _ => () := by rw [← map_closeFlights, h, map_closeFlights]
  have r := m.closeFlights_ready
  have r' := m'.closeFlights_ready
  generalize m.closeFlights = x at *
  generalize m'.closeFlights = y at *
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [map, mk.injEq] at e r r' ⊢
  refine ⟨e.1, ?_⟩
  have back : ∀ l : List (Opened φ), (∀ a ∈ l, a.flight = none) → (l.map (Opened.map fun _ => ())).map
      (fun a => (⟨a.key, a.signers, a.approvers, a.approved, a.names, a.data, none⟩ : Opened φ)) = l := fun l hl => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun a ha => ?_
    have := hl a ha
    cases a
    simp_all [Opened.map]
  rw [← back b r, e.2, back d r']
end Memory

end Refine.NunatakCores
