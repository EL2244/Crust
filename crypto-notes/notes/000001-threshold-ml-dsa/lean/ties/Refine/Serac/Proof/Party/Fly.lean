import Refine.Serac.Proof.Party.Given
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get vec_get_mut)
variable {φ : Type}
/-- Attempt i gets another flight. -/
def refly (m : Memory φ) (i : ℕ) (o : Option φ) : Memory φ := { m with attempts := m.attempts.modify i fun a => { a with flight := o } }
theorem fly_mem (σ : Signing.State) (i : ℕ) (x : Flying) : (Signing.fly σ i x).mem = refly σ.mem i (some x) := rfl
theorem memory_at (ρ : pool.Flight → φ) {p : pool.Pool} {i : ℕ} {a : pool.Open} (h : p.attempts.val[i]? = some a) :
    (memory ρ p).attempts[i]? = some (openedOf ρ a) := by simp [memory, h]
theorem memory_length (ρ : pool.Flight → φ) (p : pool.Pool) : (memory ρ p).attempts.length = p.attempts.val.length := by simp [memory]
theorem memory_refly (ρ : pool.Flight → φ) {p : pool.Pool} {i : Usize} {a : pool.Open} (h : p.attempts.val[i.val]? = some a) (o : Option pool.Flight) :
    memory ρ { p with attempts := p.attempts.set i { a with flight := o } } = refly (memory ρ p) i.val (o.map ρ) := by
  simp only [memory, refly, alloc.vec.Vec.set_val_eq, List.map_set, Memory.mk.injEq, true_and]
  refine List.ext_getElem? fun j => ?_
  by_cases c : i.val = j
  · subst c
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
    simp [hi, e, openedOf]
  · simp [List.getElem?_set_ne c, c]
theorem set_self {p : pool.Pool} {i : Usize} {a : pool.Open} (h : p.attempts.val[i.val]? = some a) : p.attempts.set i a = p.attempts := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
  have : (p.attempts.set i a).val = p.attempts.val := by rw [alloc.vec.Vec.set_val_eq, ← e, List.set_getElem_self]
  exact alloc.vec.Vec.ext _ _ this

section
variable (m : Memory φ) (i : ℕ) (o o' : Option φ)
theorem refly_at {a : Opened φ} (h : m.attempts[i]? = some a) : (refly m i o).attempts[i]? = some { a with flight := o } := by simp [refly, h]
theorem refly_refly : refly (refly m i o) i o' = refly m i o' := by
  simp only [refly, Memory.mk.injEq, true_and]
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_modify]
  cases m.attempts[j]? <;> simp
  split <;> rfl
theorem refly_close : (refly m i o).close i = m.close i := by
  cases h : m.attempts[i]? with
  | none =>
    have : refly m i o = m := by simp only [refly]; rw [List.modify_eq_self (by simpa using h)]
    rw [this]
  | some a =>
    unfold Memory.close
    rw [refly_at m i o h, h]
    simp only [refly, Option.elim, NunatakCores.Memory.out_modify _ _ _ (List.getElem?_eq_some_iff.1 h).1]
theorem refly_bound (part : ℕ) : (refly m i o).bound i part = m.bound i part := by
  cases h : m.attempts[i]? with
  | none => simp [Memory.bound, refly, h]
  | some a => simp only [Memory.bound, refly_at m i o h, h, Option.bind_eq_bind, Option.bind_some]; rfl
theorem refly_spend (part : ℕ) : (refly m i o).spend i part = (m.spend i part).map fun x => (x.1, refly x.2 i o) := by
  simp only [Memory.spend, refly_bound, Option.bind_eq_bind]
  cases m.bound i part with
  | none => rfl
  | some j =>
    show (m.items[j]?.bind _) = (m.items[j]?.bind _).map _
    cases m.items[j]? <;> rfl
end

theorem _root_.Refine.Serac.FitParty.refly {P : Party} (h : FitParty P) {i : Usize} {a : pool.Open} (ha : P.pool.attempts.val[i.val]? = some a)
    (o : Option pool.Flight) (ho : ∀ x ∈ o, FitFlight P.share.group.profile a.signers.val x) :
    FitParty { P with pool := { P.pool with attempts := P.pool.attempts.set i { a with flight := o } } } := by
  have e := memory_refly id ha o
  refine ⟨h.share, h.keys, h.layer, h.limits, h.named, h.noise, h.salt, ?_, h.work, ?_⟩
  · rw [e]
    refine ⟨h.pool.items, h.pool.kits, h.pool.pools, fun x hx => ?_⟩
    obtain ⟨j, c⟩ := List.getElem?_of_mem hx
    simp only [Proof.refly, List.getElem?_modify, Option.map_eq_map, Option.map_eq_some_iff] at c
    obtain ⟨g, c, rfl⟩ := c
    obtain ⟨h1, h2, h3, h4⟩ := h.pool.attempts g (List.mem_of_getElem? c)
    split
    · rename_i s
      subst s
      cases c.symm.trans (memory_at id ha)
      exact ⟨h1, h2, h3, by simpa [openedOf] using ho⟩
    · exact ⟨h1, h2, h3, h4⟩
  · have := h.count
    rw [e]
    simpa [Proof.refly, Memory.count] using this
theorem _root_.Refine.Serac.FitParty.opened {P : Party} (h : FitParty P) {i : ℕ} {a : pool.Open} (ha : P.pool.attempts.val[i]? = some a) :
    let p := P.share.group.profile
    Signs p P.share.me.val a.signers.val ∧ FitAttempt p a.data ∧ a.names.val.length = 1 + stages p ∧ ∀ x ∈ a.flight, FitFlight p a.signers.val x := by
  obtain ⟨h1, h2, h3, h4⟩ := h.pool.attempts _ (List.mem_of_getElem? (memory_at id ha))
  exact ⟨h1, h2, by simpa [openedOf] using h3, by simpa [openedOf] using h4⟩
theorem _root_.Refine.Serac.FitParty.me_lt {P : Party} (h : FitParty P) : P.share.me.val < 32 := by
  have := h.share.me; have := h.row.sizes; omega
theorem _root_.Refine.Serac.FitParty.signer {P : Party} (h : FitParty P) {S : ℕ} (hS : Signs P.share.group.profile P.share.me.val S)
    {layer : Slice (Array U8 32#usize)} (e : layer.val = P.layer.val.val) : Signer P.share layer P.limits S :=
  ⟨h.share, e ▸ h.layer_length, h.limits, h.named, hS⟩

/-- The state of the machine that a party holds. -/
def stateOf (P : Party) (failed : Bool) : Signing.State := ⟨memory flying P.pool, P.used.2.val, failed⟩
/-- P' differs from P in memory, in the count of releases and, if it failed, in the batch in work. -/
def Moved (P P' : Party) (failed : Bool) : Prop :=
  P' = { P with pool := P'.pool, used := (P.used.1, P'.used.2), work := if failed then none else P.work } ∧ FitParty P'
/-- A step of the code against an outcome of the machine, which reads at most cap bytes. -/
def Did (P : Party) (out : Bytes) (cap : ℕ) (o : Signing.Outcome) (r : Except Abort ℕ) (P' : Party) (out' : Bytes) : Prop :=
  Moved P P' o.2.failed ∧ stateOf P' o.2.failed = o.2 ∧ P'.used.2.val ≤ P.used.2.val + 1 ∧ match o.1 with
    | .ok (len, more) => r = .ok len ∧ len ≤ cap ∧ out' = out ++ more ∧ more.length ≤ 8192 ∧ o.2.failed = false
    | .error e => r = .error e
def counted : core.result.Result Usize Abort → Except Abort ℕ | .Ok n => .ok n.val | .Err e => .error e
def uncounted : core.result.Result Unit Abort → Except Abort ℕ | .Ok _ => .ok 0 | .Err e => .error e
theorem Did.refuse {P : Party} (h : FitParty P) (out cap e out') : Did P out cap (.error e, stateOf P false) (.error e) P out' :=
  ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl⟩

variable [X : serac.Ext] [G : Given]
theorem _root_.Refine.Serac.FitParty.close (W : Words64) {P : Party} (h : FitParty P) (i : Usize) (hi : i.val < P.pool.attempts.val.length) :
    pool.Pool.close P.pool i ⦃ r => memory flying r = (memory flying P.pool).close i.val ∧ FitParty { P with pool := r } ⦄ :=
  spec_mono (spec_both ((G.pools W _ flying P.pool P.limits).2.2.2.1 i (by rwa [memory_length])).1
    ((G.pools W _ id P.pool P.limits).2.2.2.1 i (by rwa [memory_length])).1) fun _ e => ⟨e.1, h.sub (e.2 ▸ close_sub _ _)⟩
theorem _root_.Refine.Serac.FitParty.closeFlights (W : Words64) {P : Party} (h : FitParty P) :
    pool.Pool.close_flights P.pool ⦃ r => memory flying r = (memory flying P.pool).closeFlights ∧
      memory id r = (memory id P.pool).closeFlights ∧ FitParty { P with pool := r } ⦄ :=
  spec_mono (spec_both (G.pools W _ flying P.pool P.limits).2.2.2.2.1 (G.pools W _ id P.pool P.limits).2.2.2.2.1)
    fun _ e => ⟨e.1, e.2, h.sub (e.2 ▸ closeFlights_sub _)⟩
theorem discard_spec {P : Party} (h : FitParty P) :
    Party.discard P ⦃ P' => With { P with work := none } P' {} ∧ memory flying P'.pool = {} ⦄ := by
  unfold Party.discard
  refine spec_bind G.whole.1 fun pl e => (spec_ok _).2 ⟨⟨rfl, e, h.idle.sub (e ▸ empty_sub _)⟩, ?_⟩
  simp only [memory, Memory.mk.injEq, List.map_eq_nil_iff] at e ⊢
  exact e

end Refine.Serac.Proof
