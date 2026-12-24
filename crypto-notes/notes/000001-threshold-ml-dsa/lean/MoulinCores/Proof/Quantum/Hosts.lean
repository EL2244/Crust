import MoulinCores.Proof.Quantum.Gains
import MoulinCores.Proof.Many
import Quantum.Lift.Proof.Recipe

/-! # The game and the forger around a quantum adversary -/
noncomputable section
namespace MoulinCores.Gained
open Common Common.KeyOnly Common.Ladder Function Classical Quantum.Lifting
variable {p : Profile} (C : Finset p.Party) (N : Counts)

/-- The honest signers over the simulator, as one host. -/
def joined (k : Public) (x : Bytes ⊕ Call p) (u : Book p × (bare p N).Sim × List Bytes × Table) :
    P (Two (fun _ => Out) Call.Reply x × Book p × (bare p N).Sim × List Bytes × Table) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (signers C N x u.1).serve (simHost (bare p N) k) u.2
theorem forger_eq (A : Adversary p (Bytes × Sig)) (k : Public) :
    forger N C A k = Prod.fst <$> A.serve (joined C N k) ({}, (bare p N).simStart, [], fun _ => none) := by
  rw [forger, toNma, serve_map, around_eq, serve_serve_pair, Functor.map_map, Functor.map_map]
  rfl
theorem costs_joined (k : Public) (x : Call p) (u) : Costs (fun _ => 1) (joined C N k (.inr x) u) 4 :=
  (Costs.serve (costs_simHost N k) (costs_step C N (c := price) (j := 1) (n := 4) (fun _ => le_rfl) le_rfl
    (fun x => by cases x <;> simp [price]) (fun _ _ _ _ => Nat.zero_le _) x u.1) _).map
theorem spends_four {α : Type} {x : P α} {j : ℕ} (h : Costs (fun _ => 1) x j) (n : ℕ) :
    Law.Spends (fun _ => true) x (j + 0 + n) fun _ m => 0 + n ≤ m :=
  Law.spends_of_calls (costs_iff.1 h) (by omega) fun _ _ _ => by omega

/-- Code that reads the hash through a table of set values, and makes at most `w` calls for each other call. -/
theorem hosts_served {X α J β K σ : Type} {R : X → Type} {F : Quantum.Attacker Unit (Bytes ⊕ X) (Two (fun _ => Out) R) α} {q d h m n w : ℕ}
    (sends : Sends Sum.isLeft F.shadow m) {G : Prog (Bytes ⊕ X) (Two (fun _ => Out) R) α → J → P β} (first : J → P K)
    (host : K → (x : Bytes ⊕ X) → σ → P (Two (fun _ => Out) R x × σ)) (s₀ : σ) (last : α → K × σ → P β) (T : σ → Table)
    (hf : ∀ j, Law.Calls (fun _ => true) (first j) 0) (reads : ∀ k x s, host k (.inl x) s = (·, s) <$> read (T s) x)
    (four : ∀ k x s, Costs (fun _ => 1) (host k (.inr x) s) w) (hl : ∀ r s, Law.Calls (fun _ => true) (last r s) n)
    (e : ∀ A j, G A j = first j >>= fun k => A.serve (host k) s₀ >>= fun r => last r.1 (k, r.2)) : Hosts F q d h (w * m + n) G := by
  have own (k : K) : Law.Own Sum.isLeft (fun _ => true) (fun x (v : K × σ) => (fun r => (r.1, v.1, r.2)) <$> host v.1 x v.2)
      (F.shadow ()) (k, s₀) (w * m + 0) :=
    own_of_spends (a := fun _ => true) (Φ := fun _ : K × σ => 0) (j := w)
      (host := fun x s => (fun r : _ × σ => (r.1, s.1, r.2)) <$> host s.1 x s.2) (by
        rintro (x | x) s n hx
        · simp at hx
        · exact Law.spends_map.2 (spends_four (four ..) n)) (sends ()) (k, s₀)
  refine ⟨fun caps => ?_, fun enc usual => ?_⟩
  · let c : Quantum.Code Unit (Two (fun _ => Out) R) α J (fun _ : Bytes => Out) β := ⟨K × σ, fun j => (fun k => ((), k, s₀)) <$> first j,
      fun x v => (fun r => (r.1, v.1, r.2)) <$> host v.1 x v.2, last⟩
    have run (A : Unit → _) (j) : G (A ()) j = c.run A j := by
      refine (e _ j).trans (.trans ?_ (Law.map_bind (fun k => ((), k, s₀)) (first j) _).symm)
      exact congrArg (first j).bind (funext fun k => carried host k (A ()) s₀ last)
    obtain ⟨within, same⟩ := (serve _ _ _ _ _ _ _ _ F c Sum.isLeft (fun _ => true) q d h 0 (w * m + 0) n
      (fun j => Law.spends_map.2 (Law.spends_of_calls (hf j) le_rfl fun k _ _ => own k)) hl).1 1 caps (by
        rintro (x | x) v hx
        · refine ⟨read (T v.2) x, ?_, by simp only [c, reads, Functor.map_map]⟩
          cases e : T v.2 x with
          | none => simp only [KeyOnly.read, e]; exact ⟨rfl, one_pos, fun _ => trivial⟩
          | some y => simp only [KeyOnly.read, e]; trivial
        · simp at hx)
    exact ⟨c, run, ⟨within.1, fun j => (within.2 j).mono (by omega)⟩, fun j => by
      show Quantum.Same (G (F.shadow ()) j) _
      rw [run]; exact same j⟩
  · rw [show h + (w * m + n) = w * m + 0 + h + n by omega]
    refine lifts_served ⟨usual.1, fun i => (usual.2 i).mono (fun _ => .inl) le_rfl le_rfl le_rfl⟩ first (fun _ => ()) host s₀ last hf ?_ own hl
      fun A j => e (A ()) j
    rintro k (x | x) s hx
    · cases e : T s x with
      | none => exact .inr ⟨x, id, rfl, by simp only [reads, KeyOnly.read, e]; rfl, fun _ => rfl⟩
      | some y => exact .inl ⟨y, by simp only [reads, KeyOnly.read, e]; rfl⟩
    · simp at hx
theorem joined_reads (k : Public) (x : Bytes) (s) : joined C N k (.inl x) s = (·, s) <$> read s.2.2.2 x := by
  simp only [Gained.joined, signers, MoulinCores.hash, serve_map, serve_call, KeyOnly.simHost, Functor.map_map]
theorem calls_won (key : Key) (a) (s : Book p × Vault p) : Law.Calls (fun _ => true) (won key a s) 4 :=
  costs_iff.1 (Costs.bind (Costs.of_calls (Prog.Calls.accepts Prog.Calls.call_one 55 _ _ _)) (fun _ => Costs.pure _ 0) (by omega))

end MoulinCores.Gained

namespace MoulinCores
open Common Common.KeyOnly Common.Ladder Function Classical Quantum.Lifting Gained

theorem quantumHosts : QuantumHosts := by
  intro p C N F q d h m sends
  have all {β : Type} (last : Bytes × Sig → Public × _ → P β) (n) (hl : ∀ r s, Law.Calls (fun _ => true) (last r s) n) {G}
      (e : ∀ A k, G A k = A.serve (joined C N k) ({}, (bare p N).simStart, [], fun _ => none) >>= fun r => last r.1 (k, r.2)) :
      Hosts F q d h (4 * m + n) G :=
    hosts_served sends pure (joined C N) _ last (·.2.2.2) (fun _ => trivial) (joined_reads C N) (costs_joined C N) hl e
  have hk (y) : (World.rom.hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  have e : forger N C = fun A k => Prod.fst <$> A.serve (joined C N k) ({}, (bare p N).simStart, [], fun _ => none) :=
    funext fun A => funext (forger_eq C N A)
  rw [e]
  exact ⟨hosts_served sends (fun _ => sample (ideal Stock.key)) (oneHost C N) ({}, {}) (fun a s => won s.1 a s.2) (fun _ _ => none)
      (fun _ _ _ => trivial) (fun _ _ _ => rfl) (costs_whole C N) (fun a s => calls_won s.1 a s.2) fun A _ => game_whole C N A,
    all (fun a _ => pure a) 0 (fun _ _ => trivial) fun _ _ => rfl,
    all (fun r s => accepts World.rom.hash 55 (.of s.1.1 s.1.2) r.1 r.2) 4
      (fun _ _ => law_calls (calls_accepts (c := 1) _ _ _ hk _)) fun A k => Law.map_bind Prod.fst (A.serve (joined C N k) _) _,
    all (fun r s => (fun x : Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) => (x.1, x.2.1, r.2.z)) <$> recompute World.rom.hash (.of s.1.1 s.1.2) r.1 r.2) 3
      (fun _ _ => Law.calls_map.2 (law_calls (calls_recompute (c := 1) _ _ _ hk)))
      fun A k => Law.map_bind Prod.fst (A.serve (joined C N k) _) _⟩

end MoulinCores
