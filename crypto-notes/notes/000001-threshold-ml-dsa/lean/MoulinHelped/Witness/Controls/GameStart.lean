import MoulinHelped.Witness.Controls.GameFlow
import MoulinHelped.Witness.Controls.GameWorld
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem t4_ok : t4.Ok := by
  refine ⟨subset_refl _, ?_, ?_, trivial⟩
  · exact ⟨i4, by rw [t4_old]; exact mem_univ _⟩
  · show G4.minBatch 0 ≤ #(G4.members 0); rw [show G4.members 0 = t4.parties from rfl, t4_old]; decide
def a0 (k0 : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)) : PrepRun G4 := ⟨i4, ⟨t4, []⟩, own0, [({}, {})], some k0, none⟩
def w0 (k0 : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)) : World G4 := ⟨[a0 k0], [], [], []⟩

theorem start4 (stop : Bool) (aim : Aim G4) (k₀ : ℕ) (σ : (U4 G4).σ)
    {k0 : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)} (hk : P0.party t4 i4 = .send {} k0) :
    step ρ0 (μ4 stop aim k₀) (.start i4 t4) (World.empty, σ) = PMF.pure (.sent {}, w0 k0, σ) := by
  have hc : i4 ∈ (t4.parties ∪ t4.receivers) \ G4.corrupt := by rw [t4_old]; decide
  simp only [step, answer, μ4, mode', StateT.run_bind]
  rw [show (StateT.run (fun s => pure ((U4 G4).takes t4 i4 s, s) : Laws (U4 G4) Bool) σ) = pure (true, σ) from rfl,
    pure_bind]
  dsimp only
  rw [if_pos ⟨t4_ok, hc, by decide, rfl, fun _ => by decide⟩]
  rw [show (ρ0 t4).party t4 i4 = .send {} k0 from hk]
  simp only [World.settle, Run.send, StateT.run_pure, pmf_pure', PMF.pure_map]
  rfl

def named0 : Party G4 → Option (PairStreams × PairStreams) := fun j =>
  if j ∈ G4.corrupt ∨ (match t4 with | Task.keygen _ => true | _ => false) = true ∨ j ∈ t4.receivers ∨ i4 ∈ t4.receivers then none else none
theorem named0_eq : named0 = fun _ => none := funext fun _ => by unfold named0; exact ite_self none
def ownN (T : Table G4) : PartyState G4 := ⟨fun j => (named0 j).getD (if j ∈ G4.corrupt then 0 else (T i4 j, T j i4)), 0, 0⟩
theorem ownN_eq (T : Table G4) : ownN T = o4 T := by simp [ownN, o4, named0_eq]
def a1 (T : Table G4) (m1 : Outgoing G4 (PartyState G4)) (k1 : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)) : PrepRun G4 :=
  { party := i4, transcript := ⟨t4, [r1]⟩, own := (⟨named0, 0, ∅⟩, 0), log := [(m1, m1.body (ownN T)), ({}, {})], wait := some k1,
    result := none }
def w1 (T : Table G4) (m1 : Outgoing G4 (PartyState G4)) (k1 : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)) : World G4 :=
  ⟨[a1 T m1 k1], if i4 ∈ m1.echo then [(i4, ⟨t4, [r1]⟩, (m1.body (ownN T)).entry)] else [], [(rid4, T)], []⟩
theorem inv1 (T : Table G4) (m1 : Outgoing G4 (PartyState G4)) (k1 : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)) :
    Inv 1 T (w1 T m1 k1) m1 k1 (a1 T m1 k1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, by simp [a1, own0, named0_eq], rfl, rfl, by simp [a1, ownN_eq], rfl, rfl⟩

theorem own_mk (l : List (PrepRun G4)) (tags : List (Tag G4)) (T : Table G4) (passed : List (SessionId G4 × (Party G4 → OutputShares)))
    (a : PrepRun G4) (hr : a.transcript.sid = some rid4) : (World.mk l tags [(rid4, T)] passed).own a =
      ⟨fun j => (a.own.1.named j).getD (if j ∈ G4.corrupt then 0 else (T a.party j, T j a.party)), a.own.1.received, a.own.2⟩ := by
  simp [World.own, hr, List.lookup]

theorem reply1 (stop : Bool) (aim : Aim G4) (k₀ : ℕ) (σ : (U4 G4).σ) {k0 : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)}
    {m1 : Outgoing G4 (PartyState G4)} {k1 : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)} (hk : k0 r1 r1.list = .send m1 k1) :
    step ρ0 (μ4 stop aim k₀) (.reply 0 r1 p0) (w0 k0, σ) =
      (unif (Table G4)).map fun T => (.sent (m1.body (o4 T)), w1 T m1 k1, σ) := by
  have ht (apart : Party G4 → Prop) : (a0 k0).take [] apart r1 p0 = some (.inr (k0 r1 r1.list)) :=
    take_ok (a0 k0) [] apart r1 rfl rfl rfl rfl (fun h => by simp at h)
  have hn1 : r1.nonces i4 = .inl 0 := by simp [r1]
  have hn2 : ∀ j i, r1.nonces j = .inl i → i < 1 := by
    intro j i hj; simp only [r1] at hj; split_ifs at hj; simp_all
  have hr : (⟨t4, [r1]⟩ : Transcript G4).sid = some rid4 := rid_of rfl
  simp only [step, answer, w0, List.getElem?_cons_zero, ht]
  simp only [a0, List.length_nil, List.length_singleton, if_true, hn1, not_true_eq_false, and_false, if_false, hr, List.lookup, Option.isSome_none,
    Bool.false_eq_true, true_and, zero_ne_one, t4_tries, ne_eq, not_true_eq_false, pure_bind, own0, p0, hk]
  rw [if_neg (not_not.2 hn2)]
  simp only [StateT.run_bind, StateT.run_map, μ4, mode', World.settle, Run.send, StateT.run_pure, pmf_pure']
  rw [show StateT.run ((U4 G4).pick (unif (Table G4))) σ = (unif (Table G4)).map (·, σ) from rfl]
  simp only [PMF.monad_map_eq_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, bind, ← ownN_eq,
    List.set_cons_zero, own_mk, hr]
  rfl
end MoulinHelped.Ablation.Game
