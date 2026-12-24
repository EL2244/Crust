import Refine.MoulinMajorityFull.Proof.JoinPlanSettlePacked
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {k : Kit G} {X : Tables} {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {r : RunOf G}

theorem settles_signer {p : Paused G β} {c common private' φ h out M D} {g : Moved G}
    (ht : t.Ok) (hP : RoundPlanAll X view d t r p.prog) {f : Fault} (hs : h.sound = true)
    (hF : FineAll X c p common private' φ h g)
    (hA : Agree k out t.attempts h M D g (next X (p.prog (some (common, private', φ))) (stepLine h)))
    (s : St G) (hR : r.Reads s t) (j : Party G) (q : Proc G) (n : ℕ) (key : Bytes)
    (hk2 : r.kind = 2) (hkeep : r.party ∈ t.signers) (hlt : r.round < packedPassAt) :
    Settles X view d t s j q n (r.heard X common private') key h (Closed c g)
      (s.after j q f n (r.heard X common private') key common private' g.1)
      (next X (p.prog (some (common, private', φ))) (stepLine h)) := by
  obtain ⟨S, key', K, et, u⟩ := hR (.inl hk2)
  have h18 : r.round < 18 := hlt
  have nS : ¬ r.Stores := fun x => by rcases x.1 with x | x <;> omega
  have nW : ¬ r.Wide := fun x => by have := x.1; omega
  have T := Send.RoundPlanAll.turn hP common private' φ h hs
  have A := hA
  have F := hF.1
  unfold TurnAll at T
  dsimp only at T
  generalize hr : r.heard X common private' = r' at T ⊢
  have e0 : r' = { r with sid := r'.sid, transcript := r'.transcript, rho := r'.rho, t := r'.t } := hr ▸ Send.heard_eq r common private'
  have ek : r'.kind = r.kind := by rw [e0]
  have ef : r'.round = r.round := by rw [e0]
  have eseat : r'.party = r.party := by rw [e0]
  have etask : r'.task s = r.task s := by rw [e0]; rfl
  have nS' : ¬ r'.Stores := by unfold RunOf.Stores; rw [ek, ef]; exact nS
  have hkeeps : ∃ t' ∈ r'.task s, r'.party ∈ t'.signers := by
    refine ⟨_, by rw [etask, u]; rfl, ?_⟩
    rw [eseat]; subst et; obtain ⟨K0, k0, w0⟩ := K; cases k0 <;> exact hkeep
  have tries : t.attempts ≠ 0 := by
    subst et; obtain ⟨K0, k0, w0⟩ := K; have : 4 ≤ K0 := ht.2.2.2.1; show K0 ≠ 0; omega
  have c5 (P : Prop) : ¬ (r'.kind = 5 ∧ P) := fun x => by have := x.1; omega
  have c1 (P : Prop) : ¬ (r'.kind = 1 ∧ P) := fun x => by have := x.1; omega
  have c14 (P : Prop) : ¬ ((r'.kind = 1 ∨ r'.kind = 4) ∧ P) := fun x => by rcases x.1 with x | x <;> omega
  have c4 : ¬ (r'.kind = 2 ∧ r'.round = readyAt) := fun x => by
    have := x.2; simp only [readyAt] at this; omega
  have c6 (P : Prop) : ¬ (r'.kind = 3 ∧ P) := fun x => by have := x.1; omega
  have c7 (P : Prop) : ¬ (r'.kind = 2 ∧ r'.slots ≠ 0 ∧ ¬ r'.passed = true ∧ r'.round = packedPassAt ∧ P) := fun x => by
    have := x.2.2.2.1; omega
  have c8 : ¬ (r'.kind = 2 ∧ r'.slots ≠ 0 ∧ ¬ r'.passed = true ∧ r'.round + 1 = packedPassAt ∧
      ¬ ∃ t ∈ RunOf.task s r', r'.party ∈ t.signers) := fun x => x.2.2.2.2 hkeeps
  rcases e : next X (p.prog (some (common, private', φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, q', l'⟩ | _ | _ <;>
    rw [e] at T A <;> try exact T.elim
  · refine ⟨T.1, T.2.1, ?_⟩
    rcases A with a | a | ⟨z, b, a⟩
    · rw [a]; exact .inl rfl
    · refine .inr ⟨(F l' e).1, by omega, ?_⟩
      rw [a]
      simp only [St.after, List.length_nil, Nat.zero_ne_one, if_false, if_neg (c5 _), if_neg (c1 _), if_neg (c14 _), if_neg c4,
        if_neg (c6 _), if_neg (c7 _), if_neg c8]
      rfl
    · exact absurd z tries
  · obtain ⟨u', kd, b, lf⟩ := T
    obtain ⟨m, a1, a2⟩ := A
    obtain rfl : m = [b] := by simpa [lf] using a1.symm
    refine ⟨u', b, lf, ?_⟩
    rw [a2]
    simp only [St.after, ek, List.length_singleton, if_true, if_pos kd]
  · exact absurd T.1 nW
  · exact absurd T.1 nS
  · obtain ⟨-, -, -, kd⟩ := T
    generalize view v = w at kd
    cases w with
    | report b => exact absurd kd.1 (fun x => by rcases x.1 with x | x <;> omega)
    | ready y _ => have := kd.2.1; simp only [readyAt] at this; omega
    | reshared _ =>
      rcases kd with kd | kd
      · have := kd.1; omega
      · exact absurd hkeep kd.2.2.1
    | online _ => have := kd.1; omega
  · obtain ⟨-, -, len, -, h₁, u', host⟩ := T
    rw [A.1]
    dsimp only [Settles]
    generalize m.getD [] = m at len ⊢
    rw [if_neg nS, if_neg nW] at host
    subst host
    refine ⟨_, u', hs, rfl, by rw [if_neg nS'], ?_⟩
    have hkept : r'.kept t m = { r' with round := r'.round + 1 } := by
      unfold RunOf.kept
      rw [if_neg nS', if_neg (fun x => by have := x.2.2.2.2; omega), if_neg (c5 _)]
    rw [if_neg nS', hkept]
    simp only [St.after, if_neg len, if_neg (c5 _), if_neg (c1 _), if_neg (c14 _), if_neg c4, if_neg (c6 _), if_neg (c7 _),
      if_neg c8]
end Refine.MoulinMajorityFull
