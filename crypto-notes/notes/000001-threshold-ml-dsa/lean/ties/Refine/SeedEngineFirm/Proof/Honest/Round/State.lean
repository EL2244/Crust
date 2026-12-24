import Refine.SeedEngineFirm.Proof.Honest.Round.Lens
import Refine.SeedEngineFirm.Proof.Honest.Pair.Message
/-! # What the senders of a round hold in common -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Round
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
variable {x y z : Member} {aes : Cipher} {P : Plan} {r : ℕ}

theorem engine_keeps {y u : Party} (e : y.prepare = .ok (.ok (), u)) : u.g = y.g ∧ y.stage = .Ready := by
  simp only [Party.prepare, ite_bind] at e
  split at e
  · cases halts_pure.1 e
  refine ⟨?_, not_not.1 ‹_›⟩
  split at e
  · cases halts_pure.1 e
  obtain ⟨⟨o, a⟩, g1, e⟩ := halts_bind.1 e
  have a1 : a.g = y.g := by
    unfold Party.linkStep at g1
    repeat' split at g1
    all_goals simp only [need_bind, draws_bind, halts_pure] at g1
    all_goals first
      | (obtain ⟨-, rfl⟩ := Prod.mk.inj g1; rfl)
      | (obtain ⟨-, rfl⟩ := Prod.mk.inj g1.2; rfl)
      | (obtain ⟨-, _, -, g1⟩ := g1; obtain ⟨-, rfl⟩ := Prod.mk.inj g1; rfl)
  split at e
  · rename_i c; cases halts_pure.1 e; exact absurd rfl c
  split at e
  · cases halts_pure.1 e
  obtain ⟨b, g2, e⟩ := halts_bind.1 e
  cases halts_pure.1 (need_bind.1 e).2
  refine Eq.trans ?_ a1
  unfold Party.weighRows at g2
  repeat' split at g2
  all_goals simp only [need_bind, draws_bind, halts_pure] at g2
  all_goals first
    | (subst g2; rfl)
    | (obtain ⟨-, _, -, rfl⟩ := g2; rfl)
theorem prepare_same (e : x.prepare = .ok (.ok (), z)) : z.plan = x.plan ∧ z.done = x.done ∧ z.me = x.me ∧ z.setup = x.setup ∧ z.g = x.g ∧
    z.crew = x.crew ∧ x.stage = .Ready := by
  simp only [Member.prepare] at e
  obtain ⟨⟨o, u⟩, e1, e⟩ := halts_bind.1 e
  split at e
  · rename_i c; exact absurd (Prod.mk.inj (halts_pure.1 e)).1 c
  obtain rfl : o = .ok () := not_not.1 ‹_›
  obtain ⟨a1, a2, a3, a4, -⟩ := prepare_keeps e1
  obtain ⟨v, e2, e⟩ := halts_bind.1 e
  obtain ⟨m', -, e⟩ := halts_bind.1 e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain ⟨l, rfl⟩ : ∃ l, v = { x with toParty := u, works := l } :=
    Pair.loop_keeps (fun a => ∃ l, a = { x with toParty := u, works := l }) (fun _ _ _ e i =>
      Pair.loop_keeps (fun a => ∃ l, a = { x with toParty := u, works := l }) (fun _ _ b e ⟨_, i⟩ => ⟨b.works, by rw [weigh_keeps e, i]⟩) _ e i)
      _ e2 ⟨_, rfl⟩
  exact ⟨a1, a2, a3, a4, (engine_keeps e1).1, rfl, (engine_keeps e1).2⟩
theorem send_body {k out} (n : x.now = .Working) (p : x.prepare = .ok (.ok (), z)) (e : x.send aes k = .ok (.ok out, y)) :
    x.On k ∧ x.done < rounds x.plan ∧ ∃ rest, out = (List.range (loads z.plan (z.done + 1)).length).flatMap
      (z.vector (x.words aes k (x.done + 1)) (loads z.plan (z.done + 1))) ++ rest := by
  unfold Member.send at e
  split at e
  · cases halts_pure.1 e
  refine ⟨not_not.1 ‹_›, ?_⟩
  simp only [n, reduceCtorEq, false_and, if_false] at e
  replace e := halts_map.1 e
  obtain ⟨⟨_ | o, u⟩, e, f⟩ := e
  · cases f
  obtain ⟨rfl, rfl⟩ : o = out ∧ u = y := by cases f; exact ⟨rfl, rfl⟩
  simp only [Member.round] at e
  split at e
  · cases halts_pure.1 e
  refine ⟨by omega, ?_⟩
  rw [ite_bind, if_neg (by simp [(prepare_same p).2.2.2.2.2.2])] at e
  obtain ⟨a, c, e⟩ := halts_bind.1 e
  obtain rfl : (.ok (), z) = a := Except.ok.inj (p.symm.trans c)
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨⟨_ | rest, t⟩, -, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain rfl := Except.ok.inj (Prod.mk.inj (halts_pure.1 e)).1
  simp only [Member.vectors] at e2
  replace e2 := (need_bind.1 e2).2
  split at e2
  · cases halts_pure.1 e2
  exact ⟨rest, by rw [Except.ok.inj (Prod.mk.inj (halts_pure.1 e2)).1]⟩

/-- The facts on sender j, whose words are w. -/
structure Ready (P : Plan) (r : ℕ) (setup g : Bytes) (z : Member) (j : ℕ) : Prop where
  plan : z.plan = P
  me : z.me = j
  done : z.done + 1 = r
  setup : z.setup = setup
  g : z.g = g
theorem facts {k} {x z : ℕ → Member} {m} (A : AllSend aes P k r x z m) : 1 ≤ r ∧ r ≤ rounds P ∧ ∃ setup seed g label,
    OneSetup P.terms setup seed (preparers P) k ∧ ∀ j ∈ members (preparers P), Ready P r setup g (z j) j ∧ (z j).crew = (x j).crew ∧
      (∀ a < (worded P r).length, ((x j).words aes (k j) r)[a]! = wordOf aes (k j) label (preparers P) (asks P r) a j) ∧
      ∃ rest, m j = (List.range (loads P r).length).flatMap ((z j).vector ((x j).words aes (k j) r) (loads P r)) ++ rest := by
  obtain ⟨setup, seed, O⟩ := A.keys
  obtain ⟨j0, h0⟩ := card_pos.1 (show 0 < #(members (preparers P)) by have := A.plan.toFramed.preparers_card; omega)
  have one (j) (hj : j ∈ members (preparers P)) := (A.sent j hj).2.elim fun _ e => send_body (A.state j hj).2.2.1 (A.sent j hj).1 e
  have := (A.state j0 h0).2.1
  refine ⟨by omega, by have := (one j0 h0).2.1; rw [(A.state j0 h0).1] at this; omega, setup, seed, (x j0).g,
    wordLabel (x j0).views[0]! r (x j0).views[r - 1]!, O, fun j hj => ?_⟩
  obtain ⟨s1, s2, -, s3⟩ := A.state j hj
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := prepare_same (A.sent j hj).1
  obtain ⟨on, -, rest, e⟩ := one j hj
  have me : (x j).me = j := on.1.symm.trans (O.2 j hj).2.2.1
  rw [a1, a2, s1, s2] at e
  refine ⟨⟨a1.trans s1, a3.trans me, a2 ▸ s2, a4.trans (on.2.1.symm.trans (O.2 j hj).2.2.2.1), a5.trans (s3 j0 h0).1⟩, a6, fun a ha => ?_, rest, e⟩
  have la : a < (asks P r).length := by rw [asks, List.length_append]; omega
  simp only [Member.words, s1, me, (s3 j0 h0).2]
  rw [getElem!_pos _ _ (by simpa using la), List.getElem_map, List.getElem_range, if_pos ha]

end Refine.SeedEngineFirm.Honest.Round
