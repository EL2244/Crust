import Shamir.EndToEnd.Defs
import Rep3.EndToEnd.BatchCoins
/-! Independent uniform strings for the hidden streams have the law of the streams cut from one uniform string. -/
namespace Faest.Shamir.E2E.Hybrid
open Prog hiding pure bind

def clip {n} (c : Members n) (σ : Streams n) : Streams n := fun s => if hidden c s then σ s else fun _ => false

theorem real_clip {n} (E : Setting n) (π ids σ) : E.real π ids (clip E.corrupt σ) = E.real π ids σ := by
  have : E.streams (clip E.corrupt σ) = E.streams σ := by
    funext s seed; simp only [Setting.streams, clip]; split <;> rfl
  simp only [Setting.real, this]

open Rep3.E2E.Batching (mean mean_select)

theorem expect_draws {β : Type} (m : Nat) (l : List β) (F : List (BitVec m) → Rat) :
    (mapList (S := Sig.empty) (fun _ => bits m) l).expect F = mean l.length F := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih => simp only [mapList, expect_bind, expect_bits, expect_pure, ih, List.length_cons, mean]

theorem streams_law (D : Scenario) (nd : D.ids.Nodup) (job) (g : Streams D.G.n → Rat) :
    ((D.askStreams job).lift (S := Rep3.E2E.Streams) (S' := Sig.empty) Prog.bits).expect (fun σ => g (clip D.corrupted σ)) =
      avg fun σ : BitVec (D.ids.length * D.length job) => g (clip D.corrupted (cut D.ids (D.length job) σ)) := by
  simp only [Scenario.askStreams, bind_eq, pure_eq, lift_bind, lift_pure, lift_mapList, expect_bind, expect_pure]
  generalize D.length job = m
  generalize hs : D.ids.filter (hidden D.corrupted) = secret
  have sub (s) (h : s ∈ secret) : s ∈ D.ids := (List.mem_filter.1 (hs ▸ h)).1
  have nds : secret.Nodup := hs ▸ nd.filter _
  have es : (secret.map D.ids.idxOf).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine nds.imp_of_mem fun {a b} ha hb ne e => ne ?_
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (sub a ha))
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (sub b hb))
    rw [← h1, ← h2]; simp only [e]
  have reg := Reg.ofFn.comp (Reg.fst.comp (Reg.chunks (m := D.ids.length * m) D.ids.length m 0 (by omega)))
  refine (expect_draws m secret _).trans ?_
  rw [← List.length_map (f := D.ids.idxOf), mean_select (m := D.ids.length) es (fun k hk => by
    obtain ⟨s, h, rfl⟩ := List.mem_map.1 hk; exact List.idxOf_lt_length_iff.2 (sub s h)) 0, ← reg]
  refine avg_congr fun σ => congrArg g ?_
  funext s
  simp only [clip]
  split
  next hid =>
    funext k
    simp only [cut]
    by_cases mem : s ∈ D.ids
    · have ms : s ∈ secret := hs ▸ List.mem_filter.2 ⟨mem, hid⟩
      have l1 := List.idxOf_lt_length_iff.2 ms
      have l2 := List.idxOf_lt_length_iff.2 mem
      simp [l1, l2, Vector.getD]
    · have ms : s ∉ secret := fun h => mem (sub s h)
      rw [List.idxOf_eq_length ms, List.idxOf_eq_length mem, BitVec.getLsbD_of_ge σ _ (by omega)]
      simp
  next => rfl

end Faest.Shamir.E2E.Hybrid
