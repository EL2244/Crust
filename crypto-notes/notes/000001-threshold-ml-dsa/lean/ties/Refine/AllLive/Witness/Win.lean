import Refine.AllLive.Witness.Session
import Refine.AllLive.Witness.Run
import Refine.AllLive.Main
/-! # The game on the code can be won -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row head₀ signer₀ committed₀ session₀ pick₀ flagged₀ seedOf seedOf_injective)
open Rime (B Key)
open AllLive.Witness (fine_filter cells_zero choose_zero)
open Rime.Live (fine)
open Rime.Live.Sign (mem_unif)
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (chance_pos)
attribute [local irreducible] Rime.cells Row.choose w1Encode Common.sampleInBall fine deal

theorem path_value {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) : Path g p (value g p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ⟨_, q.support_nonempty.some_mem, ih _⟩
  | ask z k ih => exact ih _
theorem path_ask {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)} {y k s r}
    {out : α × σ} (e : value g (h y s) = r) (p : Path g ((k r.1).serve h r.2) out) : Path g ((Prog.ask y k).serve h s) out :=
  Shared.Games.Lifted.OneH.Live.path_bind (e ▸ path_value g (h y s)) p
theorem g₀_mem (z : Ora row φ₀.kem) : g₀ z ∈ z.law.support := by
  rcases z with y | x
  · exact mem_unif _
  · cases x with
    | deal _ u => cases u <;> exact mem_unif _
    | _ => exact mem_unif _
/-- A string that the verifier accepts under the key of zeros, on the empty message. -/
theorem accepted : ∃ σ : Bytes, value g₀ (accepts fips 55 (pkOf O₀ record₀) (format [] []) (Fips204.decodeSig σ)) := by
  obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 (combined (muOf φ₀ O₀ record₀ [] []))
  let d : Desk row := ⟨0, 0, 0, 0, muOf φ₀ O₀ record₀ [] [], 0, [], 0⟩
  exact ⟨σ, combines φ₀ O₀ row record₀ [] [] _ _ 0 σ (pick_zero d rfl ⟨0, by decide⟩) e⟩
/-- No corrupt party, one Commit for each party and one session. -/
abbrev Y₀ : Setup := ⟨φ₀, row, ∅, 5, 1⟩
/-- A forger that asks for the key and bets on its value. -/
def bettor (σ : Bytes) : Player Y₀ := fun _ => .ask (.inr (.deal fun _ => alloc.vec.Vec.new U8)) fun _ => .ret ([], [], σ)

theorem winnable_of (carried : Carried) : Winnable := by
  obtain ⟨σ, hσ⟩ := accepted
  obtain ⟨K⟩ := playable Y₀ row_mem
  refine ⟨Y₀, K, bettor σ, row_mem, by decide, ?_⟩
  rw [(carried Y₀ K (bettor σ) row_mem).2.1]
  have fit : Function.Injective (merged (G := Y₀.G) keyOfParty fun _ => fixed 1568 (alloc.vec.Vec.new U8).val) := keyOfParty_injective
  refine chance_pos g₀_mem ⟨(shown (G := Y₀.G) keyOfParty, seedOf, 0, .start), (([], [], Fips204.decodeSig σ),
    seedOf, 0, ⟨true, some dealt₀, fun _ => none, [], []⟩), ⟨seedOf, mem_unif _, 0, mem_unif _, rfl⟩, ?_, ?_⟩
  · have good : firstBad φ₀ (List.ofFn fun i : row.Party => if i ∈ Y₀.C then bytes (alloc.vec.Vec.new U8).val
        else (shown (G := Y₀.G) keyOfParty i).elim [] bs) = none :=
      keys_good (congrArg List.ofFn (funext fun i => by rw [if_neg (Finset.notMem_empty i), show shown (G := Y₀.G) keyOfParty i = some (keyOfParty i) from if_neg (Finset.notMem_empty i), Option.elim_some]))
    unfold toModel bettor
    simp only [Prog.serve, front, Bool.false_eq_true, if_false, good]
    refine path_ask (r := (some (record₀, fun _ => parcel₀), seedOf, 0, ⟨true, some dealt₀, fun _ => none, [], []⟩)) ?_ ?_
    swap
    · refine path_ask rfl ?_
      exact rfl
    simp only [answer, State.start, Bool.false_eq_true, if_false, value_map]
    exact congrArg (fun d : Option (Dealt row φ₀.kem) => (d.map fun d => (d.record, d.parcels), seedOf, (0 : Dig),
      (⟨true, d, fun _ => none, [], []⟩ : State Y₀.G))) (deal₀ 0 fit)
  · have e := path_value g₀ (verdict (G := Y₀.G) ([], [], Fips204.decodeSig σ) ⟨true, some dealt₀, fun _ => none, [], []⟩)
    rwa [show value g₀ (verdict (G := Y₀.G) ([], [], Fips204.decodeSig σ) ⟨true, some dealt₀, fun _ => none, [], []⟩) = true from ?_] at e
    simp only [verdict, value_bind, value_pure, at_expandA]
    exact decide_eq_true ⟨hσ, Nat.zero_lt_succ _, fun _ => ⟨⟨0, by decide⟩, by simp, by simp⟩⟩
theorem winnable : Winnable := winnable_of carried
end AllLive.Tie.Witness
