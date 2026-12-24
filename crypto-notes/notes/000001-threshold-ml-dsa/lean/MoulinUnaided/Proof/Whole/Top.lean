import MoulinUnaided.Proof.Whole.Flat.All
import MoulinUnaided.Proof.Whole.Flat.KeyAll
import MoulinUnaided.Proof.Whole.Flat.MarkAll
import MoulinUnaided.Proof.Whole.Flat.OnePathAll
import MoulinUnaided.Proof.Whole.Flat.QuAll
import MoulinUnaided.Proof.Whole.Flat.SureAll
import MoulinUnaided.Proof.Whole.Flat.WideRowAll
import MoulinUnaided.Proof.Whole.KeyOnly
import MoulinUnaided.Proof.Whole.KeyOnlyRows
/-! # The whole protocol in one game: the claims, from the layers below -/
open Common Common.Hop Moulin.Proof MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Real.BothHops
namespace MoulinUnaided.Whole
open Finset MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Real
open MoulinUnaided.Whole (Places)
open MoulinUnaided.Whole.Lines (lines)
set_option exponentiation.threshold 6000
theorem unforgeable : Unforgeable := fun G l k idle ok kok hi z =>
  let h := quantum_flat.1 G l k idle ok kok hi z
  ⟨bound_of h.2.1 fun _ _ Y _ hY => ⟨fun _ => Y, hY, rfl⟩, bound_of h.1 fun _ _ Y _ hY => ⟨fun _ => Y, hY, rfl⟩⟩
theorem secret : Secret := fun G l k idle ok kok hi z =>
  bound_of (quantum_flat.1 G l k idle ok kok hi z).2.2 fun _ _ Y _ hY => ⟨fun _ => Y, hY, rfl⟩
theorem fromKeyOnly : FromKeyOnly := fromKeyOnly_of Lines.splits Lines.passing
theorem consistent : Consistent := keys_all.1.2.2.2.2
theorem strong : Strong := Listed.claims.2
attribute [local irreducible] Moulin.Engine.crs Engine.Shared.trapdoors LatticeCommit.comKeys
  layoutOf placing Layer.run Game.chance
theorem idle_keyOnly {G : Setup} {l : Places} {k : Setting.Kit G} {New idle} (x r) :
    keyOnly (l := l) (k := k) (New := New) idle (fun _ => .ret (.found 0 0)) x r ≤ 1 / 2 ^ 290 := by
  let s : Split G := ⟨0, fun _ => but x, fun _ _ => none⟩
  have z := KeyOnly.idle_zero G.caps r (B := boxCaller (but x) k.nb
      (Real.lined (l := l) (k := k) (last := verdict New) idle Marking.onClaim (fun _ => .ret (.found 0 0)) x)) fun i =>
    (Draws.Quit.run_only (ok' := fun _ => True) (ownOf (but x) forged)
      ((Solvers.leads_own s 0 Late.last_calls).profile tools) (fun _ _ => trivial)
      (Sizes.boxed_only (s := s) (k := k) 0 (Wit.lined_only Lines.passing x)) (Inv := (·.2.2.2.2.2 = .init)) i
      (Late.Quit.top (leaves_map _ fun _ => rfl)) fun b t e' h => by
        subst e'
        show Draws.Quit.Only _ _ (Box.below (forged _ t.2.2.2.2.2))
        rw [h]; rfl).leaves
  rw [keyOnly, ← KeyOnly.nma_same G.caps (sameAt _ x r), ← KeyOnly.recover_same G.caps (same forged x r _), z.1, z.2]
  norm_num
theorem witnesses : Witnesses := ⟨quantum_flat.2.2.1, quantum_flat.2.1, fun G l k idle _ _ _ z m =>
  have s : signer G.R (1 / 2 ^ 290) ≤ 1 / 2 ^ 100 := by
    have := Joint.signing_small z.1 (ε := 1 / 2 ^ 290 + 1 / 2 ^ 4900) (by positivity) (by norm_num)
    rwa [Joint.signing, zero_add] at this
  ⟨quits (a := Claim.found 0 0) (Quit.verdict_init _) Lines.passing (Late.verdict_calls _)
      (Quit.verdict_init _) z m le_rfl ⟨fun _ => (trivial : Stock (.found 0 0)), idle_keyOnly, rfl⟩ fun _ => s,
    quits (a := Claim.found 0 0) (Quit.verdict_init _) Lines.passing (Late.verdict_calls _)
      (Quit.verdict_init _) z m (by positivity) ⟨fun _ => (trivial : Stock (.found 0 0)), idle_keyOnly, rfl⟩ fun _ => s⟩⟩
theorem plays : Plays := Path.paths
theorem cheap : Cheap := ⟨Draws.passing, Solvers.shown, fun _ _ _ _ _ x r _ fin hc hB =>
  ⟨Solvers.finder_row hc hB x r fin, fun ω => Solvers.light hc hB x r ω fin⟩⟩
theorem ownCoins : OwnCoins := Mark.all
theorem tables : Tables := ⟨Real.claims.2.2.2.1, fun G l k α last c h => by
  rcases c with c | z
  swap; · exact .inl ⟨z, rfl⟩
  rcases c with b | x
  · cases h
  rcases x with _ | _ | _ | x
  any_goals cases h
  by_cases f : (net l k last).free x
  swap; · exact .inr (.inr (.inr (.inr ⟨x, f, rfl⟩)))
  rcases x with _ | _ | y | _
  any_goals cases f
  rcases y with m | p
  swap; · exact .inr (.inr (.inl ⟨p, rfl⟩))
  cases m
  case base b =>
    rcases b with b | x
    swap; · exact .inr (.inr (.inr (.inl ⟨x, rfl⟩)))
    cases b
    case up q =>
      obtain ⟨q, hq⟩ := q
      cases q
      case ora z => exact .inr (.inl ⟨z, rfl⟩)
      all_goals cases f
    all_goals cases f
  all_goals cases f⟩
theorem numbers : Numbers := ⟨fun _ _ => card_image_of_injective _ (Fin.castSucc_injective _), fun l => (Places.upTo l).card, fun l => by
  rw [show (#(Lines.lines l) : ℝ) = l.val + 1 by exact_mod_cast l.card]; exact (quantum_flat.2.2.2 l).1,
  Lines.claims.2.2.2.2, Lines.claims.2.2.2.1⟩
end MoulinUnaided.Whole
