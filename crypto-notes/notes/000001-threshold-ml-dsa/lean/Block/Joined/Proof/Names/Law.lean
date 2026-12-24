import Block.Joined.Proof.Names.Share
import MoulinUnaided.Proof.Names.Law
/-! # Rows under a map, and the dealt values of an account as shares of formulas -/
open _root_.Common
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Block.Joined.Join Shared.Games
open MoulinBlock.Engine (Form one Account Secrets Results base nodeq)
open MoulinUnaided.Join (eng upCoin upPlaces upPoints)
open MoulinUnaided.Proof.Names (Parts part parts total part_parts part_none share_apply holdsOf spotAt_no)
variable {G : MoulinUnaided.Box.Setup} {S S' ι : Type}

attribute [local irreducible] Form.on MoulinUnaided.Layout.listed MoulinUnaided.Layout.unlisted
variable (sh : Lab → Moulin.Fp) (f : Layout.Out → S) (φ : S → S')
theorem entryFrom_map : (entryFrom sh f).map φ = entryFrom sh (φ ∘ f) := by
  simp only [Loading.map, entryFrom, Loading.mk.injEq]
  exact ⟨funext fun p => by rcases p with _ | _ | _ <;> rfl, rfl⟩
theorem moveFrom_map : (moveFrom sh f).map φ = moveFrom sh (φ ∘ f) := rfl
theorem teeFrom_map : (teeFrom sh f).map φ = teeFrom sh (φ ∘ f) := rfl
theorem blockFrom_map : (blockFrom sh f).map φ = blockFrom sh (φ ∘ f) := by
  simp only [Box.Block.map, blockFrom, entryFrom_map, Box.Block.mk.injEq, true_and]
  funext i
  rw [Option.map_map]; rfl

theorem keying_uses {k : Layout.Kind} (hk : k.Deals) (p : MoulinUnaided.Box.Place) : (k.base p).Uses k := by
  rcases hk with rfl | rfl
  · exact .inl rfl
  · rcases p with (x | l | x) | l
    exacts [show Kind.reshare ≠ .keygen from nofun, first_uses (r := .tag) trivial l, .inr (.inl ⟨x, rfl⟩), .inr (.inr ⟨rfl, l, rfl⟩)]
variable {P : Placing} {a : Account (eng G)} (u : Secrets) {r : Moulin.Proof.Row} {ρ : ℕ} {V : View}
theorem dealt_part (hG : G.Ok) (hk : V.k.Deals) (hL : a.L = P.layout V.k r (some ρ)) (ht : a.t.to = some ρ) (ω : Join.ModP) (o i) (p : MoulinUnaided.Box.Place) :
    part _ o (shares P V.k a u ω ((dealt G (G.t ρ) V).point i p)) = (a.dealt (put u ω) o i).1 (p.map spotNo id) := by
  have h128 := hG.small ρ
  have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [spotAt_no]
  simp only [dealt, map_add, map_sum, map_smul, Account.dealt, ht, Option.elim_some, smul_eq_mul]
  refine congrArg₂ _ ?_ ?_
  · rw [shares, View.base, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, looseL, lift_atom, add_zero, Placing.form,
      lift_atom, base, hL]
    simp only [if_pos (keying_uses hk p), Placing.layout, e]
    rw [name_eq]
    cases o with
    | none => rw [part_none, holding_name]
    | some j => rw [part_parts, share_apply, holding_name, constant_name, show (one _).2 = 0 from rfl, ite_self, add_zero]
  · rw [sum_range]
    refine sum_congr rfl fun x _ => congrArg₂ _ (by cases i <;> rfl) ?_
    have hx : x.val < 127 := by omega
    rw [shares, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, looseL, lift_atom, Placing.form, lift_atom,
      map_zero, map_zero, zero_add, Moulin.Engine.nth, dif_pos hx, show Fin.ofNat 127 x.val = ⟨x, hx⟩ from Fin.ext (Nat.mod_eq_of_lt hx)]
    rfl
theorem dealt_two {E : Moulin.Engine.Setup} (a : Account E) (u : Secrets) (o i) : (a.dealt u o i).2 = a.t.to.elim 0 fun ρ l =>
    ((a.loose u o).2.2 l : Fq) + ∑ e ∈ range (E.t ρ - 1),
      i.elim 0 nodeq ^ (e + 1) * Moulin.Engine.nth (a.loose u o).2.1 e l := by
  unfold Account.dealt
  generalize a.name u = f
  cases a.t.to <;> rfl
theorem dealt_snd (ω : Join.ModP) (i) : (a.dealt (put u ω) (some a.h) i).2 = (a.dealt u (some a.h) i).2 := by
  have e : (a.loose (put u ω) (some a.h)).2 = (a.loose u (some a.h)).2 := by rw [Account.loose, Account.loose, if_pos rfl, if_pos rfl, put]
  rw [dealt_two, dealt_two, e]
theorem points_some (u : Secrets) (out j) : upPoints (a.points u) (some j) = upPlaces ((a.entry u out).given j).1 := by
  rw [show (a.entry u out).given = a.holds u from rfl, upPoints, show a.points u (some j) = a.holds u j from rfl]
theorem holds_eq (hG : G.Ok) (hk : V.k.Deals) (hL : a.L = P.layout V.k r (some ρ)) (ht : a.t.to = some ρ) (ω : Join.ModP) :
    holdsOf ((dealt G (G.t ρ) V).map (shares P V.k a u ω)) (fun j => upPlaces (a.off j).1) = upPoints (a.points (put u ω)) := by
  funext i p
  have e : total _ (shares P V.k a u ω ((dealt G (G.t ρ) V).point i p)) =
      (∑ o ∈ insert none (a.t.old.image some), a.dealt (put u ω) o i).1 (p.map spotNo id) := by
    rw [sum_insert (by simp), sum_image fun _ _ _ _ h => Option.some.inj h, total, LinearMap.add_apply, LinearMap.sum_apply,
      add_comm, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
    simp only [dealt_part u hG hk hL ht]
  rw [holdsOf, Dealt.map, e]
  cases i with
  | none => exact add_zero _
  | some j => rfl
end Block.Joined.Names
