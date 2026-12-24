import Frm.TestProg
import Frm.QuoLss
/-! Tests of the layer that opens shared values by quorums, with sharings of degree one over the integers. -/
namespace Frm.Test.Shares
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Lss Frm.Quo

/-- Party i holds row i, at the point i - 8. The sharing of 1 vanishes at the point of party 9. -/
def line : Par Nat Nat Int := ⟨fun _ => 0, fun i => [i], fun _ _ => 1, fun _ k _ => k - 8, fun _ => 1, fun _ _ => -1⟩
def own (i : Nat) (x : Int) : Nat → Int := fun k => if k = i then x else 0
/-- A quorum has three or more members. -/
def trio (_ V : List Nat) : Prop := 3 ≤ V.length
def open0 (W : List Nat) : Req Nat Unit Int Int := ⟨(), W, [0], fun v => v 0⟩
/-- The opening shares of the value 5 under the sharing (9 - i) 5, with the share of party j moved by d. -/
def ents (j : Nat) (d : Int) (i : Nat) : Nat → Int := own i ((9 - i) * 5 + if i = j then d else 0)

private theorem code (V e v) : line.Code 0 V e v ↔ ∃ t : Int, ∀ j ∈ V, e j j = v + (j - 8) * t := by
  simp only [Par.Code, line, List.forall_mem_singleton, Par.row, msum, Mod.smul, List.range_one, List.foldr, Int.one_mul]
  exact ⟨fun ⟨ρ, h⟩ => ⟨ρ 0, fun j m => (h j m).trans (congrArg _ (Int.add_zero _))⟩,
    fun ⟨t, h⟩ => ⟨fun _ => t, fun j m => (h j m).trans (congrArg _ (Int.add_zero _).symm)⟩⟩
private theorem on_line (V) : ∃ v, line.Code 0 V (ents 0 0) v := ⟨5, (code ..).2 ⟨-5, fun j _ => by simp [ents, own]; omega⟩⟩
private theorem off_line : ¬ ∃ v, line.Code 0 [3, 4, 9] (ents 9 1) v := by simp [code, ents, own]; omega

/-- A party tests that it is in the list, that the list is a quorum within the set, and that the shares lie on one sharing. -/
theorem list_tests : Tests line trio 3 (open0 [3, 4, 5, 9]) [3, 4, 9] (ents 0 0) ∧ ¬ Tests line trio 5 (open0 [3, 4, 5, 9]) [3, 4, 9] (ents 0 0) ∧
    ¬ Tests line trio 3 (open0 [3, 4, 5]) [3, 4, 9] (ents 0 0) ∧ ¬ Tests line trio 3 (open0 [3, 4, 5, 9]) [3, 4] (ents 0 0) ∧
    ¬ Tests line trio 3 (open0 [3, 4, 5, 9]) [3, 4, 9] (ents 9 1) :=
  ⟨⟨by decide, by decide, Nat.le_refl 3, on_line _⟩, fun h => absurd h.1 (by decide), fun h => absurd h.2.1 (by decide),
    fun h => absurd h.2.2.1 (by simp [trio]), fun h => off_line h.2.2.2⟩

/-- Quorums of allowed sets need two honest rows to determine the secret. -/
theorem enough :
    let B : BoxPar Nat Int Int := ⟨(· == 9), (· = [3, 4, 9]), fun _ _ => True, 0⟩
    Enough line B (fun W V => V = W) ∧ ¬ Enough line B fun W V => V = W.drop 2 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro _ ⟨_, rfl, rfl⟩
    exact ⟨0, fun _ _ => rfl, [(3, 3), (4, 4)], fun b => if b.1 = 3 then -4 else 5, by simp [line], by decide,
      fun _ _ => show (-4 : Int) * (3 - 8) + (5 * (4 - 8) + 0) = 0 by decide⟩
  · obtain ⟨_, _, l, _, hl, e, _⟩ := h [9] ⟨_, rfl, rfl⟩
    cases l with
    | nil => cases e
    | cons b l => have := hl b (.head _); simp at this; omega

def par : BoxPar Nat Int Int := ⟨(· == 9), fun _ => True, fun _ _ => True, 0⟩
/-- Each party holds record 0, with the value 5. -/
def five : Src Nat Unit Int Unit Unit := ⟨Unit, .pure (), fun _ _ => .pure (some ((), 5), ()), fun _ _ => .pure ((), ())⟩
abbrev Line := (BH Nat Unit Int Int ⊕ QA Nat Nat Unit Int Int (DN Nat Int ⊕ Unit)) ×
  Option (BB Unit Int ⊕ Lss.EC Nat Nat Unit Int Int (Option (Nat → Int) ⊕ Unit))
abbrev brings (i : Nat) (V : List Nat) (e : Nat → Nat → Int) (b : Bool) : Line := adv (.inl (i, open0 [3, 4, 5, 9], V, e)) (.inl b)

/-- A list is accepted from a quorum if it has the party's own share and shares that the honest members sent. The visible part of a
sharing is set once, before a share leaves. -/
def lists : List Line :=
  [adv (.inr (.inl (.inl (.peek 1 3)))) (.inr (.inl (.inl none))), adv (.inr (.inl (.inl (.set 1 0 fun _ => 2)))) (.inr (.inl (.inl none))),
   stops (.inr (.inl (.inl (.set 1 0 fun _ => 3)))), adv (.inr (.inl (.inl (.peek 1 9)))) (.inr (.inl (.inl (some (own 9 2))))),
   adv (.inr (.inl (.inl (.peek 0 9)))) (.inr (.inl (.inl (some (own 9 0))))), stops (.inr (.inl (.inl (.set 0 0 fun _ => 3)))),
   hon (.opn 4 (open0 [3, 4, 5, 9])) (.bit true), brings 3 [3, 4, 9] (ents 0 0) false, hon (.opn 3 (open0 [3, 4, 5, 9])) (.bit true),
   brings 3 [3, 4, 5] (ents 0 0) false, brings 3 [3, 4] (ents 0 0) false, brings 9 [3, 4, 9] (ents 0 0) false,
   brings 3 [3, 4, 9] (ents 9 1) false, hon (.get 3 (open0 [3, 4, 5, 9])) (.val none), brings 3 [3, 4, 9] (ents 0 0) true,
   hon (.get 3 (open0 [3, 4, 5, 9])) (.val (some 5)), hon (.get 4 (open0 [3, 4, 5, 9])) (.val none)]

private theorem com_line (i) : line.com i = 0 := rfl
private theorem value_line : line.value 0 [3, 4, 9] (ents 0 0) = 5 := by
  have := (code ..).1 (Classical.choose_spec (on_line [3, 4, 9]))
  rw [Par.value, dif_pos (on_line _)]
  simp [ents, own] at this ⊢; omega
private theorem share_line (ρ x i) : line.share ρ x i = own i ((i - 8) * ρ 0 + (9 - i) * x) := by
  funext k; by_cases h : k = i <;> simp [Par.share, Par.ell, line, own, Par.row, msum, ksum, Mod.smul, h]; grind
private theorem ent_line (i W y) : line.ent i (open0 W) y = own i (y 0 i) := by
  funext k; by_cases h : k = i <;> simp [Par.ent, line, own, open0, h]
private theorem own_self (i x) : own i x i = x := if_pos rfl
private theorem ents_at : ents 0 0 3 = own 3 30 ∧ ents 0 0 4 = own 4 25 ∧ ents 9 1 3 = own 3 30 ∧ ents 9 1 4 = own 4 25 := ⟨rfl, rfl, rfl, rfl⟩
private theorem fields (W) : (open0 W).W = W ∧ (open0 W).G = [0] := ⟨rfl, rfl⟩

/-- The parties on dealt shares and tags. -/
theorem engine_lists : Says (Quo.engine line par trio ((deal line par.cor 0).on five)) lists := by
  steps [lists, Quo.engine, Quo.parties, take, Tests, trio, paH, onCall, who, lookup, checkEach, tags, deal, par, five, readAll, read1, Cache.keep,
    Cache.val, Vis.at, Vis.fix, com_line, value_line, share_line, ent_line, own_self, ents_at, fields, on_line, off_line]

private theorem seen_line (ρ : Nat → Int) : (fun k => if k ∈ line.rows 9 then line.row 0 0 ρ k else 0) = own 9 (ρ 0) := by
  funext k; by_cases h : k = 9 <;> simp [line, own, Par.row, msum, Mod.smul, h]
private theorem entry_line (v i W x) : line.entry v (i, open0 W, x) = (i, open0 W, own i ((i - 8) * v.at Int (0, 0) 0 + (9 - i) * x)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k; by_cases h : k = i <;> simp [Par.entry, Par.ell, line, own, open0, Par.row, msum, ksum, Mod.smul, h]; grind
private theorem fn0 (W v) : (open0 W).fn v = v 0 := rfl

/-- The simulator on openings by quorums gives the same answers. -/
theorem engine_simulated : Says ((Quo.sim line par.cor trio Unit Unit).on ((Late.qbox par trio).on five)) lists := by
  steps [lists, Simu.on, Quo.sim, Quo.step, qLog, Tests, trio, Late.qbox, Late.Arrives, BSt.Asked, box, par, five, readAll, read1, Cache.keep,
    Cache.val, Vis.at, Vis.fix, com_line, seen_line, entry_line, fn0, ents_at, fields, on_line, off_line]

end Frm.Test.Shares
