import Frm.TestBox
import Frm.DlMix
import Frm.LssTagSum
/-! Tests of the layers for verified sums under the ordinary dealer, for two parties over seven elements and any lists to draw from.
Such lists exist by `Dl.lists_exist`. -/
namespace Frm.Test.LayWhole
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Mac.Vs Frm.Dl

abbrev F := ZP 7
/-- Party 1 is corrupt. The points are 2 and 3, with the inverses 4 and 5, and the key is 5. -/
def bpar : BoxPar (Fin 2) F F := ⟨(· == 1), fun _ => True, fun _ _ => True, 0⟩
def pt (i : Fin 2) : F := if i = 0 then 2 else 3
def inv (i : Fin 2) : F := if i = 0 then 4 else 5
noncomputable abbrev born := stdBorn (Pt := Fin 2) (.pure (5 : F)) (fun _ => ()) .pure (fun _ => ()) 0
def rq : Req (Fin 2) Unit F F := ⟨(), [0, 1], [0], (· 0)⟩
/-- The value in the share of party 1, its keys, or the answer to a delivery. -/
def seen {α β γ δ ε : Type} : VA F F 2 ⊕ (α ⊕ ((Option (Fin 2 → Au (Fin 2) 2 F) ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε → Option (Nat → F)
  | .inl (.inr (some k)) => some k.1
  | .inr (.inl (.inr (.inl (.inl (.inl (some y)))))) => some fun _ => (y 1).1
  | _ => none
variable (U : Lists (Fin 2) F F F 2 1) (G : List (Option (Nat → F)) → Rat)
/-- Keys with two coordinates, and a share of 5 on a line at the point 3. -/
noncomputable def expected : Rat := (alLaw U.pts U.fld 2).E fun α => (beLaw (K := F) U.bet).E fun _ => (unif U.aux).E fun ρ =>
  G [none, some fun _ => 5 + 3 * ρ.1, some (α 1)]
/-- The weight of the keys and values β. -/
noncomputable def whole : Rat := (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).mass
private theorem share (α : Al (Fin 2) F) (β : Be (Fin 2) F 2) (ρ i q) : (plain (sham 1 pt q []) (auth α β 0 5) ρ i i).1 = 5 + pt i * (ρ 0).1 := by
  rw [plain, if_pos (show i ∈ (sham 1 pt q []).rows i from List.mem_singleton_self i)]
  show (1 * 5 + (pt i ^ 1 * (ρ 0).1 + 0) : F) = _
  grind
/-- The calls that deal the key, read the share of party 1 and read its keys, and a delivery that is refused. -/
abbrev Call (N P : Type) := BH (Fin 2) Unit F F ⊕ VQ (Fin 2) Unit F F 2 ⊕ (N ⊕ (((Nat × Fin 2) ⊕ Std.SA (Fin 2)) ⊕ Unit) ⊕ P) ⊕ Unit
def look {N P : Type} : List (Call N P) :=
  [.inr (.inr (.inl (.inr (.inl (.inl (.inr (.give 0))))))), .inr (.inr (.inl (.inr (.inl (.inl (.inl (0, 1))))))), .inr (.inl (.inr 1))]
def list {N P : Type} : Call N P := .inr (.inl (.inl (0, rq, 0, fun _ => 0)))

local macro "runs" : tactic => `(tactic| (
  unfolds [look, list, expected, whole, seen, mixed, ordinaryVs, vsums, engineMB, engineB, belowO, belowP, mix, partiesM, partiesU, parties, Sum.padEnginePair, Sum.padEngineAll, Sum.summers,
    ordinary, dealerG, dealerAt, gA, ensure, share, show pt 1 = 3 from rfl, E_zero, mass, macBorn, macSrc, stdBorn, Std.stdSrc, Lss.tags, Sum.pairPads, Sum.padsAll, Lss.coins, bpar, Prog.fail]))

/-- The mixed layer with degree 1 and a cap of three deliveries shows party 1 its share and keys, and stops at the fourth delivery. -/
theorem mixed_run :
    let R := mixed (L := Unit) (fun _ => true) 1 pt inv bpar U born 3
    ((script look).out R.sys).E (fun l => G (l.map (Sum.elim (fun _ => none) seen))) = expected U G ∧
      ((script [list, list, list]).out R.sys).mass = whole U ∧ ((script [list, list, list, list]).out R.sys).mass = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> runs
/-- So does the layer with pads over the whole set. -/
theorem ordinary_run :
    let R := ordinaryVs (L := Unit) 1 pt inv bpar 3 U born
    ((script look).out R.sys).E (fun l => G (l.map (Sum.elim (fun _ => none) seen))) = expected U G ∧
      ((script [list, list, list]).out R.sys).mass = whole U ∧ ((script [list, list, list, list]).out R.sys).mass = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> runs
/-- So does the layer with pairwise pads and no cap. -/
theorem vsums_run : ((script look).out (vsums 1 pt inv bpar U born Unit).sys).E (fun l => G (l.map (Sum.elim (fun _ => none) seen))) = expected U G := by
  runs

/-- A simulator drawn from a family keeps its draw and its state. -/
theorem drawn_run : answers ((drawn (unif [1, 2]) fun w => { simu' with t0 := 10 * w }).on shaky).sys [.inr 0, .inr 0] =
    [([.inr 17, .inr 21], 1 / 8), ([.inr 27, .inr 41], 1 / 8)] := by
  decide +kernel

private theorem weight (q) : Sum.coOf (sham 1 pt q []) [0, 1] (0, 0) = 3 := by
  have h : ∃ a c, (∀ j ∈ [0, 1], (sham 1 pt q []).com j = c) ∧ (sham 1 pt q []).Recovers c (Sum.allRows (sham 1 pt q []) [0, 1]) a :=
    ⟨fun b => if b.1 = 0 then 3 else 5, 0, fun _ _ => rfl, show (3 * 1 + (5 * 1 + 0) : F) = 1 by decide,
      fun | 0, _ => show (3 * 2 ^ 1 + (5 * 3 ^ 1 + 0) : F) = 0 by decide⟩
  rw [Sum.coOf, dif_pos h]
  obtain ⟨c, -, h1, h2⟩ := Classical.choose_spec h
  generalize Classical.choose h = a at *
  have h1 : a (0, 0) * 1 + (a (1, 1) * 1 + 0) = 1 := h1
  have h2 : a (0, 0) * 2 ^ 1 + (a (1, 1) * 3 ^ 1 + 0) = 0 := h2 0 Nat.zero_lt_one
  grind
private theorem asked : Lin F [0] (low 2 rq).r.fn ∧ (∀ c a x, lowQ ⟨c, fun _ => True, a, x⟩ (low 2 rq)) ∧ (low 2 rq).r.W = [0, 1] ∧ (low 2 rq).r.G = [0] ∧ (low 2 rq).chk = [] ∧
    ∀ v, (low 2 rq).r.fn v = v 0 :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ h => h 0 (by simp)⟩, fun _ _ _ => ⟨_, rfl, trivial⟩, rfl, rfl, rfl, fun _ => rfl⟩
private theorem value : (∀ a b : Au (Fin 2) 2 F, (@HAdd.hAdd _ _ _ (@instHAdd _ (auMod (K := F)).toAdd) a b).1 = a.1 + b.1) ∧
    (∀ (r : F) (a : Au (Fin 2) 2 F), (Mod.smul r a).1 = r * a.1) ∧ (∀ a : Au (Fin 2) 2 F, (Sum.neg F a).1 = -1 * a.1) ∧
    (@OfNat.ofNat (Au (Fin 2) 2 F) 0 (@Zero.toOfNat0 _ (auMod (K := F)).toZero)).1 = 0 ∧ pt 0 = 2 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩
/-- The value in the piece that party 0 sends. -/
def piece {α β γ δ ε : Type} : α ⊕ β ⊕ ((γ ⊕ Option (Au (Fin 2) 2 F)) ⊕ δ) ⊕ ε → Option F
  | .inr (.inr (.inl (.inl (.inr (some y))))) => some y.1
  | _ => none
/-- The key is dealt to party 0, which asks for the sum of the key and sends its piece. -/
def send {N P : Type} : List (Call (N ⊕ Fin 2 × Rq (Fin 2) Unit F F 2) P) :=
  [.inr (.inr (.inl (.inr (.inl (.inl (.inr (.give 0))))))), .inl (.opn 0 rq), .inr (.inr (.inl (.inl (.inr (0, low 2 rq)))))]

variable (H : List (Option F) → Rat)
/-- A share at the point 2 times the weight 3 of this point among 2 and 3, under the pads of the pairs (0, 1) and (1, 0). -/
noncomputable def padded : Rat := (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).E fun _ => (unif U.aux).E fun ρ => (unif U.out).E fun _ =>
  (unif U.out).E fun s => (unif U.out).E fun t => H [none, none, some (3 * (5 + 2 * ρ.1) + s.1 - t.1)]
local macro "sends" : tactic => `(tactic| (
  unfolds [send, piece, padded, mixed, vsums, ordinaryVs, engineMB, engineB, belowO, belowP, mix, partiesM, partiesU, parties, Sum.padEnginePair, Sum.padEngineAll,
    Sum.summers, Sum.sumH, Sum.sumN, Sum.piece, Sum.GReq.Ok, highB, lowB, ordinary, dealerG, dealerAt, gA, Dl.gH, ensure, macBorn, macSrc, stdBorn, Std.stdSrc, Lss.tags,
    Sum.pairPads, Sum.fill, Sum.draw, Sum.pairs, Sum.padsAll, Sum.Last, Sum.corSum, Lss.lookup, Lss.coins, bpar, readAll, read1, Cache.keep, asked, weight, Cache.val,
    Lss.Par.ent, Sum.part, Lss.msum, show ∀ f p q, (sham f p q [] : Lss.Par (Fin 2) _ F).rows 0 = [0] from fun _ _ _ => rfl, show rq.W = [0, 1] from rfl, value, share]
  repeat refine E_congr _ fun _ => ?_
  congr 5
  grind))

/-- Party 0 sends this piece in the mixed layer and in the layer with no cap. -/
theorem pieces : ((script send).out (mixed (L := Unit) (fun _ => true) 1 pt inv bpar U born 3).sys).E (fun l => H (l.map piece)) = padded U H ∧
    ((script send).out (vsums 1 pt inv bpar U born Unit).sys).E (fun l => H (l.map piece)) = padded U H := by
  constructor <;> sends
/-- With pads over the whole set, the pad of the one honest party is 0 if the adversary names none. -/
theorem piece_all : ((script send).out (ordinaryVs (L := Unit) 1 pt inv bpar 3 U born).sys).E (fun l => H (l.map piece)) =
    (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).E fun _ => (unif U.aux).E fun ρ => H [none, none, some (3 * (5 + 2 * ρ.1))] := by
  sends

/-- With tags from dealt keys, party 1 also sees keys with two coordinates for its tags. -/
theorem tagged_run (w : List (Fin 2 → Unit → F)) :
    ((script [.inr (.inr (.inl (.inr (.inl (.inl (.inr (.give 0))))))), .inr (.inr (.inl (.inr (.inl (.inl (.inl (0, 1))))))), .inr (.inr (.inr (.key (0, 1, rq, 0))))]).out
      (Tag.sums U born rq 1 pt inv bpar w).sys).E (fun l => G (l.map fun
        | .inr (.inr (.inl (.inr (.inl (.inl (.inl (some y))))))) => some fun _ => (y 1).1
        | .inr (.inr (.inr (.key (some k)))) => some k.1
        | _ => none)) =
    (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).E fun _ => (Mac.keyLaw U.pts U.fld 2).E fun κ => (unif U.aux).E fun ρ => (unif w).E fun _ =>
      G [none, some fun _ => 5 + 3 * ρ.1, some (κ 0 1)] := by
  unfolds [Tag.sums, Tag.withMacs, Tag.mA, Sum.draw, mix, partiesU, belowP, Sum.padEnginePair, Sum.summers, ordinary, dealerG, dealerAt, gA, ensure, share,
    show pt 1 = 3 from rfl, macBorn, macSrc, stdBorn, Std.stdSrc, Lss.tags, Sum.pairPads, Lss.coins, bpar]

end Frm.Test.LayWhole
