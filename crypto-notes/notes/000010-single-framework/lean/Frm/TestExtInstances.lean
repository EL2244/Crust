import Frm.TestStd
import Frm.KeyEcdsa
import Frm.UovShort
import Frm.KeyWide
import Frm.KeyReshSeed
import Frm.PubPreAvg
import Frm.PubSeedDef
/-! Tests of the programs for ECDSA with tweaks and for MAYO, and of the openings, views and sources for published nonces. -/
namespace Frm.Test.Instances
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Key Frm.Pub

abbrev F := Zp 7
/-- The outputs of T with their weights, when H adds 1 to its input. -/
def ev {α : Type} (T : Prog F F α) : List (α × Rat) := (T.out ⟨Unit, .pure (), fun _ x => .pure (x + 1, ())⟩).atoms

/-- With generator 2, key 3, nonce 4 and hash value 6 the program opens R = 1 and then s = 4⁻¹ (6 + 2 · 3) = 3, as the signer does, and the
verifier's point gives R back. -/
theorem ecdsa_values :
    let A := Ecdsa.alg (Pt := Nat) [0, 4] (2 : F) (· + 1) id id
    let Γ := Ecdsa.prg (Pt := Nat) (2 : F) (· + 1) id id
    A.gen.atoms = [((4, 0, 0, 0), 1)] ∧ A.pub (3, 1, 1, 1) = .key 6 ∧ ev (A.eval (3, 0, 0, 0) 5) = [((2, 3), 1)] ∧
      (Ecdsa.slot [0, 4] (3, 0, 0, 0)).atoms = [(((4 : F), 2, 6, 0), 1)] ∧
      Γ.once = true ∧ Γ.G 1 = [0, 2] ∧ Γ.W 0 [.key 6, .slot [1] ()] = some [1] ∧ Γ.W 0 [.key 6, .key 6] = none ∧ Γ.o0 = (0, 0, 0) ∧
      ev (Std.trace Γ 1 [] 5 (fun g => if g = 2 then (4, 2, 6, 5) else (1, 1, 1, 1)) 3 []).prog = [([(0, 0, 1), (3, 0, 0)], 1)] ∧
      ev (Ecdsa.sim (Pt := Nat) (2 : F) id id 0 [.key 6] 5 (2, 3)) = [([(0, 0, 1), (3, 0, 0)], 1)] := by
  simp only [Ecdsa.alg, Ecdsa.slot, show Inv.nz [0, (4 : F)] = [4] by simp +decide [Inv.nz]]
  exact ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- The tweak 3 moves key, public key and slot to those of the key 6. The tweak 4 would give the public key 0 and is refused. -/
theorem ecdsa_tweak :
    let Z := Ecdsa.tweak (Pt := Nat) (K := F) (2 : F)
    Z.τ 3 = (3, 0, 0, 0) ∧ Z.dp 3 (.key 6) = .key 5 ∧ Z.sh 3 (4, 2, 6, 1) = (4, 2, 5, 1) ∧ Z.ok 3 (.key 6) = true ∧ Z.ok 4 (.key 6) = false :=
  ⟨rfl, rfl, by decide +kernel, dec_true (by decide +kernel), dec_false (by decide +kernel)⟩

/-- A system over the integers in which the map M of a slot is a number that multiplies the target. -/
def M : Mayo Int Int Int Int Int Int Int Int :=
  ⟨.zero, fun k => k.2.2.1, (· * ·), fun _ => .pure (3, 4), fun k v t => (k.2.1 + v) * t, fun k v => k.2.2.2 * (k.2.1 + v), .pure 6, (· + 1), (· * ·), (· * ·)⟩
/-- The slot stores salt, map and constant part, and the program opens the salt and then the vector that the signer outputs. -/
theorem mayo_values :
    let k : MX Int Int Int Int := (9, 2, 7, 10)
    let ev {α : Type} (T : Prog (Int × Int) Int α) := (T.out ⟨Unit, .pure (), fun _ x => .pure (x.1 + 10 * x.2, ())⟩).atoms
    let Γ := M.prog Int (Pt := Nat) (In := Int)
    ev ((M.alg Int (Pt := Nat)).eval k 1) = [((6, 3 + 10 * (5 * (62 - 21) + 4)), 1)] ∧ (M.slot Int k).atoms = [((6, 50, 3 + 10 * (4 - 5 * 21), 0), 1)] ∧
      Γ.once = true ∧ Γ.G 1 = [0, 2] ∧ Γ.W 0 [.inl 7, .inr [1]] = some [1] ∧ Γ.o0 = (0, 0) ∧
      ev (Std.trace Γ 1 [] 1 (fun g => if g = 2 then (6, 50, 3 + 10 * (4 - 5 * 21), 0) else k) 3 []).prog =
        [([(6, 0), (0, 3 + 10 * (5 * (62 - 21) + 4))], 1)] ∧
      ev (Mayo.sim Int (Pt := Nat) (Pk := Int) 0 [] 1 (6, (8 : Int))) = [([(6, 0), (0, 8)], 1)] := by
  decide +kernel

/-- Codes and the wide view write a value in one coordinate, with 0 in the other. -/
theorem codes : (Code.inl (K := Int) (X := Int) (G := Int)).enc 3 = (3, 0) ∧ (Code.inl (K := Int) (X := Int) (G := Int)).dec (3, 4) = 3 ∧
    (Code.inr (K := Int) (X := Int) (Y := Int)).enc 3 = (0, 3) ∧ (Code.inr (K := Int) (X := Int) (Y := Int)).dec (3, 4) = 4 ∧
    (wide Int Nat Int fun x : Int => x).enc 3 = (0, 3) ∧ (wide Int Nat Int fun x : Int => x).dec (3, 4) = 4 := by
  decide

/-- The image is the double, the key is 5, and nonces are 1 or 3. -/
def S : Sig.Sigma Int Int Int Nat Nat Nat :=
  ⟨(2 * ·), fun a b r => by show 2 * (a + r * b) = 2 * a + r * (2 * b); grind, .pure 5, [1, 3], fun _ _ m => m, (↑·)⟩
def opens {X O : Type} (Z : Par X O) (v : Nat → X) : List (Option O) := [0, 1, 2, 3].map fun g => (Z.ψ g).map (· v)

/-- The key is not published. A slot publishes a map of itself and, if asked, of the key, and of the nonces every second one. -/
theorem published_maps : opens (slotPar true fun k x : Nat => k + 10 * x) (· + 1) = [none, some 21, some 31, some 41] ∧
    (slotPar true fun k x : Nat => k + x).D 2 = [0, 2] ∧ (slotPar false fun k x : Nat => k + x).D 2 = [2] ∧
    opens (nonces S) (↑·) = [none, some (2, 0), none, some (6, 0)] ∧
    (pairZ S).D 1 = [1] ∧ opens (pairZ S) (fun g => (g, 7)) = [none, some ((2, 14), 0), some ((4, 14), 0), some ((6, 14), 0)] ∧
    (ecdsaZ (K := F) (2 : F)).D 1 = [1] ∧ ((ecdsaZ (K := F) (2 : F)).ψ 1).map (· fun _ => (3, 1, 1)) = some (6, 0) ∧
    (bbsZ (K := F) F).D 1 = [1] ∧ ((bbsZ (K := F) F).ψ 1).map (· fun _ => (1, 2, 3, 4)) = some (3, 0, 0) := by
  decide +kernel

/-- The views put the opened value into the public data of the slot and leave the key as it is. -/
theorem views :
    ((pairV (X := Int) Int).f (.inr [1], some ((2, 3), 4)) = .inr ([1], (2 : Int), 3) ∧ (pairV (X := Int) Int).f (.inl (2 : Int), none) = .inl (β := List Nat × _) 2 ∧
      (pairV (Pt := Nat) (Y := Int) Int).enc (4 : Int) = ((0, 0), 4)) ∧
    ((ecdsaV F).f (.slot [1] (), some ((2 : F), 3)) = .slot [1] 2 ∧ (ecdsaV (Pt := Nat) (G := F) F).pr (1, 2, 3) = (2, 3) ∧
      (ecdsaV (Pt := Nat) (G := F) F).enc 4 = (0, 4)) ∧
    (bbsV (G₂ := F) F F).f (.slot [1] (), some (2, 3, 4)) = .slot [1] 2 ∧
    (seedView Nat Int Int).f (.slot [1] none, some (2, 3)) = .slot [1] (some 2) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

def draw {Pb X : Type} : Prog ((Nat × Nat) ⊕ Std.SA Nat) (Option (Pb × X) ⊕ Pb ⊕ Bool) (List (Option (Pb × X) ⊕ Pb ⊕ Bool)) :=
  (script [.inr (.give 3), .inr (.new 0 [3]), .inr (.hand 0 3), .inl (3, 0), .inl (3, 1)]).map (·.drop 3)
/-- The sources below the views: a key, and pairs of nonces, slots (k, k⁻¹, k⁻¹ x) or slots (ω, ω x, θ). -/
theorem sources :
    (∀ G, (draw.out (pairSrc S 1).sys).E G = (unif [1, 3]).E fun d => (unif [1, 3]).E fun e =>
      G [.inl (some (.inl 10, (5, 0))), .inl (some (.inr [3], (d, e)))]) ∧
    (∀ G, (draw.out (ecdsaSrc [0, (4 : F)] (2 : F) 1).sys).E G = G [.inl (some (.key 1, (0, 4, 0))), .inl (some (.slot [3] (), (4, 2, 1)))]) ∧
    ∀ G, (draw.out (bbsSrc [2, (3 : F)] (2 : F) 1).sys).E G = (unif [2, 3]).E fun x => (unif [2, 3]).E fun e => (unif [2, 3]).E fun ρ =>
      G [.inl (some (.key (x * 2), (x, 0, 0, 0))), .inl (some (.slot [3] (), (ρ, ρ * x, e, 0)))] := by
  refine ⟨?_, fun G => ?_, ?_⟩ <;>
    unfolds [draw, pairSrc, ecdsaSrc, bbsSrc, Std.stdSrc, S, E_one, Mod.smul, show Inv.nz [0, (4 : F)] = [4] by simp +decide [Inv.nz]]
  rfl

end Frm.Test.Instances
