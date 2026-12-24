import ExactSeeds.Robust.Witness.JoinOrders
import ExactSeeds.Robust.Witness.EngineRows
import ExactSeeds.Robust.Statement.JoinClaims
import ExactSeeds.SlotBatch.Proof.Prep.ComputedDeals
/-! # Batches and runs among 25 holders on nine slots fit together -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Nine
open Classical Finset Function Common Join
open SlotBatch.Witness (Eight slot)
open SlotBatch.Prep.Design (program)
open SeedEngine.Witness (Digest)
open Shares.Witness (products_two products_short)

variable (admits : Bytes → Prop) (cap span : ℕ) (κ : Eight) (A : Mat)
/-- 25 holders bear eight corrupt ones, at the design's test slots, and kept parts are carried. -/
abbrev wide : Profile := ⟨25, 8, design, true, admits⟩
theorem wide_valid : (wide admits).Valid := ⟨rfl, (by decide : 25 ≤ 255)⟩
/-- Points of bits lie in the field of 256 elements, and the levels are those of the design. -/
def recipe : Recipe (wide admits) :=
  { m := 8, deg := dvd_rfl, fit := (by decide : 25 + (8 + 1) ≤ 2 ^ 8), most := 2 ^ 16, deep := 5, cap, span, blocks, levels }
theorem recipe_good : (recipe admits cap span).Good := fun mode c hc => by
  dsimp only [recipe]
  cases c
  · rw [products_two]; cases mode <;> decide
  · rw [products_short]; cases mode <;> decide
  · exact absurd rfl hc
/-- The engine of runs. -/
def engine : Engine (wide admits) := (recipe admits cap span).engine κ.C κ.plus
theorem engine_fits : (engine admits cap span κ).Fits := ⟨wide_valid admits, Recipe.valid _ _ _ (recipe_good admits cap span), κ.within⟩
theorem engine_shaped : Shaped (2 ^ 8) cap span (engine admits cap span κ) where
  sized := ⟨(recipe admits cap span).sized _ _ le_rfl, rfl, rfl⟩
  points := ⟨SlotRuns.Witness.card_bits (recipe admits cap span).deg, rfl⟩
  layouts _ := trivial
  levels _ _ := ⟨rfl, rfl⟩
  bundles c k D h y hy := ⟨mem_zone _ k (SlotRuns.Witness.le_room (2 ^ 16) design c) D h y, (recipe admits cap span).pos_lt _ _ c k D h y hy⟩
  lines := (recipe admits cap span).line_lt _ _
  caps := ⟨rfl, rfl⟩
  accounts _ := (recipe admits cap span).capped _ _
  fits C h := (recipe admits cap span).fits C (wide_valid admits) (recipe_good admits cap span) h
theorem least (c : (SlotBatch.Witness.Full.design κ A).setting.Rg) :
    q ^ 11 ≤ SeedEngine.residues ((SlotBatch.Witness.Full.design κ A).setting.ring c).Λ := SlotBatch.Witness.Full.least κ A false c (mem_univ c)
/-- The set-up at a matrix. Salts of tallies and strings of locks have 32 bytes. -/
def setup : Setup (wide admits) (engine admits cap span κ) where
  D := SlotBatch.Witness.Full.design κ A
  X := profile κ A
  π := picker κ A
  extra := RobustTools.Witness.Batch.extra _ id () (least κ A)
  holder := .refl _
  sets := .refl _
  slot := .refl _
  bits := .refl _
  digest := .refl _
theorem setup_fits : (setup admits cap span κ A).Fits A where
  design := SlotBatch.Witness.Full.design_ok ..
  matrix := rfl
  slots := rfl
  sets := ⟨rfl, (map_refl (s := κ.C)).symm, rfl, fun U => (map_refl (s := U.1)).symm⟩
  points _ := ⟨rfl, rfl, rfl⟩
  stands _ := ⟨rfl, rfl, rfl⟩
  rings := ⟨(by decide : 2 ≤ 26), ⟨.two, mem_univ _⟩, Subset.rfl, Nat.one_le_pow _ _ (by norm_num [q]), least κ A⟩
  programs x z h := by
    obtain ⟨b, rid, e, get⟩ := get_parse κ A h
    exact ⟨fields_le κ A h, get.trans_ne nofun, e ▸ shape .., e ▸ separates κ A b rid, e ▸ linked .., e ▸ robust κ A b rid⟩
theorem order_eq {x y} (h : (setup admits cap span κ A).order x = some y) : ∃ b rid, y = order κ A b rid := by
  obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, rid, -, get⟩ := get_parse κ A hz
  exact ⟨b, rid, Option.some.inj (hy.symm.trans get)⟩
theorem order_first (ν) : (setup admits cap span κ A).order (ν, none) = some (order κ A false 0) := get_order κ A false 0 fun _ => rfl
theorem order_second (ν rid g) : (setup admits cap span κ A).order (ν, some (rid, g)) = some (order κ A true rid) :=
  get_order κ A true rid nofun
theorem preparers_eq (b rid) : (setup admits cap span κ A).preparers (order κ A b rid) = univ := filter_true_of_mem fun _ _ => mem_univ _
/-- The requests as the rules on items read them. -/
theorem request_first (ν n number) : (setup admits cap span κ A).request (ν, none) n number =
    some ⟨univ, none, 36, 36, 36, (List.range 36).map fun i => ((n, i), (n, i))⟩ := by
  unfold Setup.request
  rw [order_first, ← preparers_eq admits cap span κ A false 0]
  rfl
theorem request_second (ν rid g n m number) (h : number rid = some m) : (setup admits cap span κ A).request (ν, some (rid, g)) n number =
    some ⟨univ, none, 0, 36, 36, (List.range 36).map fun i => ((m, i), (n, i))⟩ := by
  have e (l : List ℕ) : (l.map fun i => (((1, i), (0, i)) : Name × Name)).mapM (fun p : Name × Name => do
      pure (← (if p.1.1 = 0 then some (n, p.1.2) else (·, p.1.2) <$> number rid),
        ← (if p.2.1 = 0 then some (n, p.2.2) else (·, p.2.2) <$> number rid))) =
      some (l.map fun i => ((m, i), (n, i))) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.mapM_cons, ih, h]; rfl
  unfold Setup.request
  rw [order_second, ← preparers_eq admits cap span κ A true rid]
  exact congrArg (Option.bind · _) (e (List.range 36))
end ExactSeeds.Robust.Witness.Nine
