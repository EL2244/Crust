import MoulinTables.Witness.Two.Engine.Sizes

/-! # Fewer preparers than holders, the least panels, and rows that share their weights -/
noncomputable section
namespace MoulinTables.Two.Run.Fewer
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Run.Frame MoulinTables.Two.Run.Witness
open MoulinCores (bits)
open MoulinTables.Two.Witness (middle rows_ok)

section Plans
variable {p : Profile} {F : Frame p}
/-- The second coefficient of `e_Γ` of an attempt. -/
def second : F.Spot → Bool | .gram _ i => i = 1 | _ => false
/-- The place whose weights a place takes. -/
def lead : F.Spot → F.Spot | .gram a i => .gram a (if i = 1 then 0 else i) | x => x
/-- The plan with panels of `2f + 1` at products and `f + 1` elsewhere, in which the first two coefficients of `e_Γ` share their weights under the factors 1 and `θ`. -/
def lean (e : Option F.Spot ↪ F.A × F.B) (S S' : Finset p.Party) (θ : F.L) : F.Plan := { plan e (Witness.bare F) with
  panel x := if x.products = 0 then S else S'
  pair x := (plan e (Witness.bare F)).pair (lead x)
  scale | some true, x => if second x then θ else 1 | _, _ => 1 }
theorem lead_inj {x y : F.Spot} (h : lead x = lead y) (h' : second x = second y) : x = y := by
  cases x <;> cases y <;> simp only [lead, second, reduceCtorEq] at h h' <;> try exact h
  rename_i a i b j
  obtain ⟨rfl, z⟩ := Spot.gram.inj h
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp_all
theorem lean_ok (many : 2 * p.f + 1 ≤ #p.preparers) (room : Roomy F) (e) {S S' : Finset p.Party} (hS : S ⊆ p.preparers ∧ p.f + 1 ≤ #S)
    (hS' : S' ⊆ p.preparers ∧ 2 * p.f + 1 ≤ #S') {θ : F.L} (hθ : θ ∉ F.up.range) (o : F.Order) : (lean e S S' θ).Ok o := by
  have ok := plan_ok many room e (Witness.bare F) o nofun
  refine ⟨fun x _ => ?_, ok.rows, ok.blocks, ok.folds, fun c a => ?_, ok.bundles, ok.fair⟩
  · simp only [lean]; split_ifs with z
    exacts [⟨hS.1, hS.2, fun h => absurd z h⟩, ⟨hS'.1, by omega, fun _ => hS'.2⟩]
  have same {x y : F.Spot} (h : (lean e S S' θ).pair x = (lean e S S' θ).pair y) : lead x = lead y :=
    Option.some.inj (e.injective (Prod.ext (Prod.mk.inj h).1 (Option.some.inj (Prod.mk.inj h).2)))
  by_cases z : c = some true
  · subst z
    suffices free : LinearIndependent F.up.range fun b : Bool => if b then θ else (1 : F.L) from
      ⟨F.up.range, free.comp (fun x : {x // o.Checks (some true) x ∧ (lean e S S' θ).pair x = a} => second x.1)
        fun x y h => Subtype.ext (lead_inj (same (x.2.2.trans y.2.2.symm)) h)⟩
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fintype.sum_bool] at hg
    obtain ⟨s, hs⟩ := (g true).2
    obtain ⟨t, ht⟩ := (g false).2
    have eq : (g true : F.L) * θ + g false = 0 := by simpa [Subring.smul_def] using hg
    have z : (g true : F.L) = 0 := by_contra fun ne => hθ (by
      have : θ = -(g false : F.L) / g true := by field_simp; linear_combination eq
      exact ⟨-t / s, by rw [map_div₀, map_neg, hs, ht, this]⟩)
    rintro (_ | _)
    exacts [Subtype.ext (by simpa [z] using eq), Subtype.ext z]
  · have : Subsingleton {x // o.Checks c x ∧ (lean e S S' θ).pair x = a} := ⟨fun x y => Subtype.ext (lead_inj (same (x.2.2.trans y.2.2.symm)) (by
      have no (w : F.Spot) (h : w.ring = c) : second w = false := by cases w <;> first | rfl | exact absurd h.symm z
      rw [no _ x.2.1.2, no _ y.2.1.2]))⟩
    refine ⟨⊤, Fintype.linearIndependent_iff.2 fun g hg i => ?_⟩
    rw [Fintype.sum_subsingleton _ i] at hg
    have one : (lean e S S' θ).scale c i.1 = 1 := by rcases c with _ | _ | _ <;> first | rfl | exact absurd rfl z
    exact Subtype.ext ((mul_one _).symm.trans (one ▸ hg :))
end Plans

/-- The first `c` of ten holders. -/
def upTo (c : ℕ) : Finset (Fin 10) := {j | j.val < c}
/-- 7 of 10 beside 3, where nine holders prepare. -/
def nine : Profile := { middle with preparers := upTo 9, wide _ _ := upTo 5, narrow _ _ := upTo 7 }
theorem nine_ok : nine.Ok :=
  have h := rows_ok.2.1
  ⟨(by decide : #(upTo 9) + 3 < 2 * 7), h.sizes, fun _ => ⟨fun _ => (by decide : #(upTo 5) = 5), fun _ => (by decide : #(upTo 7) = 7)⟩, h.widths, h.ranks⟩
/-- **Nine of ten holders prepare.** With counted circuits, one deployment on one slot meets its premises with panels of four and seven, and two rows of each attempt share
their weights. -/
theorem fewer : #nine.preparers < nine.N ∧ ∃ F : Frame nine, Capped F ∧ F.most = 128 ∧ Fintype.card F.R.Slot = 1 ∧ ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧
    ∀ o, (∀ x, #((plan o).panel x) = if x.products = 0 then 4 else 7) ∧ ∀ a, (plan o).pair (.gram a 0) = (plan o).pair (.gram a 1) := by
  have h := site_middle _ rows_ok.2.1 (Nat.zero_le 8)
  let G := resize (frame h ∅ (counted (r := middle.row) nofun)) 13 5900
  let F : Frame nine := { G with R := { G.R with garblers _ := upTo 4, panel _ := upTo 7 } }
  have room : Roomy F := have z := Sizes.roomy h ∅ nofun (le_refl 13); ⟨z.pairs, z.levels⟩
  obtain ⟨e⟩ := exists_pairs room
  have z := sized h ∅ (counted (r := middle.row) nofun) 13 5900
  obtain ⟨θ, hθ⟩ : ∃ θ : F.L, θ ∉ F.up.range := by
    by_contra! all
    have := Fintype.card_le_of_surjective F.up all
    rw [show Fintype.card F.L = prime ^ 6 from z.fields.2.2, ZMod.card] at this
    norm_num at this
  have r := rings_ok h
  have k := frame_ok h ∅ (counted (r := middle.row) nofun) 13 5900
  have sub (c) (hc : c ≤ 9) : upTo c ⊆ upTo 9 := fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.trans_le hc⟩
  have many : 2 * nine.f + 1 ≤ #nine.preparers := (by decide : 2 * 3 + 1 ≤ #(upTo 9))
  refine ⟨(by decide : #(upTo 9) < 10), F, capped (p := middle) (F := G) (h := nofun) ⟨rfl, rfl, rfl⟩, rfl, z.slots.1, fun read => ⟨fun _ => lean e (upTo 4) (upTo 7) θ,
    ⟨nine_ok, { r with roles := fun _ => ⟨(by decide : 3 + 1 ≤ #(upTo 4)), (by decide : upTo 4 ⊆ upTo 7), (by decide : 2 * 3 + 1 ≤ #(upTo 7))⟩ },
      ⟨k.circuits, many, k.seeds, fun _ => ⟨fun _ => sub 5 (by omega), fun _ => sub 7 (by omega), sub 7 (by omega)⟩, k.down₁, k.down₂, k.coin, k.batch⟩, h.one,
      fun o _ => lean_ok many room e ⟨sub 4 (by omega), (by decide : 3 + 1 ≤ #(upTo 4))⟩ ⟨sub 7 (by omega), (by decide : 2 * 3 + 1 ≤ #(upTo 7))⟩ hθ o, z.large⟩,
    fun o => ⟨fun x => ?_, fun _ => rfl⟩⟩⟩
  exact (apply_ite card _ _ _).trans (if_congr Iff.rfl (by decide : #(upTo 4) = 4) (by decide : #(upTo 7) = 7))

end MoulinTables.Two.Run.Fewer
