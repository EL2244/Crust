import MoulinCores.Witness.Engine.Supply.Entries
import MoulinCores.Statement.Engine.Deployed
import SeedEngine.Keyed.Statement.Keys

/-! # The coins, messages and sources of a frame as entries -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame
variable {p : Profile} (F : Frame p)

/-- A frame at degree 260 with no bundles, whose rings have coordinates and whose sizes are small. -/
structure Narrow : Prop where
  (K : Has F.K.Λ 1 0) (odd : Has F.F.Λ 11 0) (short : Has F.short.check.Λ 260 0) (long : Has F.long.check.Λ 260 0) (L : Has F.L 6 6)
  star : F.star = 2 ^ 260 - 1
  (parties : p.N ≤ 31) (most : F.most ≤ 128) (holders : F.core.holders ≤ 31)
  (spots : Fintype.card F.Spot ≤ 2 ^ 27) (columns : Fintype.card F.Column ≤ 2 ^ 20)
  drawn : F.nonce.drawn ≤ 2 ^ 10 ∧ F.kit.drawn ≤ 2 ^ 10
  weights : Fintype.card F.A ≤ 2 ^ 14 ∧ Fintype.card F.B ≤ 2 ^ 14
  levels : F.top ≤ 16 ∧ F.deep ≤ 20 ∧ F.sums ≤ 9
  slots : Fintype.card F.Position ≤ 16
  plain : IsEmpty F.Bundle ∧ F.family = ∅

variable {F} (h : Narrow F) (C : Finset p.Party) (C' : Sets p.Party p.f)
include h
namespace Narrow
omit h in
theorem rings : Fintype.card Ring ≤ 4 := by decide
theorem check (c : Ring) : Has (F.check c).Λ 260 0 := by
  rcases c with _ | _ | _ | _
  exacts [h.K.mono (by norm_num) le_rfl, h.odd.mono (by norm_num) le_rfl, h.short, h.long]
theorem ring (c) : Has ((F.setting C C').ring c).Λ 260 0 := by
  rcases c with _ | _ | _ | _
  exacts [h.check .two, h.check (.odd ()), h.short, h.long]
theorem sums : Fintype.card ((_ : Unit) × Fin F.sums) ≤ 9 := by simpa using h.levels.2.2
theorem parts_le : parts F.deep ≤ 210 := by
  have := h.levels.2.1
  exact Nat.div_le_of_le_mul ((Nat.mul_le_mul this (Nat.succ_le_succ this)).trans (by norm_num))
theorem coins : Has F.Coins (2 ^ 26) 0 :=
  (Has.pi rings fun c => ((Has.pi h.weights.1 fun _ => h.check c).prod (.pi h.weights.2 fun _ => h.check c)).prod (h.check c)).mono (by norm_num) le_rfl
theorem expansion : Has F.Expansion (2 ^ 26) 0 :=
  ((Has.pi h.sums fun _ => .pi h.columns fun _ => .residue).prod (.pi h.sums fun _ => show Has (ZMod F.star) 1 0 from h.star ▸ Has.exponent)).mono (by norm_num) le_rfl
theorem value (x : F.Spot) : Has (F.kind x.sort).V 1536 0 := by
  have one {V} (e : Has V 1 0) : Has V 1536 0 := e.mono (by norm_num) le_rfl
  cases x
  case terms => exact (Has.fin le_rfl fun _ => .residue).mono (by norm_num) le_rfl
  case square | root => exact one (.bits _ (by dsimp only; omega))
  case sign | cover => exact one (.bits 16 (by norm_num))
  case difference => exact one (.bits 40 (by norm_num))
  case tagLow => exact h.odd.mono (by norm_num) le_rfl
  case tagTop => exact one h.K
  all_goals exact one .bit
theorem card_spots : Fintype.card (F.setting C C').Spot ≤ 2 ^ 28 := by
  have := h.plain.1
  have a := h.spots; have b := h.parties; have c := h.parts_le; have d := h.levels; have e := h.slots; have r := rings
  rw [← Fintype.card_congr (proxy_equiv% (F.setting C C').Spot)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, smul_eq_mul, Fintype.card_bool, Fintype.card_unique,
    Fintype.card_eq_zero (α := F.Bundle)]
  have r' : Fintype.card (F.setting C C').Rg ≤ 4 := r
  obtain ⟨d, -, s⟩ := d
  exact le_trans (b := 2 ^ 27 + (31 * (1 * 9 * 23) + (2 + (31 * (1 * 9) + (31 * (1 * 9 * 43) + (31 * 210 + (4 * (16 * 14) + (4 * 16 + 0))))))))
    (by gcongr) (by norm_num)
theorem message : Has (F.setting C C').Msg (2 ^ 39) 0 := by
  refine (Has.pi (h.card_spots C C') (t := 1536) (w := 0) fun x => ?_).mono (by norm_num) le_rfl
  have one {V} (e : Has V 1 0) : Has V 1536 0 := e.mono (by norm_num) le_rfl
  cases x
  case prog => exact h.value _
  case nbit | kbit => exact one .bit
  case coin => exact one h.K
  case note => exact one .residue
  case part => exact (h.K.prod h.K).mono (by norm_num) le_rfl
  case level | opened => exact (h.ring C C' _).mono (by norm_num) le_rfl
  case bundle b => exact h.plain.1.elim b
theorem verdict : Has (F.setting C C').Ver (2 ^ 39) 0 := (Has.pi rings (h.ring C C')).mono (by norm_num) le_rfl
theorem twin : Has (F.L × F.K.Λ) 7 6 := h.L.prod h.K
theorem sources : Has F.Sources (2 ^ 30) (2 ^ 15) := by
  have roots (n m) (e : n < 260) : Has (Circuits.Roots n m) (m * 1) (m * 0) := .fin le_rfl fun _ => .bits _ (by omega)
  have small : Has Short 1 0 := .bits 16 (by norm_num)
  refine (((Has.pi h.columns fun _ => .residue).prod <| (Has.fin h.most fun _ => .fin h.holders fun _ => .fin le_rfl fun _ => .fin le_rfl fun _ => .bit).prod <|
    (Has.fin h.most fun _ => .fin le_rfl fun _ => .fin h.drawn.1 fun _ => .bit).prod <| (Has.fin h.most fun _ => .fin le_rfl fun _ => roots 16 5 (by norm_num)).prod <|
    (Has.fin h.most fun _ => .fin le_rfl fun _ => small).prod <| (Has.fin h.most fun _ => .fin le_rfl fun _ => small).prod <|
    (Has.fin h.most fun _ => .fin h.drawn.2 fun _ => .bit).prod <| (Has.fin h.most fun _ => roots 40 41 (by norm_num)).prod <|
    (Has.fin h.most fun _ => .wide).prod (h.twin.prod (.fin h.most fun _ => h.twin.prod (.fin h.parties fun _ => h.twin)))).via
    (V' := F.Sources) ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2⟩, fun s => (s.xi, s.dither, s.bits, s.roots, s.sign, s.r, s.coin, s.beta, s.mask, s.pool), fun _ => rfl, fun _ => rfl⟩).mono ?_ ?_ <;>
  norm_num
end Narrow

omit h
variable (F) in
/-- What the three long streams of a seed give under a name: sources, masks and blinds. -/
abbrev Drawn := F.Sources × (p.Party → (_ : Unit) × Fin F.sums → Fq) × (Bool → F.K.Λ)
variable (F) in
@[inherit_doc Drawn] abbrev Masks := F.Values × (p.Party → (_ : Unit) × Fin F.sums → Fin 23 → ZMod 2) × (p.Party → (_ : Unit) × Fin F.sums → Fin 43 → ZMod 2) ×
  (p.Party → Fin (parts F.deep) → F.K.Λ × F.K.Λ) × ((c : Ring) → Fin F.top → Fin 14 → ((F.setting C C').ring c).Λ) ×
  ((c : Ring) → F.Position → ((F.setting C C').ring c).Λ)
variable (F) in
@[inherit_doc Drawn] abbrev Blinds := p.Party → (c : Ring) → Option (Option F.Position) → ((F.setting C C').ring c).Λ
variable (F) in
/-- All values of a seed under a name. -/
abbrev Seeded := (F.setting C C').Stream × (F.setting C C').Side × Blinds F C C'
/-- The three parts, joined. -/
def regroup : Drawn F × Masks F C C' × Blinds F C C' ≃ Seeded F C C' :=
  ⟨fun x => ((x.1.1, x.2.1.1), ⟨x.1.2.1, x.1.2.2, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2.1, x.2.1.2.2.2.2.2⟩, x.2.2),
    fun y => ((y.1.1, y.2.1.nu, y.2.1.coin), (y.1.2, y.2.1.nbit, y.2.1.kbit, y.2.1.part, y.2.1.level, y.2.1.last), y.2.2), fun _ => rfl, fun _ => rfl⟩
include h
theorem Narrow.drawn' : Has (Drawn F) (2 ^ 38) (2 ^ 15) :=
  (h.sources.prod ((Has.fin h.parties fun _ => .pi h.sums fun _ => .residue).prod (.pi Fintype.card_bool.le fun _ => h.K))).mono (by norm_num) (by norm_num)
theorem Narrow.masks : Has (Masks F C C') (2 ^ 38) 0 :=
  ((Has.pi h.spots h.value).prod <| (Has.fin h.parties fun _ => .pi h.sums fun _ => .fin le_rfl fun _ => .bit).prod <|
    (Has.fin h.parties fun _ => .pi h.sums fun _ => .fin le_rfl fun _ => .bit).prod <| (Has.fin h.parties fun _ => .fin h.parts_le fun _ => h.K.prod h.K).prod <|
    (Has.pi Narrow.rings fun c => .fin h.levels.1 fun _ => .fin le_rfl fun _ => h.ring C C' c).prod
    (Has.pi Narrow.rings fun c => .pi h.slots fun _ => h.ring C C' c)).mono (by norm_num) le_rfl
theorem Narrow.blinds : Has (Blinds F C C') (2 ^ 38) 0 :=
  (Has.fin h.parties fun _ => .pi Narrow.rings fun c => .pi (k := 18) (by have := h.slots; simp only [Fintype.card_option]; omega) fun _ => h.ring C C' c).mono (by norm_num) le_rfl
theorem Narrow.secrets (f : p.f ≤ 31) : Has F.rings.Secrets (2 ^ 12) (2 ^ 11) := by
  refine (Has.pi (k := 4) (card_le_four (a := Wire.Tested.top) (b := .low) (c := .mask) (d := .pass)) (t := 32 * 22) (w := 32 * 12) fun t => .fin (Nat.succ_le_succ f) fun _ => ?_).mono (by norm_num) (by norm_num)
  cases t
  exacts [(h.K.prod h.K).mono (by norm_num) (by norm_num), (h.odd.prod h.odd).mono le_rfl (by norm_num), (h.L.prod h.L).mono (by norm_num) le_rfl,
    (h.K.prod h.K).mono (by norm_num) (by norm_num)]

end MoulinCores.Run.Bytewise
