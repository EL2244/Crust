import OutsideTables.Witness.Engine.Frames
import OutsideTables.Proof.Engine.Rules
import SeedEngine.Proof.Honest

/-! # A batch passes on the real engine

The batch is the first one of the engine's game, with the honest environment of `SeedEngine/Statement/Honest`. Corrupt helpers run honest code on any known streams. -/
noncomputable section
namespace OutsideTables.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame
open MoulinCores (bits)
open MoulinTables (prime devs)
open OutsideTables.Witness (row sizes rows_ok)
open MoulinTables.Run.Witness (tower counted)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h}

/-- The store under the key `s` and the named points. -/
def storeOf (s : Pair) (ring : Wire.Slot F.R × Entry → p.Helper → F.words.R) : (F.setting C C').Store
  | .ring n, l => let v : F.words.R := (Sum.elim s.1 s.2 l.2 : ℤ)
    if n = 16 then some (v, F.words.pts.fill (F.words.slot l.1) C'.1 v (ring l)) else none
  | .bit, l | .wide, l | .key, l | .guard, l => l.elim
theorem square_even {n : ℕ} (β : ZMod (2 ^ (n + 1))) : parity (MoulinCores.Circuits.square β) = 0 := by
  have h (x : ZMod (2 ^ (n + 1))) : parity x = ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2) x := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val]; rfl
  rw [h, MoulinCores.Circuits.square, map_add, map_pow]
  generalize ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2) β = b
  revert b; decide
/-- The plan for a batch with these numbers of items. The key `s` is stored, with the points `ring` at `C⁺`. -/
def plan (X : F.Rules C C') (o : F.Order) (s : Pair) (ring : Wire.Slot F.R × Entry → p.Helper → F.words.R) (known : (F.setting C C').Table)
    (write : ℕ → (F.setting C C').Msg → F.Str) (lead : p.Helper) (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V) :
    (F.setting C C').Plan where
  prog := o.program (X.layout o)
  known := known
  lasting := storeOf s ring
  priv _ := ()
  salt := o.fresh
  name ν := .inl { o with fresh := ν }
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ _ := 0
  write := write
  lead := lead
  back := back

/-- **A batch passes on messages,** but for the chance that the coin of a level meets a node. The layouts do not read the salts, packed values read back, and
strings read as they were written, for messages that are zero at the coins of the link, which no batch has. -/
def PassesOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (X : F.Rules C C') (o : F.Order)
  s ring known write lead back, 1 ≤ p.h → C ⊆ C'.1 → F.Ok → X.Ok → o.toOrder.Fits → (∀ ν, X.layout { o with fresh := ν } = X.layout o) →
  (∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) → let u := plan X o s ring known write lead back
  (∀ x b, u.prog.bundle x = some b → ∀ τ : F.Values, back x b (u.prog.joined b (fun x' => (F.kind _).up (τ x')) (u.prog.maskSlot x)) = τ x) →
  mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ u.prog.nodeChance

variable {X : F.Rules C C'} {o : F.Order} {s ring known write lead back}
theorem plan_fits (fits : o.toOrder.Fits) (lay : ∀ ν, X.layout { o with fresh := ν } = X.layout o) (nl : ¬ (o.program (X.layout o)).Linked)
    (rd : ∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) (bk : let P := o.program (X.layout o)
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) :
    (plan X o s ring known write lead back).Fits X.profile := by
  refine ⟨fun ν _ => (if_pos fits).trans (by rw [lay]; rfl), fun _ c => c.elim, fun _ _ => trivial, fun k' l h => ?_, fun k' l v y h => ?_,
    fun r y _ _ w => rd _ _ _ fun b => by rw [← w.1]; exact if_neg fun z => z.2.1 (z.1.symm.trans (if_neg nl)), bk⟩
  · cases k' with
    | ring n => exact (congrArg Option.isSome (if_pos h.2)).trans rfl
    | _ => exact l.elim
  · cases k' with
    | ring n =>
      simp only [plan, storeOf] at h
      split_ifs at h
      cases h
      have := (Proof.fills _ _ F.words.pts _ (F.words.isSlot l.1) C'.1 (Sum.elim s.1 s.2 l.2 : ℤ) (ring l)).1
      rw [C'.2] at this
      exact ⟨intCast_mem _ _, this⟩
    | _ => exact l.elim
theorem plan_accepts (t a) : ¬ (plan X o s ring known write lead back).Refused t a := by
  rintro (⟨r, -, -, ⟨d, -, h⟩, bad⟩ | ⟨-, l, -⟩)
  · refine bad fun e x => ?_
    by_cases z : o.Has (Spot.square (F := F) x).item
    · have role : (plan X o s ring known write lead back).prog.role (.square x) = .opened _ (MoulinCores.Run.squared (rootWire x)) .fixed := if_pos z
      simp only [Program.pub, role, Program.before]
      split_ifs with c
      · have := h (.square x) (Nat.le_of_lt_succ c)
        rw [role] at this
        rw [this]
        simp only [Program.truth, Program.masked, role]
        exact (congrArg (fun y => parity ((F.words.kind x.size).pr y)) (sub_zero _)).trans ((congrArg parity (Wired.rd_squared _ _ _ x)).trans (square_even _))
      · simp [parity]
    · have role : (plan X o s ring known write lead back).prog.role (.square x) = .idle := if_neg z
      simp [Program.pub, role, parity]
  · exact Wired.not_linked l
theorem passesOnEngine : PassesOnEngine := fun p F C C' X o _ _ _ _ _ _ one sub hF hX fits lay rd bk =>
  Proof.Honest.passesAlways _ (setting_ok F one sub) X.profile _ _ ((programGood p F C C' X hF hX).1.good (.inl o) _ (if_pos fits)).1
    (plan_fits fits lay Wired.not_linked rd bk) plan_accepts

omit X o s ring known write lead back
theorem residues_K : residues F.R.K = Fintype.card F.R.K := by
  rw [residues, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (RingEquiv.ofBijective (IsLocalRing.residue F.R.K) ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩).toEquiv.symm

/-- With the sizes stated and at most 13 levels, the chance of a node is at most 390 / 2^256. -/
theorem node_small (z : Sized F) (top : F.top = 13) (D : F.Deployment) {k ε ε'} (ok : D.Ok k ε ε') (o : F.Order) (fits : o.toOrder.Fits) :
    (o.program ((D.rules C C').layout o)).nodeChance ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
  have b := (ok.plans o fits).blocks
  have s : ∀ f : (F.setting C C').Rg → ℝ≥0∞, ∑ c, f c = f .two + f (.more ()) := fun f => by
    rw [← sum_subset (subset_univ {.two, .more ()}) (by rintro (_ | m | _) _ h <;> first | exact m.elim | simp at h),
      sum_pair (a := Ring3.two) (b := Ring3.more ()) (fun h => by cases h)]
  have r₁ : residues ((F.setting C C').ring .two).Λ = 2 ^ 256 := (residues_K (F := F)).trans z.fields.1
  have r₂ : residues ((F.setting C C').ring (.more ())).Λ = 2 ^ 256 := z.fields.2.1
  have l₁ : (((o.program ((D.rules C C').layout o)).blocks .two).length : ℝ≥0∞) ≤ 13 := by exact_mod_cast (b false).1.trans top.le
  have l₂ : (((o.program ((D.rules C C').layout o)).blocks (.more ())).length : ℝ≥0∞) ≤ 13 := by exact_mod_cast (b true).1.trans top.le
  rw [Program.nodeChance, s, r₁, r₂, show (26 : ℝ≥0∞) = 13 + 13 by norm_num, add_mul]
  gcongr

theorem sizes_le (F : Frame p) (m : p.most = 128) (N : p.M ≤ 25) (c : Counted F) :
    rows F ≤ 34000000 ∧ products F ≤ 3456 ∧ F.depth ≤ 72 := by
  obtain ⟨⟨-, ⟨w1, w2, w3⟩, w4⟩, ⟨-, ⟨n1, n2, n3⟩, n4⟩, -, ⟨t1, t2, t3⟩, t4, -, ⟨c1, c2, c3⟩, -⟩ := c
  refine ⟨?_, ?_, ?_⟩
  · simp only [rows, Tag, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, m]
    omega
  · have a1 : (univ.sup fun x => (F.wide.gates.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (w3 x).1
    have a2 : (univ.sup fun x => (F.narrow.gates.form x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (n3 x).1
    have a3 : (univ.sup fun x => (F.kit.toss.form x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (t3 x).1
    have a4 : (univ.sup fun x => (F.kit.cells.form x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (c3 x).1
    have a5 : (univ.sup fun x => (F.wide.out x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (w4 x).1
    have a6 : (univ.sup fun x => (F.narrow.out x).prods.length) ≤ 64 := Finset.sup_le fun x _ => (n4 x).1
    have a7 : (univ.sup fun x => (F.kit.low x).prods.length) ≤ 128 := Finset.sup_le fun x _ => (t4 x).1
    unfold products; omega
  · unfold Frame.depth; omega

/-- **A full batch passes.** With 25 helpers, 8 of them corrupt, nine slots, counted circuits and 13 levels, one deployment packs each place in use and passes a first batch
of 128 attempts, kits and coins for each set `S` of `T` holders and each pair of sets of helpers, but for `390/2^256`. The widths are the least ones, which no chains give, and
the frame names over `2^48` bundles. -/
theorem row_passes (N T : ℕ) : ∃ F : Frame (large N T 128), Counted F ∧ Sized F ∧ F.R.κ = 9 ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧
    ∃ Y : F.Deployment, Y.Ok (2 ^ 256) (bits 256) (1 / prime ^ 4) ∧ (∀ o x, o.Has x.item → ((Y.plan o).bundle x).isSome) ∧
    ∀ C C', C ⊆ C'.1 → ∃ write, ∀ S, #S = T → ∀ salt g, ∃ back, ∀ s ring known lead,
      let X := Y.rules C C'; let u := plan X ⟨⟨S, 128, 128, 128, salt⟩, fun _ => g⟩ s ring known write lead back
      mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
  let F := base N T 128 13 5900
  have sz := sizes_le F rfl le_rfl counted_ok
  have room : Roomy F := ⟨sz.1.trans (show _ ≤ Fintype.card (Fin 5900) * Fintype.card (Fin 5900) by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul sz.1 sz.2.1
      _ < 8 ^ 13 := by norm_num⟩
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (nine N T 128 13 5900 n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := Plain.exists_pairs room'
  have z := sized (large N T 128) 8 counted (wideCover ∅).family 13 5900
  have z' : Sized (nine N T 128 13 5900 n) := ⟨z.hash, z.fields, z.strings⟩
  obtain ⟨pok, -, many, -, -, seeds, -⟩ := OutsideTables.Witness.rows_ok (25, 8, 11, 17) (by decide) N T 128
  have f := frame_ok (large N T 128) 8 counted (wideCover ∅).family 13 5900 many seeds
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 8) (by decide)
  obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨s, hs⟩
  obtain ⟨read, rd⟩ := deployed_reads (nine N T 128 13 5900 n) (.refl ℕ)
  have g := counted.ok
  have ok : Deployment.Ok (F := nine N T 128 13 5900 n) ⟨fun o => Plain.plan e (bundles o), read⟩ (2 ^ 256) (bits 256) (1 / prime ^ 4) :=
    ⟨pok, rings_ok _ 8 (by decide : 2 * 8 + (8 + 1) ≤ 24 + 1), ⟨f.1, f.2, f.3, f.4, f.5⟩, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok many room' e _ o fun x b h =>
      ⟨spare N T 128 13 5900 n, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
      Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge⟩
  refine ⟨nine N T 128 13 5900 n, counted_ok, z', rfl, rfl, Fintype.card_fin _, _, ok,
    fun o x h => all_packed (F := F) (e := e') g.1.1 g.2.1.1 g.2.2.layered.1 g.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h), fun C C' h => ?_⟩
  obtain ⟨write, hw⟩ := rd (fun o => Plain.plan e (bundles o)) C C'
  obtain ⟨e''⟩ := exists_pairs room' C C'
  refine ⟨fun _ => write, fun S hS salt d => ?_⟩
  obtain ⟨back, hb⟩ := reads_back (F := F) (K := packer N T 128 13 5900) (e := e'') (o := ⟨⟨S, 128, 128, 128, salt⟩, fun _ => d⟩)
    (bits_packs N T 128 13 5900).choose_spec
    fun m => (tower.packs (small (large N T 128) 8) MoulinCores.Run.Witness.Nine.fifteen MoulinCores.Run.Witness.Nine.card_small m).choose_spec
  exact ⟨back, fun s ring known lead => (passesOnEngine _ _ C C' _ _ s ring known _ lead back ok.one h ok.frame (Deploy.rules_ok many ok.plans)
    ⟨hS, le_rfl, le_rfl, le_rfl⟩ (fun _ => rfl) (fun P r m hm => hw P r m hm) hb).trans (node_small z' rfl _ ok _ ⟨hS, le_rfl, le_rfl, le_rfl⟩)⟩
/-- A frame with 13 levels, 5,900 weights a side and no bundle, and a deployment in bounds with one plan for all requests, whose strings read back. -/
def Feasible (F : Frame p) (Y : F.Deployment) : Prop := Counted F ∧ Sized F ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧ IsEmpty F.Bundle ∧
  Y.Ok (2 ^ 256) (bits 256) (1 / prime ^ 4) ∧ (∀ o o', Y.plan o = Y.plan o') ∧
  ∀ C C', ∃ write : (F.setting C C').Msg → F.Str, ∀ P r m, (∀ b, m (.coin b) = 0) → (Y.rules C C').read P r (write m) = some m
theorem exists_feasible (p : Profile) (κ : ℕ) (ok : p.Ok) (one : 1 ≤ p.h) (hκ : 1 ≤ κ) (many : 2 * p.h + κ ≤ p.M) (few : p.M ≤ 25)
    (seeds : p.seeds + 1 = p.M.choose p.h) (m : p.most = 128) : ∃ (F : Frame p) (Y : F.Deployment), F.R.κ = κ ∧ Feasible F Y := by
  obtain ⟨κ, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  haveI : Fact (p.M + (κ + 1) ≤ 256) := ⟨by omega⟩
  let F := resize (frame p κ counted ∅) 13 5900
  have sz := sizes_le F m few counted_ok
  have room : Roomy F := ⟨sz.1.trans (show _ ≤ Fintype.card (Fin 5900) * Fintype.card (Fin 5900) by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul sz.1 sz.2.1
      _ < 8 ^ 13 := by norm_num⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  have z := sized p κ counted ∅ 13 5900
  have f := frame_ok p κ counted ∅ 13 5900 (by omega) seeds
  obtain ⟨read, rd⟩ := deployed_reads F (.refl ℕ)
  exact ⟨F, ⟨fun _ => Plain.plan e (bare _), read⟩, rfl, counted_ok, z, rfl, Fintype.card_fin _, Fintype.card_fin _, inferInstanceAs (IsEmpty Empty),
    ⟨ok, rings_ok p κ many, f, one, fun o _ => Plain.plan_ok f.majority room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge⟩,
    fun _ _ => rfl, rd fun _ => Plain.plan e (bare _)⟩
/-- Each row, at the widths of the chains that the rule picks and with batches of 128, has such a deployment on `M - 2h` slots. -/
theorem rows_feasible : ∀ s ∈ sizes, ∀ N T : ℕ, ∃ d : MoulinTables.Chains, ByRule (s.2.2.1 - s.2.1) (s.2.2.2 - s.2.1) d ∧
    let p : Profile := { row (s.1 - 1) s.2.1 N T s.2.2.1 s.2.2.2 128 with dev := devs 17 d }
    (p.rank = Moulin.ranked ∧ p.T₂ ≤ 25) ∧ ∃ (F : Frame p) (Y : F.Deployment), F.R.κ = s.1 - 2 * s.2.1 ∧ Feasible F Y := by
  intro s hs N T
  have one : 1 ≤ s.2.1 := by revert s; decide
  obtain ⟨ok, hM, many, few, hT, seeds, rk⟩ := rows_ok s hs N T 128
  obtain ⟨d, fit, ok'⟩ := exists_byRule _ ok
  have h : (row (s.1 - 1) s.2.1 N T s.2.2.1 s.2.2.2 128).h = s.2.1 := rfl
  refine ⟨d, fit, ⟨rk, hT⟩, ?_⟩
  exact exists_feasible _ (s.1 - 2 * s.2.1) ok' one (by omega) (show 2 * s.2.1 + _ ≤ s.1 - 1 + 1 by omega) few seeds rfl
/-- **One instance has all premises, a feasible size and a pass.** On each row, at the widths of the chains that the rule picks, one deployment with 13 levels, 5,900 weights
a side and no bundle meets the premises of the joined bounds and passes a first batch of 128 attempts, kits and coins, but for `390/2^256`. -/
theorem one_instance : ∀ s ∈ sizes, ∀ N T : ℕ, ∃ d : MoulinTables.Chains, ByRule (s.2.2.1 - s.2.1) (s.2.2.2 - s.2.1) d ∧
    let p : Profile := { row (s.1 - 1) s.2.1 N T s.2.2.1 s.2.2.2 128 with dev := devs 17 d }
    ∃ (F : Frame p) (Y : F.Deployment), F.R.κ = s.1 - 2 * s.2.1 ∧ Feasible F Y ∧
    ∀ C C', C ⊆ C'.1 → ∃ write, ∀ S, #S = p.T → ∀ salt g back s ring known lead,
      let X := Y.rules C C'; let u := plan X ⟨⟨S, 128, 128, 128, salt⟩, fun _ => g⟩ s ring known write lead back
      mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
  intro s hs N T
  obtain ⟨d, fit, -, F, Y, k, c⟩ := rows_feasible s hs N T
  refine ⟨d, fit, F, Y, k, c, fun C C' h => ?_⟩
  obtain ⟨-, z, top, -, -, none', good, same, rd⟩ := c
  obtain ⟨write, hw⟩ := rd C C'
  refine ⟨fun _ => write, fun S hS salt g back s ring known lead => ?_⟩
  exact (passesOnEngine _ _ C C' _ _ s ring known _ lead back good.one h good.frame (Deploy.rules_ok good.frame.majority good.plans)
    ⟨hS, le_rfl, le_rfl, le_rfl⟩ (fun _ => congrArg (Plan.at C C') (same _ _)) (fun P r m hm => hw P r m hm) (fun x b _ => none'.elim b)).trans
    (node_small z top _ good _ ⟨hS, le_rfl, le_rfl, le_rfl⟩)
/-- **Limit.** The premises read neither the ways into bundles nor the reading of replies. Zero ways and a reading that refuses all strings meet them too. -/
theorem dead_deployment (Y : F.Deployment) (k ε ε') (h : Y.Ok k ε ε') :
    Deployment.Ok (F := F) ⟨fun o => { Y.plan o with pack := fun _ _ => default }, fun _ _ _ _ _ => none⟩ k ε ε' :=
  ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles⟩, h.fields⟩

end OutsideTables.Run.Witness
