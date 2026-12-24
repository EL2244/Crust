import OutsideTables.Witness.Engine.Honest.Signs

/-! # Honest runs around the engine, on rows of proofs/outside-tables.md -/
noncomputable section
namespace OutsideTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame Run.Witness
open MoulinCores (bits)
open MoulinTables (prime devs)
open MoulinTables.Run.Witness (tower counted)
open OutsideTables.Witness (row sizes rows_ok)
open SeedEngine.Proof.Honest (Hits)

variable {p : Profile} {F : Frame p} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (X : F.Rules ∅ C') (v : Choices p) (d : F.Dg) (msg msg' : Bytes) (i : ℕ)
/-- Under some fixed functions that meet the premises of `SignsOnEngine`, a run with all steps on messages ends with both lists served and all tests passed, the first list
at the position `i`. -/
def MetOnEngine (write : ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Helper) (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V) : Prop :=
  ∃ rid H g key hash, Stands ∅ Cs 16 v key ∧ Tame v H key msg msg' ∧ Wire.Shut ∅ Cs v g {} ∧ F.number rid = 0 ∧ (∀ x, hash (.name x) = rid) ∧
    (∀ r d e P i, ¬ Hits P i (hash (.chain r d e)).2.1) ∧ ∃ t υ I, Gives C' g key rid (Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)) I ∧
    ∃ e ∈ (lawWith (stepOn Cs 16 H g (F.mailPorts ∅ C') (parties X hash) key fun _ => υ) (coordinator Cs (prepareMail X write lead back v.order d) v msg msg')
      ({}, Real.first { zero F C' with src := fun _ _ => t })).support,
      Mirrors C' Cs 16 H g v msg msg' key I e.1 e.2.1 fun r => ServedAt H key v msg msg' r ∧ MetAt H key v i r
variable {Cs X v d msg msg' i} in
theorem met_on_engine {ε ε' write lead back} (J : Joined Cs X (2 ^ 256) ε ε') (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25) (m : p.most = 128) (hS : #v.signers = p.T)
    (hi : i + 1 < v.stock) (k2 : v.stock ≤ 16) (dg : 11 ≤ v.digits) (lay : ∀ ν, X.layout ⟨v.order, ν⟩ = X.layout ⟨v.order, fun _ => d⟩)
    (rd : ∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) (bk : let o : F.Order := ⟨v.order, fun _ => d⟩; let P := o.program (X.layout o)
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) :
    MetOnEngine Cs X v d msg msg' i write lead back := by
  obtain ⟨runs, tame⟩ := OutsideTables.Witness.runs_met J.layer.ok rk hT (C := ∅) (by simp) J.layer.few v hS (by omega) k2 (by omega) dg 0 msg msg'
  replace runs : Stands ∅ Cs 16 v (0, 0) := ⟨runs.1, runs.2.1, runs.2.2.1, runs.2.2.2.1, runs.2.2.2.2.1, k2, k2, runs.2.2.2.2.2.2.2⟩
  obtain ⟨rid, hash, nm, name, off⟩ := exists_hash J (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 4 ≤ 256 by norm_num))) ⟨v.order, fun _ => d⟩
  have shut := Wire.Calm.shut_apart (Cs := Cs) (v := v) (ν := ({} : Wire.Named F.R)) runs.1 runs.2.1
  exact ⟨rid, _, _, _, hash, runs, tame, shut, nm, name, off,
    signsOnEngine p F C' Cs X _ 16 ε ε' v d rid msg msg' _ _ _ hash write lead back J runs shut nm name off lay rd bk i tame hi⟩

omit Cs X v d msg msg' i in
/-- **On each row an honest run with all steps on messages serves both lists and passes all tests,** at the widths of the chains that the rule picks but with exact noise, on
the deployment of `one_instance`, beside `T - 1` or fewer corrupt holders that follow the steps. -/
theorem rows_sign : ∀ s ∈ sizes, ∀ N T : ℕ, ∃ c : MoulinTables.Chains, ByRule (s.2.2.1 - s.2.1) (s.2.2.2 - s.2.1) c ∧
    let p : Profile := { row (s.1 - 1) s.2.1 N T s.2.2.1 s.2.2.2 128 with dev := devs 17 c }
    ∃ (F : Frame p) (Y : F.Deployment), F.R.κ = s.1 - 2 * s.2.1 ∧ Feasible F Y ∧ ∀ C', ∃ write, ∀ (Cs : Finset p.Holder) (v : Choices p) d msg msg' i lead back,
      #Cs < T → #v.signers = T → i + 1 < v.stock → v.stock ≤ 16 → 11 ≤ v.digits → MetOnEngine Cs (Y.rules ∅ C') v d msg msg' i write lead back := by
  intro s hs N T
  obtain ⟨c, fit, ⟨rk, hT⟩, F, Y, k, f⟩ := rows_feasible s hs N T
  refine ⟨c, fit, F, Y, k, f, fun C' => ?_⟩
  obtain ⟨-, -, -, -, -, none', good, same, rd⟩ := f
  obtain ⟨write, hw⟩ := rd ∅ C'
  exact ⟨fun _ => write, fun Cs v d msg msg' i lead back few hS hi k2 dg => met_on_engine ((deploys _ _ _ _ _ _ good).1 ∅ C' Cs (empty_subset _) few) rk hT rfl hS hi k2 dg
    (fun _ => congrArg (Plan.at ∅ C') (same _ _)) (fun P r m hm => hw P r m hm) fun x b _ => none'.elim b⟩

omit Cs X v d msg msg' i in
/-- **The same with packed places,** for 25 helpers, a bound of 8, nine slots, counted circuits and 13 levels, at the least widths. The frame names over `2^48` bundles. -/
theorem row_signs_on_engine (N T : ℕ) : ∃ F : Frame (large N T 128), Counted F ∧ Sized F ∧ F.R.κ = 9 ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧
    ∃ Y : F.Deployment, Y.Ok (2 ^ 256) (bits 256) (1 / prime ^ 4) ∧ (∀ o x, o.Has x.item → ((Y.plan o).bundle x).isSome) ∧
    ∀ C', ∃ write, ∀ (v : Choices (large N T 128)) d, ∃ back, ∀ (Cs : Finset (large N T 128).Holder) lead msg msg' i, #Cs < T → #v.signers = T → i + 1 < v.stock →
      v.stock ≤ 16 → 11 ≤ v.digits → MetOnEngine Cs (Y.rules ∅ C') v d msg msg' i write lead back := by
  let F := base N T 128 13 5900
  have sz := sizes_le F rfl le_rfl counted_ok
  have room : Roomy F := ⟨sz.1.trans (show _ ≤ Fintype.card (Fin 5900) * Fintype.card (Fin 5900) by simp), by
    calc _ ≤ 34000000 * 3456 := Nat.mul_le_mul sz.1 sz.2.1
      _ < 8 ^ 13 := by norm_num⟩
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (nine N T 128 13 5900 n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := Witness.Plain.exists_pairs room'
  have z := sized (large N T 128) 8 counted (wideCover ∅).family 13 5900
  obtain ⟨pok, -, many, -, hT, seeds, rk⟩ := rows_ok (25, 8, 11, 17) (by decide) N T 128
  have f := frame_ok (large N T 128) 8 counted (wideCover ∅).family 13 5900 many seeds
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 8) (by decide)
  obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨s, hs⟩
  obtain ⟨read, rd⟩ := deployed_reads (nine N T 128 13 5900 n) (.refl ℕ)
  have g := counted.ok
  have ok : Deployment.Ok (F := nine N T 128 13 5900 n) ⟨fun o => Witness.Plain.plan e (bundles o), read⟩ (2 ^ 256) (bits 256) (1 / prime ^ 4) :=
    ⟨pok, rings_ok _ 8 (by decide : 2 * 8 + (8 + 1) ≤ 24 + 1), ⟨f.1, f.2, f.3, f.4, f.5⟩, (by decide : 1 ≤ 8), fun o _ => Witness.Plain.plan_ok many room' e _ o fun x b h =>
      ⟨spare N T 128 13 5900 n, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
      Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge⟩
  refine ⟨nine N T 128 13 5900 n, counted_ok, ⟨z.hash, z.fields, z.strings⟩, rfl, rfl, Fintype.card_fin _, _, ok,
    fun o x h => all_packed (F := F) (e := e') g.1.1 g.2.1.1 g.2.2.layered.1 g.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h), fun C' => ?_⟩
  obtain ⟨write, hw⟩ := rd (fun o => Witness.Plain.plan e (bundles o)) ∅ C'
  obtain ⟨e''⟩ := exists_pairs room' ∅ C'
  refine ⟨fun _ => write, fun v d => ?_⟩
  obtain ⟨back, hb⟩ := reads_back (F := F) (K := packer N T 128 13 5900) (e := e'') (o := ⟨v.order, fun _ => d⟩) (bits_packs N T 128 13 5900).choose_spec
    fun m => (tower.packs (small (large N T 128) 8) MoulinCores.Run.Witness.Nine.fifteen MoulinCores.Run.Witness.Nine.card_small m).choose_spec
  exact ⟨back, fun Cs lead msg msg' i few hS hi k2 dg => met_on_engine ((deploys _ _ _ _ _ _ ok).1 ∅ C' Cs (empty_subset _) few) rk hT rfl hS hi k2 dg
    (fun _ => rfl) (fun P r m hm => hw P r m hm) hb⟩

end OutsideTables.Run.Honest
