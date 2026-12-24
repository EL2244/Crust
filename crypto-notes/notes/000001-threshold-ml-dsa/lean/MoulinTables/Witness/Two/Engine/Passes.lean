import MoulinTables.Witness.Two.Engine.Honest.Join
import MoulinTables.Witness.Two.Engine.Sizes
import MoulinTables.Witness.Two.Engine.Chained

/-! # One deployment in two rounds meets the premises, passes full batches and signs -/
noncomputable section
namespace MoulinTables.Two.Run.Passes
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Run.Frame MoulinTables.Two.Run.Witness Honest
open MoulinCores (bits commitment)
open MoulinCores.Run.Witness.Nine (card_small fifteen)
open MoulinTables.Two.Witness (large middle rows_ok)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

theorem residues_field (K : Type) [Field K] [Fintype K] : residues K = Fintype.card K := by
  rw [residues, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (RingEquiv.ofBijective (IsLocalRing.residue K) ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩).toEquiv.symm
/-- With the sizes stated, at most 13 levels and no level modulo `P`, the chance of a node is at most `390/2^256`. -/
theorem node_small {κ} (z : Sized F κ) (top : F.top = 13) (D : F.Deployment) {k ε} (ok : D.Ok k ε) (o : F.Order) (fits : o.Fits) (fold : (D.plan o).blocks (some true) = []) :
    (o.program ((D.rules C C').layout o)).nodeChance ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) := by
  have b := (ok.plans o fits).blocks
  have s : ∀ f : (F.setting C C').Rg → ℝ≥0∞, ∑ c, f c = f .two + (f (.more false) + f (.more true)) := fun f => by
    rw [← sum_subset (subset_univ {.two, .more false, .more true}) (by rintro (_ | m | _ | _) _ h <;> first | exact m.elim | simp at h),
      sum_insert (by simp), sum_pair (a := Ring3.more false) (b := Ring3.more true) (fun h => by cases h)]
  have r₁ : residues ((F.setting C C').ring .two).Λ = 2 ^ 256 := (residues_field F.R.K).trans z.fields.1
  have r₂ : residues ((F.setting C C').ring (.more false)).Λ = 2 ^ 256 := z.fields.2.1
  have l₁ : (((o.program ((D.rules C C').layout o)).blocks .two).length : ℝ≥0∞) ≤ 13 := by exact_mod_cast (b none).1.trans top.le
  have l₂ : (((o.program ((D.rules C C').layout o)).blocks (.more false)).length : ℝ≥0∞) ≤ 13 := by exact_mod_cast (b (some false)).1.trans top.le
  have l₃ : (o.program ((D.rules C C').layout o)).blocks (.more true) = [] := fold
  rw [Program.nodeChance, s, r₁, r₂, l₃, List.length_nil, Nat.cast_zero, zero_mul, add_zero, show (26 : ℝ≥0∞) = 13 + 13 by norm_num, add_mul]
  gcongr

/-- The field for residues modulo `P` does not fold. The two other rings fold just if `fold` holds. -/
def Folds (fold : Prop) (L : F.Plan) : Prop := ∀ c, L.blocks c = [] ↔ c = some true ∨ ¬ fold
variable (p) in
/-- On `κ` slots some frame has counted circuits, the sizes of `Sized`, room for 13 levels and 5,900 weights a side, and one deployment on it meets its premises, packs its
places if there is more than one slot, and reads what was written. For each pair of sets a first batch of 128 attempts and 128 coins passes in the engine's own game, where
corrupt parties follow the code, but for `390/2^256`, and always if no ring folds. With no corrupt party, for each set of `T` signers, each message and all terms, the
written run on one attempt in the first slot can sign on the functionality and on messages, and under each name some end on the functionality meets all tests and some end
shows a refusal. -/
def Works (κ : ℕ) (fold : Prop := True) : Prop := ∃ F : Frame p, Capped F ∧ Sized F κ ∧ F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧
  ∃ D : F.Deployment, D.Ok (2 ^ 256) (bits 256) ∧ (∀ o, Folds fold (D.plan o) ∧ (1 < κ → Packs (D.plan o) o)) ∧
    (∀ C C', C ⊆ C'.1 → ∃ write, (∀ P r y, (∀ b, y (.coin b) = 0) → (D.rules C C').read P r (write r y) = some y) ∧ ∀ d, ∃ back, ∀ s ring gram known lead,
      let X := D.rules C C'; let u := Honest.plan X ⟨128, 128, fun _ => d⟩ s ring gram known write lead back
      mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤
        if fold then 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) else 0) ∧
    ∀ C', let X := D.rules ∅ C'; ∃ write, ∀ d, ∃ back, ∀ S : Finset p.Party, #S = p.T → ∀ msg (terms : List (Vec 6 Fq)), terms.length + 1 = p.T₂ →
      0 < (func X.profile matching).Pr (signingOn 1 (F.runPorts ∅ C') (Outcome'.sig <$> whole X terms 1 12 S d msg) msg) ∧
      (∀ lead, 0 < (real X.profile).Pr (signingOn 1 (F.mailPorts ∅ C') (Outcome'.sig <$> wholeMail X write lead back terms 1 12 S d msg) msg)) ∧
      ∃ (key : Key) (a : F.Index), Honest.Fit X (2 ^ 256) 1 (bits 256) S key a ∧ ∀ rid H, Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) → ∀ pass : Bool,
        ∃ g hash υ t, ∃ e ∈ (lawWith (step X 1 H g key υ hash) (whole X terms 1 12 S d msg) ({}, start t)).support, (∃ o, e.1 = some (F.name rid a, o)) ∧
          Ends (C' := C') g key υ t a S msg e.1 e.2.1 fun ok V l sums o => ok ∧
            if pass then (∃ x ∈ o, Met H key V l (digitError 12 p.T₂) sums x) ∧ msg ∈ e.2.1.desk.book.signed else Refused H key V l

/-- The claims on honest runs that a deployment inherits. -/
structure Runs' : Prop where (passes : PassesOnEngine) (runs : SignsOnRuns) (mail : SignsOnEngine) (tests : TestsMet)
theorem works_of (w : Runs') {κ} {fold : Prop} (F : Frame p) (c : Capped F) (z : Sized F κ) (top : F.top = 13) (a : Fintype.card F.A = 5900) (b : Fintype.card F.B = 5900)
    (all : p.preparers = univ) (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25) (sl : F.slot 0 = default) (plan : F.Order → F.Plan)
    (ok : ∀ read, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256)) (pk : ∀ o, Folds fold (plan o) ∧ (1 < κ → Packs (plan o) o))
    (salts : ∀ (o : F.Order) ν, plan { o with salt := ν } = plan o)
    (bk : ∀ C C' (o : F.Order), let P := o.program ((plan o).at C C'); ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V,
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x) : Works p κ fold := by
  obtain ⟨e⟩ := z.strings
  obtain ⟨read, rd⟩ := deployed_reads F e
  have J (C C') (h : C ⊆ C'.1) := (deploys _ _ _ _ _ (ok read)).1 C C' h
  have lay (C C') (o : F.Order) (ν) : (Deployment.rules (F := F) C C' ⟨plan, read⟩).layout { o with salt := ν } =
      (Deployment.rules (F := F) C C' ⟨plan, read⟩).layout o := congrArg (Plan.at C C') (salts o ν)
  have most : 0 < F.most := z.most ▸ by norm_num
  refine ⟨F, c, z, top, a, b, ⟨plan, read⟩, ok read, pk, fun C C' h => ?_, fun C' => ?_⟩
  · obtain ⟨write, hw⟩ := rd plan C C'
    refine ⟨fun _ => write, hw, fun d => ?_⟩
    obtain ⟨back, hb⟩ := bk C C' ⟨128, 128, fun _ => d⟩
    have fits : Order.Fits (F := F) ⟨128, 128, fun _ => d⟩ := ⟨z.most.ge, z.most.ge⟩
    refine ⟨back, fun s ring gram known lead => (w.passes _ _ C C' _ _ _ _ s ring gram known _ lead back (J C C' h) fits (lay C C' _) hw hb).trans ?_⟩
    split_ifs with f
    · exact node_small z top _ (ok read) _ fits (((pk _).1 _).2 (.inl rfl))
    · refine (sum_eq_zero fun c _ => ?_).le
      have : ((Order.program (F := F) ⟨128, 128, fun _ => d⟩ ((plan ⟨128, 128, fun _ => d⟩).at C C')).blocks c) = [] := by
        rcases c with _ | m | c
        exacts [((pk _).1 _).2 (.inr f), rfl, ((pk _).1 _).2 (.inr f)]
      exact mul_eq_zero_of_left (Nat.cast_eq_zero.2 (List.length_eq_zero_iff.2 this)) _
  · obtain ⟨write, hw⟩ := rd plan ∅ C'
    refine ⟨fun _ => write, fun d => ?_⟩
    obtain ⟨back, hb⟩ := bk ∅ C' (order fun _ => d)
    refine ⟨back, fun S hS msg terms len => ?_⟩
    have sub : S ⊆ p.preparers := all ▸ subset_univ _
    obtain ⟨key, -, h1, h2, ht⟩ := exists_key
    have fit : Honest.Fit _ _ 1 _ S key ⟨0, most⟩ := ⟨J ∅ C' (empty_subset _), rfl, sl, ⟨sub, hS⟩, le_rfl, h1, ht⟩
    exact ⟨w.runs _ _ C' _ _ 1 12 _ S d msg terms fit.1 most sl sub hS le_rfl rk (by norm_num) hT len,
      fun lead => w.mail _ _ C' _ _ 1 12 _ S d msg terms _ lead back fit.1 (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 4 ≤ 256 by norm_num)))
        most sl sub hS le_rfl rk (by norm_num) hT len (lay ∅ C' (order fun _ => d)) hw hb,
      key, _, fit, fun rid H hc pass => w.tests _ _ C' _ _ 1 12 _ S d msg key _ terms rid H fit len h2 rk (by norm_num) hT hc pass⟩
theorem folds {L : F.Plan} (h : Folding L) : Folds True L := fun c => (h c).trans (by simp)
theorem works_plain (w : Runs') (h : Site p 0) (r : p.row ≠ .three) (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25) : Works p 1 := by
  have room := Sizes.roomy h ∅ r le_rfl
  obtain ⟨e⟩ := exists_pairs room
  exact works_of w _ (capped (h := r) ⟨rfl, rfl, rfl⟩) (sized h ∅ _ 13 5900) rfl (Fintype.card_fin _) (Fintype.card_fin _) h.all rk hT rfl _
    (plain_ok h ∅ _ room e) (fun _ => ⟨folds (folding room _ _), fun x => absurd x (lt_irrefl _)⟩) (fun _ _ => rfl) fun _ _ _ => ⟨fun _ b => Empty.elim b, fun _ b => Empty.elim b⟩
theorem works_packed (w : Runs') {κ} (h : Site p κ) (r : p.row ≠ .three) (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25) {Φ}
    (spare : (frame h Φ (counted r)).Spare) : Works p (κ + 1) := by
  let g := counted r
  have room := Sizes.roomy h Φ r le_rfl
  let F := resize (frame h Φ g) 13 5900
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (packed h Φ g 13 5900 n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := exists_pairs room'
  have bk (o) := reads_back (o := o) (bits_packs h Φ g 13 5900).choose_spec (fun m => (tower.packs (small h) fifteen card_small m).choose_spec) e
  exact works_of w (packed h Φ g 13 5900 n) (capped (h := r) ⟨rfl, rfl, rfl⟩) (packed_sized h Φ g 13 5900 n) rfl (Fintype.card_fin _) (Fintype.card_fin _)
    h.all rk hT rfl _ (bundled_ok h Φ g room spare e) (fun o => ⟨folds (folding room' _ _), fun _ =>
      ⟨all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega), bk o⟩⟩) (fun _ _ => rfl) fun C C' o => bk o C C'
/-- The plan with no level. -/
def flat (L : F.Plan) : F.Plan := { L with blocks := fun _ => [] }
/-- It is in bounds if `3f + 1` holders prepare. -/
theorem flat_ok {L : F.Plan} {o} (ok : L.Ok o) (many : 3 * p.f + 1 ≤ #p.preparers) : (flat L).Ok o :=
  ⟨ok.panels, ok.rows, fun _ => ⟨Nat.zero_le _, nofun⟩, fun _ _ => (if_neg fun h => h rfl).mpr (.inr many), ok.groups, ok.bundles, ok.fair⟩
theorem works_flat (w : Runs') {κ} (h : Site p κ) (r : p.row ≠ .three) (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25) {Φ}
    (spare : (frame h Φ (counted r)).Spare) (many : 3 * p.f + 1 ≤ #p.preparers) : Works p (κ + 1) False := by
  let g := counted r
  have room := Sizes.roomy h Φ r le_rfl
  let F := resize (frame h Φ g) 13 5900
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (packed h Φ g 13 5900 n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := exists_pairs room'
  have bk (o) := reads_back (o := o) (bits_packs h Φ g 13 5900).choose_spec (fun m => (tower.packs (small h) fifteen card_small m).choose_spec) e
  exact works_of w (packed h Φ g 13 5900 n) (capped (h := r) ⟨rfl, rfl, rfl⟩) (packed_sized h Φ g 13 5900 n) rfl (Fintype.card_fin _) (Fintype.card_fin _)
    h.all rk hT rfl (fun o => flat (plan e (bundles o))) (fun read => have z := bundled_ok h Φ g room spare e read
      ⟨z.profile, z.rings, z.frame, z.one, fun o f => flat_ok (z.plans o f) many, z.fields⟩) (fun o => ⟨fun _ => iff_of_true rfl (.inr id), fun _ =>
      ⟨all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega), bk o⟩⟩) (fun _ _ => rfl) fun C C' o => bk o C C'
/-- Both rows, at any widths in bounds. -/
theorem rows_of (w : Runs') : (∀ σ, Profile.Ok { large with dev := σ } → ∀ κ ∈ [1, 9], Works { large with dev := σ } κ) ∧
    ∀ σ, Profile.Ok { middle with dev := σ } → ∀ κ ∈ [1, 4], Works { middle with dev := σ } κ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun σ ok => ⟨works_plain w (site_large σ ok (Nat.zero_le _)) nofun rfl (show 17 ≤ 25 by decide), ?_⟩,
    fun σ ok => ⟨works_plain w (site_middle σ ok (Nat.zero_le _)) nofun rfl (show 7 ≤ 25 by decide), ?_⟩⟩
  · have h := site_large σ ok le_rfl
    exact works_packed w h nofun rfl (show 17 ≤ 25 by decide) (spare_large h _)
  · have h := site_middle σ ok (by norm_num : 3 ≤ 8)
    exact works_packed w h nofun rfl (show 7 ≤ 25 by decide) (spare_all h _ (by decide : 2 * 3 + (3 + 1) ≤ 10) le_rfl)

end MoulinTables.Two.Run.Passes
