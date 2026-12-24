import MoulinTables.Witness.Two.Engine.Row

/-! # Deployments in bounds exist in two rounds

On the rows 17 of 25 beside 8 and 7 of 10 beside 3, on one slot with no bundle, and on nine or four slots with packed places. -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting _root_.MoulinTables.Two.Run.Frame
open SeedEngine.Witness (wideCover wide_ok)
open MoulinCores (bits)
open MoulinCores.Run.Witness.Nine (card_small fifteen)
open MoulinTables.Two.Witness (large middle rows_ok)
variable {p : Profile} {κ : ℕ} (h : Site p κ) (Φ : Finset (Finset p.Party)) (g : Gates p.row)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance {F : Frame p} : Finite F.Reply := Finite.of_equiv _ (proxy_equiv% F.Reply)

/-- The plan with no bundle is in bounds on a frame with enough room. -/
theorem plain_ok {t a : ℕ} (room : Roomy (resize (frame h Φ g) t a)) (e read) :
    Deployment.Ok (F := resize (frame h Φ g) t a) ⟨fun _ => plan e (bare _), read⟩ (2 ^ 256) (bits 256) :=
  ⟨h.ok, rings_ok h, frame_ok h Φ g t a, h.one, fun o _ => plan_ok h.many room e _ o nofun, (sized h Φ g t a).large⟩
/-- So is the plan with bundles, if the preparers are enough for the slots. -/
theorem bundled_ok {t a n : ℕ} (room : Roomy (resize (frame h Φ g) t a)) (spare : (frame h Φ g).Spare) (e read) :
    Deployment.Ok (F := packed h Φ g t a n) ⟨fun o => plan e (bundles o), read⟩ (2 ^ 256) (bits 256) :=
  ⟨h.ok, rings_ok h, packed_ok h Φ g t a n, h.one, fun o _ => plan_ok (F := packed h Φ g t a n) h.many ⟨room.pairs, room.levels⟩ e _ o (bundles_ok spare),
    (packed_sized h Φ g t a n).large⟩

/-- The frame has these circuits. -/
def Gates.On {p : Profile} (g : Gates p.row) (F : Frame p) : Prop := F.wide = g.wide ∧ F.narrow = g.narrow ∧ F.kit = g.kit
/-- The field for residues modulo `P` does not fold, and the two other rings do. -/
def Folding {p : Profile} {F : Frame p} (L : F.Plan) : Prop := ∀ c, L.blocks c = [] ↔ c = some true
theorem folding {F : Frame p} (room : Roomy F) (e u) : Folding (plan (F := F) e u) := fun c => by
  have tall : F.top ≠ 0 := fun z => by
    have := room.levels; have : 1 ≤ rows F := by unfold rows; omega
    have : 1 ≤ products F := by unfold products; omega
    rw [z] at *; nlinarith
  simp only [plan]; split_ifs with z <;> simp [z, tall]

include h in
/-- A deployment with no bundle, for each way to read replies. -/
theorem deployed_plain : ∃ F : Frame p, g.On F ∧ Sized F (κ + 1) ∧ IsEmpty F.Bundle ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o, Folding (plan o) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frame h ∅ g) t a) := ⟨_, _, roomy_resize _⟩
  obtain ⟨e⟩ := exists_pairs room
  exact ⟨_, ⟨rfl, rfl, rfl⟩, sized h ∅ g t a, inferInstanceAs (IsEmpty Empty), fun read => ⟨_, plain_ok h ∅ g room e read, fun _ => folding room _ _⟩⟩
/-- Each place in use is packed but for the residues modulo `P`, and its value reads back from the element of its slot. -/
def Packs {p : Profile} {F : Frame p} (L : F.Plan) (o : F.Order) : Prop := (∀ x, (L.bundle x).isSome ↔ o.Has x.index ∧ x.ring ≠ some true) ∧
  ∀ C C', let P := o.program (L.at C C')
    ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V, ∀ x b, P.bundle x = some b →
      ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x
/-- A deployment with packed places, if the preparers are enough for the slots under the keys for covers `Φ`. -/
theorem deployed_packed (spare : (frame h Φ g).Spare) : ∃ F : Frame p, g.On F ∧ Sized F (κ + 1) ∧ F.family = Φ ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o, Folding (plan o) ∧ Packs (plan o) o := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frame h Φ g) t a) := ⟨_, _, roomy_resize _⟩
  let F := resize (frame h Φ g) t a
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (packed h Φ g t a n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := exists_pairs room'
  exact ⟨packed h Φ g t a n, ⟨rfl, rfl, rfl⟩, packed_sized h Φ g t a n, rfl, fun read => ⟨_, bundled_ok h Φ g room spare e read, fun o => ⟨folding room' _ _,
    all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega),
    reads_back (bits_packs h Φ g t a).choose_spec (fun m => (tower.packs (small h) fifteen card_small m).choose_spec) e⟩⟩⟩

/-! ## Spare parties -/
/-- With a key for each set of `κ + 2` holders, `2f + κ + 1` preparers are enough for `κ + 1 ≤ f + 1` slots. -/
theorem spare_all (a : 2 * p.f + (κ + 1) ≤ p.N) (b : κ ≤ p.f) : (frame h (powersetCard (κ + 2) univ) g).Spare := by
  have c : Fintype.card (frame h (powersetCard (κ + 2) univ) g).R.Slot = κ + 1 := Fintype.card_fin _
  have m : #p.preparers = p.N := by rw [h.all, card_univ, Fintype.card_fin]
  simp only [Frame.Spare, c, m]
  refine ⟨a, by omega, fun B hB => (mem_powersetCard.1 hB).2, fun A _ hA => ?_⟩
  obtain ⟨O, o₁, o₂⟩ := exists_subset_card_eq (s := A) (n := κ + 1) (by omega)
  exact ⟨O, o₁, o₂, fun j _ hj => mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem hj, o₂]⟩⟩
theorem site_large (σ) (ok : Profile.Ok { large with dev := σ }) {κ : ℕ} (hκ : κ ≤ 8) : Site { large with dev := σ } κ :=
  ⟨ok, rfl, (by decide : 1 ≤ 8), (by decide : 2 * 8 + 1 ≤ 17), ⟨(by decide : 17 ≤ 25), (by decide : 25 ≤ 30), hκ⟩, (by norm_num : Nat.Prime 101),
    rows_ok.2.2.1.trans (by decide +kernel : 1081575 = Nat.choose 25 8)⟩
theorem site_middle (σ) (ok : Profile.Ok { middle with dev := σ }) {κ : ℕ} (hκ : κ ≤ 8) : Site { middle with dev := σ } κ :=
  ⟨ok, rfl, (by decide : 1 ≤ 3), (by decide : 2 * 3 + 1 ≤ 7), ⟨(by decide : 7 ≤ 10), (by decide : 10 ≤ 30), hκ⟩, (by norm_num : Nat.Prime 151),
    rows_ok.2.2.2.trans (by decide : 120 = Nat.choose 10 3)⟩
/-- The 25 preparers are enough for nine slots, with a key for each anchor and one more preparer. -/
theorem spare_large {σ} (h : Site { large with dev := σ } 8) (g) : (frame h (wideCover ∅).family g).Spare := by
  have same {d d' : DecidableEq (Fin 25)} {j O} {S : Finset (Finset (Fin 25))} (z : @insert _ _ (@instInsert _ d) j O ∈ S) :
      @insert _ _ (@instInsert _ d') j O ∈ S := Subsingleton.elim d d' ▸ z
  have anchor (A : Finset (Fin 25)) (hA : 25 ≤ #A + 8) : ∃ O ⊆ A, #O = 9 ∧ ∀ j ∉ O, insert j O ∈ (wideCover ∅).family := by
    have := card_add_card_compl A
    rw [Fintype.card_fin] at this
    obtain ⟨O, o₁, o₂, o₃⟩ := (wide_ok Aᶜ (by omega)).2.2.2.2.2
    exact ⟨O, fun j hj => by_contra fun z => disjoint_left.1 o₂ hj (mem_compl.2 z), o₁, fun j hj => same (o₃ j hj)⟩
  refine ⟨(by decide : 2 * 8 + Fintype.card (Fin 9) ≤ #(univ : Finset (Fin 25))), (by decide : Fintype.card (Fin 9) ≤ 8 + 1),
    (wide_ok ∅ (by simp)).2.2.2.2.1, fun A _ hA => ?_⟩
  obtain ⟨O, o₁, o₂, o₃⟩ := anchor A hA
  exact ⟨O, o₁, o₂, fun j _ hj => same (o₃ j hj)⟩

/-- **One deployment serves all corrupt sets** on one slot, on both rows and for each way to read replies. -/
theorem deployed_one : ∀ p ∈ [large, middle], ∀ g : Gates p.row, ∃ F : Frame p, g.On F ∧ Sized F 1 ∧ IsEmpty F.Bundle ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o, Folding (plan o) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨deployed_plain (site_large _ rows_ok.1 (Nat.zero_le _)), deployed_plain (site_middle _ rows_ok.2.1 (Nat.zero_le _))⟩
/-- **The same on nine slots among 25 holders and on four among 10,** where the plan packs each place in use but the residues modulo `P`. -/
theorem deployed_slots : ∀ x ∈ [(large, 9), (middle, 4)], ∀ g : Gates x.1.row, ∃ F : Frame x.1, g.On F ∧ Sized F x.2 ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o, Folding (plan o) ∧ Packs (plan o) o := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have h := site_large _ rows_ok.1 le_rfl
    exact (deployed_packed h _ g (spare_large h g)).imp fun _ z => ⟨z.1, z.2.1, z.2.2.2⟩
  · have h := site_middle _ rows_ok.2.1 (by norm_num : 3 ≤ 8)
    exact (deployed_packed h _ g (spare_all h g (by decide : 2 * 3 + (3 + 1) ≤ 10) le_rfl)).imp fun _ z => ⟨z.1, z.2.1, z.2.2.2⟩

/-- Numbers can name all replies, so each message that is zero at the places of the link has a string that a deployment reads as it. -/
theorem deployed_reads {p : Profile} (F : Frame p) (e : F.Str ≃ ℕ) : ∃ read, ∀ plan C C', ∃ write : (F.setting C C').Msg → F.Str,
    ∀ P r m, (∀ b, m (.coin b) = 0) → (Deployment.rules (F := F) C C' ⟨plan, read⟩).read P r (write m) = some m := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Option F.Reply, Surjective g := exists_surjective_nat _
  refine ⟨fun _ _ _ _ s => g (e s), fun plan C C' => ?_⟩
  let y (m : (F.setting C C').Msg) : F.Reply := ⟨fun x => m (.prog x), fun | none, i, n => m (.level .two i n) | some c, i, n => m (.level (.more c) i n),
    fun | none, s => m (.opened .two s) | some c, s => m (.opened (.more c) s), fun b => m (.bundle b)⟩
  refine ⟨fun m => e.symm (surjInv hg (some (y m))), fun P r m z => ?_⟩
  change Option.map _ (g (e (e.symm _))) = _
  rw [e.apply_symm_apply, surjInv_eq hg, Option.map_some]
  refine congrArg some (funext fun x => ?_)
  rcases x with _ | ⟨_, t, _⟩ | b | ⟨_, t⟩ | ⟨_, t, _⟩ | ⟨_, i⟩ | ⟨_ | c | _, _, _⟩ | ⟨_ | c | _, _⟩ | b
  exacts [rfl, t.1.elim, (z b).symm, t.1.elim, t.1.elim, absurd (i.2.trans_eq (by decide : parts 0 = 0)) (Nat.not_lt_zero _), rfl, c.elim, rfl, rfl, c.elim, rfl, rfl]

end MoulinTables.Two.Run.Witness
