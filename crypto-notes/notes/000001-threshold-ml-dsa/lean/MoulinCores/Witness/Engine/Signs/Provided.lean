import MoulinCores.Witness.Engine.Signs.RowsTools
import MoulinCores.Witness.Engine.Provided.Rows

/-! # One provision for all corrupt sets meets the premises of the signing runs

As in `Signs/Rows`, the hashes of the set-up are constant, there are 31 runs and streams repeat across batches, so by reading the bounds are void on this provision. Its
strings send own lists back. No instance joins one provision with strings that leave own lists out, as the specification asks. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Finset Function Classical SeedEngine SeedEngine.Setting Run.Frame Bytewise Pulled
open SeedEngine.Setup.Setting (Hedging)
variable {p : Profile} {F : Frame p}

variable (F) in
/-- One deployment and one provision are ready for all corrupt sets, with keys after the message of both kinds. With no corrupt party they meet the premises of the
runs at the caps of the bounds, and a KEM exists whose bound `loss` is under 1. -/
def Serving (d : Chains) : Prop := ∃ (D : F.Deployment) (V : F.Provision), Ready D V (2 ^ 127) (2 ^ 113) ∧ (∃ L : V.Second, L.Ok (1 / 2 ^ 261)) ∧
  (∃ L : V.First, L.toLayer.Ok) ∧ ∀ C' : Sets p.Party p.f, (∃ (W : (V.supply ∅ C' ∅).setup.Wiring) (E : Hedging W), loss _ E < 1) ∧
    ∃ write wrap back a₀ τ run, ∀ c lead, Fits (V.supply ∅ C' ∅) (D.rules ∅ C') c write wrap lead back sizes ⟨2 ^ 67, 2 ^ 65⟩ d a₀ τ run

set_option exponentiation.threshold 400 in
theorem serving {d : Chains} (serve : d.Serve p ⟨2 ^ 67, 2 ^ 65⟩) (wide : Wide p) (most : 0 < F.most) (e : F.Str ≃ ℕ) (all : Provisioned F) : Serving F d := by
  obtain ⟨h, all⟩ := all
  have := h.plain.1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → F.Reply × List ((x : F.Spot) × (F.kind x.sort).V), Surjective g := exists_surjective_nat _
  let enc (y : F.Reply × List ((x : F.Spot) × (F.kind x.sort).V)) : F.Str := e.symm (surjInv hg y)
  have dec (y) : g (e (enc y)) = y := by simp only [enc, e.apply_symm_apply, surjInv_eq]
  obtain ⟨D, C₀, R, P, pieces, rd, spare, all⟩ := all fun _ _ s => some (g (e s)).1
  let I : Specified.Intake (F.setting ∅ C₀) := ⟨fun _ _ _ _ => [], fun _ _ _ _ s => s⟩
  let split (_ : F.Sketch) (_ : p.Party) (_ : ℕ) (s : F.Str) := (g (e s)).2
  let fill (_ : F.Sketch) (_ : p.Party) (_ : ℕ) (_ : F.Reply) (s : F.Str) := enc ((g (e s)).1, [])
  have any := ((all I split fill 31 (0, 0, 0) (fun _ _ => Classical.arbitrary _) (by norm_num)).1.each ∅ C₀ ∅ (empty_subset _)).sized.1.digest
  obtain ⟨F₀, apart⟩ := apart_supply h R I 31 (0, 0, 0) any
  obtain ⟨ready, late, even⟩ := all I split fill 31 (0, 0, 0) F₀ (by norm_num)
  let bare (o : F.Order) : F.Order := { o with salt := fun _ => Classical.arbitrary _ }
  have each (C C' O within) := Met.unsalted (ready.each C C' O within) rfl
  obtain ⟨short, few, same⟩ := ready.provision.enough
  refine ⟨⟨fun o => D.plan (bare o), D.read⟩, _, ⟨{ ready.deployment with plans := fun o ho => { ready.deployment.plans (bare o) ho with } },
    { ready.provision with enough := ⟨short, few, fun o => same (bare o)⟩ }, ready.price, ready.origins, each⟩,
    ⟨_, late (fun _ _ => Classical.arbitrary _) (fun _ => Classical.arbitrary _) fun _ => Classical.arbitrary _⟩,
    ⟨_, even (fun _ _ => Classical.arbitrary _) fun _ => Classical.arbitrary _⟩, fun C' => ?_⟩
  have ok := each ∅ C' ∅ (empty_subset _)
  obtain ⟨τ, hτ⟩ := ok.ready.1
  refine ⟨Met.loss ok, fun _ m => enc (.of m, []), fun P j r m => enc (.of (P.keep r m),
      ({y | P.round y = r ∧ P.target y = some j} : Finset F.Spot).toList.map fun y => ⟨y, m (.prog y)⟩), fun _ _ b => isEmptyElim b, ⟨0, most⟩, τ, id, fun c lead =>
    ⟨serve, ok.joined, ok.ok, ?_, ⟨rfl, Nat.one_le_two_pow, Nat.one_le_two_pow⟩, wide, fun _ _ _ => rfl, ⟨fun P r m => ?_, fun P j r m => ⟨fun _ _ => ?_, ?_, fun y => ?_⟩⟩,
      fun _ _ _ b => isEmptyElim b, apart, fun P' rid U plain => ?_, hτ, injective_id⟩⟩
  · have top : (F.top : ℝ) ≤ 16 := by exact_mod_cast h.levels.1
    calc _ ≤ (60 * 16 / (Common.q ^ 11 : ℕ) + 1 / 2 ^ 260 : ℝ) := by simp only [Bytewise.sizes]; gcongr
      _ < 1 := by norm_num [Common.q]
  · change Option.map _ (D.read _ _ _) = _
    rw [rd]
    dsimp only
    rw [dec]
    exact congrArg some (Provide.replyAt.right_inv m)
  · change enc ((g (e (enc _))).1, []) = _
    rw [dec]
  · change (List.map _ (g (e (enc _))).2).Nodup
    rw [dec, List.map_map]
    exact (List.map_id _).symm ▸ nodup_toList _
  · change y ∈ (g (e (enc _))).2 ↔ _
    simp only [dec, List.mem_map, mem_toList, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, z⟩; exact ⟨y.1, ⟨a, b⟩, by rw [← z]⟩
  · exact (Provide.valueAt (C := ∅) (C' := C') (.seed rid U)).surjective.comp ((valueOf (C := ∅) (C' := C₀) (.seed rid U)).surjective.comp
      (onto_supply h spare I 31 (0, 0, 0) F₀ P rid U plain))

end MoulinCores.Run.Signs
