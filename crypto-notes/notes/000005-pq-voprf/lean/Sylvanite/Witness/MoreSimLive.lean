import Sylvanite.Witness.MoreSimWins
import Sylvanite.Witness.ClientLive
import Sylvanite.Witness.Live
/-!
The simulation witnesses in the random-oracle model: `ExactBroken` and `SimBroken`, obtained from `ExactLost` and
`SimLost`, and shown for weakened clients under `Facts`, `Small` and `Alive`.
-/
open ENNReal
namespace Sylvanite.Witness
open Suite Seeding Final Final.Scheme Bridge

/-- Some simulator names the function of the key, and one server with `Few` calls
tells the clients from the exact simulation by any such simulator with advantage at least `c`. -/
def ExactBroken (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ) (c : ℝ≥0∞) : Prop :=
  (∃ X : S.ClientSim, ∀ H, X.Names H) ∧ ∀ lim ≠ 0,
    ∃ A : Env (Final.rom Final.Bytes (RB Final.Bytes Block)) ℕ Bool, Few A ∧
      ∀ X : S.ClientSim, (∀ H, X.Names H) → c ≤ S.simAdv X true lim A

/-- For every simulator, one of two servers with `Few` calls has advantage at least `c`. -/
def SimBroken (S : Scheme Final.Bytes (RB Final.Bytes Block) ℕ) (c : ℝ≥0∞) : Prop :=
  ∃ A₀ A₁ : Env (Final.rom Final.Bytes (RB Final.Bytes Block)) ℕ Bool,
    Few A₀ ∧ Few A₁ ∧ ∀ (X : S.ClientSim) exact lim,
      c ≤ S.simAdv X exact lim A₀ ⊔ S.simAdv X exact lim A₁

theorem SimLost.broken {S done ε} (h : SimLost S done)
    (he : Pr ((Final.rom _ _).run (Model.hon done)) (· = false) ≤ ε) : SimBroken S ((1 - ε) / 2) := by
  obtain ⟨A₀, A₁, a, b, k⟩ := h _ _ Model.lifts_rom
  refine ⟨A₀, A₁, a, b, fun X x lim => ENNReal.div_le_of_le_mul ?_⟩
  rw [mul_two]
  exact (Live.true_ge he).trans ((k X x lim).trans (add_le_add le_sup_left le_sup_right))

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- The one-byte input `b` in every place. -/
def oneByte (b : Byte) : (C.suite N).Inputs := fun _ => ⟨[b], by simp⟩

theorem oneByte_len : SameLengths (T.W.inputs (oneByte 0)) (T.W.inputs (oneByte 1)) := by
  simp only [SameLengths, Codec.inputs, List.map_ofFn]; rfl

theorem oneByte_ne (i) : oneByte (C := C) (N := N) 0 i ≠ oneByte 1 i := fun e =>
  absurd (congrArg Subtype.val e) (show [(0 : Byte)] ≠ [1] by decide)

def noTag : (C.suite N).H.Tag := ⟨⟨[], by simp⟩, fun _ => rfl⟩

variable {T} (F : Facts T.W T.Good) (hs : Small T.W T.β) {e α δ ε : ℝ≥0∞}
  (A : Alive (C.seeding N) T.W e α δ)
include F hs A

theorem ExactLost.broken {fin c} (h : ExactLost T.W T.Good T.β fin c) (he : (4 : ℕ) * e ≤ ε) :
    ExactBroken (scheme T.W (changed T.W (C.suite N).checkKey fin id) T.Good T.β) (c * (1 - ε)) := by
  obtain ⟨d, i, hd, h⟩ := h
  refine ⟨exists_names T fin, fun lim hl => ?_⟩
  obtain ⟨B, b, k⟩ := h _ _ Model.lifts_rom lim noTag (oneByte 0) hl
  refine ⟨B, b, fun X hX => le_trans ?_ (k X hX)⟩
  gcongr
  exact Live.true_ge ((shift_fails F hs A noTag hd (oneByte 0) [oneByte 0] [oneByte 0]
    fun _ _ => le_self_add).trans he)

theorem simBroken_unbound (κ) (he : α + e + e ≤ ε) : SimBroken
    (scheme T.W (changed T.W (checkUnbound (S := C.suite N) κ) (C.suite N).finalize id) T.Good T.β) ((1 - ε) / 2) :=
  (simLost_unbound F hs noTag (oneByte_len T) ⟨0, C.hmain⟩ κ).broken
    ((unbound_fails F hs A noTag (oneByte_ne _) κ).trans he)

theorem simBroken_unchecked {mat i} (hf : Fixes (S := C.suite N) mat i) (he : e + e + e ≤ ε) : SimBroken
    (scheme T.W (changed T.W (checkNothing (S := C.suite N)) (C.suite N).finalize id) T.Good T.β)
    ((1 - ε) / 2) :=
  (simLost_unchecked F hs noTag (oneByte_len T) hf).broken
    ((unchecked_fails F hs A noTag (oneByte_ne _) mat).trans he)

theorem simBroken_replay (r) (he : e + (δ + e) + (δ + e) ≤ ε) : SimBroken
    (scheme T.W (changed T.W (C.suite N).checkKey (C.suite N).finalize fun _ => r) T.Good T.β)
    ((1 - ε) / 2) :=
  (simLost_replay F hs noTag (oneByte_len T) r).broken
    ((replay_fails F hs A noTag (fun h => oneByte_ne ⟨0, C.hmain⟩ (congrFun h _)) r).trans he)

end Sylvanite.Witness
