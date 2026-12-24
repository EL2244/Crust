import Refine.Nunatak.Proof.Whole.Inv
import Refine.Nunatak.Proof.Game.Batch
import Refine.Nunatak.Proof.Dealer.Bits
/-! # The first state -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (RState RandState)
open Refine.Nunatak.Engine Refine.Nunatak.Wire Refine.Nunatak.Batch Refine.Nunatak.Code

variable (P : Parts) (W : Words64) {Y : Scene} (F : Y.Fair)
include P W F
theorem party_first (p : Party) : ∃ r, @party Y.C.sign Y.K p = ok r ∧ (r.isSome ↔ Alive Y.K) ∧ ∀ x ∈ r,
    Tracks Y.C.O Y.K p x noNotes ⟨[], [], [], []⟩ ∧ x.preparing = none ∧ x.seen.val = [] ∧ Reached Y.calling x := by
  letI := Y.C.sign
  have room := usize_room
  obtain ⟨s1, e₁, x₁, y₁⟩ := partsOf_ok Y.K p (n := 5 * 256) (by norm_num) (·.1)
  obtain ⟨s2, e₂, x₂, y₂⟩ := partsOf_ok Y.K p (n := 6 * 256) (by norm_num) (·.2)
  obtain ⟨pk, e₃, x₃⟩ := WP.spec_imp_exists (vec_spec (PK.of Y.K.a (image Y.K.a.2 Y.K.s)).encode (by rw [PK.length_encode]; omega))
  obtain ⟨t0, e₄, x₄, -⟩ := words_residues (n := 6 * 256) (by norm_num) (modq (low (image Y.K.a.2 Y.K.s))) False
  rw [if_neg id] at e₄
  have num : (⟨BitVec.ofNat _ p⟩ : Usize).val = p := by
    show (BitVec.ofNat _ p).toNat = p
    have := p.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    show p.val < 2 ^ System.Platform.numBits
    rw [show System.Platform.numBits = 64 from W]; omega
  let pair : Std.Array (Std.Array U8 32#usize) 3#usize :=
    .make 3#usize (.ofFn fun J : Party => arr 32#usize (fix _ (if J = p then [] else Y.K.pair J)))
  have keys (J : Party) (d : J ≠ p) : bytes (pair.val[J.val]!).val = Y.K.pair J := by
    have e : pair.val[J.val]! = arr 32#usize (fix _ (if J = p then [] else Y.K.pair J)) := by fin_cases J <;> rfl
    rw [e, bytes_arr, if_neg d]; exact ofFn_fix _ _ (by rw [F.1]; exact b32Bytes_length _)
  have own (J : Party) (d : J ≠ p) := And.intro (And.intro (x₁ J d) (x₂ J d)) (keys J d)
  obtain ⟨r, run, a, b⟩ := WP.spec_imp_exists ((P.parties W Y.C.O Y.K p Y.C.signs).1.new _ pair s1 s2 pk t0 noNotes _ num
    own x₃ (x₄ id) F.2 rfl rfl rfl)
  refine ⟨r, by simp only [party, e₁, e₂, e₃, e₄, bind_tc_ok]; exact run,
    a.trans (and_iff_left (by rw [y₁, y₂]; simp)), fun x hx => ?_⟩
  obtain rfl : r = some x := hx
  exact ⟨(b x rfl).1, (b x rfl).2.2.1, (b x rfl).2.2.2, .new ⟨Y.K, p, num, own, x₃, x₄ id, F.2⟩ run⟩
theorem joint_start : Joint Y 0 Y.first noBooks firstU := by
  have made := party_first P W F
  have at' (p) : ∃ r, Y.first.party p = r ∧ (r.isSome ↔ Alive Y.K) ∧ ∀ x ∈ r, Tracks Y.C.O Y.K p x noNotes ⟨[], [], [], []⟩ ∧
      x.preparing = none ∧ x.seen.val = [] ∧ Reached Y.calling x := by
    obtain ⟨r, run, a⟩ := made p
    exact ⟨r, by simp only [Scene.first, run, value_ok, Option.join_some], a⟩
  have z {α : Type} {Q : α → Prop} : ∀ a ∈ ([] : List α), Q a := fun _ h => absurd h List.not_mem_nil
  have L : Listed Y.first.names Y.first.link ⟨[], [], [], []⟩ :=
    ⟨by simp [Scene.first], by simp [Scene.first], by simp [Scene.first], by simp [Scene.first], by simp [State.find], by simp,
      by simp [Scene.first]⟩
  have G : Ground Y firstU.1.1 Y.first.names Y.first.link ⟨[], [], [], []⟩ := by
    constructor <;> first | exact L | exact z | exact rfl | exact fun _ _ => (if_neg List.not_mem_nil).symm
  have R : Runs Y firstU.1.1 := by
    constructor <;> first | exact z | exact .nil | exact ⟨z, z, z⟩ | exact ⟨z, z⟩
  refine ⟨⟨decide_eq_false fun ⟨p, e⟩ => ?_, fun p _ => ⟨⟨rfl, rfl⟩, rfl, G, ⟨.nil, .nil⟩, by simp [firstU, RandState.init, State.find],
      by simp [Approved, Scene.first, noBooks, noNotes], ?_, by simp [noBooks, noNotes], by simp [firstU, RandState.init]⟩,
      fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨by simp [noBooks, noNotes], by simp [noBooks, noNotes], by simp [noBooks, noNotes],
        by simp [Logged, firstU, RandState.init]⟩, by simp [firstU, RandState.init, State.find], by simp [noBooks, noNotes]⟩,
    ⟨R, rfl⟩, fun p _ => ?_, nofun, ⟨le_rfl, fun _ => le_rfl⟩, fun p x hx => ?_⟩
  · obtain ⟨r, run, -⟩ := made p
    simp only [run, value_ok] at e; cases e
  · obtain ⟨r, e, a, b⟩ := at' p
    rw [e]
    cases r with
    | none => exact ⟨fun y => by simpa using a.2 y, rfl, by simp [firstU, RandState.init]⟩
    | some x => exact ⟨a.1 rfl, (b x rfl).1⟩
  · obtain ⟨r, e, -, b⟩ := at' p
    rw [e]
    cases r with
    | none => rfl
    | some x => exact ⟨by rw [(b x rfl).2.1]; trivial, by rw [(b x rfl).2.2.1]; rfl, nofun, nofun, nofun⟩
  · obtain ⟨r, e, -, b⟩ := at' p
    exact (b x (e ▸ hx)).2.2.2

end Refine.Nunatak.Whole
