import MoulinMajority.Algorithms.Main
import MoulinMajority.WithoutKeyFile.Main
import MoulinMajority.WithoutKeyFile.Algorithms.Proof.More
import MoulinMajority.WithoutKeyFile.Algorithms.Proof.CapTop
/-! # The theorems -/
namespace MoulinMajority.WithoutKeyFile.Algorithms
open Common Moulin.Proof MoulinMajority.UniformRelay
open MoulinMajority.Algorithms (GrowsWithin of_shape unmarked key_kind)
local instance : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
theorem aims : Aims := let ⟨a, b, c, d, e⟩ := WithoutKeyFile.approvals
  ⟨a, b, c, cast (congrArg (Approvals.Bounded _) (funext₃ fun _ _ _ => congrArg pure (decide_eq_decide.2 .rfl))) d,
    cast (congrArg (Approvals.Bounded _) (funext₃ fun _ _ _ => congrArg pure (decide_eq_decide.2 .rfl))) e, fun _ _ _ _ x => by rcases x with _ | _ <;> trivial⟩
theorem with_approvals : WithApprovals := fun G k α aim hk =>
  let ⟨sm, h, _⟩ := UniformRelay.Approved.claims; let ⟨a, b, c⟩ := h G k α aim hk; have s := Hop.small_of_kinds _ (sm G).1 (sm G).2.1
  ⟨fun κ => ⟨of_shape s unmarked (a κ).1, of_shape s (Hop.small_const Out) (a κ).2⟩,
    fun last l => ⟨fun n h => of_shape s unmarked ((b last l).1 n h), of_shape s unmarked (b last l).2⟩, c⟩
theorem with_coordinator : WithCoordinator := fun G k n hk =>
  let ⟨sm, _, h⟩ := UniformRelay.Approved.claims; let ⟨a, b⟩ := h G k n hk; have s := Hop.small_of_kinds _ (sm G).1 (sm G).2.2
  ⟨fun κ => ⟨of_shape s unmarked (a κ).1, of_shape s (Hop.small_const Out) (a κ).2⟩, fun level =>
    let ⟨e, ⟨ans, c, c1, r, t⟩, u⟩ := b level
    ⟨e, ans, c1 ▸ Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c _ 4 r t u s unmarked (.inl (by omega))⟩⟩
theorem one_kem_key : OneKemKey := fun G k m h hk => by
  have sm := UniformRelay.Approved.claims.1 G
  intro level n
  obtain ⟨ans, c, c1, r, t⟩ := one_key_counted hk m h level n
  have u := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c _ 4 r t
    (kinds_comp none_kind (kinds_comp none_kind (key_kind m h (kinds_comp none_kind (kinds_comp none_kind UniformRelay.Approved.ora_kind)))))
    (Hop.small_of_kinds _ sm.1 sm.2.2) unmarked (.inl (by omega))
  rw [c1, ← one_key_run] at u
  exact ⟨ans, u⟩
theorem light_in_front : LightWithApprovals ∧ LightWithCoordinator := by
  refine ⟨fun G k α aim hk => ?_, fun G k n hk => ?_⟩ <;> intro C κ <;>
    obtain ⟨-, b, c⟩ := (LightSimulator.claims G hk.1).2.2 κ <;> have sm := UniformRelay.Approved.claims.1 G
  · have b := of_shape (Hop.small_of_kinds _ sm.1 sm.2.1) unmarked (served_gated hk b aim)
    have c := of_shape (Hop.small_of_kinds _ sm.1 sm.2.1) (Hop.small_const Out) (served_gated hk c aim)
    exact ⟨b, c⟩
  · have b := of_shape (Hop.small_of_kinds _ sm.1 sm.2.2) unmarked (served_coordinated hk b n)
    have c := of_shape (Hop.small_of_kinds _ sm.1 sm.2.2) (Hop.small_const Out) (served_coordinated hk c n)
    exact ⟨b, c⟩
theorem of_counted {G : Setup} {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) R α I' R' β}
    {o o'} {data : L.σ → T} {fits own} (s : Hop.Small o R) (s' : Hop.Small o' R') (u : Hop.Flat L.ν ∧ ∀ z, L.V z ∈ kinds)
    (h : UniformRelay.Approved.Counted L o o' data fits own) : GrowsWithin L o o' data fits own :=
  let ⟨ans, c, c1, r, t⟩ := h
  ⟨ans, c1 ▸ Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c _ 4 r t u s s' (.inl (by omega))⟩
theorem capped_above {G : Setup} {k : Kit G} {β I' Q' T : Type} {R' : Q' → Type} {L : Layer Unit (Move.Reply (G := G)) Win I' R' β}
    {o' F} {data : L.σ → T} {fits} (hk : k.Ok) (h : KeyOnly.Shape L o' F data fits) (s' : Hop.Small o' R') :
    CappedAbove k L o' data fits :=
  let ⟨_, b, c⟩ := UniformRelay.Approved.capped G k _ _ _ _ _ L o' F data fits hk h
  have sm := UniformRelay.Approved.claims.1 G; have u := (behind claims.1 hk h).2.2
  ⟨fun α aim => of_counted (Hop.small_of_kinds _ sm.1 sm.2.1) s' (kinds_comp none_kind (kinds_comp none_kind u)) (b α aim),
    fun n => of_counted (Hop.small_of_kinds _ sm.1 sm.2.2) s'
      (kinds_comp none_kind (kinds_comp none_kind (kinds_comp none_kind u))) (c n)⟩
theorem capped_data : CappedData := fun G k κ hk =>
  let ⟨_, _, b, c⟩ := KeyOnly.shapes G κ; let ⟨_, e, f⟩ := (LightSimulator.claims G hk.1).2.2 κ
  ⟨capped_above hk b unmarked, capped_above hk c (Hop.small_const Out), capped_above hk e.2 unmarked, capped_above hk f.2 (Hop.small_const Out)⟩
end MoulinMajority.WithoutKeyFile.Algorithms
