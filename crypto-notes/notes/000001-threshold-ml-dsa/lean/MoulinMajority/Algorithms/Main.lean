import MoulinMajority.Algorithms.Statement
import MoulinMajority.Proof.UniformRelay.OneTop
import MoulinMajority.Proof.UniformRelay.Top
import MoulinMajority.Proof.UniformRelay.LightTop
import MoulinMajority.Algorithms.Proof.More
import MoulinMajority.Proof.UniformRelay.CapTop
import MoulinMajority.Proof.UniformRelay.Ask
import MoulinMajority.Proof.UniformRelay.Kem
import MoulinMajority.Algorithms.Proof.KeyOnce
import Common.Hops.Proof.Reduction
import Common.Hops.Growing
import Common.Tools.Law
import Common.OracleGames.Proof.Mean
/-! # The theorems -/
namespace MoulinMajority.Algorithms
open Common Moulin.Proof MoulinMajority.UniformRelay
theorem of_shape {G : Setup} {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type} [Nonempty β]
    {L : Layer (Party G → Bytes) R α I' R' β} {o o' F} {data : L.σ → T} {fits w} (s : Hop.Small o R) (s' : Hop.Small o' R')
    (h : (∀ A i, Quantum.Same (F A i) (L.run A i)) ∧ (∃ c, c 1 = 2 ∧ Hop.Shaped L o o' data fits c w 1 False) ∧
      Hop.Flat L.ν ∧ ∀ z, L.V z ∈ kinds) : IsAlgorithm L o o' F data fits w :=
  let ⟨e, ⟨_, c, ans, Inv, r, t, f, _⟩, u⟩ := h
  ⟨e, Hop.Shaped.reduction (adds := False) ⟨ans, Inv, r, t, f, False.elim⟩ (fun _ => rfl) c u s s' (.inl le_rfl)⟩
theorem unmarked {Q : Type} {R : Q → Type} : Hop.Small (fun _ => false) R := ⟨0, fun _ h => nomatch h⟩
local instance : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
theorem on_the_wire : OnTheWire := ⟨claims.2.2, fun G k hk =>
  let ⟨sm, a, b, c⟩ := claims.2.1 G k hk; have s := Hop.small_of_kinds _ sm.1 sm.2
  ⟨fun κ all => ⟨of_shape s (Hop.small_const Out) (a κ all).1, of_shape s (Hop.small_const Out) (a κ all).2⟩,
    fun κ => ⟨of_shape s unmarked (b κ).1, of_shape s (Hop.small_const Out) (b κ).2⟩,
    fun α last h => of_shape s unmarked (c α last h)⟩⟩
theorem with_approvals : WithApprovals := fun G k α aim hk =>
  let ⟨sm, h, _⟩ := Approved.claims; let ⟨a, b, c⟩ := h G k α aim hk; have s := Hop.small_of_kinds _ (sm G).1 (sm G).2.1
  ⟨fun κ => ⟨of_shape s unmarked (a κ).1, of_shape s (Hop.small_const Out) (a κ).2⟩,
    fun last l => ⟨fun n h => of_shape s unmarked ((b last l).1 n h), of_shape s unmarked (b last l).2⟩, c⟩
theorem with_coordinator : WithCoordinator := fun G k n hk =>
  let ⟨sm, _, h⟩ := Approved.claims; let ⟨a, b⟩ := h G k n hk; have s := Hop.small_of_kinds _ (sm G).1 (sm G).2.2
  ⟨fun κ => ⟨of_shape s unmarked (a κ).1, of_shape s (Hop.small_const Out) (a κ).2⟩, fun level =>
    let ⟨e, ⟨ans, c, c1, r, t⟩, u⟩ := b level
    ⟨e, ans, c1 ▸ Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c _ 4 r t u s unmarked (.inl (by omega))⟩⟩
theorem over_light_simulator : OverLightSimulator := fun G k κ hk =>
  let ⟨a, b, c⟩ := overLightSimulator G k κ hk; let ⟨sm, _⟩ := claims.2.1 G k hk; have s := Hop.small_of_kinds _ sm.1 sm.2
  ⟨fun all => ⟨of_shape s (Hop.small_const Out) (a all).1, of_shape s (Hop.small_const Out) (a all).2⟩,
    of_shape s unmarked b, of_shape s (Hop.small_const Out) c⟩
theorem light_in_front : LightWithApprovals ∧ LightWithCoordinator := by
  refine ⟨fun G k α aim hk => ?_, fun G k n hk => ?_⟩ <;> intro C κ <;>
    obtain ⟨-, b, c⟩ := (LightSimulator.claims G hk.1).2.2 κ <;> have sm := Approved.claims.1 G
  · have b := of_shape (Hop.small_of_kinds _ sm.1 sm.2.1) unmarked (served_gated hk b aim)
    have c := of_shape (Hop.small_of_kinds _ sm.1 sm.2.1) (Hop.small_const Out) (served_gated hk c aim)
    exact ⟨b, c⟩
  · have b := of_shape (Hop.small_of_kinds _ sm.1 sm.2.2) unmarked (served_coordinated hk b n)
    have c := of_shape (Hop.small_of_kinds _ sm.1 sm.2.2) (Hop.small_const Out) (served_coordinated hk c n)
    exact ⟨b, c⟩
theorem one_kem_key : OneKemKey := fun G k m h hk => by
  have sm := Approved.claims.1 G; have s := Hop.small_of_kinds _ sm.1 (claims.2.1 G k hk).1.2
  refine ⟨fun α last l => of_shape s unmarked (one_key hk m h last l), fun level n => ?_⟩
  obtain ⟨ans, c, c1, r, t⟩ := one_key_counted hk m h level n
  have u := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c _ 4 r t
    (kinds_comp none_kind (kinds_comp none_kind (key_kind m h (kinds_comp none_kind (kinds_comp none_kind Approved.ora_kind)))))
    (Hop.small_of_kinds _ sm.1 sm.2.2) unmarked (.inl (by omega))
  rw [c1, ← one_key_run] at u
  exact ⟨ans, u⟩
theorem of_counted {G : Setup} {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) R α I' R' β}
    {o o'} {data : L.σ → T} {fits own} (s : Hop.Small o R) (s' : Hop.Small o' R') (u : Hop.Flat L.ν ∧ ∀ z, L.V z ∈ kinds)
    (h : Approved.Counted L o o' data fits own) : GrowsWithin L o o' data fits own :=
  let ⟨ans, c, c1, r, t⟩ := h
  ⟨ans, c1 ▸ Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c _ 4 r t u s s' (.inl (by omega))⟩
theorem capped_above {G : Setup} {k : Kit G} {β I' Q' T : Type} {R' : Q' → Type} {L : Layer Unit (Move.Reply (G := G)) Win I' R' β}
    {o' F} {data : L.σ → T} {fits} (hk : k.Ok) (h : KeyOnly.Shape L o' F data fits) (s' : Hop.Small o' R') :
    CappedAbove k L o' data fits :=
  let ⟨a, b, c⟩ := Approved.capped G k _ _ _ _ _ L o' F data fits hk h
  have sm := Approved.claims.1 G; have u := (behind claims.1 hk h).2.2
  ⟨of_counted (Hop.small_of_kinds _ sm.1 (claims.2.1 G k hk).1.2) s' u a,
    fun α aim => of_counted (Hop.small_of_kinds _ sm.1 sm.2.1) s' (kinds_comp none_kind (kinds_comp none_kind u)) (b α aim),
    fun n => of_counted (Hop.small_of_kinds _ sm.1 sm.2.2) s'
      (kinds_comp none_kind (kinds_comp none_kind (kinds_comp none_kind u))) (c n)⟩
theorem capped_data : CappedData := fun G k κ hk =>
  let ⟨_, a, b, c⟩ := KeyOnly.shapes G κ; let ⟨d, e, f⟩ := (LightSimulator.claims G hk.1).2.2 κ
  ⟨fun all => ⟨(capped_above hk (a all).1 (Hop.small_const Out)).1, (capped_above hk (a all).2 (Hop.small_const Out)).1⟩,
    capped_above hk b unmarked, capped_above hk c (Hop.small_const Out),
    fun all => ⟨(capped_above hk (d all).1.2 (Hop.small_const Out)).1, (capped_above hk (d all).2.2 (Hop.small_const Out)).1⟩,
    capped_above hk e.2 unmarked, capped_above hk f.2 (Hop.small_const Out)⟩
theorem kem_queries : Approved.KemQueries := Approved.kemQueries
theorem one_kem_key_queries : OneKemKeyQueries := fun G k m h hk =>
  ⟨fun α last A N u => @Approved.kem_sends G k m h _ _ _ (@Approved.above_sent G α k hk last A N u) (Approved.sums N).1,
    fun level n A N u => @Approved.kem_sends G k m h _ _ _
      (@Approved.probed_sends G k hk level _ _ (@Approved.front_sent G k hk n A N u)) (Approved.sums N).2.2⟩
theorem kem_linear : KemLinear := fun G k level n hk => by
  obtain ⟨e, ⟨ans, c, c1, r, t⟩, u⟩ := Approved.kemLinear G k level n hk
  have sm := Approved.claims.1 G
  have g := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c _ 4 r t u (Hop.small_of_kinds _ sm.1 sm.2.2) unmarked (.inl (by omega))
  rw [c1] at g
  refine ⟨by rw [funext e]; exact ⟨ans, g⟩, fun m h => ?_⟩
  obtain ⟨e, ans, c, c1, r, t⟩ := Approved.key_linear k level m h hk n
  have g := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans kinds c _ 4 r t
    (kinds_comp none_kind (kinds_comp none_kind (key_kind m h (kinds_comp none_kind (kinds_comp none_kind Approved.ora_kind)))))
    (Hop.small_of_kinds _ sm.1 sm.2.2) unmarked (.inl (by omega))
  rw [c1] at g
  rw [e]
  exact ⟨ans, g⟩
theorem same_advantage : SameAdvantage := by
  classical
  have a {p q : P Prop} (e : ∀ g, fixed g p = fixed g q) : Pr p = Pr q := by
    have u {p q : P Prop} (e : ∀ g, fixed g p = fixed g q) := averaged _ _ _ _ (fun _ => unif Out) p q (fun r => if r = True then 1 else 0)
      (fun r => if r = True then 1 else 0) fun g => by rw [e g]
    have v (x : PMF Prop) : ∑' r, x r * (if r = True then 1 else 0) = x True := by simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq]
    rw [Pr, Pr, Common.law_eq_lazy, Common.law_eq_lazy, ← v, ← v, le_antisymm (u e) (u fun g => (e g).symm)]
  have t {β : Type} {p q : P β} (e : Quantum.SameOnTables (fun _ => true) p q) (f : β → P Prop) (g) :
      fixed g (p >>= f) = fixed g (q >>= f) := by
    rw [Common.fixed_eq_lawWith, Common.fixed_eq_lawWith]
    exact congrArg _ ((lawWith_bind ..).trans ((congrArg (PMF.bind · _) (e _ _ _ fun x _ _ => ⟨g x, rfl⟩)).trans (lawWith_bind ..).symm))
  have s {Q β : Type} {R : Q → Type} {p q : Prog Q R β} (e : Quantum.SameOnTables (fun _ => false) p q) : Quantum.Same p q :=
    fun σ h x => e σ h x fun _ _ u => nomatch u
  have b {p q : Prog Empty Nothing Bool} (e : Quantum.Same p q) : Common.odds p = Common.odds q := by
    rw [Common.odds, Common.odds, e.fixed_eq]
  refine ⟨fun D D' e => ?_, fun D D' e => a fun g => congrArg (PMF.bind _) (funext fun x => t (e _) _ g),
    fun D D' e => a fun g => congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => t (e _) _ g)),
    fun D D' e => a fun g => congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => t (e _) _ g)),
    fun _ _ _ _ Γ D D' e => b (.aside _ (.bind (.refl _) fun y => .bind ((s (e y.1)).serve _ _) fun _ => .refl _))⟩
  exact congrArg abs (congrArg₂ _ (b (.bind (.refl _) fun _ => .bind (.refl _) fun _ => s (e _))) (b (.bind (.refl _) fun _ => s (e _))))
end MoulinMajority.Algorithms
