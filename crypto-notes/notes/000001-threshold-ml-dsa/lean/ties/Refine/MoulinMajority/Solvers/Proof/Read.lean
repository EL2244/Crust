import Refine.MoulinMajority.Solvers.Proof.Relay
import Common.Hops.Proof.EveryCode
/-! # The terms of the bounds at the circuits -/
namespace Refine.MoulinMajority
open Common _root_.MoulinMajority _root_.MoulinMajority.Algorithms MoulinMajority.Reduction Shared.Games _root_.Moulin.Proof Refine.Moulin Refine.Moulin.Fed
variable {G : Setup} {k : Kit G} {α β I' Q' T : Type} {R' : Q' → Type}
theorem counts_pass (G : Setup) (k : Kit G) (α β I' Q' : Type) (R' : Q' → Type) (F : ByteAdversary G α → I' → Prog Q' R' β) (w : ℕ)
    (h : UniformRelay.Approved.Asks ByteMove.isOra F w) (A N) (hN : Sends Call.isOra A N) :
    Sends (fun _ => false) (F ((Moulin.relay k α).run A)) (w * (2 * N + 2)) := h _ _ (relay_sends k hN)
section
attribute [local irreducible] UniformRelay.Approved.Asks Common.Sends
theorem counts_at (hk : k.Ok) (last) (A : Moulin.Adversary G α) (N) (hs : Sends Call.isOra A N) :
    Sends (fun _ => false) ((ManyKeys.toMany k).run ((safe k false).run ((above k last).run ((Moulin.relay k α).run A)))) (2 ^ 31 * (2 * N + 2)) ∧
    ∀ m j, Sends (fun _ => false) ((toKem k m j).run ((safe k false).run ((above k last).run ((Moulin.relay k α).run A)))) (2 ^ 31 * (2 * N + 2)) :=
  ⟨counts_pass G k _ _ _ _ _ _ _ ((Algorithms.kem_queries G k hk).1 α last) _ N hs,
    fun m j => counts_pass G k _ _ _ _ _ _ _ ((Algorithms.one_kem_key_queries G k m j hk).1 α last) _ N hs⟩
theorem kemCounts : KemCounts :=
  ⟨Algorithms.kem_queries, Algorithms.one_kem_key_queries, counts_pass, fun _ _ _ last A N hk hs => counts_at hk last A N hs⟩
end
theorem circuit_of {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β} {o' F S v} {data : ((Moulin.relay k α).comp L).σ → T} {fits ans w}
    (r : Hop.Reduction ((Moulin.relay k α).comp L) Call.isOra o' F data fits ans UniformRelay.kinds 2 w 4) {A q d h N} (hc : A.Caps Call.isOra 1 q d h)
    (hs : Sends Call.isOra A.shadow N) (e : ∀ i, Quantum.SameOnTables o' (S i) (F A.shadow i))
    (hv : ∀ D, (∀ i, Quantum.SameOnTables o' (S i) (D i)) → v S = v D) (b₀ : β) : AtCircuit k L o' A q d (w * (N + 2) + 2 * h) S v := by
  obtain ⟨V₀, _, _, code₀, side₀, h1⟩ := ((r.2.2.2.2.2.2 A q d h N hs).1 hc).2
  have hp : Law.Pointwise Call.isOra (Sum.elim o' fun _ : ((Moulin.relay k α).comp L).Z => true) 2 ((Moulin.relay k α).comp L).host :=
    fun x t hx => ⟨_, r.2.2.1 _ x hx, r.2.1 t x hx⟩
  refine ⟨⟨V₀, inferInstance, inferInstance, code₀, side₀, (h1 b₀).1, (h1 b₀).2.1⟩, fun V _ _ code side c1 c2 b => ?_⟩
  obtain ⟨a1, a2, -, -, t₀⟩ := h1 b
  have g := Hop.EveryCode.general_any _ A hp hc b (w * (N + 2) + 2 * h) V code side c1 c2
  have t i σ hh x st := ((e i σ hh x st).trans (t₀ i σ hh x st)).trans
    (((Hop.EveryCode.general_any _ A hp hc b _ V₀ code₀ side₀ a1 a2).2 i σ hh x st).symm.trans (g.2 i σ hh x st))
  exact ⟨⟨c1, c2, .refl _, g.1, t⟩, hv _ t⟩
theorem circuit_behind {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' β} {o' F v} {data : L.σ → T} {fits w}
    (r : Behind k L o' F data fits w) {A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply α} {q d h N} (hc : A.Caps Call.isOra 1 q d h)
    (hs : Sends Call.isOra A.shadow N) (hv : ∀ D D', (∀ i, Quantum.SameOnTables o' (D i) (D' i)) → v D = v D') (b₀ : β) :
    AtCircuit k L o' A q d ((4 + 3 * w) * (N + 2) + 2 * h) (F ((Moulin.relay k α).run A.shadow)) v := by
  obtain ⟨s, a, r⟩ := r
  exact circuit_of r hc hs (fun i σ hh x _ => s A.shadow i σ hh x) (hv _) b₀
theorem kem_at (sa : SameAdvantage) {last} (r : KemBehind (α := α) k last) : KemAtCircuit k last := fun A q d h N hc hs => by
  refine ⟨?_, fun m j => ?_⟩
  · obtain ⟨a, r⟩ := r.1
    refine circuit_of r hc hs (fun _ _ _ _ _ => rfl) (fun D t => ?_) false
    unfold ManyKeys.cca
    rw [sa.2.2.2.2 _ _ _ _ _ _ _ t, sa.2.2.2.2 _ _ _ _ _ _ _ t]
  · obtain ⟨a, r⟩ := r.2 m j
    refine circuit_of r hc hs (fun _ _ _ _ _ => rfl) (fun D t => ?_) false
    unfold _root_.MoulinMajority.Kem.cca
    rw [sa.2.2.2.2 _ _ _ _ _ _ _ t, sa.2.2.2.2 _ _ _ _ _ _ _ t]
theorem termsAtCircuits : TermsAtCircuits := fun G k hk => by
  obtain ⟨-, sa, every⟩ := solversNamed
  obtain ⟨lat, k1, k2, ko, k3⟩ := every G k hk
  exact ⟨fun A q d h N hc hs κ => ⟨circuit_behind (lat κ).1 hc hs sa.1 false, circuit_behind (lat κ).2 hc hs sa.2.1 (Classical.arbitrary _),
      fun all => ⟨circuit_behind (ko κ all).1 hc hs sa.2.2.1 ([], ⟨Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩), circuit_behind (ko κ all).2 hc hs sa.2.2.2.1 (Classical.arbitrary _)⟩⟩,
    fun m => kem_at sa (k1 m), kem_at sa k2, fun all m => kem_at sa (k3 all m)⟩
end Refine.MoulinMajority
