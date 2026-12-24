import Refine.MoulinMajorityFull.Proof.ClaimCombined
import Refine.MoulinMajorityFull.Proof.RelayCosts
import MoulinMajority.Proof.Combined.Levels
import MoulinMajority.Proof.Combined.Low
import MoulinMajority.Proof.Combined.Watch
import Refine.MoulinMajorityFull.Proof.Game.WideJoin
/-! # The relay's calls, and the bound of the combined game behind it -/
open Common.Hop MoulinMajority MoulinMajority.Approvals MoulinMajority.ManyKeys MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
open Common (Gains Sends)
variable {G : Setup}

/-- The relay answers each oracle call of the attacker by at most one oracle call below, and keeps its state. -/
theorem relay_forwards (k : Kit G) (N : ℕ) {α β : Type} (fin : α → St G → Dn G β) :
    (relay k N fin).Profile Move.isOra isOra id := by
  rintro (z | f | _ | _ | _) s hx <;> simp [Move.isOra] at hx
  · exact ⟨real (.ora z), rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · exact ⟨real (.fn f), rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩

theorem noAct_profile (α : Type) : (noAct (G := G) α).Profile isOra Play.isOra id := by
  intro x s hx
  exact ⟨.ask (.inl (.inl x)) .ret, rfl, fun _ => ⟨by simpa [Play.isOra] using hx, le_rfl, fun _ => trivial⟩⟩

theorem finCombined_calls (o : Named G) (s : St G) : Law.Calls (fun _ => true) (finCombined o s) 0 := by
  rcases o with (o | c | t)
  · rcases o <;> trivial
  · trivial
  · trivial

/-- For M messages of the attacker, the relay of the claims makes at most 2^40 (M + 2) oracle calls of its own and sends
at most 8 M + 8 messages. -/
theorem relay_costs_combined (k : Kit G) (N : ℕ) : Relay.Costs (relay k N (finCombined (G := G))) := relay_costs k N _ finCombined_calls

theorem noAct_own (α : Type) (B : (Party G → Bytes) → Prog (Call G) (Reply (G := G)) α) {N : ℕ}
    (hB : Common.Sends isOra B N) : (noAct (G := G) α).Own isOra (onBelow Play.isOra) B 0 := by
  have o := Pass.owns _ _ _ _ _ _ _ _ (noAct (G := G) α) isOra (onBelow Play.isOra) B N hB
  have st : (noAct (G := G) α).Steps isOra (onBelow Play.isOra) (fun _ => True) 0 :=
    ⟨fun _ => trivial, fun x s hx _ => ⟨by show (isOra x).toNat ≤ 0; simp [Bool.eq_false_iff.2 hx], fun _ => trivial⟩,
      fun _ _ _ => trivial⟩
  simpa using o.1 _ _ st

theorem noAct_sends (α : Type) (B : (Party G → Bytes) → Prog (Call G) (Reply (G := G)) α) {N : ℕ}
    (hB : Common.Sends isOra B N) : Common.Sends Play.isOra ((noAct (G := G) α).run B) N := by
  have o := Pass.owns _ _ _ _ _ _ _ _ (noAct (G := G) α) isOra (onBelow (!Play.isOra ·)) B N hB
  have bud : (noAct (G := G) α).Budget isOra (onBelow (!Play.isOra ·)) (fun _ m => m) N N :=
    ⟨fun _ => le_rfl, fun x s m hx => ⟨by show (!isOra x).toNat ≤ m + 1; simp [Bool.eq_false_iff.2 hx],
      fun _ => by show m ≤ m + 1 - (!isOra x).toNat; simp [Bool.eq_false_iff.2 hx]⟩, fun _ _ _ => trivial⟩
  exact Pass.sends_layer (c := id) (noAct_profile α) (o.2.1 _ _ bud)

theorem whole_adversary {k : Kit G} {N M q d h : ℕ} {A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Named G)}
    (ok : k.Ok) (caps : Caps k (sent M)) (hA : A.Caps Move.isOra 1 q d h) (hq : q ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32)
    (hh : h + own M ≤ 2 ^ 180) (hs : Common.Sends Move.isOra A.shadow M) {Y Z : ℝ}
    (hZ : advantage k ((safe k false).run ((probed k 0).run (front k 0 (adversary k N A.shadow)))) ≤ Z)
    (hY : Solved k (fun i => (·.2.1.2) <$> front k 0 (adversary k N A.shadow) i) Y) :
    (OnBytes.whole k 0).chance (met k 0 (adversary k N A.shadow)) ≤ bound q d (h + own M) G.maxKeys 0 Y Z := by
  have hv0 : (Mix.mixed q d h).Bounds Move.isOra A.shadow := Mix.claim _ _ _ _ _ A q d h hA
  obtain ⟨ho, hsent⟩ := (relay_costs_combined k N).2 A.shadow M hs
  have hv1 := (tools.passes _ _ _ _ _ _ _ _ (relay k N (finCombined (G := G))) Move.isOra isOra id
    (relay_forwards k N _)).1 ⟨{ pk := fun _ => [] }⟩ A.shadow _ (own M) ho hv0
  have hv2 := (tools.passes _ _ _ _ _ _ _ _ (noAct (G := G) OnBytes.Aim) isOra Play.isOra id
    (noAct_profile _)).1 ⟨()⟩ _ _ 0 (noAct_own _ _ hsent) hv1
  rw [mixed_under, mixed_under] at hv2
  refine (Wide.whole_le met_holds watched (low_zero lowKeys) ok caps hv2 (noAct_sends _ _ hsent)
    (fine_mixed (s := 0) hq hd hh (Nat.zero_le _))
    (fun s t l => by
      rw [mixed_under, mixed_under]
      simpa [Nat.add_assoc] using fine_mixed (s := 0 + s + t) hq hd hh (by omega)) hZ hY).trans_eq ?_
  simp

theorem whole_adversary_counted {k : Kit G} {N M h : ℕ} {A : Attacker G (Named G)}
    (ok : k.Ok) (caps : Caps k (sent M)) (hA : ∀ i, Law.Calls Move.isOra (A i) h) (hh : h + own M ≤ 2 ^ 180)
    (hs : Common.Sends Move.isOra A M) {Y Z : ℝ}
    (hZ : advantage k ((safe k false).run ((probed k 0).run (front k 0 (adversary k N A)))) ≤ Z)
    (hY : Solved k (fun i => (·.2.1.2) <$> front k 0 (adversary k N A) i) Y) :
    (OnBytes.whole k 0).chance (met k 0 (adversary k N A)) ≤ bound 0 0 (h + own M) G.maxKeys 0 Y Z := by
  have hv0 : (Gains.counted h).Bounds Move.isOra A := (tools.meets _ _ _ _ _).1 A h hA
  obtain ⟨ho, hsent⟩ := (relay_costs_combined k N).2 A M hs
  have hv1 := (tools.passes _ _ _ _ _ _ _ _ (relay k N (finCombined (G := G))) Move.isOra isOra id
    (relay_forwards k N _)).1 ⟨{ pk := fun _ => [] }⟩ A _ (own M) ho hv0
  have hv2 := (tools.passes _ _ _ _ _ _ _ _ (noAct (G := G) OnBytes.Aim) isOra Play.isOra id
    (noAct_profile _)).1 ⟨()⟩ _ _ 0 (noAct_own _ _ hsent) hv1
  rw [counted_under, counted_under] at hv2
  refine (Wide.whole_le met_holds watched (low_zero lowKeys) ok caps hv2 (noAct_sends _ _ hsent)
    (fine_counted (s := 0) hh (Nat.zero_le _))
    (fun s t l => by
      rw [counted_under, counted_under]
      simpa [Nat.add_assoc] using fine_counted (s := 0 + s + t) hh (by omega)) hZ hY).trans_eq ?_
  simp

end Refine.MoulinMajorityFull
