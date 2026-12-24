import Refine.AllLive.Statement.Quantum
import Refine.AllLive.Proof.Game
import Quantum.Proof.BaseServe
import Quantum.Proof.BaseLaw
/-! # The front keeps a quantum adversary quantum -/
noncomputable section
namespace AllLive.Tie
open Common
open AllLive (Ora Req rows game)
variable {Y : Setup} {α β : Type} {S : Quantum.Regs}

theorem front_pointwise (ek) : Law.Pointwise Sum.isLeft Sum.isLeft 1 (front (Y := Y) ek) := fun x t hx => by
  cases x with
  | inl z => exact ⟨call (R := AllLive.Reply Y.G) (.inl z), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  | inr _ => cases hx
theorem caps_front (hN : 1 ≤ Y.r.N) (ek) (fin : α → β) {t : Quantum.Tree S (Ora Y.r Y.φ.kem ⊕ Move Y) (Replies Y) α} {q d h M : ℕ}
    (ht : t.Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) q d h) (hm : t.Caps (!·.isLeft) (fun _ => True) q d M) (s : Notes Y.r) :
    (t.serve (front ek) (fun a _ => pure (fin a)) s).Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) q d (h + Y.r.N * M) ∧
    (t.serve (front ek) (fun a _ => pure (fin a)) s).Caps (!·.isLeft) (Law.Plain Sum.isLeft · 1) q d M := by
  induction t generalizing s q d h M with
  | ret a => exact ⟨trivial, trivial⟩
  | draw l k ih => exact ⟨fun b hb => (ih b (ht b hb) (hm b hb) s).1, fun b hb => (ih b (ht b hb) (hm b hb) s).2⟩
  | ask x k ih =>
    have a1 := ht.1; have b1 := hm.1
    have sum : (if x.isLeft then 1 else Y.r.N) + (h - x.isLeft.toNat + Y.r.N * (M - (!x.isLeft).toNat)) ≤ h + Y.r.N * M := by
      cases e : x.isLeft <;> simp only [e] at a1 b1 ⊢
      · obtain ⟨m, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by simp at b1; omega⟩
        simp [Nat.mul_succ]; omega
      · simp at a1 ⊢; omega
    exact ⟨Quantum.caps_after.2 (Law.spends_of_calls (front_oracles hN ek x s) (le_trans (Nat.le_add_right _ _) sum) fun r m l =>
        (ih r.1 (ht.2 r.1) (hm.2 r.1) r.2).1.mono (fun _ e => e) le_rfl le_rfl ((Nat.le_sub_of_add_le' sum).trans l)),
      Quantum.caps_after.2 (Law.spends_of_calls (front_requests ek x s) b1 fun r m l =>
        (ih r.1 (ht.2 r.1) (hm.2 r.1) r.2).2.mono (fun _ e => e) le_rfl le_rfl l)⟩
  | act m op k ih => exact ⟨⟨ht.1, fun o => (ih o (ht.2 o) (hm.2 o) s).1⟩, ht.1, fun o => (ih o (ht.2 o) (hm.2 o) s).2⟩
  | layer l f k ih =>
    have p := fun x => Quantum.plain_served (front_pointwise ek) (ht.1 x) s
    exact ⟨⟨p, ht.2.1, ht.2.2.1, (ih ht.2.2.2 hm.2.2.2 s).1⟩, p, ht.2.1, ht.2.2.1, (ih ht.2.2.2 hm.2.2.2 s).2⟩
theorem plain_silent {Q : Type} {R : Q → Type} {o : Q → Bool} {f : Prog Q R α} : ∀ {j}, Law.Plain o f j → Law.Calls (!o ·) f 0 := by
  induction f with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun h => h.elim
  | ask x k ih => exact fun h => ⟨by simp [h.1], fun r => by simpa using ih r (h.2.2 r)⟩
theorem chance_alike {A B : AllLive.Adversary Y.G} (h : ∀ i, Alike (A i) (B i)) : (game Y.G).chance A = (game Y.G).chance B := by
  rw [Hop.chance_eq, Hop.chance_eq]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Alike.lazy_eq ?_ _ _)
  unfold Game.play Hop.play
  refine Alike.bind_right _ fun y => ?_
  exact ((h y.1).serve_left _ _).bind_left _

theorem secureQuantum_of (hc : Carried) : SecureQuantum := fun Y K A S α F q d h M hr hC hS hh hα hπ hq hA hM => by
  have hN := (tame hr).sizes.1.trans (tame hr).sizes.2.1
  have caps (ek) := caps_front hN ek (fun o : Bytes × Bytes × Bytes => (o.1, o.2.1, Fips204.decodeSig o.2.2))
    (hA.2 fun i => (ek i).map bs) (hM.2 _) ⟨false, none, fun _ => false, [], []⟩
  have c1 : (fronted A).Caps Sum.isLeft 1 q d (h + Y.r.N * M) := ⟨hA.1, fun ek => (caps ek).1⟩
  have c2 : Sends Sum.isLeft (fronted A).shadow M :=
    fun ek => Law.calls_mono (Quantum.calls_shadow (j := 0) (caps ek).2 (fun _ u => plain_silent u) A.start) (by simp)
  refine ⟨c1, c2, ?_⟩
  rw [(hc Y K A.shadow hr).2.1, chance_alike (A := toModel A.shadow) (B := (fronted A).shadow) fun ek =>
    Quantum.shadow_serve (fun (o : Bytes × Bytes × Bytes) _ => pure (o.1, o.2.1, Fips204.decodeSig o.2.2)) (hA.2 fun i => (ek i).map bs)
      (fun _ u => Quantum.stays_plain (front_pointwise ek) u) A.start ⟨false, none, fun _ => false, [], []⟩]
  exact AllLive.quantumBound Y.G S α F (fronted A) q d _ M (row_ok hr) hC hS hh hα hπ hq c1 c2
end AllLive.Tie
