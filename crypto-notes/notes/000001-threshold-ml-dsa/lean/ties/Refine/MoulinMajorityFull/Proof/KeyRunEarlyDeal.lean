import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealPoints
import Refine.MoulinMajorityFull.Proof.KeyRunOnSquares
import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.ReplayFlow
import Refine.MoulinMajorityFull.Proof.ReshareFacts
import Refine.MoulinMajorityFull.Proof.StartOpen
open Common Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Classical Shared.Games
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem mrel_tailOneX {s : Stage} {bare : Bool} {t : MoulinMajority.Task G} {i : Party G} {x : link.Link} {H : Here G} (y : Landing G)
    (h : MRel s bare t i x H) : MRel s bare t i x (tailOneX H y) := by
  obtain ⟨⟨hL, hn, hb, hsl⟩, ht, hi, hst, hfit, hA, hS, hr, htr, hlen, hk⟩ := h
  exact ⟨⟨⟨hL.group, hL.place, hL.keys, hL.sid, hL.digest, hL.round, hL.runs, hL.erased, hL.early, hL.seeds, hL.mode,
    hL.showing⟩, hn, hb, hsl⟩, ht, hi, hst, hfit, hA.keep rfl rfl rfl rfl rfl,
    fun hd f hf => ShowArcs.keep (hS hd f hf) rfl rfl rfl rfl, hr, htr, hlen, hk⟩

def KeyDealt (ρ : ℕ) (j : Party G) (x' : link.Link) (d : dealt.Points × program.Program × link.received.Received)
    (y : Broadcast G × (Party G → Vals)) (σ : Here G) : Prop :=
  ∃ H' yy pts0, y = (yy.r, yy.lst) ∧ σ = tailOneX H' yy ∧ MRel .early false (.keygen ρ) j x' H' ∧ H'.l.n = 2 ∧
    SizesMade dealt.Sizes.KEY pts0 d.2.1 d.1 ∧ Key.DealtAt (.keygen ρ) j σ.own pts0

theorem key_deal_step (hok : G.Ok) (hw : System.Platform.numBits = 64) {ρ : ℕ} {j : Party G} {parts : List Bytes}
    {x1 : link.Link} {H1 : Here G} (hR1 : MRel .early false (.keygen ρ) j x1 H1)
    (hK1 : K1Frame (Here.begin j (.keygen ρ) parts) H1) (htok : (Task.keygen ρ : MoulinMajority.Task G).Ok) :
    Meets X.toTables (·.line) endKind
      (prep.deal link.Link.Insts.Moulin_majority_fullPrepRunning x1 dealt.Sizes.KEY (alloc.vec.Vec.new wire.Field)
        (alloc.vec.Vec.new (alloc.vec.Vec U8)))
      ((Batch.sendAfter (partyRole X.K) (dealBody (.keygen ρ) j H1.own) ∅ false false .other).run H1) x1.line
      (fun r x' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ KeyDealt ρ j x' d y v.2) := by
  have hn : H1.l.n = 1 := hK1.n
  have hc : ∀ b, (ceilDiv ((Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) b).1 (Task.keygen ρ : MoulinMajority.Task G).width < 2 ^ 21 ∧
      ceilDiv ((Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) b).2 (Task.keygen ρ : MoulinMajority.Task G).width < 2 ^ 21) ∧
      ((Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) b).1 ≤ 4194302 ∧ ((Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) b).2 ≤ 4194302 := by
    intro b
    obtain ⟨e, he, k1⟩ := (Task.keygen ρ : MoulinMajority.Task G).plan.k1_pow
    have hk1 : (Task.keygen ρ : MoulinMajority.Task G).plan.k1 ≤ 2 ^ 16 := k1 ▸ Nat.pow_le_pow_right (by decide) he
    have hk2 := Again.per_le (Task.keygen ρ : MoulinMajority.Task G).plan.products (Task.keygen ρ : MoulinMajority.Task G).plan.k1
    have p1 := Again.per_le ((Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) b).1 (Task.keygen ρ : MoulinMajority.Task G).width
    have p2 := Again.per_le ((Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) b).2 (Task.keygen ρ : MoulinMajority.Task G).width
    have c1 : ((Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) b).1 ≤ 2000000 ∧ ((Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) b).2 ≤ 2000000 := by
      cases b <;> simp only [Plan.count, if_true, Bool.false_eq_true, if_false, Plan.k2] <;> simp only [Task.plan] at * <;> omega
    omega
  refine meets_weaken (partyDealMeets hok hw (by decide) hR1 hn (fun S k ρ' h => by cases h) (dealt_KEY_is ρ)
    (by simp [Check.Sized, Task.plan]) (by simp only [Prog.PreStart, Key.key_dealt]; simp [dealt.Sizes.KEY])
    (rest := []) (by simp [Task.rounds]) (more := alloc.vec.Vec.new wire.Field) .nil
    (fun c hc => by simp [alloc.vec.Vec.new] at hc) (data := alloc.vec.Vec.new (alloc.vec.Vec U8)) rfl
    (fun k hk => absurd hk (by simp)) (fun k hk => absurd hk (by simp))
    (fun b => dealKeys_k1 (by simpa [Here.begin] using htok) hK1 b) (by simp [dealt.Sizes.KEY])
    (fun b => (hc b).1) (fun h => absurd rfl h) (fun b => (hc b).2)) (fun _ _ h => h) ?_
  rintro r x' v ⟨pts, c, ld, y, H', pts0, rfl, hv1, hv2, hR', -, -, -, hn', -, -, -, hsm, hD⟩
  exact ⟨(pts, c, ld), (y.r, y.lst), rfl, hv1, H', y, pts0, rfl, hv2, hR', by rw [hn', hn], hsm, by rw [hv2]; exact hD⟩

end Refine.MoulinMajorityFull
