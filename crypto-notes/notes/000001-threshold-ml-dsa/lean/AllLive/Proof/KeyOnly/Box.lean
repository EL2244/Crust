import AllLive.Proof.KeyOnly.Notes
import AllLive.Proof.Sessions.Box
import AllLive.Proof.Sessions.Relay
/-! # The last session game is at most the box under the outer layer and the layer that notes sessions -/
noncomputable section
namespace AllLive.Proof.KeyOnly
open Classical Common Common.Hop Function Boxed
open Finset hiding image
open Inner (look wary)
variable {G : Setting} {g : Tbl G}

theorem asked_key (f : Bytes → Out) (ω k msg s) : k.encode ∈ asked f (accepts call ω k msg s) := by
  simp [accepts, verify, recompute, digest]
/-- On a log that is apart, the digest of the key is the digest of a session only if both come from one input. -/
theorem no_clash (o : Output) {s : All G} {E cs} (I : Inv g s) (t : Tie g s E cs) (w : fixed g (final flat true o s) true ≠ 0) :
    ¬ Clash s.1.k.pk (heldMus (below s.1 cs)) (g.f s.1.k.pk.encode) := by
  obtain ⟨b, s, K⟩ := s
  rw [← masked_summed, fixed_final] at w
  have e : true = _ := by_contra fun e => w (PMF.pure_apply_of_ne _ _ e)
  obtain ⟨-, -, -, -, -, A⟩ := of_decide_eq_true e.symm
  have R := (show Records g b (gidOf g s) s K from I.records).later (grown_heard g (accepts call 55 b.k.pk (format o.1 o.2.1) o.2.2) K).later
  rintro ⟨hm, ne⟩
  obtain ⟨c, hc, q⟩ := List.mem_map.1 hm
  obtain ⟨m, hc⟩ := List.getElem?_of_mem hc
  have lt : m < E.length := t.length ▸ (List.getElem?_eq_some_iff.1 hc).1
  have B := t.both m _ c (List.getElem?_eq_getElem lt) hc
  obtain ⟨i, a, x, op, qe⟩ := B.made
  obtain ⟨-, -, -, -, -, ctx, msg, -, -, mu, lg⟩ := R.opened i a x op
  have key := asked_key g.f 55 b.k.pk (format o.1 o.2.1) o.2.2
  have := Low.f.inj (A _ lg _ (mem_heard g key K) (head_inj (mu.symm.trans ((B.opened i a x op qe).1.symm.trans q))))
  refine ne ?_
  conv_rhs => rw [← this, muIn, List.take_left' (length_take64 _)]
theorem boxes_wary (A : Adversary G) (ok : G.r.Ok) (few : #G.C < G.r.T) (σ : PMF (Start G.r)) :
    (stored σ true flat true).chance A ≤ (held G.C G.qs σ false false).chance ((wary G.r).run ((outer G).run A)) := by
  refine (boxes_of A σ (strict Held.ending (fun s => look (base s.g) s.set) (·.k.pk) heldMus) fun g o s E cs I t => ?_).trans_eq
    (chance_wary (held_notes G.C G.qs) (first σ) (fun _ => ⟨rfl, rfl⟩) _).symm
  by_cases w : fixed g (final flat true o s) true = 0
  · exact w.trans_le bot_le
  · refine (last (some_honest ok few) o I t).trans_eq ?_
    show _ = fixed g.f (if Clash s.1.k.pk (heldMus (below s.1 cs)) (g.f s.1.k.pk.encode) then pure false else _) true
    rw [if_neg (no_clash o I t w)]
/-- Gains pass through the layer, which makes one call of its own. -/
theorem wary_bounds {r : Row} (B : Inner.Caller r) (v : Gains) (h : v.Bounds Inner.Call.isOra B) :
    (v.under id 1).Bounds Inner.Call.isOra ((wary r).run B) := by
  refine (passes _ _ _ _ _ _ _ _ (wary r) _ _ id fun x s o => ?_).1 ⟨(.of (0, 0) 0, [])⟩ B v 1 (fun i => ?_) h
  · cases x with
    | f y => exact ⟨call (Sum.inl (Inner.Call.f y)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · show (wary r).Mine _ _ (B i) (.of i.1 i.2.1, []) 1
    generalize B i = p; generalize ((.of i.1 i.2.1, []) : (wary r).σ) = s
    induction p generalizing s with
    | ret a => exact ⟨le_rfl, fun _ => trivial⟩
    | draw q k ih => exact fun b _ => ih b s
    | ask x k ih =>
      cases x with
      | f y => exact fun r => ih r s
      | _ => exact ⟨Nat.zero_le _, fun r => ih r _⟩
theorem under_under (v : Gains) (c : ℕ → ℕ) (n : ℕ) : (v.under c n).under id 1 = v.under c (n + 1) := by
  have e (k m : ℕ) : m + k * 1 + k * n = m + k * (n + 1) := by ring
  simp only [Gains.under, id, e]
end AllLive.Proof.KeyOnly
