-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.Cut`.
import Common.Hops.Proof.LawSim
import MoulinHelped.Adaptive.Static.Proof.Fast.UpChain
open Common.Hop MoulinMajority MoulinHelped.Adaptive.Fast
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Common.Hop (val_ret val_draw val_ask)
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}

theorem val_split (h : (x : Q) → σ → PMF (R x × σ)) (f f₂ : α → σ → ℝ≥0∞) (f₁ : Unit → σ → ℝ≥0∞)
    (le : ∀ a s, f a s ≤ f₁ () s + f₂ a s) (p : Prog Q R α) (s : σ) :
    Hop.val h f p s ≤ Hop.val h f₁ ((fun _ => ()) <$> p) s + Hop.val h f₂ p s := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans_le ((le a s).trans_eq (congrArg₂ _ (val_ret ..).symm (val_ret ..).symm))
  | draw q k ih =>
    exact (val_draw ..).trans_le ((Up.mean_mono _ fun b _ => ih b s).trans_eq ((Up.mean_add ..).trans
      (congrArg₂ _ (val_draw h f₁ q (fun b => (fun _ => ()) <$> k b) s).symm (val_draw ..).symm)))
  | ask x k ih =>
    exact (val_ask ..).trans_le ((Up.mean_mono _ fun r _ => ih r.1 r.2).trans_eq ((Up.mean_add ..).trans
      (congrArg₂ _ (val_ask h f₁ x (fun b => (fun _ => ()) <$> k b) s).symm (val_ask ..).symm)))

namespace Fast.Cut
variable {G : Setup} {s s' : State G}
theorem torn_of (e : s'.seen = s.seen) (h : s'.Torn) : s.Torn := by
  have r : s'.stored.map (fun x => (x.1, x.2.1, cut (2944, 1280) x.2.2)) = s.stored.map _ := congrArg (·.2.1) e
  have q : s'.runs.map (fun b => (b.party, b.own.1, b.transcript.task, if b.transcript.task matches .keygen _ then cut (2944, 1280) (keyWithMasks b.own.2) else 0)) =
    s.runs.map _ := congrArg (·.2.2.2.2.2) e
  have mem {j key y} (hy : (j, key, y) ∈ s'.stored) : ∃ y', (j, key, y') ∈ s.stored ∧ cut (2944, 1280) y' = cut (2944, 1280) y := by
    obtain ⟨⟨_, _, y'⟩, h1, h2⟩ := List.mem_map.1 (r ▸ List.mem_map.2 ⟨_, hy, rfl⟩ : (j, key, cut (2944, 1280) y) ∈ s.stored.map _)
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, h2⟩ := h2
    exact ⟨y', h1, h2⟩
  have run {b : OnlineRun G} (hb : b ∈ s'.runs) (m : b.transcript.task matches .keygen _) : ∃ b' ∈ s.runs, b'.party = b.party ∧ b'.own.1 = b.own.1 ∧
      b'.transcript.task = b.transcript.task ∧ cut (2944, 1280) (keyWithMasks b'.own.2) = cut (2944, 1280) (keyWithMasks b.own.2) := by
    obtain ⟨b', h1, h2⟩ := List.mem_map.1 (q ▸ List.mem_map.2 ⟨b, hb, rfl⟩ : _ ∈ s.runs.map _)
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3, e4⟩ := h2
    rw [e3, if_pos m] at e4
    exact ⟨b', h1, e1, e2, e3, (if_pos m).symm.trans e4⟩
  have lin (x y z : Vals) : cut (2944, 1280) (x - y + z) = cut (2944, 1280) x - cut (2944, 1280) y + cut (2944, 1280) z :=
    funext fun k => Prod.ext (by simp only [cut, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub]; split_ifs <;> simp)
      (by simp only [cut, Pi.add_apply, Pi.sub_apply, Prod.snd_add, Prod.snd_sub]; split_ifs <;> simp)
  obtain ⟨of, h⟩ := h
  refine ⟨of, fun ⟨u, an, hu⟩ => h ⟨u, fun x hx e a ha h1 h2 m => ?_, fun x hx e => ?_⟩⟩
  · obtain ⟨y', hy, ey⟩ := mem (j := x.1) (key := x.2.1) (y := x.2.2) hx
    obtain ⟨a', ha', a1, a2, a3, a4⟩ := run ha m
    obtain ⟨c, h0, hc⟩ := an _ hy e a' ha' (a2.trans h1) (a1.trans h2) (a3 ▸ m)
    refine ⟨c, h0, fun b hb hn mb => ?_⟩
    obtain ⟨b', hb', b1, b2, b3, b4⟩ := run hb mb
    rw [lin, ← ey, ← a4, ← b4, ← lin, ← b1]
    exact hc b' hb' (b2.trans hn) (b3 ▸ mb)
  · obtain ⟨y', h1, -⟩ := mem (j := x.1) (key := x.2.1) (y := x.2.2) hx
    obtain ⟨c, h0, hc⟩ := hu _ h1 e
    exact ⟨c, h0, fun j hj y hy => let ⟨y', h1, h2⟩ := mem hy; h2 ▸ hc j hj y' h1⟩
theorem sees_verdict (b : Bool) : Sees (G := G) (adversaryWins b) := by
  intro o s s' h
  simp only [State.seen, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  have sg : s'.Signed = s.Signed := funext fun d => by simp only [State.Signed, h1, h5]
  have get (n : ℕ) : (s'.stored[n]?).map (fun x => (x.1, x.2.1, cut (2944, 1280) x.2.2)) =
      (s.stored[n]?).map fun x => (x.1, x.2.1, cut (2944, 1280) x.2.2) := by
    rw [← List.getElem?_map, ← List.getElem?_map, h2]
  have both_cut (y : Vals) : (both fun k => (cut (2944, 1280) y k).1) = both fun k => (y k).1 :=
    Prod.ext (funext fun k => if_pos (by have := k.2; omega)) (funext fun k => if_pos (by have := k.2; omega))
  cases o with
  | forged n m σ =>
    have := get n
    simp only [adversaryWins, sg, h4]
    rcases e : s'.stored[n]? with _ | x <;> rcases e' : s.stored[n]? with _ | y <;> simp only [e, e', Option.map, reduceCtorEq] at this ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    simp only [Option.elim]; rw [this.2.1]
  | key n k =>
    have := get n
    simp only [adversaryWins]
    rcases e : s'.stored[n]? with _ | x <;> rcases e' : s.stored[n]? with _ | y <;> simp only [e, e', Option.map, reduceCtorEq] at this ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    simp only [Option.elim]; rw [this.2.1]
  | shareModP n v =>
    have := get n
    simp only [adversaryWins]
    rcases e : s'.stored[n]? with _ | x <;> rcases e' : s.stored[n]? with _ | y <;> simp only [e, e', Option.map, reduceCtorEq] at this ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', ← both_cut x.2.2, ← both_cut y.2.2, this.2.2]
  | shareModQ n v =>
    have := get n
    simp only [adversaryWins]
    rcases e : s'.stored[n]? with _ | x <;> rcases e' : s.stored[n]? with _ | y <;> simp only [e, e', Option.map, reduceCtorEq] at this ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    have q (k : Fin (5 * 256)) : (x.2.2 k).2 = (y.2.2 k).2 := by
      have := congrArg (fun z => (z k).2) this.2.2
      simpa only [cut, if_pos (show k.val < 1280 from k.2)] using this
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', q]
theorem fair_lined (g : Oracles) : Fair (lined (G := G) g) where
  most o s := by unfold lined; split_ifs; exacts [zero_le, PMF.coe_le_one _ _]
  void o s h := if_pos h
  seen o s s' b h := by
    have t : s'.Torn ↔ s.Torn := ⟨torn_of h, torn_of h.symm⟩
    simp only [lined, t, sees_verdict true o s s' h]
end Fast.Cut

theorem cuts : Cuts := by
  refine fun G g => ⟨Cut.fair_lined g, fun A => ?_⟩
  refine val_split (step Task.plan (leftMode g)) (fun a z => paid g (adversaryWins true) a z.2) (fun a z => lined g a z.2)
    (fun a z => payOn g State.Split a z.2) (fun o z => ?_) (A ()) _
  simp only [paid, payOn, lined]
  by_cases h : z.2.2 = true
  · simp [h]
  · by_cases h' : z.2.1.Split
    · simp only [h, h', if_true, if_false, Bool.false_eq_true]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp [h, h', show ¬ z.2.1.Torn from fun c => h' (Key.split_of_shares c)]
end MoulinHelped.Adaptive
