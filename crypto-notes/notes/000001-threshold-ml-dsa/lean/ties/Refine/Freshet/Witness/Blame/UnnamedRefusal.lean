import Refine.Freshet.Witness.Blame.UnnamedLive
import Refine.Freshet.Witness.Blame.UnnamedCode
/-! # A refusal in round 8, with names beside it -/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (Vals cut Fault Stop seedBytes)
open Fips204.Keccak (cshake256)
open Sharing
/-- The same state with the byte b at each place of each front. -/
def paint (p : Planned) (b : Fin 256) : Planned := { p with counted := { p.counted with dealt :=
  { p.counted.dealt with fronts := p.counted.dealt.fronts.map fun s => List.replicate s.length b } } }
theorem paint_get (p : Planned) (b : Fin 256) (i : ℕ) :
    (paint p b).counted.dealt.fronts[i]! = List.replicate (p.counted.dealt.fronts[i]!).length b := by
  by_cases h : i < p.counted.dealt.fronts.length
  · simp [paint, h]
  · have e : p.counted.dealt.fronts[i]! = [] := getElem!_neg _ _ h
    have e' : (paint p b).counted.dealt.fronts[i]! = [] := getElem!_neg _ _ (by simpa [paint] using h)
    rw [e, e']; rfl
theorem paint_ok {g : Group} {p : Planned} (b : Fin 256) (ok : p.counted.Ok g) : (paint p b).counted.Ok g := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, b1, b2, b3, b4⟩ := ok
  refine ⟨⟨a1, a2, a3, a4, by simpa [paint] using a5, a6, a7, fun i hi => ?_⟩, b1, b2, fun i hi => ?_, b4⟩
  · rw [paint_get] at hi ⊢
    have : p.counted.dealt.fronts[i]! ≠ [] := fun e => hi (by rw [e]; rfl)
    rw [List.length_replicate]; exact a8 i this
  · rw [paint_get]
    have := b3 i hi
    intro e; apply this; simpa using e
/-- One of two bytes spoils the digest of the first kept lot. -/
theorem spoil {O : Oracles} {g : Group} {p : Planned} (u : Vals) (ok : p.counted.Ok g)
    (pk : p.plan.Ok g p.counted.dealt.shape p.counted.dealers) : ∃ b i, BadLot O g (paint p b) u i := by
  obtain ⟨⟨a1, -, -, -, -, -, -, a8⟩, -, -, b3, -, b4⟩ := ok
  obtain ⟨c1, -, -, c4, c5, c6⟩ := pk
  have kp : 0 < p.counted.dealt.shape.keys := by
    obtain ⟨⟨k, hk⟩, -⟩ := a1
    unfold keyCount at hk
    split at hk
    · cases hk
    · rename_i h
      simp only [not_or] at h
      exact Nat.div_pos (by omega) (by omega)
  have mem : p.plan.makers[0]! ∈ p.counted.dealers := by
    rw [getElem!_pos _ _ (by omega)]; exact c5 (c4 (List.getElem_mem _))
  obtain ⟨s1, -, -, s4, -⟩ := b4 _ mem
  have lt : p.counted.sorted[p.plan.makers[0]! - 1]!.keys[0]! < p.counted.dealt.shape.keyLots := by
    apply s4; rw [getElem!_pos (p.counted.sorted[p.plan.makers[0]! - 1]!.keys) 0 (by omega)]; exact List.getElem_mem _
  have len := (a8 _ (b3 _ mem)).1
  have cutv b : cut ((paint p b).counted.digests g p.plan.makers[0]!) (64 * p.counted.sorted[p.plan.makers[0]! - 1]!.keys[0]!) 64 = List.replicate 64 b := by
    rw [Counted.digests, paint_get, len, cut, List.drop_replicate, List.drop_replicate, List.take_replicate, Shape.frontLen]
    congr 1; omega
  have pos : 0 < p.plan.sums.length * p.plan.makers.length := Nat.mul_pos (by omega) (by omega)
  have mk b (h : List.replicate 64 b ≠ (commit O p.counted.dealt.sid p.plan.makers[0]! p.counted.sorted[p.plan.makers[0]! - 1]!.keys[0]!
      (seedBytes (cut u (17 * 0) 17))).1) : BadLot O g (paint p b) u p.plan.makers[0]! := by
    refine ⟨0, pos, by rw [Nat.zero_mod]; rfl, ?_⟩
    rw [Nat.zero_div, ← cutv b] at *
    exact h
  by_cases c : List.replicate 64 (0 : Fin 256) = (commit O p.counted.dealt.sid p.plan.makers[0]! p.counted.sorted[p.plan.makers[0]! - 1]!.keys[0]!
      (seedBytes (cut u (17 * 0) 17))).1
  · exact ⟨1, _, mk 1 (by rw [← c]; decide)⟩
  · exact ⟨0, _, mk 0 c⟩
theorem refusalLive : RefusalLive := fun hw => by
  obtain ⟨grp, g, M, -, l⟩ := Honest.made (G := cshake256) (n := 7#usize) hw ⟨by decide, by decide⟩ rfl expands
  obtain ⟨x, -, -, -, -, -, -, -, U, n, hs, -⟩ := id M
  have n : g.s = ⟨7⟩ := congrArg Setting.mk n
  obtain ⟨u, -, sg, hf, -, S, sh, -⟩ := fair_all U.group.setting.ok (Honest.signs g.m) (views := 1) (span := 1) (by omega) shapes_fit.1
  have h : Seven (runOf (Honest.oracles cshake256) g u) := ⟨(Honest.vouches hs hf sg l).toDeals, n, S.trans (by rw [n]; rfl), fun _ _ _ => rfl⟩
  obtain ⟨out, F⟩ := forged h
  generalize hR : runOf (Honest.oracles cshake256) g u = R at h F
  have eO : R.O = Honest.oracles cshake256 := hR ▸ rfl
  obtain rfl : R.g = g := hR ▸ rfl
  obtain ⟨p, plan, last, -, ⟨seen, old⟩, -, -, un, liars, -⟩ := lives_on h F (.replicate 64 7) (seed := .replicate 64 0) (eO ▸ coin_ne List.mem_cons_self)
  obtain ⟨c, ok, curve⟩ := seen.planned_curve h.ok h.std.lengths last (.replicate 64 0)
  obtain ⟨b, i, bad⟩ := spoil (O := R.O) (keyRow R.g R.low p 0) c ok
  have began : p.counted.dealt.Began R.g R.O := Reached.began seen
  refine ⟨R.O, R.g, paint p b, last, .replicate 64 0, keyRow R.g R.low p, eO ▸ Honest.hashed fun _ _ => rfl, n, ⟨_, grp, eO ▸ M⟩, began,
    paint_ok b c, ok, curve, un.2.1, un.2.2, liars, fun m => absurd ((old 6 (by rw [n]; decide)).1 m) (by decide),
    (old 7 (by rw [n]; decide)).2 (by decide), ?_⟩
  have t := (decodings R.O R.g h.ok last (.replicate 64 0) (keyRow R.g R.low p)).2 (paint p b) (paint_ok b c) ok curve un.2.1
  revert t
  rcases (paint p b).open R.O R.g last (.replicate 64 0) with ⟨f, N⟩ | t' <;> intro t
  · obtain ⟨m, -, e1, -, t⟩ := t
    cases e1
    have t := (t un.2.2).2
    refine ⟨m, N, rfl, (t 6).2 (.inr (.inl ?_)), (t 7).2 (.inl ((old 7 (by rw [n]; decide)).2 (by decide)))⟩
    exact (show (eighth R.O p last (.replicate 64 0) (keyRow R.g R.low p)).liars R.g = [6] from liars).symm ▸ List.mem_cons_self
  · exact absurd bad ((t.2 un.2.2).1 i)
end Refine.Freshet.Prepare.Unnamed
