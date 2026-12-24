import Refine.FrazilRobust.Proof.Coordinator.Passed
import Refine.FrazilRobust.Proof.Certificate
import Refine.SeedEngineFirm.Proof.Sketch
import Refine.SeedEngineFirm.Proof.Claiming.Lengths
/-! # Groups of open elements, digests and the preface of a dispute -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem flat_within {α γ : Type} {l : List α} {f : α → List γ} {n m : ℕ} (h : ∀ x ∈ l, (f x).length ≤ n) (k : l.length ≤ m) : (l.flatMap f).length ≤ m * n := by
  refine le_trans ?_ (Nat.mul_le_mul_right n k)
  rw [List.length_flatMap]
  simpa using List.sum_le_card_nsmul (l.map fun x => (f x).length) n fun y m => by obtain ⟨x, k, rfl⟩ := List.mem_map.1 m; exact h x k
omit X in
theorem counts_le (z : List Sheaf) : (countsOf z).1 + (countsOf z).2 ≤ (z.map (·.count + 1)).sum := by
  induction z with
  | nil => simp [countsOf]
  | cons b z ih => by_cases c : OverP b.kind <;> simp [countsOf, c] at ih ⊢ <;> omega
theorem bunches_spec (G : Ground g t) (hr : IsCourse r c) (hc : Ended g c) (x : story.Quarrel) (hx : FitFeud c (feud x)) :
    story.Story.bunches r.story g x.height ⦃ v => v.val.map sheaf = c.tale.sheaves g.profile c.opened ⦄ := by
  have w := hc.1.sizes; have Q := hr.reads
  have := (((tales_holds G.words).2.2 r.story).2.2.1 (by rw [Q.tale]; omega) x.height).2 g G.robust
  rwa [Q.tale, show x.height.val = c.opened from hx.1] at this
theorem counts_spec (G : Ground g t) (hc : Ended g c) (v : Slice story.Bunch) (hv : v.val.map sheaf = c.tale.sheaves g.profile c.opened) :
    story.counts v ⦃ n => let z := countsOf (c.tale.sheaves g.profile c.opened); nats n.val = [z.1, z.2] ∧ z.1 + z.2 < 2 ^ 12 ⦄ := by
  have := sheaves_small G.robust hc
  have k := ((opens_holds G.words).2.1 v (by rw [hv]; omega)).1
  rw [hv] at k
  exact spec_mono k fun _ k => ⟨k, (counts_le _).trans_lt this⟩
/-- The count in a ring and the digest of a pair. -/
theorem on_bind {γ : Type} (G : Ground g t) (hr : IsCourse r c) (hc : Ended g c) (x : story.Quarrel) (hx : FitFeud c (feud x)) (j l ring : Usize)
    (h2 : ring.val < 2) {k : Usize → Digest → Result γ} {post}
    (h : ∀ n on, (bytes on.val, n.val) = Office.signedOn g c (feud x) j.val l.val ring.val → n.val < 2 ^ 12 → k n on ⦃ post ⦄) :
    (do
      let v ← story.Story.bunches r.story g x.height
      let a ← story.counts v.deref
      let count ← Array.index_usize a ring
      let on ← story.Quarrel.digest x g.kid (j, l) ring count
      k count on) ⦃ post ⦄ := by
  step with bunches_spec G hr hc x hx as ⟨v, hv⟩
  step with counts_spec G hc v.deref (by rwa [deref_val]) as ⟨u, hu, lt⟩
  step as ⟨n, hn⟩
  step with ((tags_holds G.words g.kid g.kid ring j l n 0#u8).2.2.2.2 x).2.2 as ⟨on, hon⟩
  have := map_at! hu ring.val (by simpa using h2)
  have en : n.val = if ring.val = 0 then (countsOf (c.tale.sheaves g.profile c.opened)).1 else (countsOf (c.tale.sheaves g.profile c.opened)).2 := by
    rw [hn, this]
    rcases (show ring.val = 0 ∨ ring.val = 1 by omega) with e | e <;> simp [e]
  refine h n on ?_ (by split at en <;> omega)
  rw [Office.signedOn, hx.1, ← en, hon]
omit X in
theorem rings_spec (ring : Usize) (h : ring.val < 2) : Array.index_usize story.RINGS ring ⦃ x => x = sketchRing ring.val ⦄ := by
  step as ⟨x, hx⟩
  rcases (show ring.val = 0 ∨ ring.val = 1 by omega) with e | e <;> simp [hx, e, story.RINGS, sketchRing]
omit X in
theorem preface_le (hr : IsCourse r c) (hc : Ended g c) (x : Feud) (hx : FitFeud c x) (ring : ℕ) :
    (prefaceOf c.tale c.picks c.mu c.coin c.digests x ring).length < 2 ^ 16 := by
  have w := hc.1.sizes; have Q := hr.reads; have n := hc.1.names; have s := hc.1.tale.2.2.1
  have a : (c.digests.flatMap fun a => a.1 ++ nameBytes 64 a.2).length ≤ 16 * 130 := flat_within (fun a m => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (Q.digests ▸ m)
    have := nameBytes_le 64 (ident y.2)
    simp at this ⊢; omega) (by omega)
  have b : (c.tale.steps.zipIdx.flatMap fun s => le 1 s.1.masked ++ ((c.picks.drop (c.tale.maskedIn s.2)).take s.1.masked).flatMap (challengeBytes ·.pick) ++
      (if s.2 = 0 then c.tale.shown else []) ++ pack 49 ((c.tale.numbers.drop (c.tale.releasedIn s.2)).take s.1.released)).length ≤ 32 * 1000 :=
    flat_within (fun y _ => by
      have : (((c.picks.drop (c.tale.maskedIn y.2)).take y.1.masked).flatMap (challengeBytes ·.pick)).length ≤ 16 * 52 := flat_within (fun p m => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take m))
        have := ((List.forall₂_iff_get.1 Q.picks).2 i (Q.picks.length_eq ▸ hi) hi).2.2.2.1
        simp only [List.get_eq_getElem] at this
        simp [challengeBytes, ← this]) (by simp; omega)
      have : (if y.2 = 0 then c.tale.shown else []).length ≤ 64 := by split <;> [split at s; simp] <;> omega
      have : ((c.tale.numbers.drop (c.tale.releasedIn y.2)).take y.1.released).length ≤ 16 := by simp; omega
      simp only [List.length_append, le_length, pack]; omega) (by simp; omega)
  have := nameBytes_le 64 c.coin; have := hx.2.2
  simp only [prefaceOf, List.length_append, le_length] at *
  omega
theorem preface_spec (G : Ground g t) (hr : IsCourse r c) (hc : Ended g c) (x : story.Quarrel) (ring : Usize) :
    certificate.preface (r.story, r.picks.deref) (r.mu, r.coin, r.digests.slice) x ring ⦃ v =>
      bytes v.val = prefaceOf c.tale c.picks c.mu c.coin c.digests (feud x) ring.val ⦄ := by
  have w := hc.1.sizes; have Q := hr.reads; have n := hc.1.names; have s := hc.1.tale.2.2.1
  have l : r.digests.val.length = c.digests.length := by simp [← Q.digests]
  have := (prefaces_holds G.words r.story x (by rw [Q.tale]; omega)).2 r.picks.deref c.picks r.mu r.coin r.digests.slice ring (by rw [deref_val]; exact Q.picks)
    (by rw [Q.tale]; omega) (Q.tale ▸ hc.1.tale.1.numbers) (by rw [Q.tale]; split at s <;> omega) (show r.digests.val.length < _ by omega)
  rwa [Q.tale, Q.mu, Q.coin, show r.digests.slice.val.map _ = _ from Q.digests] at this

end Refine.FrazilRobust.Proof.Bureau
