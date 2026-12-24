import Refine.Nunatak.Proof.Whole.Sem
import Refine.Nunatak.Proof.Game.Still
/-! # A call of a batch that leaves signing's state alone -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Request Sid RState)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Quiet Shrinks after)

variable {Y : Scene} {z z' : Z} {p q : Party} {x x' : nunatak.party.Party} {B B' : Books} {n : ℕ} {s : Code.State} {u u' : U}
/-- The runs of the parties other than p stay at their places, and what they kept and dropped stays. -/
structure Frame (p : Party) (z z' : Z) : Prop where
  stay : ∀ (i : ℕ) (r : ERun), z.runs[i]? = some r → r.party ≠ p → z'.runs[i]? = some r
  back : ∀ r ∈ z'.runs, r.party ≠ p → r ∈ z.runs
  kept : ∀ y ∈ z.kept, y ∈ z'.kept
  dropped : ∀ y ∈ z'.dropped, y.1 ≠ p → y ∈ z.dropped
theorem Frame.refl : Frame p z z := ⟨fun _ _ h _ => h, fun _ h _ => h, fun _ h => h, fun _ h _ => h⟩
theorem Frame.trans {z''} (f : Frame p z z') (g : Frame p z' z'') : Frame p z z'' :=
  ⟨fun i r h d => g.stay i r (f.stay i r h d) d, fun r h d => f.back r (g.back r h d) d, fun y h => g.kept y (f.kept y h),
    fun y h d => f.dropped y (g.dropped y h d) d⟩
theorem Frame.alike (a : Alike z z') : Frame p z z' :=
  ⟨fun _ _ h _ => a.runs ▸ h, fun _ h _ => a.runs ▸ h, fun _ h => a.kept ▸ h, fun _ h _ => a.dropped ▸ h⟩
theorem Frame.named (rq sd) : Frame p z (withName z rq sd) := ⟨fun _ _ h _ => h, fun _ h _ => h, fun _ h => h, fun _ h _ => h⟩
theorem Frame.append (r : ERun) (h : r.party = p) : Frame p z { z with runs := z.runs ++ [r] } :=
  ⟨fun i _ e _ => (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e,
    fun _ m d => (List.mem_append.1 m).resolve_right fun e => d (List.mem_singleton.1 e ▸ h), fun _ h => h, fun _ h _ => h⟩
theorem Frame.setRun {i} {r r' : ERun} (hr : z.runs[i]? = some r) (h : r.party = p) (h' : r'.party = p) :
    Frame p z (z.setRun i r') := by
  refine ⟨fun j a e d => ?_, fun a m d => ?_, fun _ h => h, fun _ h _ => h⟩
  · have : i ≠ j := fun w => d (by subst w; rw [hr] at e; cases e; exact h)
    exact (List.getElem?_set_ne this).trans e
  · exact (List.mem_or_eq_of_mem_set m).resolve_right fun e => d (e ▸ h')
theorem Frame.drop (plan) : Frame p z (z.drop p plan) :=
  ⟨fun _ _ h _ => h, fun _ h _ => h, fun _ h => h, fun y m d => (List.mem_append.1 m).resolve_right fun e => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 e; exact d rfl⟩
theorem Frame.done (f : Frame p z z') (d : q ≠ p) {sid} : Done z' q sid ↔ Done z q sid := by
  constructor
  · rintro ⟨r, m, a, b⟩; exact ⟨r, f.back r m (a ▸ d), a, b⟩
  · rintro ⟨r, m, a, b⟩
    obtain ⟨i, e⟩ := List.getElem?_of_mem m
    exact ⟨r, List.mem_of_getElem? (f.stay i r e (a ▸ d)), a, b⟩
theorem AtStage.frame (f : Frame p z z') (d : q ≠ p) {w t} (h : AtStage Y q x z w t) : AtStage Y q x z' w t := by
  unfold AtStage at h ⊢
  split at h
  · trivial
  · obtain ⟨a, b, c, r, e, g, k⟩ := h; exact ⟨a, b, c, r, f.stay _ r e (g ▸ d), g, k⟩
  · obtain ⟨a, b, c, r, e, g, k⟩ := h; exact ⟨a, b, c, r, f.stay _ r e (g ▸ d), g, k⟩
  · obtain ⟨a, b, c, c', r, e, g, k⟩ := h; exact ⟨a, b, c, c', r, f.stay _ r e (g ▸ d), g, k⟩
  · obtain ⟨a, b, c, r, e, g, k⟩ := h; exact ⟨a, b, c, r, f.stay _ r e (g ▸ d), g, k⟩
  · exact h.elim
theorem Placed.frame (h : Placed Y q x B z) (d : q ≠ p) (f : Frame p z z') (a : B'.stage q = B.stage q) (b : B'.seen q = B.seen q)
    (c : ∀ y, y.2 = q → (y ∈ B'.notes.kept ↔ y ∈ B.notes.kept)) (e : B'.notes.party q = B.notes.party q) : Placed Y q x B' z' := by
  refine ⟨a ▸ h.stage.frame f d, b ▸ h.seen, fun r m g sid hs => ?_, fun y m g => ?_, fun m hm sp => ?_⟩
  · obtain ⟨k₁, k₂⟩ := h.runs r (f.back r m (g ▸ d)) g sid hs
    exact ⟨b ▸ k₁, (c _ rfl).trans (k₂.trans (f.done d (sid := sid)).symm)⟩
  · obtain ⟨sid, k₁, k₂, k₃⟩ := h.kept y ((c y g).1 m) g
    exact ⟨sid, b ▸ k₁, k₂, (f.done d).2 k₃⟩
  · obtain ⟨sid, ρ, g, k₁, k₂, k₃, k₄⟩ := h.takes m (e ▸ hm) sp
    exact ⟨sid, ρ, g, k₁, k₂, f.kept _ k₃, fun w => k₄ (f.dropped _ w d)⟩
theorem inv_ground {O c K G G' g N st} (I : Code.Inv O c K G g N st) (h : G' st) : Code.Inv O c K G' g N st :=
  { I with holds := fun p hp => { I.holds p hp with ground := h } }
/-- **A quiet call** of p: signing's state, the names, the links and the finished batches stay. -/
theorem Joint.quiet (J : Joint Y n s B u) (hp : Honest Y.c p) (hx : s.party p = some x)
    (T : Tracks Y.C.O Y.K p x' B'.notes u.1.2.proto) (Q : Quiet p B.notes B'.notes)
    (ap : B'.notes.approvals p = B.notes.approvals p) (sh : Shrinks p B.notes B'.notes)
    (proto : u'.1.2.proto = u.1.2.proto) (G : Ground Y u'.1.1 s.names s.link u.1.2.proto) (R : Runs Y u'.1.1)
    (len : B'.runs = u'.1.1.runs.length) (full : ∀ r ∈ u'.1.1.runs, Full r) (f : Frame p u.1.1 u'.1.1)
    (others : ∀ q ≠ p, B'.stage q = B.stage q ∧ B'.seen q = B.seen q) (own : Placed Y p x' B' u'.1.1)
    (count : (B'.seen p).length ≤ n + 1) (reached : Reached Y.calling x') :
    Joint Y (n + 1) (after s p [] [] x x' (s.approvals p) s.signs) B' u' := by
  have H := J.signing.holds p hp
  have I := Code.inv_quiet J.signing hp hx (H.after hx T Q.fixed.1 Q.fixed.2.1 Q.fixed.2.2.2 (ap ▸ H.approvals)
    ⟨fun b hb => H.known.1 b (sh.batches b hb), fun m hm => by
      obtain ⟨m₀, a, e⟩ := sh.nonces m hm; exact e ▸ H.known.2 m₀ a⟩) Q
  refine ⟨proto ▸ inv_ground I G, ⟨R, len⟩, fun q hq => ?_, full, ⟨J.count.1.trans (Nat.le_succ _), fun q => ?_⟩,
    fun q y hy => ?_⟩
  · by_cases d : q = p
    · subst d; simpa [Code.after] using own
    have := J.placed q hq
    have e : (after s p [] [] x x' (s.approvals p) s.signs).party q = s.party q := by simp [Code.after, d]
    rw [e]
    split at this
    · exact this.frame d f (others q d).1 (others q d).2 (fun _ _ => by rw [Q.fixed.2.2.2]) (Q.others q d).1
    · exact (others q d).1.trans this
  · by_cases d : q = p
    · exact d ▸ count
    · rw [(others q d).2]; exact (J.count.2 q).trans (Nat.le_succ _)
  · by_cases d : q = p
    · subst d; obtain rfl : x' = y := by simpa [Code.after] using hy
      exact reached
    · exact J.reached q y (by simpa [Code.after, d] using hy)

end Refine.Nunatak.Whole
