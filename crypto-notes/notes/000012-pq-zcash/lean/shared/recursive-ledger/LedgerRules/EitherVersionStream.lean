import LedgerRules.EitherVersionEnd
import LedgerRules.StreamNodeCheck
/-! Mints and the stream for versions of either kind. PS.stream_bind, lane_bind, stream_node read no memo and hold for both. -/
namespace LedgerRules.ChainCircuits.PD
open List TransparentLane PS
theorem marked_found {net Xs ch rows} {o : Ops W4} {P : Par} {Hs : Hist} {c : Cf W4 Bytes} {X : Vs W4} {au vr : W4} {a : Arch W4 (Hs.S W4)} (on : ∀ c, P.off c = false) (off : c.off = 0)
    (dn : c.dn = W4.ofNat) {s n lb hs ms s' x l} {q : Lane.Out Nat} (h : (laneNet net o c).block s n lb hs ms = .ok s') (hx : x ∈ (TransparentLane.reads c).secs ((cutG lb).1, hs, ms))
    (hq : q ∈ TransparentLane.marks (ownRow o P X.s au vr) x.1.2.2) (mx : X ∈ Xs) (r : mintRows c lb hs ⊆ rows) (ml : l ∈ a.leaves)
    (f : ms.map (mintCm o) ⊆ l) : q.kind = 1 ∧ Minted o P X.s au vr (mintRows c lb hs) q (Has o P Hs Xs a ch rows au vr) := by
  obtain ⟨hq, t⟩ := mem_filter.1 hq
  simp only [ownRow, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Option.isSome_iff_exists, minted_iff on] at t
  obtain ⟨k, u, _, rfl, t⟩ := t
  refine ⟨by omega, out_row off h hx hq k, fun i m => ?_⟩
  let g := X.s.mint o P au vr (q.d + 2 ^ 96 * q.kind, i, .ofNat q.w, .ofNat q.v)
  have t : kOf (val o) g.nt.rcm g.nt.pk = .ofNat q.w := t
  refine ⟨congrArg (cmOf (val o) · g.nt.psi g.nt.v) t, ?_⟩
  have lf : g.nt.cm o ∈ l := f (by rw [Note.cm, t, ← rows_ms off dn h]; exact mem_map.2 ⟨_, mem_map_of_mem m, rfl⟩)
  cases e : a.live o P Hs ((pakV o au vr g.j).mkk o P g.nt)
  · exact .inr ⟨g, mem_found.2 ⟨X, mx, .inr ⟨_, r m, (minted_iff on).2 ⟨rfl, t⟩⟩⟩, rfl, mem_flatten.2 ⟨l, ml, lf⟩, e⟩
  · refine .inl (mem_eraseDups.2 (mem_map_of_mem (a := g) (mem_filter.2 ⟨mem_found.2 ⟨X, mx, .inr ⟨_, r m, (minted_iff on).2 ⟨rfl, t⟩⟩⟩, ?_⟩)))
    simp only [accept, on, e, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem]
    exact ⟨rfl, l, ml, lf⟩
/-- SHOWN, PAID, FOUND -/
theorem shown_found {net Xs ch rows} {o : Ops W4} {P : Par} {Hs : Hist} {c : Cf W4 Bytes} {X : Vs W4} {a : Arch W4 (Hs.S W4)} (on : ∀ c, P.off c = false)
    (off : c.off = 0) (dn : c.dn = W4.ofNat) {s n lb hs ms s' x l d sd cd en k} {q : Lane.Out Nat}
    (h : (laneNet net o c).block s n lb hs ms = .ok s') (hx : x ∈ (TransparentLane.reads c).secs ((cutG lb).1, hs, ms)) (m : q ∈ x.1.2.2.outs)
    (sh : X.s.shwM o P d sd cd en k = some (q.kind, q.d, .ofNat q.w)) (mx : X ∈ Xs) (r : mintRows c lb hs ⊆ rows) (ml : l ∈ a.leaves) (f : ms.map (mintCm o) ⊆ l) :
    Minted o P X.s (cd.avk o d sd) (cd.view o sd) (mintRows c lb hs) q (Has o P Hs Xs a ch rows (cd.avk o d sd) (cd.view o sd)) :=
  (marked_found on off dn h hx (shown_marked on sh m) mx r ml f).2
/-- the rule: SHOW and marks of mints use memo version 1's par, whatever the host asks; every reader's list starts with it -/
theorem mint_inl {K Xs} : (.inl (ps1 K) : Vs W4) ∈ .inl (ps1 K) :: Xs ∧ ∀ K' o P au vr m, (ps1 K).minted o P au vr m = (ps1 K').minted o P au vr m := ⟨.head _, fun _ _ _ _ _ _ => rfl⟩
/-- found reads bodies and rows only -/
theorem found_str {W} [DecidableEq W] {o : Ops W} {P} {Xs : List (Vs W)} {au vr ms} (ch : List (Blk W)) : foundD o P Xs au vr ch ms =
    (ch.map (·.flatten.map (·.1))).flatten.flatMap (fun b => Xs.flatMap (·.scan o P au vr b)) ++ ms.flatMap fun m => Xs.filterMap (·.s.minted o P au vr m) := by
  simp only [foundD, ← flatMap_def, flatMap_assoc, flatMap_map]
end LedgerRules.ChainCircuits.PD
#print axioms LedgerRules.ChainCircuits.PD.shown_found
#print axioms LedgerRules.ChainCircuits.PD.found_str
