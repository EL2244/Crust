import Refine.MoulinMajorityFull.Proof.StartStore
import Refine.MoulinMajorityFull.Proof.TaskParties
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Refine.MoulinMajorityFull.Code
variable {G : Setup} {X : Tables} {r : Saved} {j : Party G}
attribute [local irreducible] pack unpack

structure Saved.At (r : Saved) (j : Party G) (keys : Party G → Bytes) : Prop where
  count : committeeSize r.committee = #(G.members (G.committee j))
  party : r.party = G.point j
  pairs : ∀ i ∈ G.members (G.committee j), i ≠ j → r.pair (G.point i) = keys i

theorem Saved.pairs_row (r : Saved) : ∀ (m a : ℕ), (List.range' (a + 1) m).flatMap r.pair = (r.keys.drop (64 * a)).take (64 * m)
  | 0, _ => by simp
  | m + 1, a => by
    rw [List.range'_succ, List.flatMap_cons, pairs_row r m (a + 1), Saved.pair, Nat.add_sub_cancel,
      show 64 * (m + 1) = 64 + 64 * m by omega, List.take_add, List.drop_drop, show 64 * a + 64 = 64 * (a + 1) by omega]
theorem Saved.At.others (ok : G.Ok) (close : Gapless G) (fits : r.Fits) {keys} (h : r.At j keys) :
    r.others = (((G.members (G.committee j)).sort (· ≤ ·)).filter (· ≠ j)).flatMap keys := by
  have hs := fits.party
  have hk := fits.keys
  have own : j ∈ G.members (G.committee j) := by simp [Setup.members]
  have e1 : (((G.members (G.committee j)).sort (· ≤ ·)).filter (· ≠ j)).flatMap keys =
      ((partyPoints (G.members (G.committee j))).filter (· ≠ r.party)).flatMap r.pair := by
    rw [partyPoints, List.filter_map, List.flatMap_map, List.filter_congr (q := (fun x => decide (x ≠ r.party)) ∘ G.point) fun i hi => ?_]
    · refine List.flatMap_congr fun i hi => ?_
      obtain ⟨m, c⟩ := List.mem_filter.1 hi
      exact (h.pairs i (by simpa using m) fun e => by simp [e, h.party] at c).symm
    · simp only [Function.comp, h.party, decide_eq_decide]
      exact ((ok.2 _).1.injOn.eq_iff (by simpa using hi) own).not.symm
  have e2 : List.range' 1 (committeeSize r.committee) = List.range' 1 (r.party - 1) ++ r.party :: List.range' (r.party + 1) (committeeSize r.committee - r.party) := by
    rw [← List.range'_succ, show r.party = 1 + 1 * (r.party - 1) by omega, Nat.add_sub_cancel_left, Nat.one_mul, List.range'_append_1]
    congr 1; omega
  rw [e1, partyPoints_on ok close, ← h.count, e2, List.filter_append, List.filter_cons_of_neg (by simp),
    List.filter_eq_self.2 fun x hx => by rw [List.mem_range'_1] at hx; simp; omega,
    List.filter_eq_self.2 fun x hx => by rw [List.mem_range'_1] at hx; simp; omega, List.flatMap_append, r.pairs_row _ 0,
    r.pairs_row, Saved.others, List.take_of_length_le (l := r.keys.drop (64 * r.party)) (by rw [List.length_drop]; omega)]
  rfl
theorem storedAt_saved (ok : G.Ok) (close : Gapless G) (fits : r.Fits) {d : Duty G} {key : KeyInfo} {H : Here G} (h : r.At H.l.party H.keys)
    (called : r.called = H.l.digest) (roster : r.committee = d.committee) (point : r.party = d.point) (rho : r.rho = key.rho) (T : r.t = key.t)
    (origin : r.origin = d.origin) : storedAt X d key r.share H = ⟨X.hashed "cohort" [r.committee], r.bytes X, (r.report X).write⟩ := by
  rw [Saved.bytes, Saved.parts, h.others ok close fits, Saved.report, called, roster, point, rho, T, origin]
  rfl
end Refine.MoulinMajorityFull
