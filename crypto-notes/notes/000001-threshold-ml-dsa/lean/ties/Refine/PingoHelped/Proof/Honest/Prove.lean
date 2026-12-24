import Refine.PingoHelped.Proof.Honest.Base
import Refine.PingoHelped.Proof.Honest.Zero
import Refine.PingoHelped.Proof.Honest.Answer
import Refine.PingoHelped.Proof.Honest.Commit
import Refine.PingoHelped.Proof.Low.Derive
import Refine.Pingo.Proof.Plays.Trees
import Refine.Pingo.Proof.Plays.Check
import Pingo.Game.Honest.Seats
/-! # An honest proof passes -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

open Refine.Pingo.Signer (sizes leafOf entryWidths publicOf)
open _root_.Pingo.Relation (Entry)
namespace Hz
open Ho
theorem trees (nm leaf) : (∀ d p, Pl.treeF nm leaf d p = Honest.treeOf (Pl.node nm) leaf d p) := fun d => by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih => exact fun p => by rw [Pl.treeF, Honest.treeOf, ih, ih]
theorem paths (nm leaf) : ∀ n d p, Pl.pathF nm leaf n d p = Honest.pathOf (Pl.node nm) leaf n d p
  | 0, _, _ => rfl
  | n + 1, d, p => by rw [Pl.pathF, Honest.pathOf, trees, paths nm leaf n]
theorem climbs (nm) : ∀ l p x, Pl.climbF nm p x l = Honest.climbOf (Pl.node nm) p x l
  | [], _, _ => rfl
  | _ :: l, _, _ => by rw [Pl.climbF, Honest.climbOf, climbs nm l]
theorem climb_root (K : Pingo.Signer Γ) (nm l k) (h : k < K.size) :
    climb (Pingo.nodeOf nm) (2 ^ K.depth + k) (l.getD k 0) (K.pathOf nm l k) = pure (K.root nm l) := by
  have lt : k < 2 ^ K.depth := h.trans_le (Nat.le_pow_clog (by norm_num) _)
  have := Honest.climb_path (Pl.node nm) (leavesAt l K.depth) K.depth 0 (2 ^ K.depth + k)
  rw [Nat.zero_add, show (2 ^ K.depth + k) / 2 ^ K.depth = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)] at this
  rw [Pl.climb_pure, Pl.pathOf_eq, Pl.root_eq, climbs, paths, trees, ← this, Honest.treeOf, leavesAt, Nat.add_sub_cancel_left]
theorem fix_fn (d : Dig) : fix 64 (ofFn d) = d := funext fun i => by
  rw [fix, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
theorem eats_entries (hr : Γ.row ∈ rows) (v : Entry → ℤ) (h : ∀ e, Relation.Fits (e.size + Γ.row.extra) (v e)) :
    Eats (signed (entryWidths Γ)) (putSigned (entryWidths Γ) (order v)) (order v) := by
  have ex := (by decide : ∀ r ∈ rows, 1 ≤ r.extra) _ hr
  refine (Eats.take (putSigned_length _ _)).bind1 (.orElse ((getSigned_iff _ _ _ fun n hn => ?_).2 ⟨by simp [entryWidths, sizes, order_length], fun i hi => ?_, rfl⟩))
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hn; omega
  · obtain ⟨e, rfl⟩ := index_onto i (by simpa [entryWidths, sizes, order_length] using hi)
    rw [order_get, show entryWidths Γ = order fun e => e.size + Γ.row.extra by simp [entryWidths, sizes, order], order_get]
    exact h e
theorem orElse_ok {β : Type} {e} {x : Option β} {s a s'} (h : (orElse e x s).run = some (.ok (a, s'))) : x = some a := by
  rw [run_orElse] at h
  cases x <;> cases h
  rfl
theorem need_ok {c : Prop} {e s z} (h : (need c e s).run = some (.ok z)) : c := by
  rw [run_need] at h
  by_contra n; rw [if_neg n] at h; cases h
theorem check_eats (hr : Γ.row ∈ rows) (K : Signer Γ) (O x tr) (m : List Roots) (b own ct k hash o) (a : Slot Γ) {salt : Bytes} {path : List Dig} {v : Entry → ℤ} {u : List F} {w}
    (ls : salt.length = 32) (lp : path.length = K.depth) (fits : ∀ e, Relation.Fits (e.size + Γ.row.extra) (v e)) (lu : u.length = 19)
    (top : climb (Pingo.nodeOf (input x.pid [b, K.party (K.seat b a)])) (2 ^ K.depth + k) (fix 64 (leafName (input x.pid [b, K.party (K.seat b a)]) k salt
      ((order v).take 258))) path = pure (fix 64 (m[(K.seat b a).val]!).2[b]!))
    (tw : K.seat b a = K.j ∧ (∃ y ∈ own, y.twist = w) ∨ K.seat b a ≠ K.j ∧ O.twist tr b k (K.party (K.seat b a)) = some w ∧ O.void w = false) :
    Eats (K.check O x tr m b own ct k hash o a (salt ++ path.flatMap ofFn ++ putSigned (entryWidths Γ) (order v) ++ u.flatMap putF)) []
      (checkPoint Γ.row (publicOf O (Common.sampleInBall fun i => Fips204.real.H hash i.val) w o) (statement (input x.pid [b, K.party (K.seat b a)]) ct k hash)
        (Relation.points Γ.places (K.seat b a) (K.masks x.pid b ct k a) ⟨fun t => ((m[(K.seat b a).val]!).1[K.turn b]!)[t.val]!,
          fun e => (order v)[e.index]!, fun e => (order v)[e.index]!⟩ K.j) (order v) u
        ((range 19).map fun i => Γ.places.point (without (K.seat b a) (K.foldPieces ct k (K.seat b a) i)) K.j)) := by
  have e1 := eats_list (p := take 64) (path.map ofFn) id (fun _ h => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; exact .take List.length_ofFn) (n := K.depth) (by rw [List.length_map, lp])
  rw [List.flatMap_id, ← List.flatMap_def] at e1
  have e3 := eats_list (p := element') _ putF (fun x _ => .element x) lu
  unfold Signer.check
  rw [List.append_assoc, List.append_assoc]
  refine (Eats.within ((Eats.take ls).bind (e1.bind ((eats_entries hr v fits).bind e3.last)))).bind0 ((Eats.need ?_).bind0 ?_)
  · rw [List.map_map, show fix 64 ∘ ofFn = (id : Dig → Dig) from funext fix_fn, List.map_id]; exact top
  · rcases tw with ⟨e, y, rfl, rfl⟩ | ⟨e, h1, h2⟩
    · rw [if_pos e]; exact (Eats.pure _).bind0 (.pure _)
    · rw [if_neg e]; exact (Eats.ends h1).bind0 ((Eats.need h2).bind0 ((Eats.pure _).bind0 (.pure _)))
end Hz
open Hz Ho

theorem proofsPass : ProofsPass := by
  intro Γ C O pid tr b a x m leaves tries ct picks sent request out π t part c n z p K nm r y hr hx e hpart hpick hz salt rot chal kap root leaf honest
  unfold Signer.prove at e
  obtain ⟨part', _, e1, e⟩ := bind_ok e
  obtain rfl : part' = part := Option.some.inj ((orElse_ok e1).symm.trans hpart)
  obtain ⟨k, _, e2, e⟩ := bind_ok e
  have lk : k < K.size := by
    obtain ⟨_, _, -, e2⟩ := bind_ok e2
    obtain ⟨_, _, e3, e2⟩ := bind_ok e2
    cases e2; exact need_ok e3
  obtain ⟨o, _, -, e⟩ := bind_ok e
  obtain ⟨_, _, -, e⟩ := bind_ok e
  obtain ⟨s, _, e3, e⟩ := bind_ok e
  obtain rfl : s = a := Option.some.inj ((orElse_ok e3).symm.trans (slot_seat C hr b a))
  obtain ⟨⟨c', n'⟩, _, e4, e⟩ := bind_ok e
  obtain ⟨_, _, -, e⟩ := bind_ok e
  obtain ⟨w, _, -, e⟩ := bind_ok e
  obtain ⟨z', _, e5, e⟩ := bind_ok e
  obtain ⟨val, _, e6, e⟩ := bind_ok e
  obtain ⟨_, _, e7, e⟩ := bind_ok e
  rw [hx] at e e6 e7
  cases e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((orElse_ok e4).symm.trans hpick))
  obtain rfl : z' = z := Option.some.inj ((orElse_ok e5).symm.trans hz)
  have fits := need_ok e7
  have ev := orElse_ok e6
  unfold Squares.Secrets.entries at ev
  split at ev
  swap
  · cases ev
  rename_i pass
  have meets := (Squares.meets Γ.row _ _ (tuned _ hr).1.deviation honest pass).1
  have ev := Option.some.inj ev
  set P := publicOf (O p) y w sent[k]! with hP
  set v := val.masked r with hv
  have holds : Relation.Holds Γ.row P (val.map Int.cast : Relation.Shared F) := fun ρ => by
    have := (Relation.maps ℤ F (Int.castRingHom F) Γ.row P val 0 0).1 ρ
    exact this.1.trans ((congrArg _ (ev ▸ meets ρ)).trans this.2.symm)
  have pts := Relation.pointsShare _ _ F Γ.places p (K.masks pid b ct k s) v
  rw [show Relation.values p (K.masks pid b ct k s) v = val from Relation.undone _ _ p _ val (ev ▸ rfl)] at pts
  obtain ⟨lv, sh⟩ := shares_zero Γ.places Γ.row P (statement nm ct k ((bytes c'.c_tilde.val).take 48)) (order (Sum.elim v.leaf v.later)) _ holds _ pts
    (fun i => value (without p (K.foldPieces ct k p i))) (fun j i => Γ.places.point (without p (K.foldPieces ct k p i)) j)
    fun i => (Seeds.knownTo _ _ F Γ.places p _).1
  refine ⟨_, sh, fun q own ho => ?_⟩
  clear e1 e2 e3 e4 e5 e6 e7
  have top : climb (Pingo.nodeOf nm) (2 ^ K.depth + k) (fix 64 (leafName nm k z'.salt ((order (Sum.elim v.leaf v.later)).take 258))) (K.pathOf nm leaves k) =
      pure (fix 64 (m[p.val]!).2[b]!) := by
    have : v.leaf = fun e => leafOf z'.fixed e - e.centre + r.leaf e := funext fun e => by rw [hv, ← ev]; cases e <;> rfl
    rw [Pl.leaf_part, this, root, fix_fn, ← climb_root K.toSigner nm leaves k lk, leaf]
  have sent' : (⟨fun t => ((m[p.val]!).1[K.turn b]!)[t.val]!, fun e => (order (Sum.elim v.leaf v.later))[e.index]!,
      fun e => (order (Sum.elim v.leaf v.later))[e.index]!⟩ : Relation.Sent) = v := by
    refine congr (congr (congrArg Relation.Sent.mk (funext fun t => ?_)) (funext fun e => order_get _ (.inl e))) (funext fun e => order_get _ (.inr e))
    rw [kap, ofFn_get]
    exact congrArg (· + r.kappa t) (congrFun (congrArg Relation.Shared.kappa ev) t)
  have pub : publicOf (O q) (Common.sampleInBall fun i => Fips204.real.H ((bytes c'.c_tilde.val).take 48) i.val) w sent[k]! = P := by
    rw [hP, chal, Pingo.Signer.publicOf, Pingo.Signer.publicOf, (rot q).2.2]
  have go := check_eats hr (C.at q) (O q) (x q) tr m b own ct k ((bytes c'.c_tilde.val).take 48) sent[k]! s (w := w) salt
    (path := K.pathOf nm leaves k) (by rw [Pl.pathOf_eq, Pl.pathF_length]; rfl) (v := Sum.elim v.leaf v.later) (Sum.rec fits.1 fits.2) lv (by rw [hx]; exact top)
    ((Classical.em (p = q)).imp (fun e => ⟨e, _, ho e.symm, rfl⟩) fun e => ⟨e, (rot q).1, (rot q).2.1⟩)
  rw [pub, hx] at go
  erw [sent'] at go
  exact go []

end Refine.PingoHelped
