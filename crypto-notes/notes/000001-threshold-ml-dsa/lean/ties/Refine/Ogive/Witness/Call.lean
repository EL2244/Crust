import Refine.Ogive.Statement
import Refine.Ogive.Statement.Calls
import Refine.Ogive.Witness.Call.Flags
import Refine.Ogive.Witness.Pick
/-! # The translated calls reach a response -/
noncomputable section
namespace Refine.Ogive.Witness.Call
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
set_option maxRecDepth 100000
open ogive

/-- The vector with the bytes b. -/
def toVec (b : Bytes) : alloc.vec.Vec U8 := if h : b.length ≤ Usize.max then .from (unbytes b) (by simpa using h) else alloc.vec.Vec.new U8
theorem toVec_bytes {b : Bytes} (h : b.length ≤ 2 ^ 30) : bytes (toVec b).deref.val = b := by
  have := usize_big
  rw [deref_val, toVec, dif_pos (by omega)]; simp
theorem array_of (N : Usize) (b : Bytes) (h : b.length = N.val) : ∃ a : Array U8 N, bytes a.val = b :=
  ⟨.from (unbytes b) (by simpa using h), by simp⟩
theorem gives {α β : Type} {R : α → β → Prop} {m : Result (Res α)} {y : Step β} {b : β} (h : m ⦃ r => Gave R r y ⦄) (e : y = .ok b) :
    ∃ a, m = ok (.Ok a) ∧ R a b := by
  obtain ⟨r, er, hr⟩ := spec_imp_exists h
  subst e
  cases r
  exacts [⟨_, er, hr⟩, hr.elim]
theorem moves {σ τ α β : Type} {S : σ → τ → Prop} {R : α → β → Prop} {m : Result (Res α × σ)} {y : τ × Step β} {K : τ} {b : β}
    (h : m ⦃ r x => Moves S R y r x ⦄) (e : y = (K, .ok b)) : ∃ a x, m = ok (.Ok a, x) ∧ R a b ∧ S x K := by
  obtain ⟨⟨r, x⟩, er, hr⟩ := spec_imp_exists h
  subst e
  cases r
  exacts [⟨_, _, er, hr.1, hr.2⟩, hr.1.elim]
theorem data_short {rho B t} (h : Keyed pairs rho B) : (described pairs).length ≤ 2 ^ 30 ∧ (data pairs rho t).length ≤ 2 ^ 30 := by
  have a : (described pairs).length = 10376 := by decide +kernel
  have b : pairs.publicLen ≤ 2 ^ 20 := by rw [Terms.publicLen, h.blocks]; simp [Terms.parties, Terms.idsLen, pairs, List.range']
  have c : (pairs.parties.map pairs.certLen).sum ≤ 2 ^ 20 := by
    refine (List.sum_le_card_nsmul _ (2 ^ 14) fun x hx => ?_).trans (by simp [Terms.parties, pairs])
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    have : (pairs.held j).length ≤ 2 := h.blocks ▸ List.length_filter_le _ _
    rw [Terms.certLen, Terms.secretLen, show pairs.boxedKeys = 4 from rfl]; omega
  refine ⟨by omega, ?_⟩
  simp only [data, List.length_append, le_length, ones_length, published_length h, a]; omega
theorem called (recovers : Recovers) (makes : Makes) (keeps : Keeps) : Called := by
  obtain ⟨rho, B, t, ctx, msg, x, l1, ex, lc, lm, lx, hx, steer⟩ := pick_pairs
  have key : Keyed pairs rho B := ⟨pairs_tame, rfl, l1, ex⟩
  let _ := outside
  obtain ⟨-, KC⟩ := recovers toy computes
  obtain ⟨R, T, MC⟩ := makes toy computes
  obtain ⟨K, BC, LC, -, CC⟩ := keeps toy computes
  obtain ⟨s, e0, g0, i0, p0⟩ := recover_toy (t := t) key (i := 1) (by simp [Terms.parties, pairs]) serves.2.2
  have hs : First s := ⟨by rw [g0]; rfl, by rw [g0]; rfl, i0, p0⟩
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.1 (steer s.g (by rw [hs.τ]; decide) (by rw [hs.τ]; rfl) (by rw [g0]; rfl) (by rw [g0]; rfl)
    (by rw [g0]; simp [Group.t, grp]))
  rw [hs.τ] at hpk
  obtain ⟨m, _, G, e1, m1, m2, hG, e2⟩ := pool_toy hs
  obtain ⟨y, _, e4⟩ := commit_toy hs hG [ones 16]
  obtain ⟨_, e5⟩ := open_toy (G := G) hs [⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩] [ones 16] ⟨lx, hx⟩
  have e6 := take_toy (G := G) hs (some (ones 32)) [⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩] [ones 16] ⟨lx, hx⟩
  obtain ⟨_, e7⟩ := list_toy (G := G) hs (ones 64) (pairs.row.opened x) [⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩] [ones 16] lc msg
  obtain ⟨ch, far, d, _, e8⟩ := flags_toy hs hG (ones 64) _ y ⟨0, 0, 0⟩ [ones 16] hpk
  obtain ⟨_, r, e9, lr⟩ := call_toy (s := s) (G := G) (some (ones 32)) (muOf s.g.tr ctx msg)
    ⟨ones 16, 15, 0, ones 64, pairs.row.opened x, [⟨y, ⟨0, 0, 0⟩, fun _ _ => 0⟩]⟩ (zeros 64) d (.new (ones 64)) ch far pk [ones 16]
  obtain ⟨s1, s2⟩ := data_short (t := t) key
  have ls := (sums_toy hs ⟨lx, hx⟩).1
  have lh : head.length = 19 := by decide
  have lq : (request ctx msg).length ≤ 2 ^ 30 := by simp [request, listRequest, poolNames]; omega
  obtain ⟨sd, hsd⟩ := array_of 32#usize (seed 1) rfl
  obtain ⟨fr, hfr⟩ := array_of 96#usize fresh rfl
  obtain ⟨a, c0, ha⟩ := gives (KC.recover sd (toVec (described pairs)).deref (toVec (data pairs rho t)).deref)
    (by rw [hsd, toVec_bytes s1, toVec_bytes s2, e0])
  obtain ⟨⟨u, r0⟩, c1, hu, -⟩ := gives (MC.toss a s (toVec (order pairs 15).bytes).deref fr ha)
    (by rw [hfr, toVec_bytes (by decide), e1])
  obtain ⟨made, c2, hp⟩ := gives (MC.step u m a s (toVec (List.replicate 192 1)).deref hu ha (fun _ => hs.τ.trans m1.symm)
    (fun r hr => by rw [m2] at hr; cases hr)) (by rw [toVec_bytes (by simp), e2])
  rcases made with _ | p
  · exact hp.elim
  replace hp : IsPool m.τ p (pool G 0 none) := hp
  obtain ⟨k0, c3, h0⟩ := spec_imp_exists (BC.new a s ha)
  obtain ⟨_, k1, c4, -, h1⟩ := moves (BC.keep k0 _ _ p _ h0 hp fun _ => m1.trans hs.τ.symm) (keep_toy hs)
  obtain ⟨r1, k2, c5, -, h2⟩ := moves (BC.commit k1 _ (toVec head).deref h1) (by rw [toVec_bytes (by omega), e4])
  obtain ⟨r2, k3, c6, -, h3⟩ := moves (BC.open k2 _ (toVec (head ++ ones 256 ++ sums x ++ zeros 32)).deref h2)
    (by rw [toVec_bytes (by simp [lh, ls]), e5])
  obtain ⟨_, k4, c7, -, h4⟩ := moves (BC.take k3 _ (toVec (head ++ ones 192)).deref h3) (by rw [toVec_bytes (by simp [lh]), e6])
  obtain ⟨r3, k5, c8, -, h5⟩ := moves (LC.approve k4 _ (toVec (request ctx msg)).deref a.g.did a.g.gid a.i p.set (toVec ctx).deref (toVec msg).deref h4
    (by rw [Slice.length, ← bytes_length, toVec_bytes lq]; exact lq))
    (by rw [toVec_bytes lq, toVec_bytes (by omega), toVec_bytes (by omega), ha.group.names.1, ha.group.names.2.1, ha.party.1, hs.gid, hp.set.2.1]; exact e7)
  obtain ⟨r4, k6, c9, -, h6⟩ := moves (CC.flags k5 _ (toVec (ones 16 ++ [0, 1] ++ zeros 64)).deref h5) (by rw [toVec_bytes (by simp), e8])
  obtain ⟨r5, k7, c10, same, -⟩ := moves (CC.call k6 _ (toVec (ones 16 ++ [0] ++ ones 32)).deref h6) (by rw [toVec_bytes (by simp), e9])
  generalize toVec (order pairs 15).bytes = q0 at c1
  generalize toVec (List.replicate 192 1) = q1 at c2
  generalize toVec head = q2 at c5
  generalize toVec (head ++ ones 256 ++ sums x ++ zeros 32) = q3 at c6
  generalize toVec (head ++ ones 192) = q4 at c7
  generalize toVec (request ctx msg) = q5 at c8
  generalize toVec (ones 16 ++ [0, 1] ++ zeros 64) = q6 at c9
  generalize toVec (ones 16 ++ [0] ++ ones 32) = q7 at c10
  refine ⟨outside, toy, computes, _, _, toVec ctx, toVec msg, fun k => [q0, q1, q2, q3, q4, q5, q6, q7][k]!,
    fun k => [r0, r1, r2, r3, r4, r5][k]!, sd, a, fr, u, p, k0, k1, k2, k3, k4, k5, k6, k7, c0, form_inj.1 ?_, c1, c2, c3, c4, c5, c6, c7,
    c8, c9, c10, ?_⟩
  · rw [ha.group.terms.form, hs.τ]; rfl
  · show r5.val.length = 1600
    rw [← bytes_length, show bytes r5.val = r from same, lr]
end Refine.Ogive.Witness.Call
