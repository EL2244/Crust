import Proof.Dsa.Attempts
/-! # Accepting or rejecting an attempt -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

variable {T : Target} {P : Params} {cm : List Nat → Common} {s : S} {τ : List Bytes} {xs : List Str} {o c : Nat}

/-- The attempt that the strings xs and the offsets in atom o belong to. -/
structure Now (T : Target) (P : Params) (τ : List Bytes) (xs : List Str) (o c : Nat) where
  m : Committing T P 0 (vals τ xs)[0]! (vals τ xs)[1]! (vals τ xs)[2]! (little (vals τ xs)[3]! + c)
  os : m.os = offsetsAt P τ o
  ct : (vals τ xs)[4]! = H ((vals τ xs)[1]! ++ glued P.k m.w1) (P.lam / 4)
  mask : ∀ j < P.l, (strAt xs (5 + j)).bytes τ = m.mask j
  w1 : ∀ i < P.k, (strAt xs (5 + P.l + i)).bytes τ = m.w1 i
  low : ∀ i < P.k, (strAt xs (5 + P.l + P.k + i)).bytes τ = m.low i
  full : FullC P (vals τ xs)[4]!
  solid : ∀ j, (strAt xs j).solid = true

variable {π}

theorem now (v : Valid P) (h : Fine T P cm τ s) (e : current s = some (c, xs)) (f : offsAtom s xs = some o) (so : xs.all Str.solid = true) :
    Nonempty (Now T P τ xs o c) := by
  obtain ⟨op, ys, e, k, -⟩ := recall_ok h e
  split at e <;> cases e
  obtain ⟨m, k1, k2, k3⟩ := k
  obtain ⟨b1, b2, b3, -⟩ := offsFor_ok v h (eq_of_beq (Option.filter_eq_some_iff.1 f).2)
  rw [← vals_at, k1] at b1
  refine ⟨⟨⟨m, _, b1, b2, b3⟩, rfl, k1, fun j hj => vals_at .. ▸ k2 j hj, fun i hi => vals_at .. ▸ (k3 i hi).1,
    fun i hi => vals_at .. ▸ (k3 i hi).2, vals_at .. ▸ offsFor_full h (eq_of_beq (Option.filter_eq_some_iff.1 f).2), fun j => ?_⟩⟩
  simp only [strAt, List.getD_eq_getElem?_getD]
  cases e : xs[j]? with
  | none => rfl
  | some x => exact List.all_eq_true.1 so x (List.mem_of_getElem? e)

theorem take_bytesAt (f a n) : (bytesAt f a n).take n = bytesAt f a n := List.take_of_length_le (by simp [bytesAt])

theorem aimed_self {τ step n size : Nat} {f os} (fit : step * 512 + n ≤ size) (c : os.length = τ) (r : ∀ o ∈ os, 1 ≤ o ∧ o ≤ 512) :
    Aimed τ step n f os (os.map fun o => part (bytesAt f 0 size) (step * o) n) := aimed_of (take_bytesAt ..) fit c r

variable (v : Valid P) (h : Fine T P cm τ s) (n : Now T P τ xs o c)
include v h n

theorem windowed_ok {k j args i} (hk : k < P.l + P.k) (e : windowed T P cm s (strAt xs 0) o k j args = true) (a : Args τ (args.drop j) i) :
    Terms T P i n.m.os (shortOf P (vals τ xs)[0]! k) := by
  simp only [windowed, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at e
  obtain ⟨sw, lw, r, u, p, q, -⟩ := made1_ok h e.2
  have ir := n.m.inRange k hk
  have sh : bitUnpack (vals τ [shortAt P (strAt xs 0) k] ++ r)[0]! P.η P.η = shortOf P (vals τ xs)[0]! k := by
    rw [shortOf, vals_at, ← bytes_sub]; rfl
  have w : (ixStr args j).bytes τ = _ := q.trans (p.2 (sh ▸ ir))
  have lw : (ixStr args j).len = T.windowSize := lw
  rw [e.1.1] at a
  rw [ats_ok v a sw (by omega) (n.os ▸ n.m.range), ← n.os]
  exact ⟨ir, aimed_of (size := T.windowSize) (by rw [w, sh]; exact List.take_of_length_le (by simp [bytesAt])) (by omega) n.m.count n.m.range⟩

theorem lowOk_ok {i a} (e : lowOk T P cm s xs o i a = true) : i < P.k ∧ T.Low' P ((outAt [1024, 8] a 0).bytes τ) ((n.m.attempt v).low i) ∧
    ((outAt [1024, 8] a 1).nat τ = 0 ↔ Below (P.γ2 - P.β) ((n.m.attempt v).low i)) := by
  simp only [lowOk, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at e
  obtain ⟨⟨⟨e1, hi⟩, e2⟩, e3⟩ := e
  obtain ⟨ins, u, k, p, z⟩ := callAny_ok h e1 nofun
  rw [← List.take_append_drop 1 (callAny s a).2, e2] at k
  obtain ⟨r, rfl, k'⟩ := args_front (xs := [_]) k (by simp [n.solid])
  have t := windowed_ok v h n (by omega) e3 k'
  have l : T.Low P (vals τ [strAt xs (5 + P.l + P.k + i)] ++ r)[0]! _ := (n.low i hi).symm ▸ (n.m.rows hi).2
  have := p ⟨_, _, _, l, n.m.low_small v i, t⟩ _ _ _ l (n.m.low_small v i) t
  exact ⟨hi, (z 0).symm ▸ this.1, by rw [Str.nat]; exact (z 1).symm ▸ this.2⟩

theorem zOk_ok {j a} (e : zOk T P cm s xs o j a = true) : j < P.l ∧
    ((outAt [zBytes P.γ1, 8] a 1).nat τ = 0 ↔ Below (P.γ1 - P.β) ((n.m.attempt v).z j)) ∧
    (Below (P.γ1 - P.β) ((n.m.attempt v).z j) → (outAt [zBytes P.γ1, 8] a 0).bytes τ = bitPack ((n.m.attempt v).z j) (P.γ1 - 1) P.γ1) := by
  simp only [zOk, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at e
  obtain ⟨⟨⟨⟨e1, hj⟩, e2⟩, e4⟩, e3⟩ := e
  obtain ⟨ins, u, k, p, z⟩ := callAny_ok h e1 nofun
  generalize (callAny s a).2 = args at *
  rcases args with _ | ⟨a0, _ | ⟨a1, args⟩⟩
  · cases e4
  · simp at e4
  rcases ins with _ | ⟨i0, _ | ⟨i1, r⟩⟩
  · exact k.elim
  · exact k.2.elim
  · have t := windowed_ok v h n (by omega) e3 k.2.2
    obtain rfl : a0 = _ := by simpa using e2
    obtain rfl : i0 = n.m.mask j := (Mt.eq k.1 (n.solid _)).trans (n.mask j hj)
    have := p ⟨_, _, t⟩ _ _ t
    exact ⟨hj, by rw [Str.nat]; exact (z 1).symm ▸ this.1, fun b => (z 0).trans (this.2 b)⟩

open Classical in
theorem hintOk_ok {i a} (e : hintOk T P cm s xs o i a = true) :
    ((outAt [1024, 8] (atomOf (partAt (callAny s a).2 0)) 1).nat τ = 0 ↔ Below (P.γ2 - P.β) ((n.m.attempt v).low i)) ∧
    (Below (P.γ2 - P.β) ((n.m.attempt v).low i) → ofMask ((outAt [32, 8] a 0).nat τ) = (n.m.attempt v).h i ∧
      (outAt [32, 8] a 1).nat τ = (places ((outAt [32, 8] a 0).nat τ)).length + if Below P.γ2 ((n.m.attempt v).e i) then 0 else 1024) := by
  simp only [hintOk, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := e
  obtain ⟨hi, l1, l2⟩ := lowOk_ok v h n e4
  refine ⟨l2, fun b => ?_⟩
  obtain ⟨ins, u, k, p, z⟩ := callAny_ok h e1 nofun
  rw [e2] at k
  obtain ⟨r, rfl, k'⟩ := args_front k (by rw [e3]; simp [n.solid, outAt, Str.solid])
  obtain ⟨st, lt, r', u', p', q, -⟩ := made1_ok h e5
  have lt : (ixStr (callAny s a).2 2).len = 1536 := lt
  have w : (ixStr (callAny s a).2 2).bytes τ = bytesAt (T.tail ((n.m.attempt v).t0 i)) 0 1536 := by
    refine q.trans (Eq.trans p' ?_)
    rw [show (vals τ [sub (strAt xs 0) _ 416] ++ r')[0]! = (sub (strAt xs 0) _ 416).bytes τ from rfl, bytes_sub, ← vals_at]; rfl
  have g : Hinting T P (vals τ [partAt (callAny s a).2 0, strAt xs (5 + P.l + i)] ++ r) ((n.m.attempt v).low i) n.m.os ((n.m.attempt v).t0 i) := by
    refine ⟨by rw [← e3] at l1; exact l1, b, (n.m.attempt v).small0 i hi, ?_⟩
    have fit : 2 * 512 + 512 ≤ (ixStr (callAny s a).2 2).len := by rw [lt]
    have := ats_ok v k' st fit (n.os ▸ n.m.range)
    rw [← n.os, w] at this
    change Aimed _ _ _ _ _ r
    rw [this]
    exact aimed_self (Nat.le_refl _) n.m.count n.m.range
  have := p ⟨_, _, _, g⟩ _ _ _ g
  rw [show (vals τ [partAt (callAny s a).2 0, strAt xs (5 + P.l + i)] ++ r)[1]! = n.m.w1 i from n.w1 i hi, n.m.high v hi,
    ← z 0, ← z 1] at this
  exact this

omit v n in
theorem summands_ok : ∀ {k x l}, summands s k x = some l → x.nat τ = (l.map (·.nat τ)).sum % 2 ^ 64
  | 0, _, _, e => by simp only [summands, Option.ite_none_right_eq_some] at e; obtain ⟨rfl, e⟩ := e; cases e; exact nat_c8 0
  | k + 1, x, _, e => by
    unfold summands at e
    split at e
    · rename_i q
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
      obtain ⟨u, l, e, rfl⟩ := e
      obtain ⟨⟨r, a, b⟩, -⟩ := binOf_ok h q
      have := add_u64 u a
      rw [summands_ok e] at this
      rw [List.map_cons, List.sum_cons]; omega
    · cases e

omit v h n in
theorem places_le (m : Nat) : (places m).length ≤ 256 := Nat.le_trans (List.length_filter_le ..) (by simp)

omit v h n in
theorem sum_upTo {f g : Nat → Nat} : ∀ {k}, (∀ i < k, f i ≤ g i) → (upTo k f).sum ≤ (upTo k g).sum ∧ ∀ i < k, f i ≤ (upTo k f).sum
  | 0, _ => ⟨Nat.le_refl _, nofun⟩
  | k + 1, a => by
    have ih := sum_upTo (f := f) (g := g) fun i hi => a i (Nat.lt_succ_of_lt hi)
    have := a k (Nat.lt_succ_self k)
    simp only [upTo, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    refine ⟨by omega, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have := ih.2 i hi; omega
    · omega

theorem counted_ok {w x a} (e : counted T P cm s xs o w x = some a) : (∀ i < P.k, hintOk T P cm s xs o i (a i) = true) ∧
    ((∀ i < P.k, Below (P.γ2 - P.β) ((n.m.attempt v).low i)) → (¬ w.nat τ < x.nat τ ↔ (n.m.attempt v).Second)) := by
  · obtain ⟨l, e1, e⟩ := Option.bind_eq_some_iff.1 e
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at e
    obtain ⟨⟨⟨rfl, e2⟩, e3⟩, rfl⟩ := e
    generalize ha : (fun i => atomOf (strAt l.reverse i)) = a at *
    simp only [show ∀ i, atomOf (strAt l.reverse i) = a i from fun i => congrFun ha i] at e2 e3 ⊢
    refine ⟨fun i hi => all_range e3 hi, fun b => ?_⟩
    have f := fun i hi => (hintOk_ok v h n (all_range e3 hi)).2 (b i hi)
    have sm := summands_ok h e1
    rw [← List.sum_reverse, ← List.map_reverse, e2, upTo, List.map_map] at sm
    have kω : P.k ≤ 8 ∧ P.ω < 1024 := by rcases v with rfl | rfl | rfl <;> decide
    have on : ones ((List.range P.k).map (n.m.attempt v).h) = (upTo P.k fun i => (places ((outAt [32, 8] (a i) 0).nat τ)).length).sum := by
      rw [← List.map_congr_left fun i hi => (f i (List.mem_range.1 hi)).1, ← Function.comp_def ofMask, ← List.map_map, ones_ofMask,
        List.length_flatMap, List.map_map]; rfl
    have up := sum_upTo (k := P.k) (f := fun i => (outAt [32, 8] (a i) 1).nat τ) (g := fun _ => 1280) fun i hi => by
      have := places_le ((outAt [32, 8] (a i) 0).nat τ); rw [(f i hi).2]; split <;> omega
    have c : (upTo P.k fun _ => 1280).sum = P.k * 1280 := by simp [upTo]
    have x0 : x.nat τ = (upTo P.k fun i => (outAt [32, 8] (a i) 1).nat τ).sum := sm.trans (Nat.mod_eq_of_lt (by
      change (upTo P.k fun i => (outAt [32, 8] (a i) 1).nat τ).sum < _; omega))
    rw [const, nat_c8, Nat.mod_eq_of_lt (by omega), Nat.not_lt, Attempt.Second, on, x0]
    constructor
    · intro le
      have all : ∀ i < P.k, Below P.γ2 ((n.m.attempt v).e i) := fun i hi => Classical.byContradiction fun nb => by
        have := up.2 i hi; rw [(f i hi).2, ite_eq_right nb] at this; omega
      exact ⟨all, Nat.le_trans (sum_upTo fun i hi => by rw [(f i hi).2]; omega).1 le⟩
    · exact fun ⟨all, le⟩ => Nat.le_trans (sum_upTo fun i hi => by rw [(f i hi).2, ite_eq_left (all i hi)]; omega).1 le

omit n in
theorem earlier_ok (e : earlier s c xs = true) :
    Rejected P (vals τ xs)[0]! (vals τ xs)[1]! (vals τ xs)[2]! (little (vals τ xs)[3]! + c) := by
  rcases Bool.or_eq_true_iff.1 e with e | e
  · simp only [vals_at]; exact knows_ok h e
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    rw [vals_at xs 3, e.1, e.2, ← Str.nat, const, nat_c8]
    exact ⟨Nat.dvd_zero _, fun _ _ _ => nofun⟩

omit v h in
theorem Now.matrix {A} (e : expandA P (part (vals τ xs)[0]! 0 32) = some A) : A = matrixOf P n.m.a :=
  Option.some.inj (e.symm.trans (expandA_eq n.m.entry))

omit v h in
theorem Now.sampled : FullC P (commitHash P (matrixOf P n.m.a) (vals τ xs)[1]! (vals τ xs)[2]! (little (vals τ xs)[3]! + c)) := by
  rw [commitHash, n.m.product, each_range, ← n.m.commitment, ← n.ct]; exact n.full

theorem Now.rejected (er : earlier s c xs = true) (no : ¬ ((n.m.attempt v).First ∧ (n.m.attempt v).Second)) :
    (Op.rej (c + P.l)).Mean T P (vals τ (head4 xs)) [] [] := by
  obtain ⟨⟨t, d⟩, k⟩ := earlier_ok v h er
  have l : 0 < P.l := by rcases v with rfl | rfl | rfl <;> decide
  change Rejected P ((strAt xs 0).bytes τ) ((strAt xs 1).bytes τ) ((strAt xs 2).bytes τ) (little ((strAt xs 3).bytes τ) + _)
  simp only [← vals_at]
  refine ⟨⟨t + 1, by rw [← Nat.add_assoc, d, Nat.mul_succ]⟩, fun A a m hm => ?_⟩
  have : m < t + 1 := Nat.lt_of_mul_lt_mul_right (a := P.l) (by rw [Nat.succ_mul, Nat.mul_comm t]; omega)
  rcases Nat.lt_succ_iff_lt_or_eq.1 this with lt | rfl
  · exact k A a m (by rw [d, Nat.mul_comm P.l]; exact Nat.mul_lt_mul_of_pos_right lt l)
  · rw [n.matrix a, Nat.mul_comm, ← d]
    exact ⟨n.m.refused v no, n.sampled⟩

omit n in
theorem refusal_ok {c' ys} (e : refusal T P cm s = some (c', ys)) : (Op.rej c').Mean T P (vals τ ys) [] [] := by
  obtain ⟨⟨c, xs⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨o, e2, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · rename_i x r q
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨⟨so, er⟩, why⟩, rfl, rfl⟩ := e
    obtain ⟨n⟩ := now v h e1 e2 so
    refine n.rejected v h er fun ⟨f, _⟩ => mt (h.known (.zero x, false) (by simp [q])).2.1 nofun ?_
    rcases why with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨i, -, k⟩ := lowOk_ok v h n b; exact a ▸ k.2 (f.1 _ i)
    · obtain ⟨i, k, -⟩ := zOk_ok v h n b; exact a ▸ k.2 (f.2 _ i)
  · rename_i w x r q
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Prod.mk.injEq, Option.isSome_iff_exists] at e
    obtain ⟨⟨⟨so, er⟩, a, b⟩, rfl, rfl⟩ := e
    obtain ⟨n⟩ := now v h e1 e2 so
    exact n.rejected v h er fun ⟨f, g⟩ => ((counted_ok v h n b).2 f.1).2 g ((h.known (.lt w x, true) (by simp [q])).2.2 rfl)
  · cases e

omit v n in
theorem isZero_ok {x} (e : isZero s x = true) : x.nat τ = 0 := (h.known.look (eq_of_beq e)).2 rfl

omit n in
theorem acceptance_ok {bits s'} (e : acceptance T P cm s bits = some s') :
    Fine T P cm τ s' ∧ bits.solid = true ∧ ((masks P.k (bits.bytes τ)).flatMap places).length ≤ P.ω ∧ bits.len = 32 * P.k ∧
      ∃ c xs, current s = some (c, xs) ∧ ∀ A, expandA P (part (vals τ xs)[0]! 0 32) = some A → ∃ x,
        attempt P (skDecode P (vals τ xs)[0]!) A (vals τ xs)[1]! (vals τ xs)[2]! (little (vals τ xs)[3]! + c) =
          some (some (x ++ packHints P.ω (masks P.k (bits.bytes τ)))) := by
  obtain ⟨⟨c, xs⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨o, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨a, e3, e⟩ := Option.bind_eq_some_iff.1 e
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at e
  generalize List.filterMap _ _ = zs at e
  obtain ⟨⟨⟨⟨⟨⟨so, gd⟩, er⟩, lb⟩, hs⟩, zz⟩, rfl⟩ := e
  obtain ⟨n⟩ := now v h e1 e2 so
  obtain ⟨x, hx, e3⟩ := List.exists_of_findSome?_eq_some e3
  split at e3
  · obtain ⟨hi, cn⟩ := counted_ok v h n e3
    have hs := fun i (l : i < P.k) => (Bool.and_eq_true_iff.1 (all_range hs l))
    have zz := fun j (l : j < P.l) => (Bool.and_eq_true_iff.1 (all_range zz l))
    have f1 := fun i l => (hintOk_ok v h n (hi i l)).1.1 (isZero_ok h (hs i l).2)
    have f2 := fun j l => (zOk_ok v h n (zz j l).1).2.1.1 (isZero_ok h (zz j l).2)
    have sec := (cn f1).1 (mt (h.known _ hx).2.1 nofun)
    have mk : masks P.k (bits.bytes τ) = upTo P.k fun i => little ((outAt [32, 8] (a i) 0).bytes τ) :=
      List.map_congr_left fun i l => by rw [← bytes_sub, eq_of_beq (hs i (List.mem_range.1 l)).1]
    have hb := fun i l => ((hintOk_ok v h n (hi i l)).2 (f1 i l)).1
    have acc := n.m.accepted v ⟨⟨f1, f2⟩, sec⟩ (fun j l => (zOk_ok v h n (zz j l).1).2.2 (f2 j l)) hb
    obtain ⟨⟨t, d⟩, k⟩ := earlier_ok v h er
    have l : 0 < P.l := by rcases v with rfl | rfl | rfl <;> decide
    refine ⟨learn_ok h (goods h gd) ?_, (good_ok h (List.all_eq_true.1 gd bits (by simp))).1, ?_, lb, c, xs, e1, fun A ea => by rw [n.matrix ea, mk]; exact ⟨_, acc⟩⟩
    · intro A ea
      change expandA P (part ((strAt xs 0).bytes τ) 0 32) = _ at ea
      change signLoop P (skDecode P ((strAt xs 0).bytes τ)) A ((strAt xs 1).bytes τ) ((strAt xs 2).bytes τ) 0 =
        some (Str.bytes τ (_ ++ _) ++ packHints P.ω (masks P.k (bits.bytes τ)))
      rw [← vals_at] at ea
      rw [bytes_append, bytes_flat, mk]
      simp only [← vals_at]
      rw [n.ct]
      exact signLoop_eq t 0 (fun m hm => by
          rw [Nat.zero_add]; exact (k A ea m (by rw [d, Nat.mul_comm P.l]; exact Nat.mul_lt_mul_of_pos_right hm l)).1)
        (by rw [Nat.zero_add, n.matrix ea, Nat.mul_comm, ← d]; exact acc)
    · have := sec.2
      rwa [← List.map_congr_left fun i l => hb i (List.mem_range.1 l), ← Function.comp_def ofMask, ← List.map_map, ones_ofMask, ← upTo,
        ← show masks P.k (bits.bytes τ) = upTo P.k fun i => (outAt [32, 8] (a i) 0).nat τ from mk] at this
  · cases e3

end PQ.Dsa
