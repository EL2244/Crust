import Refine.GlazeSamples.Proof.Proved.Hand
import Refine.GlazeSamples.Proof.Solves
import Refine.GlazeSamples.Proof.Witnessed
import Refine.GlazeSamples.Proof.Weigh.Parts
import Refine.GlazeJoined.Proof.Commit.Loops
/-! # What prove gives is read and passes -/
noncomputable section
namespace Refine.GlazeSamples.Prover.Whole
open Rust Classical Finset
open Common (Bytes)
open Glaze (F cshake sq stream draws)
open GlazeJoined (residues)
open Score Own

attribute [local irreducible] value onJ onJ' kc turned squares fit Finset.sum in
theorem constraints_congr {A : Type} [CommRing A] [Algebra F A] (s : Input) (O G z) {k k' : ℕ → A} (D : A) (big : 472 ≤ count s.row.slack) (h : ∀ p < count s.row.slack, k p = k' p) :
    constraints s O G z k D = constraints s O G z k' D := by
  have e (p : ℕ) (hp : p < 472) : k p = k' p := h p (by omega)
  have v (r : ℕ) (hr : r < 11) : value s k D r = value s k' D r := by
    have := Weighing.first_le s.row.slack r hr
    unfold value; exact congrArg _ (sum_congr rfl fun i hi => by rw [h _ (by have := mem_range.1 hi; omega)])
  have j1 (T) : onJ s k D T = onJ s k' D T := by simp (disch := omega) only [onJ, two, one, e]
  have j2 (T) : onJ' s k D T = onJ' s k' D T := by simp (disch := omega) only [onJ', two, one, e]
  have c (t) : kc s k t = kc s k' t := by unfold kc; exact sum_congr rfl fun i hi => by have := mem_range.1 hi; unfold adjoint; split_ifs <;> first | rfl | rw [e _ (by omega)]
  have u (M t) : turned k M t = turned k' M t := by unfold turned; exact sum_congr rfl fun i hi => by rw [e _ (by have := mem_range.1 hi; omega)]
  have q (a n) (l : a + n ≤ 472) : squares k a n = squares k' a n := by unfold squares; exact sum_congr rfl fun i hi => by rw [e _ (by have := mem_range.1 hi; omega)]
  have x (j) : ∑ i ∈ range 391, (G[391 * j + i]! : A) * k (if i < 385 then i else i + 75) = ∑ i ∈ range 391, (G[391 * j + i]! : A) * k' (if i < 385 then i else i + 75) :=
    sum_congr rfl fun i hi => by rw [e _ (by have := mem_range.1 hi; split <;> omega)]
  unfold constraints
  dsimp only
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (List.map_congr_left fun p hp => ?_) (List.map_congr_left fun p hp => ?_)) ?_) ?_) ?_) ?_)
    (List.map_congr_left fun j hj => ?_)
  · rw [h p (by rw [List.mem_range'_1] at hp; omega)]
  · rw [e p (by simp only [List.mem_append, List.mem_range'_1, List.mem_singleton] at hp; omega)]
  · rw [e 459 (by omega)]
  · simp (disch := omega) only [List.map_cons, List.map_nil, e]
  · simp (disch := omega) only [e, v, j1, j2, c, u, q]
  · exact congrArg _ (funext fun i => by rw [e _ (by omega), e 395 (by omega)])
  · rw [x, e _ (by have := List.mem_range.1 hj; omega), e 459 (by omega)]
theorem of_add (a d : Fin 5 → F) (w : F) : Kq.of (a + fun i => d i * w) = Kq.of a + Kq.of d * inK w := by
  simp only [Kq.of, Pi.add_apply, ← sum_add_distrib, sum_mul, inK, Algebra.smul_def, map_mul, map_add]; exact sum_congr rfl fun i _ => by ring
theorem group_three (u v w : Fin 5 → F) : Kq.group (List.ofFn u ++ (List.ofFn v ++ (List.ofFn w ++ []))) 3 = [.of u, .of v, .of w] := by
  simp only [Kq.group, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg _ (funext fun c => ?_) <;> fin_cases c <;> rfl
theorem read_packed {x : List ℤ} (h : Fit x) {n} (l : x.length = n) : Packed.readSamples 59 n (packed x) = some (x.map Int.toNat) := by
  have := Packed.claim.2.1.1 59 (x.map Int.toNat) fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; have := h a ha; omega
  rwa [List.length_map, l] at this
theorem mapM_get {α β} {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m → m.length = l.length ∧ ∀ i (h : i < l.length) (h' : i < m.length), f l[i] = some m[i]
  | [], m, h => by cases h; simp
  | a :: l, m, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, e, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨t, e', h⟩ := Option.bind_eq_some_iff.1 h; cases h
    obtain ⟨p, q⟩ := mapM_get e'
    exact ⟨by simp [p], fun i h h' => by cases i with | zero => exact e | succ i => exact q i _ _⟩
attribute [local irreducible] Inner.vector in
theorem vectors_down {P V a b} (h : vectors P b = some V) (l : a ≤ b) : vectors P a = some V := by
  unfold vectors Inner.public at *
  split at h
  · rename_i q; rw [← h]; refine if_pos fun n hn => q n ?_
    obtain ⟨p, hp, c, d⟩ := hn; rw [List.mem_singleton.1 hp] at c d
    exact ⟨_, List.mem_singleton_self _, c, by dsimp only at d ⊢; omega⟩
  · cases h
theorem lanes_shape {pd p h a b m L} (e : lanes pd p h a b m = some L) : L.length = 5 := by
  obtain ⟨x, q, r⟩ := Option.map_eq_some_iff.1 e; rw [← r]; simp [Glaze.draws_length q]

variable [moulin_core.Ext]
theorem fit_of (V os key title k first w) : Fit ((commit V os key title k first w).map (·.1)) := fun y hy => by
  simp only [commit, List.map_map, List.mem_map, Function.comp_def] at hy; obtain ⟨i, -, rfl⟩ := hy
  exact ⟨(Packed.claim.2.2 onP (.inl rfl) ..).1, (Packed.claim.2.2 onP (.inl rfl) ..).2.1⟩
theorem len_of (V os key title k first w) : (commit V os key title k first w).length = w.length := by simp [commit]
theorem kept {s V os key leaf g x D k} : ∀ {n t i}, trials s V os key leaf g x D n t i = some (some k) → ∃ (y : List ℤ) (e : ℤ) (t : ℕ), y.length = 59 ∧ (e = 1 ∨ e = -1) ∧
    k.values = residues (y ++ [e]) ++ g ∧ k.sent = commit V os key "first" t 400 k.values ∧ testMatrix s leaf (k.sent.map (·.1)) = some k.G ∧
    k.z = ((List.range 59).map fun j => y[j]! + e * (times k.G x)[j]!) ∧ sq k.z ≤ bound ∧ ∀ a ∈ k.z, |a| ≤ 4 * sigma
  | 0, _, _, h => by cases h
  | n + 1, t, i, h => by
    rw [trials] at h
    obtain ⟨⟨y, j⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨G, e2, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h; split at h
    · cases h; exact ⟨y, _, t, Glaze.draws_length e1, by omega, rfl, rfl, e2, rfl, ‹Keeps _ _ _ _›.2.2.2⟩
    · exact kept h

set_option maxHeartbeats 400000 in
attribute [local irreducible] commit packed weighed split lanes formed testMatrix Packed.sums Tags.counters keyAt tagAt in
theorem complete : Complete := by
  intro s P os b x r path seed dest y lκ la h key n blk
  unfold prove at h
  split at h; · cases h
  rename_i c; obtain ⟨f, ctx⟩ := not_or.1 c; rw [not_not] at f ctx
  split at h; · cases h
  rename_i w v hw
  obtain ⟨V, eV, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨k', ek, h⟩ := Option.bind_eq_some_iff.1 h
  cases k' with | none => cases h | some k => ?_
  obtain ⟨⟨pd, context, chi⟩, ef, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hs, eh, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨Y, E, t, lY, bE, k1, k2, k3, k4, k5, k6⟩ := kept ek
  have sl := f.2.2.2.1.2.2.2.2.2.2.2.2; obtain ⟨n1, n2⟩ : 556 ≤ n ∧ n ≤ 557 := Val.count_val sl
  have met := Meeting.witnessed s _ k.G _ x r w v Y E f.2.2.2.1 f.2.1 f.2.2.1 lκ la lY bE hw
  have ll : (leafValues b.kappa x).length = 400 := by simp [leafValues, residues, bits, la, lκ]
  obtain ⟨lw, w4⟩ : w.length = n ∧ w.take 400 = leafValues b.kappa x := by
    rw [Val.witness_eq] at hw; split at hw <;> cases hw
    refine ⟨?_, by rw [Val.front]; simp only [List.append_assoc]; exact List.take_left' ll⟩
    have : (((ranges s.row.slack).zip (Val.vals s (split cshake s) b.kappa x r)).flatMap fun p => p.1.limbs p.2).length + 472 = n := by
      rw [List.length_flatMap, List.map_congr_left (g := fun p => p.1.weights.length) fun p hp => Val.limbs_len (Val.fine sl _ (List.of_mem_zip hp).1) _, add_comm]; rfl
    simp [Val.front, ll, residues, Val.gs, (Val.roots_facts _ _).1, -List.reduceReplicate, -List.length_flatMap]; omega
  set block := keyOf "glaze-samples/block-draws" b.context b.seed P
  set leaf := commit V os block "leaf" s.attempt 0 (w.take 400)
  set last := commit V os key "second" 0 466 (w.drop 466)
  set vals := w.take 400 ++ k.values ++ w.drop 466
  have lk : k.values.length = 66 := by rw [k1]; simp [residues, lY]; omega
  have ev : w.take 400 ++ residues (Y ++ [E]) ++ w.drop 460 = vals := by
    simp only [vals, k1, List.append_assoc]; congr 2; rw [show 466 = 460 + 6 from rfl, ← List.drop_drop, List.take_append_drop]
  rw [ev, ← k4] at met
  have lv : vals.length = n := by simp [vals, lk]; omega
  have l1 : leaf.length = 400 := by rw [len_of]; simp; omega
  have l2 : k.sent.length = 66 := by rw [k2, len_of, lk]
  have l3 : last.length = n - 466 := by rw [len_of]; simp; omega
  set A := (leaf ++ k.sent ++ last).map (·.1)
  have fA : Fit A := fun a ha => by
    simp only [A, List.map_append, List.mem_append] at ha; exact ha.elim (·.elim (fit_of _ _ _ _ _ _ _ a) (k2 ▸ fit_of _ _ _ _ _ _ _ a)) (fit_of _ _ _ _ _ _ _ a)
  have lA : A.length = n := by simp [A, l1, l2, l3]; omega
  have lz : k.z.length = 59 := by rw [k4]; simp
  set zb := Packed.samples 25 (k.z.map fun a => (a + 2 ^ 24).toNat)
  have lzb : zb.length = 185 := by simp [zb, Packed.samples, lz]
  have ls : (saltOf block s.attempt).length = 32 := by simp [saltOf, Mldsa.read]
  obtain ⟨m1, m2⟩ := mapM_get eh
  have l4 : (w.take 400).length = 400 := by rw [w4]; exact ll
  have v1 : vals.take 400 = w.take 400 := by simp only [vals, List.append_assoc]; exact List.take_left' l4
  have v2 : (vals.drop 400).take 66 = k.values := by simp only [vals, List.append_assoc]; rw [List.drop_left' l4]; exact List.take_left' lk
  have v3 : vals.drop 466 = w.drop 466 := List.drop_left' (by rw [List.length_append, l4, lk])
  refine ⟨V, ⟨vals, (leaf ++ k.sent ++ last).map (·.2), k.G, k.z, pd, context, chi⟩, t, leaf ++ k.sent ++ last, eV, lv, v1.trans w4,
    by dsimp only; rw [v1, v2, v3, ← k2], rfl, fun i hi => ?_⟩
  intro h long
  have one := m2 i (by simpa using hi) (by rw [m1]; simpa using hi)
  rw [List.getElem_zipIdx, zero_add, ← getElem!_pos hs] at one
  refine ⟨one, ?_⟩
  dsimp only at one ⊢
  change hand s P V os key _ i h long = _ at one
  generalize hs[i]! = msg at one
  unfold hand at one
  obtain ⟨M, eM, one⟩ := Option.bind_eq_some_iff.1 one; obtain ⟨L, eL, one⟩ := Option.bind_eq_some_iff.1 one
  have lM : M.length = 20 := by obtain ⟨q, e, rfl⟩ := Option.map_eq_some_iff.1 eM; exact Glaze.draws_length e
  dsimp only at eL one; rw [lv] at eL one
  set sent := commit V os key "masks" i (557 + 20 * i) M
  set rs := (leaf ++ k.sent ++ last).map (·.2) ++ sent.map (·.2)
  set T := tagAt V key rs n i h long
  set C := Tags.counters onP (n + 20) (Inner.dithered V 39 (parts n i) (long[·]!) key "dither" h) (rs[·]!)
  generalize eU : proven s (split cshake s) k.G k.z chi (joined (n + 20) T) (vals[·]!) (maskKey fun c => joined (n + 20) T (n + c)) ((Kq.group M 3)[·]!) = U at one
  obtain ⟨u0, u1, u2, u3, rfl⟩ : ∃ a b c d, U = [a, b, c, d] := ⟨_, _, _, _, eU.symm⟩
  set op : List F := L.map (fun l => ∑ v ∈ range (n + 20), l[v]! * (vals ++ M)[v]!) ++ [u0, u1, u2, u3].tail.flatMap (List.ofFn ·.coords)
  have lL := lanes_shape eL
  have lo : op.length = 20 := by simp [op, lL]
  have ps : (packed (sent.map (·.1))).length = 148 := by rw [packed_length, List.length_map, len_of, lM]
  have po : (onP.packed op).length = 110 := by rw [Kind.packed, lo]; rfl
  set body := packed (sent.map (·.1)) ++ onP.packed op ++ Packed.counters C
  have lhash (a c) : (Packed.sums context P.prover h a c).length = 64 := by unfold Packed.sums; simp [Glaze.digest, Mldsa.read]
  obtain rfl := Option.some.inj one
  have cut1 (a c) : (body ++ Packed.sums context P.prover h a c).take ((body ++ Packed.sums context P.prover h a c).length - 64) = body :=
    List.take_left' (by rw [@List.length_append _ body, lhash]; omega)
  have cut2 (a c) : (body ++ Packed.sums context P.prover h a c).drop ((body ++ Packed.sums context P.prover h a c).length - 64) = Packed.sums context P.prover h a c :=
    List.drop_left' (by rw [@List.length_append _ body, lhash]; omega)
  have b1 : body.take 148 = packed (sent.map (·.1)) := by simp only [body, List.append_assoc]; exact List.take_left' ps
  have b2 : body.drop 258 = Packed.counters C := List.drop_left' (by rw [List.length_append, ps, po])
  have cC : C.length = 20 * ((n + 47) / 28) ∧ ∀ t ∈ C, t < 256 := ⟨by unfold C Tags.counters; rw [GlazeLasting.Setup.Turns.flat_length _ ((n + 20 + 27) / 28) fun _ => by simp, mul_comm], fun t ht => by
    unfold C Tags.counters at ht
    obtain ⟨c, -, ht⟩ := List.mem_flatMap.1 ht; obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht
    unfold Tags.counter; cases q : List.find? _ _ with
    | none => simp
    | some a => have := List.mem_range.1 (List.mem_of_find?_eq_some q); simp; omega⟩
  have fS : Fit (sent.map (·.1)) := fit_of _ _ _ _ _ _ _
  have fl (a c) : fields n (packed A ++ zb) (body ++ Packed.sums context P.prover h a c) = some (A ++ sent.map (·.1), k.z, C, op) := by
    have t1 : (body ++ Packed.sums context P.prover h a c).take 148 = packed (sent.map (·.1)) := by simp only [body, List.append_assoc]; exact List.take_left' ps
    have t2 : ((body ++ Packed.sums context P.prover h a c).take 258).drop 148 = onP.packed op := by
      simp only [body]; rw [List.append_assoc, List.take_left' (by rw [List.length_append, ps, po]), List.drop_left' ps]
    have zz := Packed.claim.2.1.1 25 (k.z.map fun a => (a + 2 ^ 24).toNat) fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; have := abs_le.1 (k6 a ha); unfold sigma at this; omega
    have oo := Packed.claim.2.1.1 44 (op.map ZMod.val) fun y hy => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; exact a.val_lt.trans (by decide)
    rw [List.length_map, lz] at zz; rw [List.length_map, lo] at oo
    have o2 : onP.packed op = Packed.samples 44 (op.map ZMod.val) := by rw [Kind.packed, Packed.samples, List.length_map]
    have cc := Packed.claim.2.1.2.2.1 C cC.2; rw [cC.1] at cc
    rw [fields, List.take_left' (by rw [List.length_append, lzb]; omega), List.drop_left' (by rw [List.length_append, lzb]; omega), t1, t2, cut1, b2, read_packed fA lA,
      read_packed fS (by rw [List.length_map, len_of, lM]), cc, zz, o2, oo]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [if_pos fun y hy => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; exact a.val_lt, List.map_append, fA.cast, fS.cast, List.map_map, List.map_map]
    refine congrArg some (Prod.ext rfl (Prod.ext ((List.map_congr_left fun a ha => ?_).trans (List.map_id' _)) (Prod.ext rfl ((List.map_congr_left fun a _ => ?_).trans (List.map_id' _)))))
    · have := abs_le.1 (k6 a ha); unfold sigma at this; simp only [Function.comp]; omega
    · exact ZMod.natCast_zmod_val a
  have a1 : (A ++ sent.map (·.1)).take 400 = leaf.map (·.1) := by simp only [A, List.map_append, List.append_assoc]; exact List.take_left' (by simp [l1])
  have a2 : ((A ++ sent.map (·.1)).drop 400).take 66 = k.sent.map (·.1) := by
    simp only [A, List.map_append, List.append_assoc]; rw [List.drop_left' (by simp [l1])]; exact List.take_left' (by simp [l2])
  have ll' : (path ++ saltOf block s.attempt ++ packed A ++ zb).length = path.length + listedBytes s.row := by
    simp only [List.length_append, ls, lzb, packed_length, lA, listedBytes]; omega
  refine ⟨⟨s, P, leafDigest s.context s.attempt (saltOf block s.attempt) (packed (leaf.map (·.1))), context, pd,
    body ++ Packed.sums context P.prover h body (sums (column L (n + 20) T) [u0, u1, u2, u3][0]!), k.G, k.z, A ++ sent.map (·.1), chi, C, op⟩, ?_, rfl, ?_, ?_⟩
  · rw [readProof, if_neg (by rw [ll', @List.length_append _ body, lhash]; simp only [body, List.length_append, ps, po, f]; simp)]
    dsimp only
    rw [List.append_assoc (path ++ _), List.drop_left' (by simp [ls]), fl]
    dsimp only
    rw [if_neg (not_lt.2 k5), a1, a2, k3, List.take_left' lA, ← List.append_assoc (path ++ _), ef, List.append_assoc, List.append_assoc, List.drop_left, List.take_left' ls]; rfl
  · rw [leaves, vectors_down eV (by omega)]; simp only [Option.map_some, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, add_zero, ← w4, ctx]; rfl
  intro M' eM'
  obtain rfl : M' = M := Option.some.inj (eM'.symm.trans eM)
  refine ⟨List.map_append.symm, rfl, fun p true => ?_⟩
  unfold fails
  dsimp only
  rw [vectors_down eV (by omega), cut1, cut2, b1, b2, eL]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, decide_eq_false_iff_not, not_not]
  generalize keyAt V _ i p = K at true ⊢
  have tr (c : ℕ) (hc : c < 20) (q : ℕ) (hq : q < n + 20) : K (c * (n + 20) + q) = T (c * (n + 20) + q) + (p.digits[c]! : ℤ) * (vals ++ M')[q]! := by
    have := true (c * (n + 20) + q) (by nlinarith)
    rwa [add_comm (c * _) q, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq, zero_add, add_comm q] at this
  set D := Kq.of (Tags.joinK fun c => ((p.digits[c]! : ℤ) : F))
  have jn (q : ℕ) (hq : q < n + 20) : joined (n + 20) K q = joined (n + 20) T q + D * inK (vals ++ M')[q]! := by
    rw [joined, joined, ← of_add, ← Tags.claim.2.2.2.2.2.2]; congr 1; funext d
    exact sum_congr rfl fun c hc => by dsimp only; rw [tr _ (by have := d.2; have := mem_range.1 hc; omega) q hq]
  refine congrArg _ (congrArg onP.packed (congrArg₂ (· ++ ·) ?_ ?_))
  · refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    have := Tags.claim.2.2.2.2.1 F (n + 20) ((L[j % 5]!)[·]!) ((vals ++ M')[·]!) T K (j / 5) _ fun q hq => tr _ (by omega) q hq
    have o : op[j % 5]! = ∑ v ∈ range (n + 20), (L[j % 5]!)[v]! * (vals ++ M')[v]! := by
      rw [getElem!_pos L _ (by omega), getElem!_pos op _ (by omega)]; simp only [op]; rw [List.getElem_append_left (by rw [List.length_map]; omega), List.getElem_map]
    rw [o]; exact this
  · have := Passing.solves s (split cshake s) k.G k.z chi (joined (n + 20) T) (vals[·]!) (maskKey fun c => joined (n + 20) T (n + c)) ((Kq.group M' 3)[·]!) D met
    dsimp only at this; rw [eU] at this
    refine congrArg List.ofFn (congrArg Kq.coords (Eq.trans ?_ this))
    unfold solved weighed
    rw [constraints_congr s _ _ _ D (by omega) (k' := fun q => joined (n + 20) T q + D * inK vals[q]!) fun q hq => by
      rw [jn q (by omega)]; simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]]
    refine congrArg _ (sum_congr rfl fun e he => ?_)
    have he := mem_range.1 he
    have g1 : (Kq.group (op.drop 5) 3)[e]! = [u0, u1, u2, u3][e + 1]! := by
      rw [show op.drop 5 = [u0, u1, u2, u3].tail.flatMap (List.ofFn ·.coords) from List.drop_left' (by simp [lL])]
      rw [List.tail_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, group_three u1.coords u2.coords u3.coords, Kq.of_coords, Kq.of_coords, Kq.of_coords, List.getElem!_cons_succ]
    have g2 : maskKey (fun c => joined (n + 20) K (n + c)) e = maskKey (fun c => joined (n + 20) T (n + c)) e + D * (Kq.group M' 3)[e]! := by
      rw [Kq.group, getElem!_pos _ e (by simpa using he), List.getElem_map, List.getElem_range, Kq.of, ← sum_range fun c => M'[5 * e + c]! • AdjoinRoot.root _ ^ c, maskKey, maskKey,
        mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun c hc => ?_
      have := mem_range.1 hc
      rw [jn _ (by omega), show (vals ++ M')[n + (5 * e + c)]! = M'[5 * e + c]! by
        simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_append_right (by omega), lv, Nat.add_sub_cancel_left], inK, Algebra.smul_def]; ring
    dsimp only; rw [g1, ← g2]

end Refine.GlazeSamples.Prover.Whole
