import RecursiveNode.GateRelations
/-! The recursive design: the laid-out relations are natural and give the node's steps. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (P : Par) (v : Vars W N B) {d : Nat} {alg : U}
include h
theorem hot_hom (g) : ∀ s, hot A' (f.b g) (s.map f.b) = (hot A g s).map f.b
  | [] => rfl
  | s :: r => by simp only [map_cons, hot, hot_hom g r, flatMap_map, map_flatMap, map_nil, h.and, h.not]
theorem rows_hom : ∀ os n l, rowsA A' (after f v) d alg os (f.n n) (f.n l) = Prod.map (mapC f) (Prod.map f.n f.n) (rowsA A v d alg os n l)
  | [], _, _ => rfl
  | o :: r, n, l => by
    have p : (pth (after f v) (o + 4) d).map (·.1) = ((pth v (o + 4) d).map (·.1)).map f.b := by simp only [pth, map_map]; rfl
    have q : ((range (2 ^ d)).map fun j => (after f v).b (o + 4 + d + j)) = ((range (2 ^ d)).map fun j => v.b (o + 4 + d + j)).map f.b := by simp only [map_map]; rfl
    simp only [rowsA, show (after f v).b o = f.b (v.b o) from rfl, p, q, hot_hom h, zip_map]
    generalize (hot A (v.b o) _).zip _ = z
    have e := rows_hom r (A.sub n (A.bits [v.b o])) (A.selN (v.b o) (A.bits (z.map fun x => A.or x.2 x.1)) l)
    simp only [h.sub, h.selN, h.bits, map_cons, map_nil, map_map, Function.comp_def, h.or] at e
    by_cases b : d ≤ 6 <;> simp only [b, ite_true, ite_false, map_map, Function.comp_def, Prod.map, e, mapC, cons_append, map_cons, map_append, map_nil, Chk.map, h.tt, h.H, h.climb, h.le, h.cN, h.cB, h.bits, h.not, pth_hom, pol_hom h] <;> rfl
theorem run_hom (os) : runA A' (after f v) d alg os = Prod.map (mapC f) (Prod.map f.n f.n) (runA A v d alg os) := by simp only [runA, ← rows_hom h, h.selN, h.cN]; rfl
theorem core_hom (x os) : coreK A' (after f v) d alg (f.w x) os = mapC f (coreK A v d alg x os) := by
  simp only [coreK, run_hom h, Prod.map, mapC, map_cons, map_nil, Chk.map, h.H, h.n2, h.not, h.le, h.cN, pol_hom h]; rfl
theorem lev_hom : ∀ l j, levA A' (l.map f.w) (j.map f.b) = Prod.map (map f.w) (map f.b) (levA A l j)
  | a :: b :: r, j => by
    simp only [map_cons, levA, ← map_tail, lev_hom r, Prod.map, h.sel, h.H, map_nil]; cases j <;> simp only [map_nil, map_cons, headD, h.cB]
  | [_], _ | [], _ => rfl
theorem tree_hom : ∀ n l j, treeA A' n (l.map f.w) (j.map f.b) = f.w (treeA A n l j)
  | n + 1, a :: b :: r, j => by have e := lev_hom h (a :: b :: r) j; simp only [map_cons] at e ⊢; simp only [treeA, e, Prod.map, tree_hom n]
  | 0, [], _ | _ + 1, [], _ => h.z.symm
  | 0, _ :: _, _ | _ + 1, [_], _ => rfl
theorem out_hom (i) : outA A' P (after f v) d i = f.w (outA A P v d i) := by
  have e := (s_nat P box_nat h (sv P v d i)).2.1
  simp only [outA, apply_ite f.w, h.sel, h.H, map_cons, map_nil, ← e]; rfl
theorem lf_hom (i) : lfK A' P (after f v) d alg i = mapC f (lfK A P v d alg i) := by
  have e := s_nat P box_nat h (sv P v d i); have r := run_hom (d := d) (alg := alg) h (sh v (P.lgE + 43)) [8]
  simp only [lfK, mapC, map_cons, Chk.map, h.cN, show ∀ k, sh (after f v) k = after f (sh v k) from fun _ => rfl, show sv P (after f v) d i = after f (sv P v d i) from rfl, e.1, e.2.2, r]; rfl
end
theorem g_nat (d alg k os) : (gR d alg k os).Natural := fun {_ _ _ _ _ _ f _ _} h v => by
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    cases k <;> simp only [gR, gK, mapC, map_append] <;> refine congr (congrArg _ ?_) ?_
    · exact h.z ▸ core_hom h v _ os
    · rfl
    · exact core_hom h v _ os
    · simp only [ite_true, map_cons, map_nil, Chk.map, h.H]; rfl
  · cases k <;> simp only [gR, gP, run_hom h, Prod.map, ite_true, ite_false, Bool.false_eq_true, map_cons, map_append, map_nil, map_map, h.z, h.H, h.n2, h.cN, h.sel, h.selN] <;> rfl
theorem rl_nat (P d alg n) : (rlR P d alg n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  have j : jn P (after f v) d n = (jn P v d n).map f.b := by simp only [jn, map_map]; rfl
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    have c := core_hom (d := d) (alg := alg) h (sh v (P.lgE + 43)) (v.w (P.lgE + 9)) [8]
    simp only [mapC, Chk.map] at c
    simp only [rlR, rlK, kid_hom P h, slot_hom h, funext (lf_hom h P v), mapC, map_append, map_flatMap, map_cons, Chk.map, h.tt, ← tree_hom h, j, map_map, ← c]; rfl
  · simp only [rlR, map_cons, map_nil, h.H, ← tree_hom h, j, map_map, funext (out_hom h P v)]; rfl
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (v : Vars W U Bool) (d : Nat) {alg : U} {sg lk rr : W → W → Bool} {Hs : Hist}
def gw (k : Bool) (x : W) (os : List Nat) : Gw W := ⟨!k, v.b 0, v.b 1, v.b 2, v.n 0, v.n 1, v.n 2, v.w 1, x, v.w 3, v.w 4, v.w 5, v.w 6, v.w 7, os.map (rowW v d)⟩
def slW (s : Nat) : Slot W := ⟨v.b s, v.w s, (range' (s + 1) 5).map fun o => (v.b (o + 11), v.b o, v.w o), stp v s⟩
def lfW (i : Nat) : Lf W := let a := lf P d i; let s := Tr.sin.ofVars (.blank P box) (sv P v d i); ⟨v.w a, v.w (a + 1), v.b a, i = 0 && v.b 0, false, s.1, s.2⟩
def rlW (n : Nat) : Rl W := ⟨⟨v.w 1, v.w 2, v.w 3, v.w 4, v.w 1, v.w 1, v.n 0, [kidW P v 5], [], false, false, false, [], [], []⟩, v.w 5, v.w 1, slW v (P.lgE + 9), slW v (P.lgE + 9 + 17),
  gw (sh v (P.lgE + 43)) d true (v.w (P.lgE + 9)) [8], (range n).map (lfW P v d), jn P v d n⟩
variable {o P v d}
theorem bit_of : ∀ (l : List Bool) j, (ofBits l).testBit j = l.getD j false
  | [], j => by simp [ofBits]
  | b :: l, 0 => by cases b <;> simp [ofBits, Nat.testBit_zero] <;> omega
  | b :: l, j + 1 => by
    rw [Nat.testBit_succ, show ofBits (b :: l) / 2 = ofBits l by cases b <;> simp [ofBits] <;> omega, bit_of l j]; rfl
omit [DecidableEq W] in
theorem pair_get (s : Bool) : ∀ (l : List Bool) j, (l.flatMap fun x => [(val o).and x ((val o).not s), (val o).and x s])[j]? = l[j / 2]?.map fun x => x && (j % 2 == s.toNat)
  | [], _ => by simp
  | x :: l, 0 | x :: l, 1 => by cases s <;> simp [val]
  | x :: l, j + 2 => by
    rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega]; exact pair_get s l j
omit [DecidableEq W] in
theorem hot_get : ∀ (s : List Bool) j, (hot (val o) true s)[j]? = if j < 2 ^ s.length then some (j == ofBits s) else none
  | [], 0 => rfl
  | [], j + 1 => by simp [hot]
  | s :: r, j => by
    rw [hot, pair_get, hot_get r, length_cons, Nat.pow_succ, show ofBits (s :: r) = 2 * ofBits r + s.toNat from rfl]
    have : s.toNat < 2 := by cases s <;> simp
    by_cases c : j / 2 < 2 ^ r.length
    · rw [ite_eq_left c, ite_eq_left (by omega), Option.map_some, Option.some.injEq, Bool.eq_iff_iff]; simp; omega
    · rw [ite_eq_right c, ite_eq_right (by omega)]; rfl
omit [DecidableEq W] in
theorem mask_ok {s : List Bool} {g : Nat → Bool} (e : s.length = d) (b : d ≤ 6) {z} (hz : z = (hot (val o) true s).zip ((range (2 ^ d)).map g)) (c : ∀ x ∈ z, (!x.1 || !x.2) = true) : let p := (UInt64.ofNat (ofBits s)).toNat; let l := (UInt64.ofNat (ofBits (z.map (·.2)))).toNat
    p < 64 ∧ l.testBit p = false ∧ ofBits (z.map fun x => x.2 || x.1) = l ||| 2 ^ p := by
  have a := ofBits_lt s; rw [e] at a
  have u : 2 ^ d ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) b
  have gz : ∀ j, z[j]? = if j < 2 ^ d then some (j == ofBits s, g j) else none := fun j => by
    rw [hz, List.zip, List.getElem?_zipWith, hot_get, e]; by_cases c : j < 2 ^ d <;> simp [c]
  have n : z.length ≤ 64 := by have := gz 64; rw [ite_eq_right (by omega), List.getElem?_eq_none_iff] at this; exact this
  have w := ofBits_lt (z.map (·.2)); rw [length_map] at w
  have w := Nat.lt_of_lt_of_le w (Nat.pow_le_pow_right (by decide) n)
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt w, Nat.mod_eq_of_lt (show ofBits s < 2 ^ 64 by omega)]
  refine ⟨by omega, ?_, Nat.eq_of_testBit_eq fun j => ?_⟩
  · have := c _ (mem_of_getElem? ((gz _).trans (ite_eq_left a)))
    simpa [bit_of, getD, gz, a] using this
  · rw [Nat.testBit_or, Nat.testBit_two_pow, bit_of, bit_of]
    by_cases k : j < 2 ^ d
    · simp [getD, gz, k, Bool.beq_eq_decide_eq, eq_comm]
    · simp [getD, gz, k]; omega
theorem rowsA_ok : ∀ os n l, Ok (rowsA (val o) v d alg os n l).1 → ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → rows o sg d (v.w 6) (v.w 4) (os.map (rowW v d)) n l = some (rowsA (val o) v d alg os n l).2) ∧
    ∀ i ∈ os, v.w (i + 3) = o.H 1033 [v.w i, v.w (i + 2)] ∧ (v.b i → v.w 5 = polA (val o) v d alg)
  | [], _, _, _ => ⟨fun _ => rfl, nofun⟩
  | i :: r, n, l, h => by
    simp only [Ok, rowsA, cons_append, forall_mem_cons, forall_mem_append, forall_mem_map, Chk.ok] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h⟩ := h
    have ih := rowsA_ok r _ _ h
    refine ⟨fun s => ?_, ⟨eq_of_beq h1, fun e => eq_of_beq (by rwa [e] at h6)⟩, ih.2⟩
    rw [← ih.1 s.2, map_cons, rowW, rows]
    revert h2 h3 h4 h5 h7; cases v.b i <;> intro h2 h3 h4 h5 h7
    · rw [ite_eq_left]
      · exact congrFun (congrArg _ (UInt64.sub_zero n).symm) l
      · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp [Row.shape, pth], s.1⟩, rfl⟩
    by_cases b : d ≤ 6
    · rw [ite_eq_left b] at h5
      have m := mask_ok (o := o) (s := (pth v (i + 4) d).map (·.1)) (by simp [pth]) b rfl h7
      cases eq_of_beq h5
      rw [ite_eq_left]
      · exact congrArg _ (congrArg UInt64.ofNat m.2.2.symm)
      · refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp [Row.shape, pth], s.1⟩, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h2, h3⟩, ?_⟩, Bool.and_eq_true_iff.2 ⟨decide_eq_true m.1, congrArg (!·) m.2.1⟩⟩⟩
        revert h4; simp [Alg.le, val, -UInt64.lt_one_iff]
    · rw [ite_eq_right b] at h5; cases h5
theorem coreK_ok {k x os} (h : Ok (coreK (val o) v d alg x os)) : ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → core o sg d alg (gw v d k x os) = some (runA (val o) v d alg os).2) ∧ ∀ i ∈ os, v.w (i + 3) = o.H 1033 [v.w i, v.w (i + 2)] := by
  simp only [Ok, coreK, forall_mem_cons, Chk.ok] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have r := rowsA_ok (sg := sg) _ _ _ h4
  refine ⟨fun s => (ite_eq_left ?_).trans (r.1 s), fun i m => (r.2 i m).1⟩
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h1, by revert h2; simp only [gw]; cases v.b 0 <;> simp [Alg.le, val, -UInt64.lt_one_iff]; exact decide_eq_true⟩, ?_⟩
  cases e : (os.map (rowW v d)).any (·.1)
  · simpa [gw, e, val, hc, polC, polA, auOf] using h3
  · obtain ⟨_, a, b⟩ := any_eq_true.1 e; obtain ⟨i, u, rfl⟩ := mem_map.1 a; exact Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 ((r.2 i u).2 b)))
theorem g_ok {k os y q kn} (h : (gR d alg k os).Holds o v y q) (m : k → v.w 1 ∈ kn) : let s := StStep.g (gw v d k (if k then v.w 2 else zero o) os) (runA (val o) v d alg os).2
    ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → s.ok o P Hs sg d alg lk rr kn) ∧ q = s.root o :: [v.w 1].take k.toNat ++ os.map fun i => o.H 1033 [v.w i, v.w (i + 2)] := by
  obtain ⟨h, -, rfl⟩ := h
  have h := forall_mem_append.1 h; have c := coreK_ok (sg := sg) (k := k) h.1
  refine ⟨fun s => Bool.and_eq_true_iff.2 ⟨?_, beq_iff_eq.2 (c.1 s)⟩, congr (congrArg _ ?_) (map_congr_left c.2)⟩
  · cases k
    · exact beq_self_eq_true _
    · have a := h.2 _ (.head _); have b := h.2 _ (.tail _ (.head _)); revert a b; simp only [gw, Chk.ok, contains_iff_mem.2 (m rfl)]; cases v.b 0 <;> cases v.b 2 <;> simp +contextual [val]
  · cases k <;> cases e : v.b 2 <;> simp only [StStep.root, gTop, gw, e] <;> rfl
omit [DecidableEq W] in
theorem lev_val : ∀ (l : List W) j, levA (val o) l j = ((level o false false l j).1, (level o false false l j).2.1)
  | _ :: _ :: r, j => by simp only [levA, level, lev_val r]; rfl
  | [_], _ | [], _ => rfl
omit [DecidableEq W] in
theorem tree_val : ∀ n (l : List W) j, treeA (val o) n l j = (tree o false false n l j).1
  | n + 1, _ :: _ :: _, j => by simp only [treeA, tree, lev_val, tree_val n]
  | 0, _, _ | _ + 1, [], _ | _ + 1, [_], _ => rfl
theorem sl_ok {s} (k : Ok (slotK (val o) v s)) : (slW v s).ok o true 5 (v.w 5) := by
  simp only [Ok, slotK, forall_mem_cons, forall_mem_map, ups_val, Chk.ok] at k
  have e : ∀ l : List Bool, l.foldr (val o).or ((val o).cB false) = l.contains true := fun l => by induction l <;> simp_all [val]
  exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.or_eq_true_iff.2 (.inr (e _ ▸ k.1))⟩, all_eq_true.2 k.2⟩
theorem rl_ok {n y q} (h : (rlR P d alg n).Holds o v y q) : let k := o.H DomainTagNumber.it [v.w 5, v.w 6]; let z := (runA (val o) (sh v (P.lgE + 43)) d alg [8]).2; let a := v.w (P.lgE + 51); let m := v.w (P.lgE + 53)
    (sg a m → (rlW P v d n).ok o P Hs sg d alg k z) ∧ q = [(StStep.r k (rlW P v d n) z).root o, k, o.H 1033 [a, m]] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [rlR, rlK, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap] at h
  obtain ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have c := coreK_ok (sg := sg) (k := true) h4
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Rl.ok, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, beq_self_eq_true _⟩, sl_ok h2⟩, sl_ok h3⟩, beq_self_eq_true _⟩, beq_iff_eq.2 (c.1 (forall_mem_singleton.2 s))⟩, ?_⟩, all_eq_true.2 (forall_mem_map.2 fun i m => ?_)⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok h1 rfl rfl, rfl⟩⟩, rfl⟩
    · simp only [Rl.inn, rlW, length_map, length_range, map_map, ← tree_val]; exact h0
    · have k := h5 i m
      simp only [lfK, forall_mem_cons, Chk.ok] at k
      refine Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, (R_s P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P box _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 k.2.2.2⟩))⟩, ?_⟩
      obtain ⟨a, b, c, -⟩ := k
      cases e : v.b (lf P d i) <;> rw [e] at a b c <;> simp only [lfW, e]
      · rfl
      · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨a, b⟩, c⟩
  · simp only [rlR, StStep.root, Rl.out, rlW, length_map, length_range, map_map, ← tree_val]
    rw [show v.w (P.lgE + 54) = _ from c.2 8 (.head _), show outA (val o) P v d = (fun x => Lf.out o x) ∘ lfW P v d from funext fun i => by cases i <;> rfl]; rfl
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.g_nat
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.rl_nat
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.g_ok
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.rl_ok
