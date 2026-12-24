import RecursiveVerifier.GateAlgebraRelations
import RecursiveVerifier.CappedPathAim
import RecursiveNode.WideParts
import RecursiveNode.StampStatement
/-! The capped recursive design: the texts are natural, and on values each gives an explicit view that is Local. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.CappedTexts
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits List LedgerRules.RecursiveRows.RecursiveSoundness
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (P : Par) (v : Vars W N B) {d : Nat} {alg : U}
include h
theorem levZ_hom : ∀ l j, levZ A' (l.map f.w) (j.map f.b) = mapC f (levZ A l j)
  | a :: b :: r, j => by
    simp only [map_cons, levZ, ← map_tail, levZ_hom r, mapC, Chk.map, h.not, h.z]; cases j <;> simp only [map_nil, map_cons, headD, h.cB]
  | [_], _ | [], _ => rfl
theorem treeZ_hom : ∀ n l j, treeZ A' n (l.map f.w) (j.map f.b) = mapC f (treeZ A n l j)
  | n + 1, a :: b :: r, j => by
    have e := lev_hom h (a :: b :: r) j; have z := levZ_hom h (a :: b :: r) j; simp only [map_cons] at e z ⊢; simp only [treeZ, e, z, Prod.map, treeZ_hom n, mapC, map_append]
  | 0, [], _ | _ + 1, [], _ | 0, _ :: _, _ | _ + 1, [_], _ => rfl
theorem wk_hom (a n x y) : wkK A' (CompiledCircuits.after f v) a n (f.w x) (f.w y) = mapC f (wkK A v a n x y) := by
  simp only [wkK, pop_hom h, mapC, map_cons, map_flatMap, Chk.map, h.tt, h.sel, h.z]; rfl
theorem rd_hom (i) : rdA A' P (CompiledCircuits.after f v) i = f.w (rdA A P v i) := by simp only [rdA, h.sel, h.H, map_cons, map_nil, h.z]; rfl
omit h in
theorem mb_hom (o) : mb (CompiledCircuits.after f v) d o = (mb v d o).map (Prod.map f.b f.b) := by simp only [mb, map_map]; rfl
theorem join_hom : ∀ os n l, joinA A' (CompiledCircuits.after f v) d alg os (f.n n) (f.n l) = Prod.map (mapC f) (Prod.map f.n f.n) (joinA A v d alg os n l)
  | [], _, _ => rfl
  | o :: r, n, l => by
    have e := join_hom r (A.selN (v.b o) (A.sub n (A.sub (v.n 2) (v.n o))) n) (A.selN (v.b o) (A.bits ((mb v d o).map fun x => A.or x.2 x.1)) l)
    simp only [h.sub, h.selN, h.bits, map_map, Function.comp_def, h.or] at e
    simp only [joinA, mb_hom, show ∀ i, (CompiledCircuits.after f v).b i = f.b (v.b i) from fun _ => rfl, show ∀ i, (CompiledCircuits.after f v).n i = f.n (v.n i) from fun _ => rfl]
    by_cases b : d ≤ 6 <;> simp only [b, ite_true, ite_false, map_map, Function.comp_def, Prod.map, e, mapC, cons_append, map_cons, map_append, Chk.map, h.le, h.sub, h.cB, h.bits, h.not, pol_hom h] <;> rfl
theorem jo_hom (e) : jo A' (CompiledCircuits.after f v) d alg e = Prod.map (mapC f) (Prod.map f.n f.n) (jo A v d alg e) := by simp only [jo, ← join_hom h, h.selN, h.cN]; rfl
theorem run8_hom (e) : run8 A' (CompiledCircuits.after f v) d alg e = Prod.map (mapC f) (Prod.map f.n f.n) (run8 A v d alg e) := by simp only [run8, jo_hom h, ← RecursiveSoundness.rows_hom h]; rfl
theorem oks_hom (e) : oks A' (CompiledCircuits.after f v) d e = (oks A v d e).map f.w := by
  unfold oks okA; simp only [mb_hom, map_cons, map_nil, map_map, Function.comp_def, h.H, h.n2, h.sel, h.bits]; rfl
theorem core8_hom (x e) : core8 A' (CompiledCircuits.after f v) d alg (f.w x) e = mapC f (core8 A v d alg x e) := by
  have j : (range' e 7).map (CompiledCircuits.after f v).b = ((range' e 7).map v.b).map f.b := by simp only [map_map]; rfl
  simp only [core8, opnK, j, oks_hom h, length_map, treeZ_hom h, tree_hom h, jo_hom h, run8_hom h, Prod.map, mapC, cons_append, map_cons, map_append, Chk.map, h.not, h.le, h.cN, pol_hom h]; rfl
theorem lf8_hom (n i) : lf8 A' P (CompiledCircuits.after f v) d alg n i = mapC f (lf8 A P v d alg n i) := by
  have e := s_nat P box_nat h (RecursiveSoundness.sv P v d i); have r := run8_hom (d := d) (alg := alg) h (sh v (P.lgE + 43)) (ex P d n)
  simp only [lf8, mapC, map_cons, Chk.map, h.cN, show ∀ k, sh (CompiledCircuits.after f v) k = CompiledCircuits.after f (sh v k) from fun _ => rfl, show RecursiveSoundness.sv P (CompiledCircuits.after f v) d i = CompiledCircuits.after f (RecursiveSoundness.sv P v d i) from rfl, e.1, e.2.2, r]; rfl
end
theorem rlCap_nat (P d alg n) : (rlCapR P d alg n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  have j : jn P (CompiledCircuits.after f v) d n = (jn P v d n).map f.b := by simp only [jn, map_map]; rfl
  refine ⟨?_, (rl_nat P d alg n h v).2⟩
  show _ = mapC f _
  have c := core8_hom (d := d) (alg := alg) h (sh v (P.lgE + 43)) (v.w (P.lgE + 9)) (ex P d n)
  simp only [mapC, Chk.map] at c
  simp only [rlCapR, rlCapK, kid_hom P h, slot_hom h, funext (lf8_hom h P v n), mapC, map_append, map_flatMap, map_cons, Chk.map, h.tt, ← tree_hom h, j, map_map, ← c]; rfl
theorem mm_nat (P q n m) : (mmR P q n m).Natural := fun {_ _ _ _ _ _ f A A'} h v => ⟨by
  show _ = mapC f _
  have w := fun a n x y => (wk_hom h v a n x y).symm
  simp only [mapC] at w
  cases q <;> simp only [mmR, mmK, kid_hom P h, rd_hom h, mapC, map_append, map_flatMap, w, ite_true, ite_false, Bool.false_eq_true, map_nil] <;> rfl, rfl, by simp only [mmR, map_cons, map_nil, map_map, Function.comp_def, h.H]; rfl⟩
theorem my_nat (P n) : (myR P n).Natural := fun {_ _ _ _ _ _ f A A'} h v => ⟨by
  show _ = mapC f _
  have w := fun a n x y => (wk_hom h v a n x y).symm
  simp only [mapC] at w
  simp only [myR, kid_hom P h, mapC, map_append, map_flatMap, w]; rfl, rfl, by simp only [myR, map_cons, map_nil, map_map, Function.comp_def, h.H]; rfl⟩
theorem ye_nat (P k) : (yeR P k).Natural := fun {_ _ _ _ _ _ f A A'} h v => ⟨by simp only [yeR, kid_hom P h, mapC, map_flatMap], rfl, by simp only [yeR, map_cons, map_nil, map_map, Function.comp_def, h.H, ch_hom h, h.z]; rfl⟩
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (v : Vars W U Bool) (d : Nat) (alg : U) {Θ : Type} (sg : Θ → W → W → Bool)
/-- the child at k, lifted -/
def kw (k : Nat) : W × RecursiveRows.Wit W := (o.H DomainTagNumber.it [v.w k, v.w (k + 1)], ⟨v.w 1, v.w 2, v.w 3, v.w 4, v.w 1, v.w 1, v.n 0, [kidW P v k], [], false, false, false, [], [], []⟩)
def kws (k : Nat) := (range k).map fun i => kw o P v (ko P i)
def wkC (a n : Nat) : Cs W := walkC ((range' 0 n).map fun j => popW v (a + 6 * j))
def mgV : Vw W Θ := let k := P.lgE + 9; reV o [kw o P v 5, kw o P v k] (v.w 1) (if v.b 0 then sn o (v.w 5) (v.w k) else v.w 5) [(tsn, [v.w 5, v.w k])]
def mmV (q : Bool) (n m : Nat) : Vw W Θ := let a := ko P 4; let b := a + 6 * m + 6
  reV o (kws o P v (3 + q.toNat)) (v.w 1) (v.w (a + 2)) ((range 4).map (fun i => (tls, [zero o, v.w (ko P i)])) ++ (wkC v a m ++ (wkC v b n ++ wkC v (b + 6 * n + 6) n)))
def myV (n : Nat) : Vw W Θ := reV o (kws o P v 2) (v.w 1) (v.w (ko P 2 + 2)) (wkC v (ko P 2) n)
def yeV (k : Nat) : Vw W Θ := let c := chain o (zero o) ((range k).map fun i => (v.w (ko P i), v.b (ko P i + (P.lgE + 4)))); reV o (kws o P v k) (v.w 1) c.1 c.2
/-- wr (m = 0), wc: children vk, join vt, slots vs, end vf -/
def wdV (k m n e : Nat) (vk vs : Nat → Vars W U Bool) (vt vf : Vars W U Bool) : Vw W Θ := let l := range' 1 k
  reV o (l.map fun i => kw o P (vk i) 5) (vf.w 1) (vf.w (2 + m)) ((tree o false false k (l.map vt.w) ((range' (k + 1) (k - 1)).map vt.b)).2 ++ ((chain o (zero o) (l.map fun s => (vt.w s, vt.b s))).2 ++
    (range m).flatMap fun i => (chain o ((vs i).w 2) ((sls n e).map fun s => ((vs i).w s, (vs i).b s))).2 ++ (sls n e).flatMap fun s => (ups o ((vs i).w s) (slW2 (vs i) e s).p).2))
def prs (os : List Nat) (f : Nat → W × W) : List (Pr W) := os.map fun i => ((v.w i, v.w (i + 2)), f i)
def nlW (os : List Nat) (f : Nat → W × W) : Vw W Θ := nlV o d alg sg (gw v d false (zero o) os) (RecursiveSoundness.runA (val o) v d alg os).2 (prs v os f)
def exW (i : Nat) : Bool × U × U := (v.b i, v.n i, (val o).bits ((mb v d i).map (·.1)))
def rlCapW (n : Nat) (p : W × W) : Vw W Θ := let u := sh v (P.lgE + 43); let e := ex P d n
  rlCapV o d alg sg (o.H DomainTagNumber.it [v.w 5, v.w 6]) ⟨rlW P v d n, (xs d e).map fun i => (exW o u d i, u.w i), (range' e 7).map u.b⟩ (run8 (val o) u d alg e).2 (prs u [8] fun _ => p)
variable (Hs : Hist) (r : Nat)
/-- the view is Local, its calls are BLAKE3's, q = root, children, then the rest e -/
def Rd (x : Vw W Θ) (q e : List W) : Prop := (Local o P Hs d alg r sg x ∧ T2 x.calls) ∧ q = x.root :: x.kids ++ e
variable {o P v d alg sg Hs r} {y : W} {q : List W} {D : Cs W} {Q : W → Prop}
theorem kw_ok {k} (h : Ok (kidK (val o) P v k)) : (kw o P v k).2.ok o P k1 [(kw o P v k).1] ∧ (kw o P v k).2.x = v.w 1 :=
  ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok h rfl rfl, rfl⟩⟩, rfl⟩, rfl⟩
theorem re_rd {ks : List (W × RecursiveRows.Wit W)} {x u C} (h : ∀ k ∈ ks, k.2.ok o P k1 [k.1] ∧ k.2.x = x) (g : ∀ D Q, Cl o D Q → C ⊆ D → (∀ k ∈ ks, Q (k.2.t o k1)) → Q u) (t : Tc C) (e : q = o.H DomainTagNumber.it [u, x] :: ks.map (·.1)) :
    Rd o P d alg sg Hs r (reV o ks x u C) q [] := ⟨⟨re_local h g, T2.of (Tc_app.2 ⟨Tc_cons.2 ⟨.inl (by decide : DomainTagNumber.it < 64), t⟩, Tc_flat.2 fun s _ => step_tc s⟩)⟩, e.trans (append_nil _).symm⟩
theorem wk_q (c : Cl o D Q) {a n x y} (h : Ok (wkK (val o) v a n x y)) (s : wkC v a n ⊆ D) (p : Q x) (q : Q y) : Q (v.w (a + 2)) := by
  simp only [Ok, wkK, forall_mem_cons, forall_mem_flatMap, mem_range] at h
  exact walk_q c _ _ _ _ s (walk_ok (a := a) n 0 (by simpa using h.2.2.2) (by rw [Nat.zero_add]; exact eq_of_beq h.2.2.1)) ((eq_of_beq h.1 : v.w a = x) ▸ p) ((eq_of_beq h.2.1 : v.w (a + 1) = y) ▸ q)
@[simp] theorem wk_tc {a n} : Tc (wkC v a n) := by simp [wkC, walkC]
theorem kws_ok {k} (h : Ok ((range k).flatMap fun i => kidK (val o) P v (ko P i))) : ∀ x ∈ kws o P v k, x.2.ok o P k1 [x.1] ∧ x.2.x = v.w 1 := forall_mem_map.2 fun i m => kw_ok (forall_mem_flatMap.1 h i m)
theorem mg_rd (h : (mgR P).Holds o v y q) : Rd o P d alg sg Hs r (mgV o P v) q [] :=
  have k := forall_mem_append.1 h.1
  re_rd (forall_mem_cons.2 ⟨kw_ok k.1, forall_mem_singleton.2 (kw_ok k.2)⟩) (fun _ _ c s t => Q_ite (c.up false (t _ (.head _)) (t _ (.tail _ (.head _))) (s (.head _))) (t _ (.head _))) (by simp) h.2.2.symm
theorem my_rd {n} (h : (myR P n).Holds o v y q) : Rd o P d alg sg Hs r (myV o P v n) q [] :=
  have k := forall_mem_append.1 h.1
  re_rd (kws_ok k.1) (fun _ _ c s t => wk_q c k.2 s (t _ (.head _)) (t _ (.tail _ (.head _)))) wk_tc h.2.2.symm
theorem ye_rd {k} (h : (yeR P k).Holds o v y q) : Rd o P d alg sg Hs r (yeV o P v k) q [] :=
  re_rd (kws_ok h.1) (fun _ _ c s t => chain_q c _ _ s c.z (forall_mem_map.2 fun i m => t _ (mem_map_of_mem m))) chain_tc (h.2.2.symm.trans (by simp only [yeR, ch_val, kws, map_map, Function.comp_def, Nat.add_sub_cancel]; rfl))
theorem mm_rd {u n m} (h : (mmR P u n m).Holds o v y q) : Rd o P d alg sg Hs r (mmV o P v u n m) q [] := by
  have k := h.1
  simp only [mmR, mmK, forall_mem_append] at k
  refine re_rd (kws_ok k.1.1.1) (fun D Q c s t => ?_) (by simp) (h.2.2.symm.trans (by simp only [mmR, kws, map_map]; rfl))
  simp only [append_subset] at s
  have g : ∀ i < 3 + u.toNat, Q (rdA (val o) P v i) := fun i l => have z := t _ (mem_map_of_mem (mem_range.2 l))
    Q_ite (c.up true c.z z (s.1 (mem_map_of_mem (f := fun i => (tls, [zero o, v.w (ko P i)])) (mem_range.2 (by cases u <;> simp at l <;> omega))))) z
  refine wk_q c k.2 s.2.1 (wk_q c k.1.1.2 s.2.2.1 (g 0 (by omega)) (g 1 (by omega))) ?_
  cases u
  · exact g 2 (by decide)
  · exact wk_q c k.1.2 s.2.2.2 (g 2 (by decide)) (g 3 (by decide))
theorem wd_rd {k m n e} {s t p q : Nat → W} {x u z} {vk vs : Nat → Vars W U Bool} {vt vf} (hk : ∀ i ∈ range' 1 k, (kdR P).Holds o (vk i) y [t i, s i, x])
    (ht : (tpR k).Holds o vt y (u :: (range' 1 k).map t)) (hs : ∀ i < m, (slR n e).Holds o (vs i) y [p i, q i, u]) (hf : (fnR m).Holds o vf y (z :: x :: if m = 0 then [u] else (range m).flatMap fun i => [p i, q i])) :
    Rd o P d alg sg Hs r (wdV o P k m n e vk vs vt vf) (z :: (range' 1 k).map s) [] := by
  obtain ⟨-, -, ht⟩ := ht; obtain ⟨f1, -, hf⟩ := hf
  simp only [tpR, fnR, cons.injEq] at ht hf; obtain ⟨rfl, rfl, hf⟩ := hf
  have b := fun i m => by simpa only [kdR, cons.injEq, and_true] using (hk i m).2.2
  refine re_rd (forall_mem_map.2 fun i m => (b i m).2.2 ▸ kw_ok (hk i m).1) (fun D Q c w g => ?_) (by simp) (by rw [map_map]; exact congrArg (_ :: ·) (map_congr_left fun i m => (b i m).2.1.symm))
  simp only [append_subset] at w
  have g : ∀ i ∈ range' 1 k, Q (vt.w i) := fun i m => by rw [map_inj_left.1 ht.2 i m, ← (b i m).1]; exact g _ (mem_map_of_mem m)
  have top : Q u := by
    have a := tree_q c _ _ _ w.1 (forall_mem_map.2 g)
    rw [← ht.1]; simp only [topA, tree_val, ch_val]; exact Q_ite (Q_ite (chain_q c _ _ w.2.1 c.z (forall_mem_map.2 g)) a) a
  split at hf
  · subst m; exact (cons.inj hf).1 ▸ top
  have j : ∀ l : List Nat, (l.flatMap fun i => [vf.w (2 + (i + 1)), vf.w (2 + i)]) = l.flatMap (fun i => [p i, q i]) → ∀ i ∈ l, vf.w (2 + (i + 1)) = p i ∧ vf.w (2 + i) = q i := fun l => by induction l <;> simp_all
  have : ∀ i ≤ m, Q (vf.w (2 + i)) := fun i => by
    induction i with
    | zero => intro; have := f1 _ (.head _); rw [show (m != 0) = true by simpa] at this; exact (eq_of_beq this : vf.w 2 = zero o) ▸ c.z
    | succ i ih =>
      intro l; have a := j _ hf i (mem_range.2 l); have z := (hs i l).2.2; simp only [slR, cons.injEq, and_true, ch_val] at z
      have w := append_subset.1 fun _ y => w.2.2 (mem_flatMap.2 ⟨i, mem_range.2 l, y⟩)
      rw [a.1, ← z.1]
      exact chain_q c _ _ w.1 (by rw [z.2.1, ← a.2]; exact ih (by omega)) (forall_mem_map.2 fun s y =>
        slot_q c (slD_ok fun _ b => (hs i l).1 _ (mem_flatMap.2 ⟨s, y, b⟩)) (fun _ b => w.2 (mem_flatMap.2 ⟨s, y, b⟩)) (z.2.2 ▸ top))
  exact this m (Nat.le_refl _)
theorem pr_t2 {l : List (Pr W)} : T2 (prC l) := forall_mem_flatMap.2 fun _ _ => by simp
theorem levZ_ok : ∀ (l : List W) j, Ok (levZ (val o) l j) → levz o l j
  | _ :: _ :: r, j, h => Bool.and_eq_true_iff.2 ⟨by simpa [Chk.ok, val, zero, Alg.z] using h _ (.head _), levZ_ok r _ fun c m => h c (.tail _ m)⟩
  | [_], _, _ | [], _, _ => rfl
theorem treeZ_ok : ∀ n (l : List W) j, Ok (treeZ (val o) n l j) → treez o n l j
  | n + 1, _ :: _ :: _, j, h => by simp only [Ok, treeZ, lev_val, forall_mem_append] at h; exact Bool.and_eq_true_iff.2 ⟨levZ_ok _ _ h.1, treeZ_ok n _ _ h.2⟩
  | 0, [], _, _ | _ + 1, [], _, _ | 0, _ :: _, _, _ | _ + 1, [_], _, _ => rfl
theorem bits_ok {z : List (Bool × Bool)} (n : z.length ≤ 64) (c : ∀ x ∈ z, (!x.1 || !x.2) = true) : let k := (UInt64.ofNat (ofBits (z.map (·.1)))).toNat; let l := (UInt64.ofNat (ofBits (z.map (·.2)))).toNat
    l &&& k = 0 ∧ ofBits (z.map fun x => x.2 || x.1) = l ||| k := by
  have w := fun f : Bool × Bool → Bool => Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ofBits_lt (z.map f)) (Nat.pow_le_pow_right (by decide) (length_map f ▸ n)))
  simp only [UInt64.toNat_ofNat', w]
  refine ⟨Nat.eq_of_testBit_eq fun j => ?_, Nat.eq_of_testBit_eq fun j => ?_⟩ <;> simp only [Nat.testBit_and, Nat.testBit_or, bit_of, getD, getElem?_map] <;> cases e : z[j]? <;> simp
  have := c _ (mem_of_getElem? e); revert this; rename_i x; cases x.1 <;> cases x.2 <;> simp
theorem joinA_ok : ∀ os n l, Ok (joinA (val o) v d alg os n l).1 → joins (v.n 2) (os.map (exW o v d)) n l = some (joinA (val o) v d alg os n l).2 ∧ ∀ i ∈ os, v.b i → v.b 0 ∧ v.w 5 = polA (val o) v d alg
  | [], _, _, _ => ⟨rfl, nofun⟩
  | i :: r, n, l, h => by
    simp only [Ok, joinA, cons_append, forall_mem_cons, forall_mem_append, forall_mem_map, Chk.ok] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h⟩ := h
    have ih := joinA_ok r _ _ h
    refine ⟨?_, fun e => ⟨by rwa [e] at h1, eq_of_beq (by rwa [e] at h2)⟩, ih.2⟩
    rw [← ih.1, map_cons, exW, joins]
    revert h3 h4; cases v.b i <;> intro h3 h4
    · rfl
    by_cases b : d ≤ 6
    · rw [ite_eq_left b] at h4
      have m := bits_ok (z := mb v d i) (by simpa [mb] using Nat.pow_le_pow_right (by decide : 0 < 2) b) h5
      cases eq_of_beq h4
      rw [ite_eq_left]
      · exact congrArg _ (congrArg UInt64.ofNat m.2.symm)
      · exact Bool.and_eq_true_iff.2 ⟨by revert h3; simp [Alg.le, val], beq_iff_eq.2 m.1⟩
    · rw [ite_eq_right b] at h4; cases h4
variable (hd : d < 64) (nj : ChainCircuits.NumInj o)
include hd nj
theorem nl_rd {os f} (h : (gR d alg false os).Holds o v y q) (t : Tied o (prs v os f)) : Rd o P d alg sg Hs r (nlW o v d alg sg os f) q (os.map fun i => o.H 1033 [v.w i, v.w (i + 2)]) :=
  have g := fun s => g_ok (P := P) (Hs := Hs) (sg := s) (lk := no) (rr := no) (kn := []) h nofun
  ⟨⟨nl_local hd nj rfl rfl t fun s p => eq_of_beq (Bool.and_eq_true_iff.1 ((g s).1 (forall_mem_map.1 p))).2, forall_mem_append.2 ⟨fun _ m => st_t2 _ _ (mem_append_left _ m), pr_t2⟩⟩, (g no).2⟩
theorem rlCap_rd {n p} (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) (h : (rlCapR P d alg n).Holds o v y q) (t : o.H 1033 [v.w (P.lgE + 51), v.w (P.lgE + 53)] = o.H 1033 [p.1, p.2]) :
    Rd o P d alg sg Hs r (rlCapW o P v d alg sg n p) q [o.H 1033 [v.w (P.lgE + 51), v.w (P.lgE + 53)]] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [rlCapR, rlCapK, core8, opnK, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap] at h
  obtain ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, c1, c2, c3, ⟨c4, c5⟩, c6⟩, h5⟩ := h
  have j := joinA_ok _ _ _ c5; have w := fun s => RecursiveSoundness.rowsA_ok (sg := s) _ _ _ c6
  refine ⟨⟨rlCap_local hd nj hr (forall_mem_singleton.2 t) fun s z => ?_, forall_mem_append.2 ⟨st_t2 _, forall_mem_append.2 ⟨T2.of tree_tc, forall_mem_append.2 ⟨forall_mem_map.2 fun _ _ => by simp [RlCap.okc, okC], pr_t2⟩⟩⟩⟩, ?_⟩
  · simp only [RlCap.ok, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨(kw_ok h1).1, beq_self_eq_true _, beq_self_eq_true _⟩, sl_ok h2⟩, sl_ok h3⟩, beq_self_eq_true _⟩, beq_iff_eq.2 ((ite_eq_left ?_).trans ?_)⟩, ?_⟩, all_eq_true.2 (forall_mem_map.2 fun i m => ?_)⟩
    · have e : RlCap.oks o ⟨rlW P v d n, (xs d (ex P d n)).map fun i => (exW o (sh v (P.lgE + 43)) d i, (sh v (P.lgE + 43)).w i), (range' (ex P d n) 7).map (sh v (P.lgE + 43)).b⟩ = oks (val o) (sh v (P.lgE + 43)) d (ex P d n) := rfl
      simp only [Bool.and_eq_true, e, ← tree_val]
      refine ⟨⟨⟨⟨⟨c3, treeZ_ok _ _ _ c4⟩, rfl⟩, ?_⟩, all_eq_true.2 (forall_mem_map.2 fun i m => ?_)⟩, ?_⟩
      · revert c1 c2; simp only [rlW, gw, Chk.ok]; cases (sh v (P.lgE + 43)).b 0 <;> simp [Alg.le, val, hc, polC, polA, auOf, -UInt64.lt_one_iff]; exact fun a b => ⟨decide_eq_true a, b⟩
      · cases e : (sh v (P.lgE + 43)).b i
        · simp [exW, e]
        · exact Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2 ⟨(j.2 i m e).1, beq_iff_eq.2 (j.2 i m e).2⟩))
      · cases e : (sh v (P.lgE + 43)).b 8
        · simp [rlW, gw, rowW, e]
        · exact Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 (((w s).2 8 (.head _)).2 e)))
    · exact (congrArg (Option.bind · _) j.1).trans ((w s).1 (forall_mem_singleton.2 (z _ (.head _))))
    · simp only [Rl.inn, rlW, length_map, length_range, map_map, ← tree_val]; exact h0
    · have k := h5 i m
      simp only [lf8, forall_mem_cons, Chk.ok] at k
      refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Option.isSome_iff_exists.2 ⟨_, (R_s P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P box _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 k.2.2.2⟩))⟩⟩, ?_⟩
      obtain ⟨a, b, c, -⟩ := k
      cases e : v.b (lf P d i) <;> rw [e] at a b c <;> simp only [lfW, e]
      · rfl
      · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨a, b⟩, c⟩
  · simp only [rlCapR, rlCapW, rlCapV, rlR, StStep.root, Rl.out, rlW, length_map, length_range, map_map, ← tree_val]
    rw [show v.w (P.lgE + 54) = _ from ((w no).2 8 (.head _)).1, show outA (val o) P v d = (fun x => Lf.out o x) ∘ lfW P v d from funext fun i => by cases i <;> rfl]; rfl
end LedgerRules.RecursiveRows.CappedTexts
#print axioms LedgerRules.RecursiveRows.CappedTexts.rlCap_nat
#print axioms LedgerRules.RecursiveRows.CappedTexts.mm_nat
#print axioms LedgerRules.RecursiveRows.CappedTexts.mm_rd
#print axioms LedgerRules.RecursiveRows.CappedTexts.wd_rd
#print axioms LedgerRules.RecursiveRows.CappedTexts.nl_rd
#print axioms LedgerRules.RecursiveRows.CappedTexts.rlCap_rd
