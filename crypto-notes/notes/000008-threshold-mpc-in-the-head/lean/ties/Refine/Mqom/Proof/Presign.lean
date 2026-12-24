import Refine.Mqom.Proof.Answers
import Refine.Mqom.Proof.Public
import Refine.Mqom.Proof.Line
/-! Presigning -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem Set.cut (h : Set P p) (u : K) : cut P u = u := by cases h <;> simp [Mqom.cut, Mqom.Params.tail]
theorem Set.toBits_tail (h : Set P p) (u : K) : toBits (u.val.setWidth P.tail) = toBits u.val := by
  cases h <;> rfl

theorem line_commitments_spec (h : Set P p) (salt : K) {leaves : Slice U8} {aux : Slice K}
    {T : Nat → Tree (K × K) P.ell} {A : Nat → K}
    (hl : bits leaves.val = (List.range P.tau).flatMap fun e => (T e).toList.flatMap pairBits) (ha : aux.val = tab P.tau A) :
    hash.commitments p salt leaves aux ⦃ r =>
      r.val.map dig = tab P.tau fun e => ev (fns P D) (lineCommit salt e (T e) (A e)) ⦄ := by
  refine spec_mono (commitments_spec h salt (fun e _ => by rw [length_pairBits, length_toList]) hl (by simp [ha])) ?_
  intro r hr
  rw [hr]
  refine List.map_congr_left fun e he => ?_
  have : aux.val.getD e 0 = A e := by simp [ha, tab, List.mem_range.1 he]
  rw [this, lineCommit, h.toBits_tail]
  exact (ev_hash (P := P) (D := D) .hash7 _).symm

theorem flatMap_tab {α : Type} (n k : Nat) (g : Nat → Nat → α) :
    ((List.range n).flatMap fun e => tab k (g e)) = tab (n * k) fun t => g (t / k) (t % k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
    simp only [tab, List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp [Nat.add_comm (n * k), Nat.add_mul_div_right _ _ (show 0 < k by omega), Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

theorem table_eq (δ : K) (T : Nat → Tree K P.ell) : (table δ (.ofFn fun e : Fin P.tau => T e)).toList.rotateLeft =
    ((List.range P.tau).flatMap fun e => tab P.ell fun j => (T e).first (P.ell - 1 - j)) ++ [δ] := by
  have : (table δ (.ofFn fun e : Fin P.tau => T e)).toList =
      δ :: tab (P.tau * P.ell) fun t => (T (t / P.ell)).first (P.ell - 1 - t % P.ell) := by
    refine List.ext_getElem (by simp [Params.entries]; omega) fun c h h' => ?_
    cases c with
    | zero => simp [table]
    | succ c => simp [table, tab, div_lt (show c < P.tau * P.ell by simpa using h')]
  rw [this, flatMap_tab]
  have : 0 < P.tau * P.ell := Nat.mul_pos (by have := two_le_tau (P := P); omega) ell_pos
  simp [List.rotateLeft, Nat.mod_eq_of_lt, this, show ¬P.tau * P.ell = 0 by omega]

/-- Tree `e` of the signer. -/
def grove (D : K → K → K) (P : Params) (salt δ : K) (roots : List K) (e : Nat) : Tree K P.ell :=
  ev (fns P D) (correlated (nodeKey P salt e) P.ell δ (roots.getD e 0))
def leavesOf (D : K → K → K) (P : Params) (salt δ : K) (roots : List K) (e : Nat) : Tree Leaf P.ell :=
  (grove D P salt δ roots e).map fun u => ev (fns P D) (leaf salt e u)

theorem presign_loop_spec (h : Set P p) (roots : Slice K) (hr : roots.val.length = P.tau) (salt δ w₁ : K) :
    presignature.SecretKey.presign_inner_loop ⟨0#usize, p.tau⟩ roots salt p.tau p.depth p.field p.grinding δ w₁
      (.new _) (.new _) (.new _) (.new _) (.new _) ⦃ out =>
      let t := leavesOf D P salt δ roots.val
      out.1.val = ((List.range P.tau).flatMap fun e => tab P.ell fun j => (grove D P salt δ roots.val e).first (P.ell - 1 - j)) ∧
      bits out.2.1.val = ((List.range P.tau).flatMap fun e => ((t e).map (·.com)).toList.flatMap pairBits) ∧
      out.2.2.1.val = (tab P.tau fun e => w₁ + ((t e).map (·.w)).sum) ∧
      out.2.2.2.1.val.length = P.tau ∧
      (∀ e (he : e < out.2.2.2.1.val.length), Words out.2.2.2.1.val[e].val 64 ((x₀ (t e)).getD · 0)) ∧
      out.2.2.2.2.val.map pair = tab P.tau fun e => (⟨pack (u₀ (t e)) 128⟩, ⟨pack (u₁ (t e)) 128⟩) ⦄ := by
  have hs := h.sizes
  have hτ := h.tau
  have := usize_big
  unfold presignature.SecretKey.presign_inner_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec K × alloc.vec.Vec U8 × alloc.vec.Vec K ×
      alloc.vec.Vec (Std.Array U16 64#usize) × alloc.vec.Vec (Std.Array K 2#usize)) =>
      let t := leavesOf D P salt δ roots.val
      out.1.val = ((List.range k).flatMap fun e => tab P.ell fun j => (grove D P salt δ roots.val e).first (P.ell - 1 - j)) ∧
      bits out.2.1.val = ((List.range k).flatMap fun e => ((t e).map (·.com)).toList.flatMap pairBits) ∧
      out.2.2.1.val = (tab k fun e => w₁ + ((t e).map (·.w)).sum) ∧
      out.2.2.2.1.val.length = k ∧
      (∀ e (he : e < out.2.2.2.1.val.length), Words out.2.2.2.1.val[e].val 64 ((x₀ (t e)).getD · 0)) ∧
      (out.2.2.2.2.val.map pair = tab k fun e => (⟨pack (u₀ (t e)) 128⟩, ⟨pack (u₁ (t e)) 128⟩)) ∧
      out.1.val.length = k * P.ell ∧ out.2.1.val.length = k * (32 * 2 ^ P.ell)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨tb, lv, co, x0, u⟩ hi e ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
    have hu : u.val.length = i.val := by simpa using congrArg List.length h6
    have hco : co.val.length = i.val := by simp [h3]
    have hp : 2 ^ P.ell ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
    have b1 : i.val * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
    have b2 : i.val * (32 * 2 ^ P.ell) ≤ 17 * (32 * 2 ^ 11) := Nat.mul_le_mul (by omega) (by omega)
    simp only [presignature.SecretKey.presign_inner_loop.body, e, bind_tc_ok]
    step as ⟨g, hg⟩
    step with tree_expand_spec (D := D) h as ⟨seeds, sums, hseeds, hsums⟩
    have hg' : g = roots.val.getD i.val 0 := by simp [hg, show i.val < roots.val.length by omega]
    rw [hg'] at hseeds hsums
    change _ = (grove D P salt δ roots.val i.val).toList at hseeds
    have hsl : sums.val.length = P.ell := by simp [hsums]
    step with extend_spec as ⟨tb1, htb⟩
    · exact fun _ _ => rfl
    · rw [deref_val]; omega
    step with commit_spec (P := P) (D := D) as ⟨v, hv⟩
    have hvl : v.val.length = 2 ^ P.ell := by simpa [hseeds, length_toList] using congrArg List.length hv
    step with append_pairs_spec as ⟨lv1, hlv, hlv'⟩
    · rw [deref_val]; omega
    step with streams_spec (P := P) (D := D) as ⟨v1, hv1⟩
    step with fold_spec (t := leavesOf D P salt δ roots.val i.val) h as ⟨v2, hv2⟩
    · simp [hv1, hseeds, leavesOf, toList_map]
    step with line_new_spec (t := leavesOf D P salt δ roots.val i.val) h as ⟨l, hl⟩
    · rwa [deref_val]
    step*
    have hk := hl.key_sum
    rw [pair_eq, Prod.mk.injEq] at hk
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · simp [htb, h1, hsums, List.range_succ, grove]
    · simp [hlv, h2, hv, hseeds, List.range_succ, leavesOf, toList_map, Function.comp_def]
    · simp [corrections1_post, h3, tab_succ, g2_post, g1_post, hk.2, GF.add_comm]
    · simp [x01_post, h4]
    · intro e he
      simp only [x01_post, List.getElem_append]
      split
      · exact h5 _ _
      · obtain rfl : e = i.val := by simp [x01_post] at he; omega
        simpa using hl.x0
    · simp [u1_post, h6, tab_succ, hl.u]
    · simp [htb, h7, hsl, Nat.succ_mul]
    · simp [hlv', h8, hvl, Nat.succ_mul]
  · rintro it it' ⟨tb, lv, co, x0, u⟩ e ⟨h1, h2, h3, h4, h5, h6, -⟩
    simp only [presignature.SecretKey.presign_inner_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hτ ▸ ⟨h1, h2, h3, h4, h5, h6⟩⟩

def linesOf (D : K → K → K) (pk : PK P) (w : Vector K 2) (salt : K) (roots : List K) : Vector (Line P) P.tau :=
  .ofFn fun e => ev (fns P D) (Selection.Mqom.line (ev (fns P D) (Selection.Mqom.equations pk.seed)) w salt e
    (leavesOf D P salt w[0] roots e))

theorem ev_preFrom (pk : PK P) (w salt) (roots : Vector K P.tau) : ev (fns P D) (preFrom pk w salt roots) =
    ((assemble pk salt (linesOf D pk w salt roots.toList)).1, (assemble pk salt (linesOf D pk w salt roots.toList)).2,
      table w[0] (.ofFn fun e => grove D P salt w[0] roots.toList e)) := by
  have (e : Fin P.tau) : roots.toList.getD e 0 = roots[e.val] := by simp
  simp only [preFrom, finish, allLeaves, ev_bind, ev_tabulate, ev_pure, ev_mapM, linesOf, leavesOf, grove, this,
    Fin.getElem_fin, Vector.getElem_ofFn]
  congr 3
  ext e he : 1
  simp [Tree.map_map, seed_leaf, Tree.map_id']

theorem blockAt_array {x : Digest} {j : Nat} {a : Std.Array U8 16#usize} (h : a.val = (x.val.drop (16 * j)).take 16) :
    (⟨ofBits 128 (bits a.val)⟩ : K) = blockAt (bits x.val) j := by
  rw [h, bits_take, bits_drop, TfCore.ofBits_take _ (by omega), blockAt, ← Nat.mul_assoc]

theorem presign_inner_spec {sk : keys.SecretKey} (h : Set P sk.public.params) (salt : K) {roots : Vector K P.tau}
    {r : Slice K} (hr : r.val = roots.toList) : presignature.SecretKey.presign_inner sk r salt ⦃ s =>
      PresigOf s (ev (fns P D) (preFrom (pkOf P sk.public) (keyOf sk.x) salt roots)) ⦄ := by
  have hs := h.sizes
  have := usize_big
  rw [ev_preFrom, ← hr]
  unfold presignature.SecretKey.presign_inner
  step as ⟨s, hs⟩
  step with array_spec as ⟨a, ha⟩
  step as ⟨δ, hδ⟩
  step as ⟨s1, hs1⟩
  step with array_spec as ⟨a1, ha1⟩
  step as ⟨w₁, hw⟩
  rw [blockAt_array (x := sk.x) (j := 0) (by simp [ha, hs])] at hδ
  rw [blockAt_array (x := sk.x) (j := 1) (by simp [ha1, hs1])] at hw
  change _ = (keyOf sk.x)[0] at hδ
  change _ = (keyOf sk.x)[1] at hw
  subst hδ hw
  step with presign_loop_spec (D := D) h as ⟨tb, lv, co, x0, u, h1, h2, h3, h4, h5, h6⟩
  · simp [hr]
  have : tb.val.length ≤ 17 * 11 := by
    rw [h1, flatMap_tab, length_tab]; exact Nat.mul_le_mul (by omega) (by omega)
  step as ⟨tb1, htb⟩
  step with line_commitments_spec (D := D) h salt (by rw [deref_val, h2]) (by rw [deref_val, h3]) as ⟨com, hcom⟩
  step with sign_answers_spec (D := D) h (by rw [deref_val, h4]) (by simpa using h5) (by rw [deref_val, h6])
    (by rw [deref_val, hcom]) as ⟨ans, hans⟩
  generalize hL : linesOf D (pkOf P sk.public) (keyOf sk.x) salt r.val = lines
  have hl (e : Nat) (he : e < P.tau) := congrArg (·[e]) hL.symm
  simp only [linesOf, Vector.getElem_ofFn, ev_line, h.cut] at hl
  have map {α : Type} (g : Line P → α) (g' : Nat → α) (H : ∀ e (he : e < P.tau), g lines[e] = g' e) :
      lines.toList.map g = tab P.tau g' :=
    List.ext_getElem (by simp) fun e he _ => by simp [tab, H e (by simpa using he)]
  step with split_answers_spec _ (pkOf P sk.public) salt (lines := lines) as ⟨pubans, hid, hpa, hhid⟩
  · rw [deref_val, hans, answersOf, List.flatMap_def, List.flatMap_def, map _ _ fun e he => by rw [hl e he]]; rfl
  step with public_new_spec (pub := (assemble (pkOf P sk.public) salt lines).1) (salt := salt) h rfl rfl as ⟨pub, hpub⟩
  · rw [deref_val, h2, assemble, Vector.toList_map, List.flatMap_map, List.flatMap_def, List.flatMap_def,
      map _ _ fun e he => by rw [hl e he]]; rfl
  · rw [h3, assemble, Vector.toList_map, map _ _ fun e he => by rw [hl e he]]
  · rw [deref_val, hcom, assemble, Vector.toList_map, map _ _ fun e he => by rw [hl e he]]
  exact ⟨hpub, hhid, by rw [TableOf, table_eq, htb, h1]⟩

end Refine.Mqom
