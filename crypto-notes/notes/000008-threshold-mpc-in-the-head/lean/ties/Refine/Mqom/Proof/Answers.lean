import Refine.Mqom.Proof.AnswersGrid
import Refine.Mqom.Proof.Pack
import Refine.Mqom.Proof.Hash
/-! The answers of the signer and of the verifier -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem gamma_eq (c : BitVec 256) : ev (fns P D) (gamma c) =
    .ofFn fun r : Fin P.eta => .ofFn fun j : Fin P.m => elem (xof 8 (toBits c) (128 * P.m)) (r * P.m + j) := rfl

theorem tab_spec {α β : Type} {f : α → β} {l : Slice α} {n g} (h : l.val.map f = tab n g) (i : Usize) (hi : i.val < n) :
    l.index_usize i ⦃ x => f x = g i.val ⦄ := by
  have : l.val.length = n := by simpa using congrArg List.length h
  step as ⟨x, hx⟩
  simpa [hx, tab, hi, this] using congrArg (·[i.val]?) h

theorem cells (h : Set P p) : P.tau * P.m ≤ 17 * 32 := Nat.mul_le_mul h.sizes.2.2.2.2.1 h.sizes.2.2.2.2.2.2.2.1

theorem solution_spec (h : Set P p) (x : Digest) :
    field.embed_all x.to_slice ⦃ r => Words (P := P) r.val 64 ((solution (keyOf x)).getD · 0) ⦄ := by
  simpa [keyOf] using embed_all_spec h x.to_slice (by simp)

variable {n m : Usize} {z z' : alloc.vec.Vec U16} {Q : Equations P} {X : Nat → Vector (L P) P.n} {s eqs}

section
variable {sk : keys.SecretKey} {Z Z' : Nat → Vector (L P) P.m}

theorem sign_column (h : Set P p) (hn : n.val = P.tau) (hm : m.val = P.m) {i : Usize} (hi : i.val < P.m)
    {a b c : alloc.vec.Vec U16} {A B C} (ha : Words a.val P.tau A) (hb : Words b.val P.tau B) (hc : Words c.val P.tau C)
    (hZ : ∀ e, (Z e)[i.val] = B e) (hZ' : ∀ e, (Z' e)[i.val] = C e + A e)
    (hz : Filled z.val Z i.val 0) (hz' : Filled z'.val Z' i.val 0) :
    presignature.SecretKey.answers_loop0_loop0 ⟨0#usize, n⟩ m z z' i a b c ⦃ (z z' : alloc.vec.Vec U16) =>
      Filled z.val Z (i.val + 1) 0 ∧ Filled z'.val Z' (i.val + 1) 0 ⦄ := by
  refine index_loop _ (fun e (z : alloc.vec.Vec U16 × alloc.vec.Vec U16) =>
    Filled z.1.val Z i.val e ∧ Filled z.2.val Z' i.val e) _ _ _ _ (by simp) ⟨hz, hz'⟩ ?_ ?_
  · intro e it it' ⟨z, z'⟩ he q ⟨hz, hz'⟩
    dsimp only at hz hz'
    have := cell_lt (hn ▸ he) hi
    have := cells h
    have := hz.1
    have := hz'.1
    simp only [presignature.SecretKey.answers_loop0_loop0.body, q, bind_tc_ok]
    step with vec_word hb as ⟨_, q⟩; subst q
    step; step; step as ⟨_, _, _, _⟩
    step with vec_word hc as ⟨_, q⟩; subst q
    step with vec_word ha as ⟨_, q⟩; subst q
    step; step as ⟨_, _, _, _⟩
    step with xor_word as ⟨_, q⟩; subst q
    exact ⟨_, rfl, by simpa [*] using hz.set (hn ▸ he) hi, by simpa [*] using hz'.set (hn ▸ he) hi⟩
  · intro it it' ⟨z, z'⟩ q ⟨hz, hz'⟩
    simpa [presignature.SecretKey.answers_loop0_loop0.body, q] using And.intro (hn ▸ hz).next (hn ▸ hz').next

theorem sign_table (h : Set P sk.public.params) (hn : n.val = P.tau) (hm : m.val = P.m) {x0 x : alloc.vec.Vec U16} {w}
    (hx0 : Lanes x0.val P.tau X) (hx : Lanes x.val P.tau fun _ => w) (hs : VectorsOf sk.public.params s P.tau X)
    (hq : EquationsOf eqs Q) (hz : z.val.length = P.tau * P.m) (hz' : z'.val.length = P.tau * P.m) :
    presignature.SecretKey.answers_loop0 sk ⟨0#usize, m⟩ n x0 x s eqs m z z' ⦃ (z z' : alloc.vec.Vec U16) =>
      Filled z.val (fun e => z₀ Q (X e)) P.m 0 ∧ Filled z'.val (fun e => z₁ Q w (X e)) P.m 0 ⦄ := by
  have := h.sizes
  refine index_loop _ (fun i (z : alloc.vec.Vec U16 × alloc.vec.Vec U16) =>
    Filled z.1.val (fun e => z₀ Q (X e)) i 0 ∧ Filled z.2.val (fun e => z₁ Q w (X e)) i 0) _ _ _ _ (by simp)
    ⟨.start hz, .start hz'⟩ ?_ ?_
  · intro i it it' ⟨z, z'⟩ hi q ⟨hz, hz'⟩
    simp only [presignature.SecretKey.answers_loop0.body, q, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift]
    step with equation_spec hq as ⟨q, hq⟩
    step with times_spec h hs hq as ⟨v, hv⟩
    step with dot_b_spec h hs hq as ⟨a, ha⟩
    step with dots_spec (count := P.tau) h (by omega) (by omega) hv.deref hx0.deref as ⟨b, hb⟩
    step with times_transpose_spec h hs hq as ⟨t, ht⟩
    step with add_spec (sum := v.slice) hv ht.deref as ⟨v', hv'⟩
    replace hv' := Lanes.add (u := fun e => mulVec Q[i.val].A (X e)) (v := fun e => mulVecT Q[i.val].A (X e)) h hv'
    step with dots_spec (count := P.tau) h (by omega) (by omega) (Lanes.deref (v := ⟨v'⟩) hv') hx.deref as ⟨c, hc⟩
    step with sign_column h hn hm (hm ▸ hi) ha hb hc (hz := hz) (hz' := hz') as ⟨z, z', hz, hz'⟩
    · simp [z₀]
    · intro e
      simp only [z₁, Vector.getElem_map, add_dot, dot_mulVecT, L.add_assoc]
    · exact ⟨_, rfl, hz, hz'⟩
  · intro it it' ⟨z, z'⟩ q hz
    simpa [presignature.SecretKey.answers_loop0.body, q, hm] using hz

theorem sign_rows (h : Set P p) (hm : m.val = P.m) {u : Slice (Std.Array K 2#usize)} {com : Slice Digest}
    {U V : Nat → Vector (L P) P.eta} {C : Nat → BitVec 256}
    (hu : u.val.map pair = tab P.tau fun e => (⟨pack (U e) 128⟩, ⟨pack (V e) 128⟩)) (hc : com.val.map dig = tab P.tau C)
    (hz : Filled z.val Z P.m 0) (hz' : Filled z'.val Z' P.m 0) :
    presignature.SecretKey.answers_loop1 ⟨0#usize, p.tau⟩ u com p.tau p.depth p.field p.grinding m z z'
      (.with_capacity _ n) ⦃ out => out.val = (List.range P.tau).flatMap fun e =>
        [⟨pack (U e + mulVec (ev (fns P D) (gamma (C e))) (Z e)) 128⟩,
          ⟨pack (V e + mulVec (ev (fns P D) (gamma (C e))) (Z' e)) 128⟩] ⦄ := by
  have := h.sizes
  have hn := h.tau
  refine index_loop _ (fun k (out : alloc.vec.Vec K) => out.val.length = 2 * k ∧ out.val = (List.range k).flatMap fun e =>
    [⟨pack (U e + mulVec (ev (fns P D) (gamma (C e))) (Z e)) 128⟩,
      ⟨pack (V e + mulVec (ev (fns P D) (gamma (C e))) (Z' e)) 128⟩]) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · intro e it it' out he q ⟨hl, ho⟩
    have := cell_le (hn ▸ he)
    have := cells h
    have := Nat.add_mul e.val 1 P.m
    simp only [presignature.SecretKey.answers_loop1.body, q, bind_tc_ok]
    step with tab_spec hc as ⟨c, hc⟩
    step with batching_matrix_spec h as ⟨g, hg⟩
    step with tab_spec hu as ⟨a, ha⟩
    rw [pair_eq, Prod.mk.injEq] at ha
    step as ⟨_, q⟩; subst q
    step; step; step
    step with row_spec hz (hn ▸ he) as ⟨w, hw⟩
    step with batch_spec h hg.deref hw as ⟨_, q⟩; subst q
    step as ⟨_, q⟩; subst q
    step as ⟨o, ho₁⟩
    have : o.val.length = 2 * e.val + 1 := by simp [ho₁, hl]
    step as ⟨_, q⟩; subst q
    step
    step with row_spec hz' (hn ▸ he) as ⟨w', hw'⟩
    step with batch_spec h hg.deref hw' as ⟨_, q⟩; subst q
    step as ⟨_, q⟩; subst q
    step as ⟨o', ho₂⟩
    refine ⟨_, rfl, by simp [ho₂, this]; omega, ?_⟩
    rw [List.range_succ, List.flatMap_append, ← ho]
    simp [ho₂, ho₁, pack_add, gamma_eq, hc, ha]
  · intro it it' out q ho
    simpa [presignature.SecretKey.answers_loop1.body, q, hn] using ho.2
end

theorem sign_answers_spec {sk : keys.SecretKey} (h : Set P sk.public.params) {x0 : Slice (Std.Array U16 64#usize)}
    {u : Slice (Std.Array K 2#usize)} {com : Slice Digest} {X : Nat → Vector (L P) P.n} {U V : Nat → Vector (L P) P.eta}
    {C : Nat → BitVec 256} (hl : x0.val.length = P.tau)
    (hx : ∀ e (he : e < x0.val.length), Words x0.val[e].val 64 ((X e).getD · 0))
    (hu : u.val.map pair = tab P.tau fun e => (⟨pack (U e) 128⟩, ⟨pack (V e) 128⟩))
    (hc : com.val.map dig = tab P.tau C) : presignature.SecretKey.answers sk x0 u com ⦃ r =>
      let eqs := ev (fns P D) (Selection.Mqom.equations (dig sk.public.seed))
      r.val = (List.range P.tau).flatMap fun e =>
        let Γ := ev (fns P D) (gamma (C e))
        [⟨pack (U e + mulVec Γ (z₀ eqs (X e))) 128⟩, ⟨pack (V e + mulVec Γ (z₁ eqs (solution (keyOf sk.x)) (X e))) 128⟩] ⦄ := by
  have := h.sizes
  have hn := h.tau
  have := cells h
  unfold presignature.SecretKey.answers
  step as ⟨s, back, hs, hb⟩
  step as ⟨_, q⟩; subst q
  step with solution_spec h as ⟨v, hv⟩
  have := hv.length
  step as ⟨_, q⟩
  · simp [*]
  subst q
  step with interleave_spec h (by omega) hx as ⟨x', hx'⟩
  step as ⟨w, hw, hw'⟩
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists (Array.clone_spec (clone := core.clone.CloneU16.clone) fun _ _ => rfl)
    exact e
  step with interleave_spec (v := fun _ => solution (keyOf sk.x)) h as ⟨x, hx⟩
  · simp [hw]; omega
  · simpa [hw, hb, Array.from_slice, this] using fun _ _ => hv
  rw [hl] at hx'
  rw [show w.deref.val.length = P.tau by simp [hw, hn]] at hx
  step with vectors_new_spec (count := P.tau) h (by omega) (by omega) hx'.deref as ⟨s, hs⟩
  step with expand_spec (D := D) h as ⟨eqs, hq1, hq2⟩
  step; step as ⟨z, _, hz⟩; step as ⟨z', _, hz'⟩
  step with sign_table (m := eqs.len) h hn (by simpa) hx' hx hs ⟨hq1, hq2⟩ as ⟨z, z', hz, hz'⟩
  step
  exact sign_rows h (by simpa) hu hc hz hz'

def zAt (eqs : Equations P) (y : Vector (L P) P.m) (r : L P) (x : Vector (L P) P.n) : Vector (L P) P.m :=
  .ofFn fun j => Selection.Mqom.dot (mulVec eqs[j].A x + scale r eqs[j].b) x + y[j] * (r * r)

section
variable {k : keys.PublicKey} {r : Slice U16} {R : Nat → L P} {y : alloc.vec.Vec U16} {Y : Nat → L P}
  {Z : Nat → Vector (L P) P.m}

theorem verify_column (h : Set P k.params) (hn : n.val = P.tau) (hm : m.val = P.m) (hr : Words r.val P.tau R)
    (hy : Words y.val P.m Y) {i : Usize} (hi : i.val < P.m) {a b : alloc.vec.Vec U16} {A B}
    (ha : Words a.val P.tau A) (hb : Words b.val P.tau B) (hZ : ∀ e, (Z e)[i.val] = A e + R e * (B e + R e * Y i.val))
    (hz : Filled z.val Z i.val 0) :
    keys.PublicKey.answers_loop0_loop0 k ⟨0#usize, n⟩ r y m z i a b ⦃ z => Filled z.val Z (i.val + 1) 0 ⦄ := by
  refine index_loop _ (fun e (z : alloc.vec.Vec U16) => Filled z.val Z i.val e) _ _ _ _ (by simp) hz ?_ ?_
  · intro e it it' z he q hz
    have := cell_lt (hn ▸ he) hi
    have := cells h
    have := hz.1
    simp only [keys.PublicKey.answers_loop0_loop0.body, q, bind_tc_ok]
    step with vec_word ha as ⟨_, q⟩; subst q
    step with slice_word hr as ⟨_, q⟩; subst q
    step with vec_word hb as ⟨_, q⟩; subst q
    step with vec_word hy as ⟨_, q⟩; subst q
    step with mul_spec h as ⟨_, q⟩; subst q
    step with xor_word as ⟨_, q⟩; subst q
    step with mul_spec h as ⟨_, q⟩; subst q
    step; step as ⟨c, hc⟩; step as ⟨_, back, _, hb⟩
    step with xor_word as ⟨_, q⟩; subst q
    refine ⟨_, rfl, ?_⟩
    have := hz.set (hn ▸ he) hi
    simpa [*] using this
  · intro it it' z q hz
    simpa [keys.PublicKey.answers_loop0_loop0.body, q] using (hn ▸ hz).next

theorem verify_table (h : Set P k.params) (hn : n.val = P.tau) (hm : m.val = P.m) (hr : Words r.val P.tau R)
    {Y : Vector (L P) P.m} (hy : Words y.val P.m (Y.getD · 0)) {x : alloc.vec.Vec U16} (hx : Lanes x.val P.tau X)
    (hs : VectorsOf k.params s P.tau X) (hq : EquationsOf eqs Q) (hz : z.val.length = P.tau * P.m) :
    keys.PublicKey.answers_loop0 k ⟨0#usize, m⟩ r n x s eqs y m z ⦃ z =>
      Filled z.val (fun e => zAt Q Y (R e) (X e)) P.m 0 ⦄ := by
  have := h.sizes
  refine index_loop _ (fun i (z : alloc.vec.Vec U16) => Filled z.val (fun e => zAt Q Y (R e) (X e)) i 0) _ _ _ _ (by simp)
    (.start hz) ?_ ?_
  · intro i it it' z hi q hz
    simp only [keys.PublicKey.answers_loop0.body, q, bind_tc_ok]
    step with equation_spec hq as ⟨q, hq⟩
    step with times_spec h hs hq as ⟨v, hv⟩
    step with dots_spec (count := P.tau) h (by omega) (by omega) hv.deref hx.deref as ⟨a, ha⟩
    step with dot_b_spec h hs hq as ⟨b, hb⟩
    step with verify_column h hn hm hr hy (hm ▸ hi) ha hb (hz := hz) as ⟨z', hz'⟩
    · intro e
      simp only [zAt, Vector.getElem_ofFn, Fin.getElem_fin, add_dot, scale_dot, getD_lt Y 0 (hm ▸ hi), L.mul_add, L.add_assoc,
        L.mul_comm _ (R e * R e), L.mul_assoc]
    · exact ⟨_, rfl, hz'⟩
  · intro it it' z q hz
    simpa [keys.PublicKey.answers_loop0.body, q, hm] using hz

theorem verify_rows (h : Set P p) (hm : m.val = P.m) (hr : Words r.val P.tau R) {u α₁ : Slice K} {com : Slice Digest}
    {U : Nat → Vector (L P) P.eta} {C : Nat → BitVec 256} {A : Nat → K}
    (hu : u.val = tab P.tau fun e => ⟨pack (U e) 128⟩) (hc : com.val.map dig = tab P.tau C) (ha : α₁.val = tab P.tau A)
    (hz : Filled z.val Z P.m 0) :
    keys.PublicKey.answers_loop1 ⟨0#usize, p.tau⟩ r u com α₁ p.tau p.depth p.field p.grinding m z (.with_capacity _ n) ⦃ out =>
      out.val = (List.range P.tau).flatMap fun e => [⟨pack (U e + mulVec (ev (fns P D) (gamma (C e))) (Z e) +
        scale (R e) (.ofFn fun c => elem (A e).val c)) 128⟩, A e] ⦄ := by
  have := h.sizes
  have hn := h.tau
  refine index_loop _ (fun k (out : alloc.vec.Vec K) => out.val.length = 2 * k ∧ out.val = (List.range k).flatMap fun e =>
    [⟨pack (U e + mulVec (ev (fns P D) (gamma (C e))) (Z e) + scale (R e) (.ofFn fun c => elem (A e).val c)) 128⟩, A e])
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · intro e it it' out he q ⟨hl, ho⟩
    have := cell_le (hn ▸ he)
    have := cells h
    have := Nat.add_mul e.val 1 P.m
    simp only [keys.PublicKey.answers_loop1.body, q, bind_tc_ok]
    step with tab_spec hc as ⟨c, hc⟩
    step with batching_matrix_spec h as ⟨g, hg⟩
    step with tab_spec ((List.map_id _).trans hu) as ⟨_, q⟩; subst q
    step; step; step
    step with row_spec hz (hn ▸ he) as ⟨w, hw⟩
    step with batch_spec h hg.deref hw as ⟨_, q⟩; subst q
    step as ⟨_, q⟩; subst q
    step with slice_word hr as ⟨_, q⟩; subst q
    step with tab_spec ((List.map_id _).trans ha) as ⟨_, q⟩; subst q
    step with scale_spec h as ⟨_, q⟩; subst q
    step as ⟨_, q⟩; subst q
    step as ⟨_, q⟩; subst q
    step with extend_spec as ⟨out', ho'⟩
    · exact fun _ _ => rfl
    refine ⟨_, rfl, by simp [ho', hl]; omega, ?_⟩
    rw [List.range_succ, List.flatMap_append, ← ho]
    simp [ho', pack_add, gamma_eq, hc, Array.make]
  · intro it it' out q ho
    simpa [keys.PublicKey.answers_loop1.body, q, hn] using ho.2
end

theorem verify_answers_spec {k : keys.PublicKey} (h : Set P k.params) {r : Slice U16} {x : Slice (Std.Array U16 64#usize)}
    {u α₁ : Slice K} {com : Slice Digest} {R : Nat → L P} {X : Nat → Vector (L P) P.n} {U : Nat → Vector (L P) P.eta}
    {C : Nat → BitVec 256} {A : Nat → K} (hr : Words r.val P.tau R) (hl : x.val.length = P.tau)
    (hx : ∀ e (he : e < x.val.length), Words x.val[e].val 64 ((X e).getD · 0))
    (hu : u.val = tab P.tau fun e => ⟨pack (U e) 128⟩) (hc : com.val.map dig = tab P.tau C) (ha : α₁.val = tab P.tau A) :
    k.answers r x u com α₁ ⦃ out =>
      let eqs := ev (fns P D) (Selection.Mqom.equations (dig k.seed))
      out.val = (List.range P.tau).flatMap fun e =>
        [⟨pack (U e + mulVec (ev (fns P D) (gamma (C e))) (zAt eqs (pkOf P k).y (R e) (X e)) +
          scale (R e) (.ofFn fun c => elem (A e).val c)) 128⟩, A e] ⦄ := by
  have := h.sizes
  have hn := h.tau
  have := cells h
  unfold keys.PublicKey.answers
  step with interleave_spec h (by omega) hx as ⟨x', hx'⟩
  rw [hl] at hx'
  step with vectors_new_spec (count := P.tau) h (by omega) (by omega) hx'.deref as ⟨s, hs⟩
  step with expand_spec (D := D) h as ⟨eqs, hq1, hq2⟩
  step as ⟨_, q⟩; subst q
  step with parse_spec h (k := 256) as ⟨y, hy⟩
  have hy : Words y.val P.m ((pkOf P k).y.getD · 0) := (hy.cast (by rcases h.cases with rfl | rfl <;> simp <;> rfl)).congr fun i hi => by
    simp [getD_lt _ _ hi, pkOf, PK.parse]
  step; step as ⟨z, _, hz⟩
  step with verify_table (m := eqs.len) h hn (by simpa) hr hy hx' hs ⟨hq1, hq2⟩ as ⟨z', hz'⟩
  step
  exact verify_rows h (by simpa) hr hu hc ha hz'

theorem key_loop (h : Set P p) {l} {x : Vector (L P) P.n} (hl : Words l.val 64 (x.getD · 0))
    (hs : VectorsOf p s 1 fun _ => x) (hq : EquationsOf eqs Q) (n : Usize) (hn : n.val = P.m)  :
    keys.SecretKey.new_inner_loop ⟨0#usize, n⟩ p.field l s eqs (.with_capacity _ n) ⦃ r =>
      Words r.val P.m ((Q.map fun q => Selection.Mqom.dot (mulVec q.A x + q.b) x).getD · 0) ⦄ := by
  have := h.sizes
  refine index_loop _ (fun k (r : alloc.vec.Vec U16) =>
    Words r.val k ((Q.map fun q => Selection.Mqom.dot (mulVec q.A x + q.b) x).getD · 0)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e hr
    have := hr.length
    simp only [keys.SecretKey.new_inner_loop.body, e, bind_tc_ok]
    step with equation_spec hq as ⟨q, hq⟩
    step with times_spec h hs hq as ⟨v, hv⟩
    step with dot_spec h ((lanes_one.1 hv).cast h.sizes.1.symm).deref (hl.cast h.sizes.1.symm).deref as ⟨_, q⟩; subst q
    step with dot_b_spec h hs hq as ⟨w, hw⟩
    step with vec_word hw as ⟨_, q⟩; subst q
    step with xor_word as ⟨_, q⟩; subst q
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    rw [Words, tab_succ, hr', ← hr, getD_lt _ _ (by omega), Vector.getElem_map, add_dot]
  · intro it it' r e hr
    simp [keys.SecretKey.new_inner_loop.body, e, ← hn, hr]

theorem new_inner_spec (h : Set P p) (x seed : Digest) : keys.SecretKey.new_inner p x seed ⦃ sk =>
    sk.x = x ∧ sk.public.params = p ∧ ev (fns P D) (publicKey (keyOf x) (dig seed)) = pkOf P sk.public ⦄ := by
  have := h.sizes
  unfold keys.SecretKey.new_inner
  step as ⟨s, q⟩; subst q
  step with solution_spec h as ⟨l, hl⟩
  step with vectors_new_spec h (by omega) (by omega) (lanes_one.2 hl).deref as ⟨s, hs⟩
  step with expand_spec (D := D) h as ⟨eqs, hq1, hq2⟩
  step with key_loop h hl hs ⟨hq1, hq2⟩ as ⟨y, hy⟩
  step with serialize_spec (n := P.m) h (by omega) hy.deref as ⟨b, hb⟩
  have hm : P.m * P.b = 256 := by omega
  rw [hm] at hb
  have hl : b.val.length = 32 := by have := congrArg List.length hb; simp at this; omega
  step with array_spec as ⟨a, ha⟩
  · simp [hl]
  have ha : a.val = b.val := by simp [ha, ← hl]
  simp only [publicKey, ev_bind, ev_pure, pkOf, PK.parse, ha, hb, Faest.ofBits_toBits, elem_pack' _ hm]
  congr 1; ext1; simp

end Refine.Mqom
