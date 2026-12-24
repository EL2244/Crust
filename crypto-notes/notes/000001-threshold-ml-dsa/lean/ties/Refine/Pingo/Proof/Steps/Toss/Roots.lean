import Refine.Pingo.Proof.Steps.Toss.Loop
/-! # Reading the messages of Roots -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
open ControlFlow
open Refine.Pingo.Signer (sizes kappaWidths)
theorem map_bind' {α β γ : Type} (f : β → γ) (x : Option α) (g : α → Option β) : (x >>= g).map f = x >>= fun a => (g a).map f := by
  cases x <;> rfl
/-- What the code holds of a message of Roots. -/
def RootsRel {Γ : Family} (K : Signer Γ) (p : Place Γ) (a : names.Roots) (m : Roots) : Prop :=
  a.kappa.val.map (ints ·.val) = m.1 ∧ a.roots.val.map (bytes ·.val) = m.2 ∧ m.1.length = min K.blocks Γ.turns ∧ m.2.length = K.blocks ∧
  ∀ n < min K.blocks Γ.turns, Γ.Active n p → (m.1[n]!).length = 128
variable {Γ : Family} [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem kappa_widths : widths names.KAPPA_SIZES.to_slice.val key.group.val.d.extra = kappaWidths Γ := by
  rw [to_slice_val, names.KAPPA_SIZES, Array.repeat_val, widths, nats, List.map_replicate, List.map_replicate, tabled.2.2.1, c.row.1.extra]
  rfl
theorem kappa_narrow : ∀ n ∈ kappaWidths Γ, 1 ≤ n ∧ n ≤ 120 := fun n hn => by
  have := Nm.row_small c.row
  rw [kappaWidths, List.mem_replicate] at hn
  rw [hn.2, Relation.kappaSize]; omega
omit c [pingo.Ext] in
theorem kappa_sum : ((kappaWidths Γ).sum + 7) / 8 = (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8 := by
  rw [kappaWidths, List.sum_replicate, smul_eq_mul]

variable {r : wire.Reader} {s : Bytes} {ℓ : engine.Layout} (p : Place Γ) (x : Usize) (hx : x.val = p)
include hx

theorem read_kappa_reads (h : Left r s) (hl : IsLayout K ℓ) :
    Reading (fun a m => a.val.map (ints ·.val) = m ∧ m.length = min K.blocks Γ.turns ∧ ∀ n < m.length, Γ.Active n p → (m[n]!).length = 128)
      (names.read_kappa key.group.val.d ℓ x r) r
      ((List.range (min K.blocks Γ.turns)).mapM fun n => if Γ.Active n p then signed (kappaWidths Γ) else pure []) s := by
  unfold names.read_kappa names.read_kappa_loop
  refine Runs.step (spec_mono (turns_len_spec c.row ℓ) fun n hn => ?_)
  rw [hl.1] at hn
  have := c.turns
  refine map_reads (List.range (min K.blocks Γ.turns)) _ _ (fun (v : alloc.vec.Vec (alloc.vec.Vec I128)) m => v.val.map (ints ·.val) = m ∧
    ∀ n < m.length, Γ.Active n p → (m[n]!).length = 128) (fun (a : alloc.vec.Vec (alloc.vec.Vec I128)) m => a.val.map (ints ·.val) = m ∧
    m.length = min K.blocks Γ.turns ∧ ∀ n < m.length, Γ.Active n p → (m[n]!).length = 128) n (by simpa using hn) h (alloc.vec.Vec.new _) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' r' s' v acc hi e hk hb hl' ⟨h1, h2⟩
    rw [List.length_range] at hi
    have vl : v.val.length = i.val := by rw [← hk, ← h1]; simp
    have big := @usize_big
    have snoc (y : List ℤ) (hy : Γ.Active i.val p → y.length = 128) :
        ∀ n < (acc ++ [y]).length, Γ.Active n p → ((acc ++ [y])[n]!).length = 128 := fun n hn ha => by
      by_cases q : n < acc.length
      · rw [getElem!_pos (acc ++ [y]) n hn, List.getElem_append_left q, ← getElem!_pos acc n q]; exact h2 n q ha
      · have : n = acc.length := by simp at hn; omega
        subst this
        rw [getElem!_pos (acc ++ [y]) _ hn, List.getElem_concat_length rfl]; exact hy (hk ▸ ha)
    simp only [names.read_kappa_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.getElem_range]
    refine Runs.step (spec_mono (slot_spec c.row K.j i (by omega) p x hx) ?_)
    rintro (_ | a) ⟨h3, -⟩
    · have na : ¬ Γ.Active i.val p := fun a => by simpa using h3.2 a
      rw [if_neg na]
      refine Runs.some (y := Except.ok (_, s')) ?_
      dsimp only
      step as ⟨o, ho⟩
      exact ⟨_, _, rfl, hb, hl', by simp [ho, ← h1, ints], snoc _ fun a => (na a).elim⟩
    · rw [if_pos (h3.1 rfl), signed, run_bind]
      refine Runs.step (spec_mono (kappa_len_spec c.words c.row) fun k hk' => ?_)
      rw [kappa_sum, ← hk']
      refine (take_reads hl' k).bind (fun u r2 w s2 b1 b2 b3 _ => ?_) fun e r2 b1 => ?_
      · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, run_orElse]
        refine Runs.some ?_
        have := (packsMasked c.words names.KAPPA_SIZES.to_slice key.group.val.d.extra (by simp)
          (by rw [kappa_widths c]; exact kappa_narrow c)).2.2 u
        rw [kappa_widths c, b2.1] at this
        step with this as ⟨y, hy⟩
        rcases e2 : getSigned (kappaWidths Γ) w with _ | z <;> rw [e2] at hy <;> rcases y with y | y <;> try exact hy.elim
        · cases (show y = .Malformed from hy)
          simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
          exact ⟨_, rfl, b1.trans hb⟩
        · simp only [branch_ok, bind_tc_ok]
          step as ⟨o, ho⟩
          refine ⟨_, _, rfl, b1.trans hb, b3, by simp [ho, ← h1, show ints y.val = z from hy], snoc _ fun _ => ?_⟩
          simpa [kappaWidths] using (getSigned_some (fun n hn => (kappa_narrow c n hn).1) e2).2.1
      · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
        exact Runs.ok ⟨_, rfl, b1.trans hb⟩
  · rintro it it' r' v acc e hk ⟨h1, h2⟩
    simp only [names.read_kappa_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by simpa using hk, h2⟩

theorem read_tops_reads (h : Left r s) (hl : IsLayout K ℓ) :
    Reading (fun a m => a.val.map (bytes ·.val) = m ∧ m.length = K.blocks) (names.read_tops key.group.val.d ℓ x r) r
      ((List.range K.blocks).mapM fun b => if Γ.Active b p then take 64 else pure (.replicate 64 0)) s := by
  unfold names.read_tops names.read_tops_loop
  have := c.turns
  refine map_reads _ _ _ (fun (v : alloc.vec.Vec Digest) m => v.val.map (bytes ·.val) = m) _ _ (by simpa using hl.1) h _ rfl ?_ ?_
  · rintro i it it' r' s' v acc hi e hk hb hl' h1
    rw [List.length_range] at hi
    have vl : v.val.length = i.val := by rw [← hk, ← h1]; simp
    have big := @usize_big
    have := c.blocks
    simp only [names.read_tops_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.getElem_range]
    refine Runs.step (spec_mono c.turns_spec fun n hn => ?_)
    refine Runs.step ?_
    step as ⟨k, hk'⟩
    rw [hn] at hk'
    refine Runs.step (spec_mono (slot_spec c.row K.j k (hk' ▸ Nat.mod_lt _ (by omega)) p x hx) ?_)
    rintro (_ | a) ⟨h3, -⟩ <;> rw [hk', Nm.active_mod] at h3
    · have na : ¬ Γ.Active i.val p := fun a => by simpa using h3.2 a
      rw [if_neg na]
      refine Runs.some (y := Except.ok (_, s')) ?_
      dsimp only
      step as ⟨o, ho⟩
      exact ⟨_, _, rfl, hb, hl', by simp [ho, ← h1, bytes]; rfl⟩
    · rw [if_pos (h3.1 rfl), ← Option.map_id' (x := (take 64 s').run)]
      refine (array_reads hl' 64#usize).map (fun u r2 w s2 b1 b2 b3 _ => ?_) fun e r2 b1 => ?_
      · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
        step as ⟨o, ho⟩
        exact ⟨_, _, rfl, b1.trans hb, b3, by simp [ho, b2, ← h1]⟩
      · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
        exact ⟨_, rfl, b1.trans hb⟩
  · rintro it it' r' v acc e hk h1
    simp only [names.read_tops_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by simpa using hk⟩

theorem read_roots_does (hl : IsLayout K ℓ) (b : Slice U8) :
    Doing (RootsRel K p) (names.read_roots key.group.val.d ℓ x b) (within (bytes b.val) (K.readRoots p)) := by
  intro s
  unfold names.read_roots
  refine Runs.step (spec_mono (reader_new_spec b) fun r ⟨_, h0⟩ => ?_)
  rw [run_within, Signer.readRoots, run_bind, map_bind']
  refine (read_kappa_reads c p x hx h0 hl).bind (fun u r1 v s1 _ b2 b3 _ => ?_) fun e r1 _ => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp]
    rw [run_bind, map_bind']
    refine (read_tops_reads c p x hx b3 hl).bind (fun u2 r2 v2 s2 _ d2 d3 _ => ?_) fun e r2 _ => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp, run_pure, Option.map_some]
      refine Runs.some ?_
      step with done_spec d3 as ⟨y, hy⟩
      split at hy <;> subst hy
      · simp only [branch_ok, bind_tc_ok, spec_ok]
        rw [if_pos ‹_›]
        exact ⟨⟨b2.1, d2.1, b2.2.1, d2.2, b2.2.1 ▸ b2.2.2⟩, rfl⟩
      · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
        rw [if_neg ‹_›]; rfl
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok rfl
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.ok rfl

omit hx in
theorem read_all_reads (h : Left r s) (hl : IsLayout K ℓ) (own : Slice U8) (ho : own.length < 2 ^ 32) :
    Reading (fun a m => a.1.val.map (bytes ·.val) = m.map (·.1) ∧ a.2.length = Γ.row.T ∧ m.length = Γ.row.T ∧ (∀ v ∈ a.1.val, v.length < 2 ^ 56) ∧
        ∀ (p : Place Γ) u y, a.2.val[p.val]? = some u → m[p.val]? = some y → RootsRel K p u y.2 ∧
          (p = K.j → ∃ s s', (within (bytes own.val) (K.readRoots K.j) s).run = some (.ok (y.2, s'))))
      (session.read_all key ℓ own r) r ((List.finRange _).mapM fun p => do
        let b ← if p = K.j then pure (bytes own.val) else take (K.rootsLength p)
        pure (b, ← within b (K.readRoots p))) s := by
  unfold session.read_all session.read_all_loop
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have f := c.facts
  refine map_reads _ _ _ (fun (a : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec names.Roots) (m : List (Bytes × Roots)) =>
    a.1.val.map (bytes ·.val) = m.map (·.1) ∧ a.2.length = m.length ∧ (∀ v ∈ a.1.val, v.length < 2 ^ 56) ∧
      ∀ (p : Place Γ) u y, a.2.val[p.val]? = some u → m[p.val]? = some y → RootsRel K p u y.2 ∧
        (p = K.j → ∃ s s', (within (bytes own.val) (K.readRoots K.j) s).run = some (.ok (y.2, s')))) _ _
    (by simpa using c.row.1.T) h _ ⟨rfl, rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' r' s' ⟨v, w⟩ acc hi e hk hb hl' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi' : i.val < Γ.row.T := by simpa using hi
    have vl : v.val.length = i.val := by rw [← hk]; simpa using congrArg List.length h1
    have wl : w.val.length = i.val := by rw [← hk]; exact h2
    have big := @usize_big
    set q : Place Γ := (List.finRange Γ.row.T)[i.val] with hq
    have iq : i.val = q := by simp [hq]
    simp only [session.read_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Runs.step (spec_mono (roots_len_spec c.words c.row ℓ (hl.1 ▸ c.blocks) q i iq) fun n hn => ?_)
    have en : n.val = K.rootsLength q := by rw [hn, Signer.rootsLength, kappa_sum, hl.1]
    have ej : decide (i = key.place) = true ↔ q = K.j := by
      rw [decide_eq_true_iff, UScalar.eq_equiv, iq, c.isKey.set.2, Fin.val_inj]
    have rd := other_reads hl' (decide (i = key.place)) own n
    rw [en, if_congr ej rfl rfl] at rd
    have eq : ((fun p : Place Γ => (do
          let b ← if p = K.j then pure (bytes own.val) else take (K.rootsLength p)
          pure (b, ← within b (K.readRoots p)) : P _)) q) =
        (if q = K.j then pure (bytes own.val) else take (K.rootsLength q)) >>= fun b => (fun y => (b, y)) <$> within b (K.readRoots q) := by
      dsimp only
      split <;> simp
    dsimp only at eq
    rw [eq, run_bind]
    refine rd.bind (fun u r2 y s2 b1 b2 b3 b4 => ?_) fun e r2 b1 => ?_
    · have ul : u.length < 2 ^ 56 ∧ (q = K.j → y = bytes own.val) := by
        have : u.length = y.length := by rw [← b2]; simp
        split at b4
        · cases b4; exact ⟨by rw [this, bytes_length]; exact ho.trans (by norm_num), fun _ => rfl⟩
        · refine ⟨?_, fun a => (‹¬ _› a).elim⟩
          rw [this, (take_length b4).1, Signer.rootsLength, kappa_sum, Relation.kappaSize]
          have a1 := List.length_filter_le (fun n => decide (Γ.Active n q)) (List.range (min K.blocks Γ.turns))
          have a2 := List.length_filter_le (fun n => decide (Γ.Active n q)) (List.range K.blocks)
          rw [List.length_range] at a1 a2
          have := c.blocks; have := Nm.row_small c.row
          have : (128 * (14 + Γ.row.extra) + 7) / 8 ≤ 2 ^ 11 := by omega
          have := Nat.mul_le_mul this (a1.trans (min_le_left _ _))
          omega
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      refine Runs.step ?_
      step as ⟨v1, hv1⟩
      refine Runs.step ?_
      step as ⟨t, ht⟩
      have et : t = u := by rw [ht]; simp [hv1, ← vl]
      subst et
      have dd := read_roots_does c q i iq hl (alloc.vec.Vec.deref t) s2
      rw [show bytes (alloc.vec.Vec.deref t).val = y by simpa using b2] at dd
      rw [run_map]
      refine Runs.map dd ?_
      rintro (a | a) (z | z) hz hy <;> try exact hy.elim
      · obtain ⟨g1, g2⟩ := hy
        simp only [branch_ok, bind_tc_ok]
        step as ⟨w1, hw1⟩
        refine ⟨_, _, rfl, b1.trans hb, g2 ▸ b3, by simp [hv1, ← h1, b2], by simp [hw1, wl, hk], ?_, ?_⟩
        · intro o ho'
          rw [hv1, List.mem_append, List.mem_singleton] at ho'
          exact ho'.elim (h3 o) fun e => e ▸ ul.1
        · intro p' u' y' e1 e2
          dsimp only at e1
          rw [hw1] at e1
          by_cases l : p'.val < i.val
          · rw [List.getElem?_append_left (by omega)] at e1 e2
            exact h4 p' u' y' e1 e2
          · have : p'.val = i.val := by
              have := (List.getElem?_eq_some_iff.1 e1).1; simp at this; omega
            obtain rfl : p' = q := Fin.ext (this.trans iq)
            rw [this, ← wl, List.getElem?_concat_length] at e1
            rw [this, ← hk, List.getElem?_concat_length] at e2
            cases e1; cases e2
            exact ⟨g1, fun ej => ⟨s2, z.2, by rw [← ul.2 ej, ← ej]; exact hz⟩⟩
      · cases (show a = z from hy)
        simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
        exact ⟨_, rfl, b1.trans hb⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact Runs.ok ⟨_, rfl, b1.trans hb⟩
  · rintro it it' r' ⟨v, w⟩ acc e hk ⟨h1, h2, h3, h4⟩
    simp only [session.read_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.length_finRange] at hk
    exact ⟨_, rfl, h1, h2.trans hk, hk, h3, h4⟩

end Refine.Pingo
