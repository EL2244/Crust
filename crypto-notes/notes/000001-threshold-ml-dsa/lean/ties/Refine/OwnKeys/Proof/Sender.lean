import Refine.OwnKeys.Proof.Field
import Refine.OwnKeys.Proof.Pack
import Refine.OwnKeys.Proof.Check
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]
variable {k : MlKem} {H : Oracles N}

@[step] theorem point_spec (i : Usize) (h : i.val < 128) : own_key_timelock.point i ⦃ r => r.val = i.val + 1 ⦄ := by
  unfold own_key_timelock.point
  step as ⟨a, ha⟩
  have : a.val = i.val := by rw [ha, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨r, hr⟩
  omega
@[step] theorem xor_spec (a b : Array U8 32#usize) : own_key_timelock.xor a b ⦃ r => r = Word.xor a b ⦄ := by
  unfold own_key_timelock.xor xor_loop
  refine WP.spec_mono (fill_loop _ (fun j (v : U8) => v.bv = a.val[j]!.bv ^^^ b.val[j]!.bv) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 32 := hi
    simp only [xor_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    refine ⟨w, ?_, by rw [hy]⟩
    have hu' : u = a.val[i.val]! := by rw [hu]; simp_lists
    have hv' : v = b.val[i.val]! := by rw [hv]; simp_lists
    rw [← hu', ← hv']; simp [*]
  · intro it it' x e
    simp [xor_loop.body, e]
  · intro r h
    exact Word.ext fun j hj => by rw [Word.xor_get _ _ hj]; exact h.1 j (by simp) hj
@[step] theorem slot_bytes_spec : SLOT_BYTES ⦃ r => r.val = 1632 ⦄ := by
  unfold SLOT_BYTES
  have h1 : table.KEM_BYTES.val = 1568 := by simp [table.KEM_BYTES]
  have h2 : field.VALUE_BYTES.val = 32 := by simp [field.VALUE_BYTES]
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  omega
@[step] theorem tail_bytes_spec : TAIL_BYTES ⦃ r => r.val = 96 ⦄ := by
  unfold TAIL_BYTES
  step as ⟨r, hr⟩
  omega

theorem encaps_spec {cx} (hr : Runs X cx k H) (e m) : ext.encaps e m ⦃ c κ => c = (k.encaps e m).1 ∧ κ = (k.encaps e m).2 ⦄ := by
  simp [ext.encaps, hr.encaps, WP.uncurry']
theorem wrap_spec {cx} (hr : Runs X cx k H) (j : Fin N) (d l w v) (i : U64) (c κ) (hi : i.val = j) (hl : Short l) : hash.wrap d l w v i c κ
    ⦃ a g => Holds a (H.wrap (((d, l), w, v), j, c, κ)).1 ∧ g = (H.wrap (((d, l), w, v), j, c, κ)).2 ⦄ := by
  obtain ⟨a, h1, h2⟩ := hr.wrap d l w v i j c κ hl hi
  simp [hash.wrap, h1, h2]
theorem mask_spec {cx} (hr : Runs X cx k H) (σ : Value) (d l a) (h : Holds a σ) (hl : Short l) : hash.mask d l a
    ⦃ p v => p = (H.mask ((d, l), σ)).1 ∧ v = (H.mask ((d, l), σ)).2 ⦄ := by
  simp [hash.mask, hr.mask d l a σ hl h, WP.uncurry']
theorem expand_spec {cx} (hr : Runs X cx k H) (σ : Value) (a) (n : Usize) (h : Holds a σ) (hn : n.val = N) : hash.expand cx a n
    ⦃ c m => c.val.length = N ∧ m.val = List.ofFn (H.expand σ).2 ∧ ∀ j : Fin N, Holds c.val[j.val]! ((H.expand σ).1 j) ⦄ := by
  obtain ⟨c, m, h1, h2⟩ := hr.expand a σ n h hn
  simpa [hash.expand, h1] using h2

theorem push_slot_spec (out : alloc.vec.Vec U8) (tb : table.Table) (label : Slice U8) (head : Head) (i : Usize) (j : Fin N)
    (e : table.Entry) (coins : Array U8 32#usize) (share : Array U16 21#usize) (y : Value) (hr : Runs X tb.cx k H)
    (hl : Short label) (hi : i.val = j) (hy : Holds share y) (ho : out.val.length ≤ 1632 * 128) :
    push_slot out tb label head i e coins share ⦃ r => r.val.length = out.val.length + 1632 ∧ bytes r.val = bytes out.val ++
      slotBytes (some ((k.encaps e.key coins).1, y + (H.wrap (((tb.d, label), head.w, head.v), j, k.encaps e.key coins)).1,
        (H.wrap (((tb.d, label), head.w, head.v), j, k.encaps e.key coins)).2)) ⦄ := by
  unfold push_slot
  have big := usize_big
  step with encaps_spec hr as ⟨c, κ, hc, hκ⟩
  step as ⟨i', hi'⟩
  have : i'.val = j := by rw [hi', usize_cast_u64, hi]
  step with wrap_spec hr j as ⟨a, g, h2, hg⟩
  step as ⟨sc, hsc⟩
  have lc : c.val.length = 1568 := c.property
  have lo1 : out.val.length + sc.val.length ≤ Usize.max := by simp [hsc]; omega
  step as ⟨o1, e1⟩
  step as ⟨s, hs⟩
  step as ⟨p, hp⟩
  have lp : p.val.length = 32 := p.property
  step as ⟨sp, hsp⟩
  have lo2 : o1.val.length + sp.val.length ≤ Usize.max := by simp [e1, hsc, hsp]; omega
  step as ⟨o2, e2⟩
  have lt : g.val.length = 32 := g.property
  step as ⟨sg, hsg⟩
  have lo3 : o2.val.length + sg.val.length ≤ Usize.max := by simp [e1, e2, hsc, hsp, hsg]; omega
  step as ⟨o3, e3⟩
  step
  step
  refine ⟨by simp [e1, e2, e3, hsc, hsp, hsg], ?_⟩
  subst hc hκ
  simp [e1, e2, e3, hsc, hsp, hsg, hp, hg, slotBytes]

theorem slots_le {tb : table.Table} (hg : Good N tb) : tb.slots.val ≤ N := by
  rw [hg.slots]; simpa using card_le_univ ({j | ((model N tb).entry j).isSome} : Finset (Fin N))

theorem seal_with_spec (tb : table.Table) (label : Slice U8) (a : Array U16 21#usize) (σ : Value) (M : Array U8 32#usize)
    (hg : Good N tb) (hr : Runs X tb.cx k H) (hl : Short label) (ha : Holds a σ) :
    seal_with tb label a M ⦃ out => bytes out.val = encode (sealWith point k H (model N tb) (tb.d, label) σ M) ⦄ := by
  unfold seal_with
  have big := usize_big
  have hN := hg.small
  have hs := slots_le hg
  have hle := hg.le
  have hn : (alloc.vec.Vec.len tb.entry).val = N := by simp [hg.size]
  step with expand_spec hr σ as ⟨c, m, hc, hm, hA⟩
  step with mask_spec hr σ as ⟨p, v, hp, hv⟩
  step as ⟨w, hw⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have loop : seal_with_loop { start := 0#usize, «end» := alloc.vec.Vec.len tb.entry } tb.cx tb.salt tb.entry tb.slots tb.t tb.d
      label a c m v w (alloc.vec.Vec.with_capacity U8 i3) ⦃ out => out.val.length ≤ 1632 * 128 ∧
        bytes out.val = (List.ofFn (sealWith point k H (model N tb) (tb.d, label) σ M).1).flatMap slotBytes ⦄ := by
    unfold seal_with_loop
    refine index_loop _ (fun n (out : alloc.vec.Vec U8) => out.val.length ≤ 1632 * n ∧ bytes out.val =
      ((List.ofFn (sealWith point k H (model N tb) (tb.d, label) σ M).1).take n).flatMap slotBytes) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' out hj e ⟨h1, h2⟩
      rw [hn] at hj
      simp only [seal_with_loop.body, e, bind_tc_ok]
      have hsz := hg.size
      step as ⟨o, ho⟩
      have ht : (List.ofFn (sealWith point k H (model N tb) (tb.d, label) σ M).1).take (j.val + 1) =
          (List.ofFn (sealWith point k H (model N tb) (tb.d, label) σ M).1).take j.val ++
            [(sealWith point k H (model N tb) (tb.d, label) σ M).1 ⟨j.val, hj⟩] := by
        rw [List.take_add_one, List.getElem?_ofFn]; simp [hj]
      have he : (model N tb).entry ⟨j.val, hj⟩ = o.map fun e => (e.key, e.digest) := by
        simp only [model, entries]; rw [ho]; simp_lists
      cases o with
      | none =>
        refine WP.spec_ok _ |>.2 ⟨_, rfl, by omega, ?_⟩
        rw [ht, List.flatMap_append, ← h2]; simp [sealWith, he, slotBytes]
      | some en =>
        simp only []
        step as ⟨z, hz⟩
        step with poly_spec tb.t a c.deref z σ (H.expand σ).1 hg.pos (by omega) (by simpa using hc) ha (by simpa using hA)
          (by omega) as ⟨sh, hsh⟩
        have lm : m.val.length = N := by simp [hm]
        step as ⟨co, hco⟩
        step with push_slot_spec (j := ⟨j.val, hj⟩) (k := k) (H := H) as ⟨o1, l1, b1⟩
        step
        refine ⟨_, rfl, by omega, ?_⟩
        have hco' : co = (H.expand σ).2 ⟨j.val, hj⟩ := by rw [hco]; simp [hm]
        rw [ht, List.flatMap_append, ← h2, b1]
        simp only [sealWith, he]
        simp [hco', hw, hp, hv, hz, point, model]
        rfl
    · rintro it it' out e ⟨h1, h2⟩
      simp only [seal_with_loop.body, e, bind_tc_ok]
      rw [hn] at h1 h2
      exact ⟨_, rfl, by omega, by rw [h2, List.take_of_length_le (by simp)]⟩
  step with loop as ⟨o1, l1, b1⟩
  step as ⟨s, hs1⟩
  have lw : w.val.length = 32 := w.property
  have lv : v.val.length = 64 := v.property
  have lo1 : o1.val.length + s.val.length ≤ Usize.max := by simp [hs1]; omega
  step as ⟨o2, e2⟩
  step as ⟨s', hs2⟩
  have lo2 : o2.val.length + s'.val.length ≤ Usize.max := by simp [e2, hs1, hs2]; omega
  step as ⟨o3, e3⟩
  step
  step
  step
  simp [e3, e2, hs1, hs2, b1, encode, hw, hp, hv, sealWith]
  rfl

theorem seals : Seals k H := by
  intro tb label M fresh a σ hg hr hl h ha
  unfold «seal» seal_fresh
  simp only [hash.secret, h, bind_tc_ok]
  step with seal_with_spec tb label a σ M hg hr hl ha as ⟨out, ho⟩
  step
  step
  exact ⟨ho, fun j => by simp [sealWith]⟩
end Refine.OwnKeys
