import Refine.SeedEngine.Proof.Link.Base
import Refine.SeedEngine.Proof.Link.Slack
/-! # The start of the link -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {d : Dealer}

theorem wipe_each {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem wipe_words {N : Usize} (a : Array U64 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial

/-- The numbers whose bits step 1 enters. -/
def preN (x : Mem) (u : Sums) (t : ℕ) : ℕ :=
  if u.modulus.val = 0 then min (nuAt x u t + nuAt x u t / 1023) (2 ^ 23 - 1) else nuAt x u t
/-- Residue j of the values of ν. -/
theorem nu_word {β : Type} (h : Stands P s x) (u : Sums) (hu : SumsOk P d u) (t : (x.values u.nu.val).There) (j : Usize)
    (hj : j.val < sumCount u.modulus.val) {k : U32 → Result β} {post : β → Prop} (hk : ∀ a : U32, a.val = nuAt x u j.val → k a ⦃ post ⦄) :
    (do let r ← store.Store.value s u.nu
        let l ← store.Data.residues r
        let a ← Slice.index_usize l j
        k a) ⦃ post ⦄ := by
  obtain ⟨w1, w2, w3⟩ := hu.1
  step with value_is h u.nu w1 as ⟨r, hr⟩
  rw [w2, w3] at hr
  step as ⟨l, hl⟩
  refine spec_bind (Residue.slice_at_spec l j (by rw [hl, (tied_words hr).2.2 t]; exact hj)) fun a ha => hk a ?_
  rw [ha, hl, tied_word hr, nuAt]
theorem preimages_spec (h : Stands P s x) (u : Sums) (hu : SumsOk P d u) (hm : u.modulus.val ≤ 1) (b : Usize) (n : Array U64 20#usize)
    (hb : b.val = sumCount u.modulus.val) (t : (x.values u.nu.val).There) :
    link.State.start_loop0_loop0_loop0 ⟨0#usize, b⟩ s u.modulus u.nu n ⦃ r => ∀ j < sumCount u.modulus.val, (r.val[j]!).val = preN x u j ⦄ := by
  unfold link.State.start_loop0_loop0_loop0
  have sz := sizes hm
  refine spec_mono (fill_loop _ (fun j v => v.val = preN x u j) _ _ n (by simp) (by simp; omega) ?_ ?_)
    fun r hr j hj => hr.1 j (by simp) (by omega)
  · intro j it it' v _ hj e _ _
    simp only [link.State.start_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine nu_word h u hu t j (by omega) fun a ea => ?_
    apply spec_bind (Pₘ := fun y : U32 => y.val = preN x u j.val)
    · have lt : a.val < modValue u.modulus.val := ea ▸ residue_lt ..
      unfold preN
      split <;> rename_i c
      · have c : u.modulus.val = 0 := by rw [c]; rfl
        rw [if_pos c, ← ea]
        exact Roots.preimage_spec a (by rwa [c] at lt)
      · have c' : ¬ u.modulus.val = 0 := fun z => c (UScalar.eq_of_val_eq z)
        rw [if_neg c']
        exact (spec_ok _).2 ea
    intro y hy
    step as ⟨z, hz⟩
    step as ⟨o, ho⟩
    exact ⟨z, by rw [← hy, hz]; scalar_tac, by rw [ho]⟩
  · intro it it' v e
    simp [link.State.start_loop0_loop0_loop0.body, e]

theorem there_update {v : ℕ → Vec} {a w : ℕ} {z : Vec} (hz : z.There) (t : (v w).There) : (Function.update v a z w).There := by
  rw [Function.update_apply]
  split_ifs
  · exact hz
  · exact t
theorem there_lanes (n c : ℕ) (f : ℕ → ℕ) : (inLanes n c f).There := by simp [inLanes, Vec.There]
theorem there_fold {f : Mem → Sums → Mem} (hf : ∀ x u w, (x.values w).There → ((f x u).values w).There) (l : List Sums) {w : ℕ}
    (t : (x.values w).There) : ((l.foldl f x).values w).There := by
  induction l generalizing x with
  | nil => exact t
  | cons u l ih => exact ih (hf x u w t)
theorem fold_succ {f : Mem → Sums → Mem} {k : ℕ} (h : k < d.sums.val.length) :
    (d.sums.val.take (k + 1)).foldl f x = f ((d.sums.val.take k).foldl f x) (sumsAt d k) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.foldl_append, sumsAt, getElem!_pos _ k h]; rfl
/-- Step 1 for one vector of sums. -/
def stepN (x : Mem) (u : Sums) : Mem := {x with values := Function.update x.values u.nu_bits.val (bitsOfN x u)}
theorem there_stepN (x : Mem) (u : Sums) (w : ℕ) (t : (x.values w).There) : ((stepN x u).values w).There :=
  there_update (there_lanes (widthN u.modulus.val) (sumCount u.modulus.val) (preN x u)) t

/-- One dealer, with its first b vectors of sums. -/
theorem dealer_spec (W : Words64) (h : Stands P s x) {v : alloc.vec.Vec Dealer} (e : v.val = dealers P) (p b : Usize)
    (hp : p.val < (dealers P).length) (hd : DealerOk P (dealerAt P p.val)) (hb : b.val ≤ (dealerAt P p.val).sums.val.length)
    (t : 0 < b.val → ∀ w ∈ nuWires (dealerAt P p.val), (x.values w).There) : link.State.start_loop0_loop0 ⟨0#usize, b⟩ s v p ⦃ r =>
      Stands P r (((dealerAt P p.val).sums.val.take b.val).foldl stepN x) ⦄ := by
  unfold link.State.start_loop0_loop0
  refine index_loop _ (fun k r => Stands P r (((dealerAt P p.val).sums.val.take k).foldl stepN x)) _ _ _ _ (by simp) h ?_ ?_
  · intro k it it' r hk en hr
    have lk : k.val < (dealerAt P p.val).sums.val.length := by omega
    have mem := sumsAt_mem lk
    have ok := hd.sums _ mem
    have hm := (sums_modulus hd mem).1
    have sz := sizes hm
    simp only [link.State.start_loop0_loop0.body, en, bind_tc_ok]
    step with dealer_at e p hp as ⟨d, ed⟩
    subst ed
    step with cell_spec (dealerAt P p.val).sums k lk as ⟨u, eu⟩
    obtain rfl : u = sumsAt (dealerAt P p.val) k.val := eu
    rw [fold_succ lk]
    have tn := there_fold there_stepN ((dealerAt P p.val).sums.val.take k.val) (t (by omega) _ (List.mem_map_of_mem mem))
    generalize ((dealerAt P p.val).sums.val.take k.val).foldl stepN x = y at *
    generalize sumsAt (dealerAt P p.val) k.val = u at *
    step with moduli_spec _ hm as ⟨m, _, _, m1, m2, _⟩
    step with preimages_spec hr u ok hm m.sums _ m1 tn as ⟨n, hn⟩
    step as ⟨l, hl, ll⟩
    step with lanes_spec W l m.bits (deg P) (sumCount u.modulus.val) (preN y u) (by simpa [m1] using ll) (by omega) (by omega) (by omega)
      (fun j hj => Eq.trans (by rw [hl]; simp_lists) (hn j hj)) as ⟨c, hc⟩
    have hw := ok.2.2.1
    have lw : u.nu_bits.val < r.values.val.length := hr.values.1 ▸ hw.1
    step as ⟨o, back, _, eb⟩
    step with wipe_words n as ⟨z⟩
    refine ⟨_, rfl, ?_⟩
    rw [m2] at hc
    exact hr.set_value (w := u.nu_bits.val) (by rw [hw.2.1, hw.2.2]; exact hc) (by simp [eb])
  · intro it it' r en hr
    simp only [link.State.start_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem starts : LinkStarts := by
  intro P s x me without h t
  unfold link.State.start
  step with link_spec h.link as ⟨l, e, _⟩
  have all : link.State.start_loop0 ⟨0#usize, alloc.vec.Vec.len l.dealers⟩ me s l.dealers ⦃ r => Stands P r (linkStart P me.val x) ⦄ := by
    unfold link.State.start_loop0
    refine index_loop _ (fun k r => Stands P r (upTo P me.val enterN x k) ∧
      ∀ w, (x.values w).There → ((upTo P me.val enterN x k).values w).There) _ _ _ _ (by simp) ⟨h.stands, fun _ a => a⟩ ?_ ?_
    · rintro p it it' r hp en ⟨hr, keep⟩
      have hp : p.val < (dealers P).length := by simpa [e] using hp
      have hd := dealerOk h.link hp
      simp only [link.State.start_loop0.body, en, bind_tc_ok]
      step with dealer_at e p hp as ⟨d, ed⟩
      subst ed
      have next (y : Mem) (hy : ∀ w, (x.values w).There → (y.values w).There) (w) (a : (x.values w).There) :
          ((enterN y (dealerAt P p.val)).values w).There := there_fold there_stepN _ (hy w a)
      rw [upTo_succ hp]
      split
      · rename_i c
        have c' : (dealerAt P p.val).owner.val = me.val := by rw [c]
        simp only [bind_assoc_eq, bind_tc_ok]
        step with dealer_at e p hp as ⟨d, ed⟩
        subst ed
        step with dealer_spec h.words hr e p _ hp hd (vec_len_val _).le (fun _ w hw => keep _ (t _ (dealerAt_mem hp) c' _ hw)) as ⟨r', hr'⟩
        rw [vec_len_val, List.take_length] at hr'
        exact ⟨_, rfl, by rw [if_pos c']; exact ⟨hr', next _ keep⟩⟩
      · rename_i c
        have c' : ¬ (dealerAt P p.val).owner.val = me.val := fun a => c (UScalar.eq_of_val_eq a)
        simp only [bind_tc_ok]
        step with dealer_spec h.words hr e p 0#usize hp hd (by simp) (by simp) as ⟨r', hr'⟩
        exact ⟨_, rfl, by rw [if_neg c']; exact ⟨by simpa using hr', keep⟩⟩
    · rintro it it' r en ⟨hr, -⟩
      simp only [link.State.start_loop0.body, en, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [show (alloc.vec.Vec.len l.dealers).val = (dealers P).length by simp [e], upTo_all] at hr
  step with all as ⟨r, hr⟩
  step with fromElem_spec (core.clone.CloneallocvecVec (core.clone.CloneallocvecVec core.clone.CloneU32)) (alloc.vec.Vec.new _)
    (vecClone_eq _ (fun v => vecClone_eq _ (fun _ => rfl) v) _) (alloc.vec.Vec.len P.factors) as ⟨v, hv⟩
  refine ⟨⟨by simp [nats3, Linked.start], by simp [nats3, hv, Linked.start], ⟨?_, by simp [Linked.start]⟩, trivial⟩, hr⟩
  intro a ha
  simp only [Linked.start, List.mem_replicate] at ha
  simp [ha.2]

end Refine.SeedEngine.Batch.Proof.Link
