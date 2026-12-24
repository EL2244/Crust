import Refine.FlatRegistered.Proof.Same.Abs
import Rust.FlatVerifyRegistered.Funs.Boolean
/-! # The links that the transcript absorbs, and the nonces of the zerocheck -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
variable [X : Ext] {c : Ctx} {a k n : ℕ} {tr : Reader} {s : St c} {m : Prop}

/-- The grinding values of the first point and of the skip, as numbers and in the code. -/
abbrev gz : ℕ := 0
@[inherit_doc gz]
abbrev gk : ℕ := 0
omit X in
theorem GZ_val : boolean.GRIND_ZEROCHECK.val = gz := by simp [global_simps]
omit X in
theorem GK_val : boolean.GRIND_SKIP.val = gk := by simp [global_simps]
theorem grind_z (h : Rep c a k tr s m) : tr.grind_subfield boolean.GRIND_ZEROCHECK ⦃ r tr' =>
    Agrees (Rep c a (afterSub k)) m (fun _ _ => True) r tr' ((tape c).grindSub gz s) ⦄ :=
  GZ_val ▸ grind_subfield_spec h _ (by rw [GZ_val]; decide)
theorem grind_k (h : Rep c a k tr s m) : tr.grind_subfield boolean.GRIND_SKIP ⦃ r tr' =>
    Agrees (Rep c a (afterSub k)) m (fun _ _ => True) r tr' ((tape c).grindSub gk s) ⦄ :=
  GK_val ▸ grind_subfield_spec h _ (by rw [GK_val]; decide)
/-- The words of an element. -/
def wordsL (x : L) : List Word := List.ofFn (Aggregate.Registered.e3.symm x)
/-- The words of a link. -/
def linkOf (n : ℕ) (base len : Word) (x : L × (ℕ → L)) : List Word :=
  base :: len :: (x.1 :: (List.range n).map x.2).flatMap wordsL
/-- The words that link 0 and link 1 add, the room that they take, and the words left to draw after them. -/
def linksWords (n : ℕ) (x : L × (ℕ → L)) (y : Option (L × (ℕ → L))) : List (List Word) :=
  linkOf n 7168 10 x :: y.elim [] fun y => [linkOf n 8176 4 y]
@[inherit_doc linksWords]
abbrev room (n : ℕ) : ℕ := 2 * (2 + nw * (n + 1))
@[inherit_doc linksWords]
abbrev afterLinks (_ : ℕ) : ℕ := cap
omit X in
theorem links_left (k : ℕ) : 100 ≤ afterSub (afterLinks k) := by simp [afterSub, afterLinks, cap]
omit X in
theorem wordsL_toL (x : e.E) : wordsL (toL x) = wds x.val := by
  rw [wordsL, show toL x = Aggregate.Registered.e3 (fun l => wd x.val[l.val]!) from toL_of3 x, Equiv.symm_apply_apply]
  conv_rhs => rw [three_limbs x]
  simp [wds]
omit X in
theorem link_words {p : ℕ → L} (base len : Usize) (v : e.E) (slot : Slice e.E) (hn : n ≤ 31) (hs : Pt IsL slot.val n p)
    (w : alloc.vec.Vec U64) (hw : w.val = [UScalar.cast .U64 base, UScalar.cast .U64 len] ++ v.val) :
    boolean.absorb_link_loop ⟨0#usize, slot.len⟩ slot w ⦃ r => r.val.length = 2 + nw * (n + 1) ∧
      wds r.val = linkOf n (wd (UScalar.cast .U64 base)) (wd (UScalar.cast .U64 len)) (toL v, p) ⦄ := by
  unfold boolean.absorb_link_loop
  have := hs.1
  have := Rust.usize_big
  refine Rust.range_loop _ n (fun i (u : alloc.vec.Vec U64) => u.val.length = 2 + nw * (i + 1) ∧
    wds u.val = linkOf i (wd (UScalar.cast .U64 base)) (wd (UScalar.cast .U64 len)) (toL v, p)) _ _ _ (by simpa) (by simp)
    ⟨by simp [hw, nw], by simp [hw, linkOf, wordsL_toL, wds]⟩ ?_ ?_
  · rintro i it it' u hi h ⟨h1, h2⟩
    simp only [boolean.absorb_link_loop.body, h, bind_tc_ok, lift]
    step with slice_get hs i hi as ⟨x, hx⟩
    have hl : x.val.length = nw := by simp
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) u x.to_slice (by simp only [Rust.to_slice_val, nw] at *; omega) as ⟨u', hu⟩
    refine ⟨u', rfl, by simp only [hu, List.length_append, Rust.to_slice_val, nw] at *; omega, ?_⟩
    rw [hu, wds, List.map_append, ← wds, h2, Rust.to_slice_val, ← wds, ← wordsL_toL, hx]
    simp [linkOf, List.range_succ]
  · rintro it u h hu
    simp only [boolean.absorb_link_loop.body, h, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨u, rfl, hu⟩
theorem absorb_link_spec {p : ℕ → L} (h : Rep c (a + (2 + nw * (n + 1))) k tr s m) (hn : n ≤ 31) (base len : Usize) (v : e.E)
    (slot : Slice e.E) (hs : Pt IsL slot.val n p) : boolean.absorb_link tr base len v slot ⦃ tr' =>
      Returns (Rep c a cap) m (fun _ _ => True) () tr' ((tape c).absorb
        (linkOf n (wd (UScalar.cast .U64 base)) (wd (UScalar.cast .U64 len)) (toL v, p)) s) ⦄ := by
  unfold boolean.absorb_link
  have := Rust.usize_big
  simp only [lift, bind_tc_ok]
  step with joined_spec core.marker.CopyU64 (fun _ => rfl)
    (Array.make 2#usize [UScalar.cast .U64 base, UScalar.cast .U64 len]).to_slice v.to_slice (by simp; omega) as ⟨w, hw⟩
  step with link_words base len v slot hn hs w (by simpa using hw) as ⟨u, h1, h2⟩
  have hl : (alloc.vec.Vec.deref u).length = 2 + nw * (n + 1) := by simpa using h1
  have := absorb_spec (alloc.vec.Vec.deref u) (hl ▸ h) (by omega)
  rwa [Rust.deref_val, h2] at this
theorem absorb_links_spec (h : Rep c (a + room n) k tr s m) (hn : n ≤ 31) (l : link.BitClaim) (mu : Option claims.Sample)
    {x : L × (ℕ → L)} {y : L × (ℕ → L)} (hl : Pt IsL l.slot.val n x.2 ∧ IsL l.value x.1)
    (hm : ∀ u ∈ mu, Pt IsL u.slot.val n y.2 ∧ IsL u.value y.1) : boolean.absorb_links tr l mu ⦃ tr' =>
      Returns (Rep c a (afterLinks k)) m (fun _ _ => True) () tr'
        ((linksWords n x (if mu.isSome then some y else none)).forM (tape c).absorb s) ⦄ := by
  unfold boolean.absorb_links
  have cast (u : Usize) (w : Word) (e : u.val = w.val) : wd (UScalar.cast .U64 u) = w :=
    Fin.ext ((Rust.usize_cast_u64 u).trans e)
  have h' : Rep c (a + (2 + nw * (n + 1)) + (2 + nw * (n + 1))) k tr s m := by rwa [add_assoc, ← two_mul]
  refine WP.spec_bind (absorb_link_spec h' hn _ _ l.value _ (by rw [Rust.deref_val]; exact hl.1)) ?_
  rintro t1 ⟨u, s1, m1, e1, -, r1⟩
  rw [cast _ 7168 (by simp [global_simps]), cast _ 10 (by simp [global_simps]), hl.2] at e1
  cases mu with
  | none => exact (WP.spec_ok _).2 (Returns.after e1 (Returns.pure trivial (r1.mono (by omega) le_rfl)))
  | some z =>
    obtain ⟨z1, z2⟩ := hm z rfl
    have at' : boolean.fixed.MU_AT ⦃ r => r.val = 8176 ⦄ := by
      unfold boolean.fixed.MU_AT
      step as ⟨i, hi⟩
      step as ⟨r, hr⟩
      all_goals simp only [global_simps] at *; scalar_tac
    step with at' as ⟨i, hi⟩
    refine WP.spec_mono (absorb_link_spec r1 hn i _ z.value _ (by rw [Rust.deref_val]; exact z1)) ?_
    rintro t2 ⟨u', s2, m2, e2, -, r2⟩
    rw [cast _ 8176 hi, cast _ 4 (by simp [global_simps]), z2] at e2
    exact Returns.after e1 (Returns.after e2 (Returns.pure trivial r2))

end Refine.FlatRegistered.Code
