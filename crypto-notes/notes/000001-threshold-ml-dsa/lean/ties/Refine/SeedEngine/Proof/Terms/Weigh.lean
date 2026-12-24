import Refine.SeedEngine.Proof.Terms.Lists
import Refine.SeedEngine.Proof.Terms.Pieces
/-! # Vectors less a mask, times a weight -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Terms

theorem weighK (W : Words64) (x : alloc.vec.Vec k.K) (mask : Slice k.K) (a : k.K) {z : List K} (hz : z.length = x.val.length)
    (hm : mask.val = [] ∨ mask.val.length = x.val.length) (hc : x.val.length < cap) (out : alloc.vec.Vec U8) (ho : out.val = [])
    (h : ∀ i < x.val.length, z[i]! = (if mask.val = [] then elK x.val[i]! else elK x.val[i]! + elK mask.val[i]!) * elK a) :
    terms.weigh_loop6 ⟨0#usize, x.len⟩ x a out mask ⦃ r => bytes r.val = z.flatMap kBytes ⦄ := by
  unfold terms.weigh_loop6
  refine index_loop _ (fun n r => bytes r.val = (z.take n).flatMap kBytes ∧ r.val.length = 32 * n) _ _ _ out (by simp) (by simp [ho]) ?_ ?_
  · rintro i it it' r hi e ⟨p, l⟩
    have hi' : i.val < x.val.length := by simpa using hi
    simp only [terms.weigh_loop6.body, e, bind_tc_ok, uncurry_apply_pair, core.slice.Slice.is_empty]
    refine spec_bind (Pₘ := fun v => elK v = if mask.val = [] then elK x.val[i.val]! else elK x.val[i.val]! + elK mask.val[i.val]!) ?_ fun v hv => ?_
    · by_cases c : mask.val = []
      · simp only [Slice.length, c, List.length_nil, decide_true, if_true]
        exact spec_mono (cell_spec x i hi') fun _ h => h ▸ rfl
      · rw [if_neg (by simpa using c), if_neg c]
        refine spec_bind (cell_spec x i hi') fun u hu => ?_
        refine spec_bind (Residue.slice_at_spec mask i (by rw [hm.resolve_left c]; exact hi')) fun w hw => ?_
        exact spec_mono (plusK_spec u w) fun _ h => by rw [h, hu, hw]
    refine spec_bind (timesK_spec v a) fun u hu => ?_
    refine spec_bind (encodeK_spec u r (by rw [umax W, l]; have := cap_eq; omega)) fun r' hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hr, p, List.take_succ_eq_append_getElem (hz ▸ hi'), List.flatMap_append, List.flatMap_singleton, hu, hv, ← h _ hi', getElem!_pos z _ (hz ▸ hi')]
    · have := congrArg List.length hr
      simp [kBytes, l] at this; omega
  · rintro it it' r e ⟨p, -⟩
    simp only [terms.weigh_loop6.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hz])] at p⟩

theorem weighF (W : Words64) (x : alloc.vec.Vec fq.F) (mask : Slice fq.F) (a : U32) {z : List F} (hz : z.length = x.val.length)
    (hm : mask.val = [] ∨ mask.val.length = x.val.length) (hc : x.val.length < cap) (out : alloc.vec.Vec U32) (ho : out.val = [])
    (rx : RedF x.val) (rm : RedF mask.val) (ra : a.val < q)
    (h : ∀ i < x.val.length, z[i]! = (if mask.val = [] then elF x.val[i]! else elF x.val[i]! - elF mask.val[i]!) * inF (res a)) :
    terms.weigh_loop7 ⟨0#usize, x.len⟩ x a out mask ⦃ r => ∃ y : List fq.F, RedF y ∧ elsF y = z ∧ r.val = y.flatMap (·.val) ⦄ := by
  unfold terms.weigh_loop7
  refine index_loop _ (fun n r => r.val.length = 11 * n ∧ ∃ y : List fq.F, RedF y ∧ elsF y = z.take n ∧ r.val = y.flatMap (·.val)) _ _ _ out
    (by simp) ⟨by simp [ho], [], nofun, rfl, ho⟩ ?_ ?_
  · rintro i it it' r hi e ⟨l, y, ry, ey, p⟩
    have hi' : i.val < x.val.length := by simpa using hi
    simp only [terms.weigh_loop7.body, e, bind_tc_ok, uncurry_apply_pair, core.slice.Slice.is_empty]
    refine spec_bind (Pₘ := fun v => IsF v (if mask.val = [] then elF x.val[i.val]! else elF x.val[i.val]! - elF mask.val[i.val]!)) ?_ fun v hv => ?_
    · by_cases c : mask.val = []
      · simp only [Slice.length, c, List.length_nil, decide_true, if_true]
        exact spec_mono (cell_spec x i hi') fun _ h => by rw [h]; exact ⟨Residue.redF_get rx hi', rfl⟩
      · have := hm.resolve_left c
        rw [if_neg (by simpa using c), if_neg c]
        refine spec_bind (cell_spec x i hi') fun u hu => ?_
        refine spec_bind (Residue.slice_at_spec mask i (by omega)) fun w hw => ?_
        rw [hu, hw]
        exact minusF_spec _ _ (Residue.redF_get rx hi') (Residue.redF_get rm (this ▸ hi'))
    refine spec_bind (scaleF_spec v a hv.1 ra) fun u hu => ?_
    have lu : u.val.length = 11 := u.property
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_spec' _ (fun _ => rfl) r _ (by rw [umax W, l]; have := cap_eq; simp; omega)) fun r' hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [hr, l]; omega, y ++ [u], fun b hb => ?_, ?_, by simp [hr, p]⟩
    · rcases List.mem_append.1 hb with c | c
      exacts [ry b c, List.mem_singleton.1 c ▸ hu.1]
    · rw [List.take_succ_eq_append_getElem (hz ▸ hi'), ← ey, ← getElem!_pos z _ (hz ▸ hi'), h _ hi', ← hv.2, ← hu.2]
      simp [elsF]
  · rintro it it' r e ⟨-, y, ry, ey, p⟩
    simp only [terms.weigh_loop7.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, y, ry, by rwa [List.take_of_length_le (by simp [hz])] at ey, p⟩

theorem lessQ (x : alloc.vec.Vec U32) (mask : Slice U32) (hm : mask.val = [] ∨ mask.val.length = x.val.length) (rx : Red x.val) (rm : Red mask.val) :
    terms.weigh_loop4 ⟨0#usize, mask.len⟩ x mask ⦃ r => r.val.length = x.val.length ∧
      ∀ i < x.val.length, IsQ r.val[i]! (if mask.val = [] then res x.val[i]! else res x.val[i]! - res mask.val[i]!) ⦄ := by
  unfold terms.weigh_loop4
  have hl : mask.val.length ≤ x.val.length := by rcases hm with c | c <;> simp [c]
  refine spec_mono (write_loop (·.val) _ (fun j v => IsQ v (res x.val[j]! - res mask.val[j]!)) _ x (by simpa) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have hi' : i.val < mask.val.length := by simpa using hi
    simp only [terms.weigh_loop4.body, e, bind_tc_ok]
    refine spec_bind (cell_spec s i (by omega)) fun u hu => ?_
    refine spec_bind (Residue.slice_at_spec mask i hi') fun w hw => ?_
    refine spec_bind (subQ u w (by rw [hu, p]; exact Residue.red_get rx _) (hw ▸ Residue.red_get rm _)) fun c hc => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨_, c, rfl, by simp [hb], hc.1, by rw [hc.2, hu, hw, p]⟩
  · rintro it it' s e
    simp [terms.weigh_loop4.body, e]
  · rintro r ⟨l, p, p'⟩
    refine ⟨l, fun i hi => ?_⟩
    split
    · rw [p' i (by simp [*])]; exact ⟨Residue.red_get rx _, rfl⟩
    · exact p i (by simpa [hm.resolve_left ‹_›] using hi)

theorem timesQ (x : alloc.vec.Vec U32) (a : U32) (rx : Red x.val) (ra : a.val < q) :
    terms.weigh_loop5 ⟨0#usize, x.len⟩ a x ⦃ r => r.val.length = x.val.length ∧ ∀ i < x.val.length, IsQ r.val[i]! (res x.val[i]! * res a) ⦄ := by
  unfold terms.weigh_loop5
  refine spec_mono (write_loop (·.val) _ (fun j v => IsQ v (res x.val[j]! * res a)) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have hi' : i.val < x.val.length := by simpa using hi
    simp only [terms.weigh_loop5.body, e, bind_tc_ok]
    refine spec_bind (cell_spec s i (by omega)) fun u hu => ?_
    refine spec_bind (mulQ u a (by rw [hu, p]; exact Residue.red_get rx _) ra) fun c hc => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨_, c, rfl, by simp [hb], hc.1, by rw [hc.2, hu, p]⟩
  · rintro it it' s e
    simp [terms.weigh_loop5.body, e]
  · rintro r ⟨l, p, -⟩
    exact ⟨l, fun i hi => p i (by simpa using hi)⟩

/-- w is u less v, or u if v is not there. -/
def Less (u v w : Vec) : Prop := (v = .none ∧ w = u) ∨ (v.There ∧ w = u.sub v)

theorem less_get {T R : Type} [Inhabited T] [CommRing R] [Inhabited R] (φ : T → R) (a : R) {x y : List T} (h : y.length = x.length) {i}
    (hi : i < x.length) : ((List.zipWith (· + ·) (x.map φ) ((y.map φ).map (- ·))).map (a * ·))[i]! =
      (if y = [] then φ x[i]! else φ x[i]! - φ y[i]!) * a := by
  rw [if_neg (by rintro rfl; simp [← h] at hi), get_map (by simp; omega), get_zip _ (by simpa) (by simp; omega), get_map hi,
    get_map (by simp; omega), get_map (by omega)]
  ring

theorem weigh_spec (W : Words64) {m n m' n' c ring d d' u v w} {b : Weights} (hr : ring = .Residue ∨ ring = .K ∨ ring = .F) (hc : c < cap)
    (hd : IsVec m n ring c d u) (t : u.There) (hd' : IsVec m' n' ring c d' v) (hw : Less u v w) (a : k.K) (r : U32)
    (ha : elK a = b.k) (hb : IsQ r b.q) : terms.weigh d d' a r ⦃ p => IsPart ring c p (w.scale b) ⦄ := by
  have := cap_eq
  have := umax W
  obtain ⟨_, _, bl, bp, bs, bg⟩ := b
  obtain ⟨ra, rfl⟩ := hb
  obtain rfl := ha
  rcases hr with rfl | rfl | rfl
  · obtain ⟨x, rfl, rfl, lx, rx⟩ := residues_of hd t
    obtain ⟨z, hz, lz, rm, hm, h⟩ : ∃ z, w.scale ⟨elK a, res r, bl, bp, bs, bg⟩ = .q z ∧ z.length = c ∧ Red (residuesIn d') ∧
        (residuesIn d' = [] ∨ (residuesIn d').length = c) ∧ ∀ i < c, z[i]! =
          (if residuesIn d' = [] then res x.val[i]! else res x.val[i]! - res (residuesIn d')[i]!) * res r := by
      rcases hw with ⟨rfl, rfl⟩ | ⟨t', rfl⟩
      · obtain ⟨rfl, -⟩ := none_of hd' (by simp [Vec.There])
        exact ⟨_, rfl, by simpa, nofun, .inl rfl, fun i hi => by rw [get_map (by simp; omega), get_map (by omega), mul_comm]; rfl⟩
      · obtain ⟨y, rfl, rfl, ly, ry⟩ := residues_of hd' t'
        exact ⟨_, rfl, by simp [lx, ly], ry, .inr ly, fun i hi => less_get res _ (ly.trans lx.symm) (lx ▸ hi)⟩
    unfold terms.weigh
    refine spec_bind (residues_spec _) fun s hs => ?_
    refine spec_bind (toVec_spec _ (fun _ => rfl) s) fun o ho => ?_
    refine spec_bind (residues_spec _) fun s' hs' => ?_
    have eo : o.val = x.val := ho.trans hs
    refine spec_bind (lessQ o s' (by rwa [hs', eo, lx]) (eo ▸ rx) (hs' ▸ rm)) fun o1 ⟨l1, h1⟩ => ?_
    refine spec_bind (timesQ o1 r (Residue.red_of fun i hi => (h1 i (l1 ▸ hi)).1) ra) fun o2 ⟨l2, h2⟩ => ?_
    have l3 : o2.val.length = c := by rw [l2, l1, eo, lx]
    obtain ⟨r2, e2⟩ := all_of (G := (·.val < q)) (φ := res) (l3.trans lz.symm) fun i hi => ⟨(h2 i (l2 ▸ hi)).1, by
      rw [(h2 i (l2 ▸ hi)).2, (h1 i (by omega)).2, h i (l3 ▸ hi), hs', eo]⟩
    rw [spec_ok, hz, ← e2]
    exact isPart_q l3 r2
  · obtain ⟨x, rfl, rfl, lx⟩ := k_of hd t
    obtain ⟨z, hz, lz, hm, h⟩ : ∃ z, w.scale ⟨elK a, res r, bl, bp, bs, bg⟩ = .k z ∧ z.length = c ∧ (ksOf d' = [] ∨ (ksOf d').length = c) ∧
        ∀ i < c, z[i]! = (if ksOf d' = [] then elK x.val[i]! else elK x.val[i]! + elK (ksOf d')[i]!) * elK a := by
      rcases hw with ⟨rfl, rfl⟩ | ⟨t', rfl⟩
      · obtain ⟨rfl, -⟩ := none_of hd' (by simp [Vec.There])
        exact ⟨_, rfl, by simpa [elsK], .inl rfl, fun i hi => by rw [elsK, get_map (by simp; omega), get_map (by omega), mul_comm]; rfl⟩
      · obtain ⟨y, rfl, rfl, ly⟩ := k_of hd' t'
        exact ⟨_, rfl, by simp [elsK, lx, ly], .inr ly, fun i hi => (less_get elK _ (ly.trans lx.symm) (lx ▸ hi)).trans (by
          rw [sub_eq_add_neg, negK]; rfl)⟩
    unfold terms.weigh
    step as ⟨i1, _⟩
    refine spec_bind (dataK_spec _) fun s hs => ?_
    refine spec_bind (weighK W x s a (lz.trans lx.symm) (by rwa [hs, lx]) (lx ▸ hc) _ rfl (by rwa [hs, lx])) fun o ho => ?_
    rw [spec_ok, hz]
    exact isPart_k lz ho
  · obtain ⟨x, rfl, rfl, lx, rx⟩ := f_of hd t
    obtain ⟨z, hz, lz, rm, hm, h⟩ : ∃ z, w.scale ⟨elK a, res r, bl, bp, bs, bg⟩ = .f z ∧ z.length = c ∧ RedF (fsOf d') ∧ (fsOf d' = [] ∨ (fsOf d').length = c) ∧
        ∀ i < c, z[i]! = (if fsOf d' = [] then elF x.val[i]! else elF x.val[i]! - elF (fsOf d')[i]!) * inF (res r) := by
      rcases hw with ⟨rfl, rfl⟩ | ⟨t', rfl⟩
      · obtain ⟨rfl, -⟩ := none_of hd' (by simp [Vec.There])
        exact ⟨_, rfl, by simpa [elsF], nofun, .inl rfl, fun i hi => by rw [elsF, get_map (by simp; omega), get_map (by omega), mul_comm]; rfl⟩
      · obtain ⟨y, rfl, rfl, ly, ry⟩ := f_of hd' t'
        exact ⟨_, rfl, by simp [elsF, lx, ly], ry, .inr ly, fun i hi => less_get elF _ (ly.trans lx.symm) (lx ▸ hi)⟩
    unfold terms.weigh
    have := Residue.degree_val
    step as ⟨i1, _⟩
    refine spec_bind (dataF_spec _) fun s hs => ?_
    refine spec_bind (weighF W x s r (lz.trans lx.symm) (by rwa [hs, lx]) (lx ▸ hc) _ rfl rx (hs ▸ rm) ra (by rwa [hs, lx]))
      fun o ⟨y, ry, ey, ho⟩ => ?_
    rw [spec_ok, hz, ← ey]
    exact isPart_f (by simpa [elsF, lz] using congrArg List.length ey) ry ho

end Terms
end Refine.SeedEngine.Batch.Proof
