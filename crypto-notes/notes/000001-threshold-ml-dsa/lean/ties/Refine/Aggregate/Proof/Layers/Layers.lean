import Refine.Aggregate.Proof.Layers.Carry
import Refine.Aggregate.Proof.Layers.Round
open Aggregate.Reader Refine.Aggregate.Math.Layers aggregate_verify.outer.keccak_layers

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Refine.Aggregate.Math.Layers Aggregate.Iop Aggregate.Iop.Keccak
open Aggregate.Iop.Fields (E2)
open Aggregate.Iop.WordReading (reads list)

structure LayerOk {F : Type} (φ : F → E2) (ly : Layout) (i : ℕ) (L : Layer F) (f : Keccak.Form E2) : Prop where
  claim : φ L.claim = f.claim
  eta : φ L.eta = f.η
  rz : ∀ k < 6, tab φ L.rz.val k = f.r k
  e : ∀ y < 8, tab φ L.e.val y = pl f.r y
  rtLen : L.rt.length = ly.fv
  rt : ∀ k < ly.fv, tab φ L.rt.val k = f.r (9 + k)
  car : f.car = scaled (tab φ L.ks.val) i (cars φ L.carried.val)
  origin : ∀ c ∈ cars φ L.carried.val, i ≤ c.2 ∧ c.2 ≤ 5
  small : ∀ c ∈ f.car, Math.Layers.Small c
  count : L.carried.length + 4 * i ≤ 120

structure FormOk {F : Type} (φ : F → E2) (ly : Layout) (m : aggregate_verify.outer.keccak_layers.Form F) (f : Keccak.Form E2) : Prop where
  claim : φ m.claim = f.claim
  gam : ∀ l < 25, tab φ m.gam.val l = gamTab f.η (pl f.r) l
  rz : ∀ k < 6, tab φ m.rz.val k = f.r k
  rho : m.rho.val.map φ = (List.range ly.lu).map (onU ly f.r) ++ [onJ ly f.r] ++ (List.range ly.lf).map (onB ly f.r)
  car : words φ m.carried.val = f.car
  small : ∀ c ∈ f.car, Math.Layers.Small c

variable {F T : Type} {I : aggregate_verify.subfield.Fe F} {φ : F → E2} {J : FrontTx T F}
  {g : Compile.Cell Srt → Val} {Rep : T → Tx → Prop} {ly : Layout}

theorem meets_split {α ε σ A : Type} {Rep : σ → Tx → Prop} {R : α → A → Prop} {r : core.result.Result α ε} {s : σ}
    {o : Option (A × Tx)} (h : Meets Rep R r s o) :
    (∃ e, r = .Err e ∧ o = none) ∨ ∃ x y t, r = .Ok x ∧ o = some (y, t) ∧ R x y ∧ Rep s t := by
  cases r <;> rcases o with _ | ⟨y, t⟩ <;> simp_all [Meets]

theorem pl_of_slice {E : Type} [Field E] (φ : F → E) (l : List F) (r : ℕ → E) (h : ∀ k < 9, tab φ l k = r k) (y : ℕ) :
    eqv 3 (tab φ (l.slice 6 9)) y = pl r y :=
  Math.Layers.eqv_congr (fun b hb => by rw [tab_slice φ l 6 9 b (by omega), h _ (by omega)]) y

theorem top_layer_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (sz : Sizes)
    (hs : SizesOk sz ly) :
    top_layer I J s sz ⦃ r s' => Meets Rep (LayerOk φ ly 5) r s' ((Ref.top ly).on g t) ⦄ := by
  have hf := fits_small hs.fits
  generalize hO : Act.on _ g t = O
  rw [Ref.top, Act.on_bind] at hO
  unfold top_layer
  have h1 := top_point_spec h hJ s t ht sz.v (by rw [hs.v]; omega)
  rw [hs.v] at h1
  step with h1 as ⟨r, s1, hm'⟩
  clear h1
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨⟨a, r0⟩, d, t1, rfl, ho, ⟨ha, hr0⟩, ht1⟩
  · simp only [ho, Option.bind_none] at hO
    subst hO
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, Act.on_bind, Act.on_pure, on_need] at hO
  simp only [branch_ok, bind_tc_ok]
  dsimp only at ha hr0
  step as ⟨z, hz⟩
  have hl0 : (alloc.vec.Vec.deref r0).length = 9 + ly.fv := by
    simpa [deref_val] using congrArg List.length hr0
  have h2 := top_rounds_spec h hJ s1 t1 ht1 sz hs z _ hl0
  rw [hz, deref_val, tab, hr0, pt_ofFn] at h2
  simp only [topDeg_eq] at h2
  step with h2 as ⟨r, s2, c1, hm'⟩
  clear h2
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨r, o, t2, rfl, ho, ⟨hc1, hrl, hr⟩, ht2⟩
  · simp only [ho, Option.bind_none] at hO
    subst hO
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, Act.on_bind, Act.on_pure, on_need] at hO
  simp only [branch_ok, bind_tc_ok]
  step as ⟨rz, hrz⟩
  · simp [deref_val]; scalar_tac
  step as ⟨s2', hs2, hs2l⟩
  step as ⟨e, he⟩
  step as ⟨s3, hs3, hs3l⟩
  step with alloc.slice.Slice.to_vec_spec _ _ (fun x _ => h.clone x) as ⟨rt, hrt⟩
  have hrt' : rt.val = r.val.drop 9 := by rw [← hs3, hrt]; rfl
  have hrtl : rt.length = ly.fv := by simp [hrt']; scalar_tac
  have hrtv : ∀ k < ly.fv, tab φ rt.val k = o.2 (9 + k) := fun k _ => by rw [hrt', tab_drop, hr]
  have hev : ∀ y < 8, tab φ e.val y = pl o.2 y := fun y hy => by
    rw [he y hy, hs2]; exact pl_of_slice φ _ _ (fun k _ => by rw [hr]) y
  refine spec_bind (top_weight_spec h sz hs a _ e o.2 (by simpa [deref_val] using hrtl)
    (by simpa [deref_val] using hrtv) hev) ?_
  intro w hw
  have h3 := close_spec h hJ s2 t2 ht2 c1 w
  rw [hc1, show (fun x : Fin 5 => tab φ w.val x) = topWeight ly (φ a) o.2 from funext hw, ha] at h3
  step with h3 as ⟨r, s3, c2, hm'⟩
  clear h3
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨η, cl, t3, rfl, ho, ⟨hc2, hη⟩, ht3⟩
  · simp only [ho, Option.bind_none] at hO
    subst hO
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, Act.on_bind, Act.on_pure, on_need] at hO
  simp only [branch_ok, bind_tc_ok]
  step as ⟨k1, hk1l, hk1⟩
  replace hk1l : k1.length = 72 := by simpa using hk1l
  have hand : (if sz.na > 0#usize then push_ands I k1 w η e else ok k1) ⦃ o => o.length ≤ 96 ∧
      cars φ o.val = cars φ k1.val ++
        tagged 5 (if 0 < ly.na then andLoop (tab φ w.val) (tab φ e.val) (φ η) 8 else []) ⦄ := by
    have := hs.na
    split
    · rw [if_pos (by scalar_tac)]
      step as ⟨k2, hk2l, hk2⟩
      exact ⟨by scalar_tac, hk2⟩
    · rw [if_neg (by scalar_tac)]
      simp [tagged]; scalar_tac
  step with hand as ⟨k2, hk2l, hk2⟩
  step as ⟨w0, hw0⟩
  step as ⟨e0, he0⟩
  step as ⟨p, hp⟩
  step as ⟨k4, hk4l, hk4⟩
  step as ⟨one, hone⟩
  have hall : cars φ k4.val = tagged 5 (topCarried ly (topWeight ly d.1 o.2) cl.2 o.2) := by
    rw [← topWords_eq ly (tab φ w.val) (tab φ e.val) o.2 _ _ (fun x => by rw [hw, ha]) hev, hk4, hk2, hk1, hp, hw0, he0,
      tab_getElem φ, tab_getElem φ, hη]
    simp [tagged, cars]
  subst hO
  refine ⟨⟨hc2, hη, fun k hk => ?_, hev, hrtl, hrtv, ?_, ?_, small_top _ _ _ _, by scalar_tac⟩, ht3⟩
  · rw [hrz, tab_take φ _ _ _ hk, deref_val, hr]
  · rw [hall, scaled_tagged]
  · rw [hall]
    intro c hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
    exact ⟨le_rfl, le_rfl⟩

theorem lower_layer_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (sz : Sizes)
    (hs : SizesOk sz ly) (i : Usize) (hi : i.val < 5) (L : Layer F) (f : Keccak.Form E2)
    (hL : LayerOk φ ly (i.val + 1) L f) :
    lower_layer I J s sz i L ⦃ r s' => Meets Rep (LayerOk φ ly i.val) r s' ((Ref.lower ly i.val f).on g t) ⦄ := by
  have hf := fits_small hs.fits
  generalize hO : Act.on _ g t = O
  rw [Ref.lower, rounds_add, rounds_congr (rnd' := fun _ => Ref.cubic) f.claim 9 (fun k hk => if_pos hk)] at hO
  simp only [show ∀ k, ¬ (9 + k < 9) by omega, if_false, bind_assoc, pure_bind] at hO
  rw [Act.on_bind] at hO
  unfold lower_layer
  step as ⟨gam, hgam⟩
  have h1 := cubics_spec h hJ s t ht L.claim
  rw [hL.claim] at h1
  step with h1 as ⟨r, s1, c1, hm'⟩
  clear h1
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨r, o, t1, rfl, ho, ⟨hc1, hr⟩, ht1⟩
  · simp only [ho, Option.bind_none] at hO
    subst hO
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, Act.on_bind, Act.on_pure, on_need] at hO
  simp only [branch_ok, bind_tc_ok]
  step as ⟨sl, hsl⟩
  step as ⟨rz, hrz⟩
  step as ⟨s2', hs2, hs2l⟩
  step as ⟨e, he⟩
  have h2 := eq_rounds_spec h hJ s1 t1 ht1 c1 (alloc.vec.Vec.deref L.rt) sz.v
    (by have := hL.rtLen; have := hs.v; simp [deref_val]; scalar_tac)
  rw [hc1, hs.v, deref_val, rounds_congr (rnd' := fun k => Ref.eqRound 2 (f.r (9 + k))) _ _
    (fun k hk => by rw [hL.rt k hk])] at h2
  step with h2 as ⟨r', s2, c2, hm'⟩
  clear h2
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨rt, o', t2, rfl, ho, ⟨hc2, hrtl, hrt⟩, ht2⟩
  · simp only [ho, Option.bind_none] at hO
    subst hO
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, Act.on_bind, Act.on_pure, on_need] at hO
  simp only [branch_ok, bind_tc_ok]
  generalize hP : (fun k => if k < 9 then o.2 k else o'.2 (k - 9)) = P at hO
  have hP9 : ∀ k < 9, tab φ r.val k = P k := fun k hk => by rw [← hP, hr]; simp [hk]
  have hrzv : ∀ k < 6, tab φ rz.val k = P k := fun k hk => by
    rw [hrz, tab_take φ _ _ _ hk, hsl, Array.val_to_slice, hP9 k (by omega)]
  have hev : ∀ y < 8, tab φ e.val y = pl P y := fun y hy => by
    rw [he y hy, hs2, Array.val_to_slice]; exact pl_of_slice φ _ _ hP9 y
  step as ⟨s3, hs3⟩
  step as ⟨rr, hrr⟩
  have hrrv : ∀ d : Fin 64, tab φ rr.val d = shifted f (fun z => eqv 6 P z) d := fun d => by
    rw [hrr d d.2, hs3, Array.val_to_slice]; exact shiftLoop_eq f P _ _ hL.rz hrzv d
  step as ⟨w, hw⟩
  have hwv : ∀ x : Fin 5, tab φ w.val x = lowWeight f P x := fun x => by
    rw [hw x x.2]
    exact lowLoop_eq (tables_of f _ _ _ _ (fun y hy => hL.e y (by omega)) (fun l hl => by rw [hgam l hl, hL.eta]) hrrv) _
      (fun y hy => hev y (by omega)) x
  have h3 := close_spec h hJ s2 t2 ht2 c2 w
  rw [hc2, show (fun x : Fin 5 => tab φ w.val x) = lowWeight f P from funext hwv] at h3
  step with h3 as ⟨r, s3, c3, hm'⟩
  clear h3
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨η, cl, t3, rfl, ho, ⟨hc3, hη⟩, ht3⟩
  · simp only [ho, Option.bind_none] at hO
    subst hO
    simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, Act.on_bind, Act.on_pure, on_need] at hO
  simp only [branch_ok, bind_tc_ok]
  have hcount := hL.count
  step as ⟨e0, he0⟩
  step as ⟨r0, hr0⟩
  step as ⟨kf, hkf⟩
  step as ⟨ks, hks⟩
  step as ⟨w0, hw0⟩
  step as ⟨e0', he0'⟩
  step as ⟨p, hp⟩
  step as ⟨k, hkl, hk⟩
  have hkf' : φ kf = pl P 0 * shifted f (fun z => eqv 6 P z) 0 := by
    rw [hkf, he0, hr0, tab_getElem φ, tab_getElem φ]; exact congrArg₂ _ (hev 0 (by omega)) (hrrv 0)
  have hp' : φ p = lowWeight f P 0 * pl P 0 := by
    rw [hp, hw0, he0', tab_getElem φ, tab_getElem φ]; exact congrArg₂ _ (hwv 0) (hev 0 (by omega))
  have hks' : tab φ ks.val = Function.update (tab φ L.ks.val) i.val (φ kf) := by
    rw [hks, Array.set_val_eq, tab_set φ _ _ _ (by scalar_tac)]
  subst hO
  refine ⟨⟨hc3, hη, hrzv, hev, hrtl, fun k _ => ?_, ?_, ?_, small_lower _ _ _ _ hL.small, by scalar_tac⟩, ht3⟩
  · rw [hrt, ← hP]; simp
  · rw [hk, hp', scaled_lower (tab φ L.ks.val) _ i.val (φ kf) _ _ (fun c hc => (hL.origin c hc).1)
      (by rw [hks', Function.update_self]) (fun c _ j hj _ => by rw [hks', Function.update_of_ne (by omega)]),
      ← hL.car, hkf']
  · intro c hc
    rw [hk, List.mem_append] at hc
    rcases hc with hc | hc
    · have := hL.origin c hc; omega
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
      exact ⟨le_rfl, by dsimp only; omega⟩

noncomputable def lowers (ly : Layout) (n : ℕ) (f : Keccak.Form E2) : Act (Keccak.Form E2) :=
  ([4, 3, 2, 1, 0].drop n).foldlM (fun f i => Ref.lower ly i f) f

theorem lowers_succ (n : ℕ) (hn : n < 5) (f : Keccak.Form E2) :
    lowers ly n f = Ref.lower ly (4 - n) f >>= lowers ly (n + 1) := by
  interval_cases n <;> rfl

theorem lower_layers_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (sz : Sizes)
    (hs : SizesOk sz ly) (L : Layer F) (f : Keccak.Form E2) (hL : LayerOk φ ly 5 L f) :
    lower_layers I J s sz L ⦃ r s' => Meets Rep (LayerOk φ ly 0) r s' ((lowers ly 0 f).on g t) ⦄ := by
  unfold lower_layers lower_layers_loop
  refine range_loop _ _ (fun n (st : T × Layer F) => ∃ f' t', Rep st.1 t' ∧ LayerOk φ ly (5 - n) st.2 f' ∧
    (lowers ly 0 f).on g t = (lowers ly n f').on g t') _ ?_ ?_ _ _ (by simp) ⟨f, t, ht, hL, rfl⟩
  · rintro it it' ⟨s', L'⟩ ⟨f', t', h1, h2, h3⟩ hn
    simp only [lower_layers_loop.body, hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    show Meets _ _ _ _ _
    rw [h3]
    exact ⟨h2, h1⟩
  · rintro k it it' ⟨s', L'⟩ hk ⟨f', t', h1, h2, h3⟩ hn
    simp only [lower_layers_loop.body, hn, bind_tc_ok]
    have hk5 : k.val < 5 := hk
    step as ⟨i, hi⟩
    have hi' : i.val = 4 - k.val := by scalar_tac
    have hx := (lower_layer_spec h hJ s' t' h1 sz hs i (by omega) L' f'
      (by rw [show i.val + 1 = 5 - k.val by omega]; exact h2))
    step with hx as ⟨r, s2, hm'⟩
    clear hx
    rw [lowers_succ _ hk5, Act.on_bind, ← hi'] at h3
    replace hm' := meets_split hm'
    rcases hm' with ⟨e, rfl, ho⟩ | ⟨L2, f2, t2, rfl, ho, h5, ht2⟩
    · simp [h3, ho, branch_err, residual_err, Meets]
    · simp only [branch_ok, bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, f2, t2, ht2, ?_, ?_⟩)
      · rw [show 5 - (k.val + 1) = i.val by omega]; exact h5
      · rw [h3, ho]; rfl

theorem layers_spec (h : FeOk I φ) (hJ : TxOk J φ g Rep) (s : T) (t : Tx) (ht : Rep s t) (lay : aggregate_verify.base.Layout)
    (hl : LayoutOk lay ly) :
    layers I J s lay ⦃ r s' => Meets Rep (FormOk φ ly) r s'
      ((Ref.top ly >>= fun f => [4, 3, 2, 1, 0].foldlM (fun f i => Ref.lower ly i f) f).on g t) ⦄ := by
  unfold layers
  refine spec_bind (sizes_of_spec lay hl) ?_
  rintro _ ⟨sz, rfl, hs⟩
  simp only [branch_ok, bind_tc_ok, Act.on_bind]
  have hx := (top_layer_spec h hJ s t ht sz hs)
  step with hx as ⟨r, s1, hm'⟩
  clear hx
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨L, f, t1, rfl, ho, hL, ht1⟩
  · simp only [ho, Option.bind_none, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  simp only [ho, Option.bind_some, branch_ok, bind_tc_ok]
  have hx := (lower_layers_spec h hJ s1 t1 ht1 sz hs L f hL)
  step with hx as ⟨r, s2, hm'⟩
  clear hx
  replace hm' := meets_split hm'
  rcases hm' with ⟨e, rfl, ho⟩ | ⟨L, f, t2, rfl, ho, hL, ht2⟩
  · rw [lowers, List.drop_zero] at ho
    simp only [ho, Option.bind_none, branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 trivial
  rw [lowers, List.drop_zero] at ho
  simp only [ho, branch_ok, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
  refine spec_bind (scale_carried_spec h L.carried.slice L.ks fun x hx => (hL.origin x hx).2) ?_
  rintro c ⟨-, hc⟩
  step as ⟨gam, hgam⟩
  refine spec_bind (bit_order_spec φ sz hs _ (by simpa [deref_val] using hL.rtLen)) ?_
  intro v hv
  refine (spec_ok _).2 ⟨⟨hL.claim, fun l hl' => ?_, hL.rz, ?_, ?_, hL.small⟩, ht2⟩
  · rw [hgam l hl', hL.eta, gamTab, gamTab, hL.e _ (by omega)]
  · rw [hv, deref_val, bitOrder_eq ly f.r _ hs.fits.1 hL.rt]
  · rw [hL.car]; exact hc

end Refine.Aggregate.Layers
