import LargeFew.Proof.Wire.Fresh.Late

/-! # Covers, screens, factors and shares are fresh where they show -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Outer R) {C : Finset p.Helper} {C' : Finset p.Helper} {Cs : Finset p.Signer} {k : ℕ} {v : View p}

theorem sum_split {A : Type} [AddCommGroup A] {H : Finset p.Signer} {h} (hh : h ∈ H) (T : A) (t) : ∑ l ∈ H, Sums.split H h T t l = T := by
  have : ∑ l ∈ H.erase h, Sums.split H h T t l = ∑ l ∈ H.erase h, t l := sum_congr rfl fun l hl => if_neg (ne_of_mem_erase hl)
  rw [← add_sum_erase _ _ hh, this, Sums.split, if_pos rfl, sub_add_cancel]
/-- Any member may take what the others leave. -/
theorem exists_swap {A : Type} [AddCommGroup A] [Fintype A] {H : Finset p.Signer} {h j} (hh : h ∈ H) (hj : j ∈ H) (T : A) :
    ∃ e : (p.Signer → A) ≃ (p.Signer → A), ∀ t, ∀ l ∈ H, Sums.split H j T (e t) l = Sums.split H h T t l := by
  have inj : Injective fun t : p.Signer → A => update (Sums.split H h T t) j (t h) := fun t t' e => by
    have a : t h = t' h := by simpa using congrFun e j
    have b (l) (n : l ≠ j) : Sums.split H h T t l = Sums.split H h T t' l := by simpa [n] using congrFun e l
    have c (l) (n : l ≠ j) : t l = t' l := by
      by_cases q : l = h
      · rw [q, a]
      · simpa [Sums.split, q] using b l n
    funext l
    by_cases q : l = j; swap; exact c l q
    by_cases q' : j = h; rw [q, q', a]
    have := b h (Ne.symm q')
    have m : j ∈ H.erase h := mem_erase.2 ⟨q', hj⟩
    simp only [Sums.split, if_true, sub_right_inj, ← add_sum_erase _ _ m] at this
    rwa [sum_congr rfl fun i hi => c i (ne_of_mem_erase hi), add_left_inj, ← q] at this
  refine ⟨.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun t l hl => ?_⟩
  by_cases q : l = j
  · subst q
    have : ∑ i ∈ H.erase l, update (Sums.split H h T t) l (t h) i = ∑ i ∈ H.erase l, Sums.split H h T t i := sum_congr rfl fun i hi => update_of_ne (ne_of_mem_erase hi) ..
    rw [Sums.split, if_pos rfl]
    exact (congrArg _ this).trans (by rw [sub_eq_iff_eq_add, add_sum_erase _ _ hl, sum_split hh])
  · exact (if_neg q).trans (update_of_ne q ..)
theorem Filled.keep {s : Sort'} {I : Type} {T T' : Bits R} {P : I → Prop} {ix : I → Ix p s} {f} (h : Filled T P ix (got T P ix f) T') {z y} (e : T z = some y) :
    T' z = some y := by
  by_cases q : ∀ i, P i → z ≠ ⟨s, ix i⟩
  · rw [h.2 z q, e]
  · push Not at q; obtain ⟨i, c, rfl⟩ := q; rw [h.1 i c, got, if_pos c, e]; rfl
theorem Filled.other {s : Sort'} {I : Type} {T T' : Bits R} {P : I → Prop} {ix : I → Ix p s} {f} (h : Filled T P ix f T') {s'} (n : s' ≠ s) (x) :
    T' ⟨s', x⟩ = T ⟨s', x⟩ := h.2 _ fun _ _ e => n (congrArg Sigma.fst e)

variable (Cs) in
structure Kept (h : Full R) (B : Sum.Rec R) (m : Vals R) (T : Bits R) : Prop where
  cover₁ : ∀ κ, T ⟨.cover, κ⟩ ≠ none → κ ∈ B.kits
  cover₂ : ∀ v (i : Fin 16) J, Done Cs B v → Masks v i → B.jobs v.list.coin.1 = some J → ∃ y, T ⟨.cover, kitAt v i⟩ = some y ∧ m.1 v.list i = whole J v i y
  screen₁ : ∀ κ, T ⟨.screen, κ⟩ ≠ none → ∃ v, ∃ i : Fin 16, Done Cs B v ∧ Opens v i ∧ kitAt v i = κ
  screen₂ : ∀ v (i : Fin 16) J, Done Cs B v → Opens v i → B.jobs v.list.coin.1 = some J → ∃ a : R.P × R.K, T ⟨.screen, kitAt v i⟩ = some a ∧ m.2 v.list i =
    ((h ⟨.key, kitAt v i⟩).1 * (m.1 v.list i - (said R v).1 i) - a.1, (if J.Passes v i then (h ⟨.key, kitAt v i⟩).2 else 0) + a.2)
  factor : ∀ κ, T ⟨.factor, κ⟩ ≠ none → Spent Cs B κ
  share : ∀ z, T ⟨.share, z⟩ ≠ none → Spent Cs B z.2
def isGuard : Sort' → Prop | .cover | .screen | .factor | .share => True | _ => False
theorem whole_before {J : Job R} {i : ℕ} (hi : i < (before v).picks.length) (y) : whole J (before v) i y = whole J v i y := by
  simp only [whole, base, chal_before hi]; rfl
theorem guards_close (ok : Fine R C Cs C') (h : Full R) {B : Sum.Rec R} {j v y d J m m' T T' z} (gd : Good C Cs B) (al : B.Allows C Cs k (.step j v y (some d)))
    (hJ : B.jobs v.list.coin.1 = some J) (e : Kept Cs h B m' T) :
    Coupled (fun r r' => only v r.1.1 = only v r'.1.1 ∧ Kept Cs h (B.after (.step j v y (some d)) z) r'.1.2 r.2) 1 0
      (lawOf (((code₃ g C Cs).close m J j v).via (pin (fun z => isGuard z.1) h)) T)
      (lawOf (((code₄ g C Cs keyCells).close m' J j v).via (pin (fun z => (fun _ => False) z.1) h)) T') := by
  have sd := al.2.2.1; have fit := (gd.jobs _ J hJ).1
  have ga := good_after gd al z
  have dn {u} := done_step (v' := u) (r := z) al
  have now : Done Cs _ v := dn.2 (.inr ⟨rfl, nofun⟩)
  have new : Disjoint (Sum.maskedKits v) B.kits := (al.2.2.2.2.2.2.2 d rfl).1
  have prev {i : ℕ} (c : i < (before v).picks.length ∨ i < (before v).told.length) : Done Cs B (before v) :=
    (dn.1 (now.before ga (before_steps c))).resolve_right fun q => by
      have := congrArg (·.steps.length) q.1
      have := List.length_pos_iff.2 sd.steps
      simp only [before, List.length_dropLast] at *; omega
  have nm₁ {i : ℕ} (c : Opens v i) : ¬ Masks v i := fun q => by have := c.2; have := q.1; omega
  have nm₂ {i : ℕ} (c : Answers v i) : ¬ Masks v i ∧ ¬ Opens v i := by
    have := c.2; have := answered_le v; exact ⟨fun q => by have := q.1; omega, fun q => by have := q.1; omega⟩
  let ky (i : Fin 16) : R.P × R.K := h ⟨.key, kitAt v i⟩
  obtain ⟨fill₁, law₁, f₁⟩ := many_law .cover (fun i : Fin 16 => Masks v i ∨ Opens v i) (kitAt v) (kitAt_inj sd fun _ c => c.imp_right .inl) T
  choose fill₂ law₂ f₂ using fun a => many_law .screen (fun i : Fin 16 => Opens v i ∨ Answers v i) (kitAt v) (kitAt_inj sd fun _ c => .inr c) (fill₁ a)
  choose fill₃ law₃ f₃ using fun a b => many_law .factor (fun i : Fin 16 => Answers v i) (kitAt v) (kitAt_inj sd fun _ c => .inr (.inr c)) (fill₂ a b)
  choose fill₄ law₄ f₄ using fun a b c => many_law .share (fun i : Fin 16 => Answers v i) (fun i => (v.list.coin.1, kitAt v i))
    (fun a b c d q => kitAt_inj sd (fun _ c => .inr (.inr c)) a b c d (Prod.mk.inj q).2) (fill₃ a b c)
  simp only [code₃, code₄, guardsAt, keyCells, via_map, via_bind, via_sample, via_pure, one_out isGuard h (k := .rows) id, one_out isGuard h (k := .streams) id,
    one_out (fun _ => False) h (k := .rows) id, many_out isGuard h (k := .key) id, many_out (fun _ => False) h (k := .key) id, many_in isGuard h (k := .cover) trivial,
    many_in isGuard h (k := .screen) trivial, many_in isGuard h (k := .factor) trivial, many_in isGuard h (k := .share) trivial, pure_bind, bind_assoc, lawOf,
    lawWith_seq, law₁, law₂, law₃, law₄, lawWith_sample, lawWith_pure, _root_.Common.lawWith_map, PMF.bind_map, PMF.map_comp, comp_def]
  refine cbind (couple_affine (.id _) surjective_id fun i : Fin 16 => base J v i) ?_
  rintro a _ rfl
  let c₂ (i : Fin 16) : R.P × R.K := ((ky i).1 * (m'.1 v.list i - (said R v).1 i), if J.Passes v i then (ky i).2 else 0)
  let L₂ : (Fin 16 → R.P × R.K) →+ Fin 16 → R.P × R.K := .mk' (fun f i => (-(f i).1, (f i).2)) fun f f' => funext fun i => Prod.ext (neg_add ..) rfl
  refine cbind (couple_affine L₂ (fun f => ⟨fun i => (-(f i).1, (f i).2), funext fun i => Prod.ext (neg_neg _) rfl⟩) c₂) ?_
  rintro b _ rfl
  refine cbind (couple_equiv (Equiv.refl _)) ?_
  rintro c c' q
  obtain rfl : c' = c := q
  -- The values that the reads give.
  have y₁ {i : Fin 16} (q : Masks v i) : got (k := .cover) T (fun i : Fin 16 => Masks v i ∨ Opens v i) (kitAt v) a i = a i := by
    rw [got, if_pos (.inl q), show T ⟨.cover, kitAt v i⟩ = none from not_not.1 fun n => disjoint_left.1 new (mem_masked q) (e.cover₁ _ n)]; rfl
  have y₂ {i : Fin 16} (q : Opens v i) : m'.1 v.list i = whole J v i (got (k := .cover) T (fun i : Fin 16 => Masks v i ∨ Opens v i) (kitAt v) a i) := by
    have q' := (opens_iff sd).1 q
    obtain ⟨w, h₁, h₂⟩ := e.cover₂ (before v) i J (prev (.inl q'.2)) q' hJ
    rw [got, if_pos (.inr q), show T ⟨.cover, kitAt v i⟩ = some w from h₁, ← whole_before q'.2]; exact h₂
  have s₁ {i : Fin 16} (q : Opens v i) : got (k := .screen) (fill₁ a) (fun i : Fin 16 => Opens v i ∨ Answers v i) (kitAt v) b i = b i := by
    have : T ⟨.screen, kitAt v i⟩ = none := not_not.1 fun n => by
      obtain ⟨u, i', du, o, q'⟩ := e.screen₁ _ n
      exact not_done al (uniq_opens ga (dn.2 (.inl du)) now o q q' ▸ du)
    rw [got, if_pos (.inl q), (f₁ a).other (by simp), this]; rfl
  have s₂ {i : Fin 16} (q : Answers v i) : let w : R.P × R.K := got (k := .screen) (fill₁ a) (fun i : Fin 16 => Opens v i ∨ Answers v i) (kitAt v) b i
      m'.2 v.list i = ((ky i).1 * (m'.1 v.list i - (said R (before v)).1 i) - w.1, (if J.Passes v i then (ky i).2 else 0) + w.2) := by
    obtain ⟨w, h₁, h₂⟩ := e.screen₂ (before v) i J (prev (.inr q.2)) q hJ
    rw [got, if_pos (.inr q), (f₁ a).other (by simp), show T ⟨.screen, kitAt v i⟩ = some w from h₁]
    simp only [Job.Passes, told_before q.2] at h₂
    exact h₂
  have t₃ (κ) : fill₂ a b ⟨.factor, κ⟩ = T ⟨.factor, κ⟩ := ((f₂ a b).other (by simp) _).trans ((f₁ a).other (by simp) _)
  have t₄ (z) : fill₃ a b c' ⟨.share, z⟩ = T ⟨.share, z⟩ := ((f₃ a b c').other (by simp) _).trans (((f₂ a b).other (by simp) _).trans ((f₁ a).other (by simp) _))
  have e₃ (κ) (n : fill₂ a b ⟨.factor, κ⟩ ≠ none) : Spent Cs B κ := e.factor κ (t₃ κ ▸ n)
  have e₄ (z) (n : fill₃ a b c' ⟨.share, z⟩ ≠ none) : Spent Cs B z.2 := e.share z (t₄ z ▸ n)
  have g₃ {i : Fin 16} (q : Answers v i) : got (k := .factor) (fill₂ a b) (fun i : Fin 16 => Answers v i) (kitAt v) c' i = c' i := got_new (s := .factor) (nm := id) gd al nofun e₃ (fun _ => rfl) c' q
  have g₄ (f) {i : Fin 16} (q : Answers v i) := got_new (s := .share) (ix := fun i => (v.list.coin.1, kitAt v i)) (nm := Prod.snd) gd al nofun e₄ (fun _ => rfl) f q
  -- The terms that are cut.
  have hh : (hon Cs v).min.getD j ∈ hon Cs v := by rw [← coe_min' ⟨j, al.1⟩]; exact min'_mem _ ⟨j, al.1⟩
  obtain ⟨Tl, hT⟩ : ∃ Tl, totals J v (fun i => glue (got (k := .cover) T (fun i : Fin 16 => Masks v i ∨ Opens v i) (kitAt v) a i)
      (@ite (R.P × R.K) (Opens v i ∨ Answers v i) (propDecidable _) (ky i) 0) (got (k := .screen) (fill₁ a) (fun i : Fin 16 => Opens v i ∨ Answers v i) (kitAt v) b i)
      (got (k := .factor) (fill₂ a b) (fun i : Fin 16 => Answers v i) (kitAt v) c' i)) - terms (restOf C v.list.coin.1 J (h ⟨.rows, v.list.coin.1⟩)) v +
      ∑ l ∈ hon Cs v, kv g v l = Tl := ⟨_, rfl⟩
  obtain ⟨lin, hl⟩ : ∃ lin, (fun l => (terms (laid C v.list.coin.1 (h ⟨.streams, v.list.coin.1⟩) 0 l) v + kv g v l).2.2.1) = lin := ⟨_, rfl⟩
  obtain ⟨sw, hs⟩ := exists_swap hh al.1 Tl.2.2.1
  let L₄ : (Fin 16 → Of R .share) →+ Of R .share := .mk' (fun f => if ∃ i : Fin 16, Answers v i then ∑ i : Fin 16, if Answers v i then f i else 0 else f 0) fun f f' => by
    split_ifs; swap; rfl
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have onto : Surjective L₄ := fun t => by
    by_cases q : ∃ i : Fin 16, Answers v i
    · obtain ⟨i, q⟩ := id q
      exact ⟨Pi.single i t, (if_pos ‹_›).trans ((sum_eq_single i (fun i' _ n => by simp [n]) (by simp)).trans (by simp [q]))⟩
    · exact ⟨fun _ => t, if_neg q⟩
  unfold PMF.map
  refine cbind (((couple_affine L₄ onto lin).trans (couple_equiv (i := inferInstance) (n := ⟨0⟩) sw)).mono (Rel' := fun f t => t = sw (lin + L₄ f))
    (by rintro f _ ⟨_, rfl, rfl⟩; rfl) (by simp) (by simp)) ?_
  rintro f _ rfl
  refine Coupled.pure ⟨?_, ?_⟩
  · dsimp only
    refine Eq.trans (congrArg (fun T => only v (mix Cs v _ T _)) hT) ?_
    refine Eq.trans (b := only v (mix Cs v j Tl (sw (lin + L₄ f)))) (only_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun o _ q => sum_congr rfl fun l hl' => ?_)
      fun _ _ _ _ _ _ => rfl) ?_
    · obtain ⟨i, q⟩ := q
      have q' : ∃ i : Fin 16, Answers v i := ⟨⟨i, (lt_positions sd (.inr (.inr q))).trans_le (short16 sd)⟩, q⟩
      rw [hs _ l hl']
      refine congrArg (fun t : p.Signer → p.Signer → R.P => cut (Sums.split _ _ Tl.2.2.1 t l o)) ?_
      funext l o
      simp only [← hl, L₄, AddMonoidHom.mk'_apply, if_pos q', Pi.add_apply, Finset.sum_apply]
      refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
      by_cases q : Answers v i
      · rw [g₄ f q, if_pos q]
      · rw [got, if_neg q, if_neg q]
    · subst hT
      refine only_mix (fun i q => ?_) (fun i q => ?_) (fun o _ _ => ⟨?_, fun _ _ => rfl⟩) fun i q o _ b' _ => ?_
      · simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply, totals, glue, y₁ q, update_self, if_pos q, whole_eq ok sd fit J (lt_positions sd (.inl q))]; rfl
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, totals, glue, ← y₂ q, s₁ q, update_self, q, true_or, if_true]
        simp only [c₂, L₂, AddMonoidHom.mk'_apply, Prod.mk_add_mk, sub_eq_add_neg, ky]
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, totals, glue, update_self]
        congr 2
        refine sum_congr rfl fun i _ => ?_
        by_cases q : Answers v i
        · rw [g₃ q]; simp only [q, if_true, (nm₂ q).1, (nm₂ q).2, if_false, s₂ q, ky]; ring
        · simp only [q, if_false]
      · simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, totals, glue, update_self, q, or_true, if_true, (nm₂ q).2, if_false, s₂ q, ky,
          add_sub_cancel_left]
        rw [g₃ q]
  · dsimp only [comp]
    have c₁ (κ) : fill₄ a b c' f ⟨.cover, κ⟩ = fill₁ a ⟨.cover, κ⟩ :=
      ((f₄ a b c' f).other (by simp) _).trans (((f₃ a b c').other (by simp) _).trans ((f₂ a b).other (by simp) _))
    have c₂' (κ) : fill₄ a b c' f ⟨.screen, κ⟩ = fill₂ a b ⟨.screen, κ⟩ := ((f₄ a b c' f).other (by simp) _).trans ((f₃ a b c').other (by simp) _)
    have old {u} {i : Fin 16} (du : Done Cs B u) (q : Masks u i) (w : Fin 16 → R.P) : update m'.1 v.list (fun i : Fin 16 => if Masks v i then w i else m'.1 v.list i) u.list i = m'.1 u.list i := by
      by_cases n : u.list = v.list
      · rw [n, update_self, if_neg fun q' => disjoint_left.1 new (mem_masked q') (n ▸ gd.kits u du (mem_masked q))]
      · rw [update_of_ne n]
    refine ⟨fun κ n => ?_, fun u i J' du q hJ' => ?_, fun κ n => ?_, fun u i J' du q hJ' => ?_, fun κ n => ?_,
      spent_after (s := .share) (nm := Prod.snd) al nofun e₄ (f₄ a b c' f) fun _ => rfl⟩
    · rw [c₁] at n
      by_cases q : ∃ i : Fin 16, Masks v i ∧ κ = kitAt v i
      · obtain ⟨i, q, rfl⟩ := q; exact mem_union_right _ (mem_masked q)
      · refine mem_union_left _ ?_
        by_cases q' : ∃ i : Fin 16, Opens v i ∧ κ = kitAt v i
        · obtain ⟨i, o, rfl⟩ := q'
          have o' := (opens_iff sd).1 o
          exact gd.kits _ (prev (.inl o'.2)) (mem_masked o')
        · exact e.cover₁ κ (by rwa [(f₁ a).2 _ fun i c e => c.elim (fun c => q ⟨i, c, by simpa using e⟩) fun c => q' ⟨i, c, by simpa using e⟩] at n)
    · rw [c₁]
      rcases dn.1 du with du | ⟨rfl, -⟩
      · obtain ⟨w, h₁, h₂⟩ := e.cover₂ u i J' du q hJ'
        exact ⟨w, (f₁ a).keep h₁, (old du q _).trans h₂⟩
      · obtain rfl : J = J' := Option.some.inj (hJ.symm.trans hJ')
        refine ⟨_, (f₁ a).1 i (.inl q), ?_⟩
        simp only [closeWith, update_self, if_pos q, y₁ q, whole_eq ok sd fit J (lt_positions sd (.inl q))]; rfl
    · rw [c₂'] at n
      by_cases q : ∃ i : Fin 16, (Opens v i ∨ Answers v i) ∧ κ = kitAt v i
      · obtain ⟨i, q | q, rfl⟩ := q
        exacts [⟨v, i, now, q, rfl⟩, ⟨before v, i, dn.2 (.inl (prev (.inr q.2))), q, rfl⟩]
      · rw [(f₂ a b).2 _ fun i c e => q ⟨i, c, by simpa using e⟩, (f₁ a).other (by simp)] at n
        obtain ⟨u, i, du, o⟩ := e.screen₁ κ n
        exact ⟨u, i, dn.2 (.inl du), o⟩
    · rw [c₂']
      rcases dn.1 du with du | ⟨rfl, -⟩
      · obtain ⟨w, h₁, h₂⟩ := e.screen₂ u i J' du q hJ'
        have q' := (opens_iff (du.sound gd)).1 q
        refine ⟨w, (f₂ a b).keep (((f₁ a).other (by simp) _).trans h₁), ?_⟩
        have o : update m'.1 v.list (fun i : Fin 16 => if Masks v i then _ else m'.1 v.list i) u.list i = m'.1 u.list i :=
          old (u := before u) (du.before gd (before_steps (.inl q'.2))) q' fun i => withNumber (((fun i : Fin 16 => base J v i) + AddMonoidHom.id _ a) i) (J.number v i)
        simp only [closeWith, o, ← h₂]
        by_cases n : u.list = v.list
        · rw [n, update_self, if_neg fun o' => not_done al (uniq_opens ga (dn.2 (.inl du)) now q o' (by rw [n]) ▸ du)]
        · rw [update_of_ne n]
      · obtain rfl : J = J' := Option.some.inj (hJ.symm.trans hJ')
        refine ⟨_, (f₂ a b).1 i (.inl q), ?_⟩
        simp only [closeWith, update_self, if_pos q, if_neg (nm₁ q), s₁ q, Pi.add_apply, c₂, L₂, AddMonoidHom.mk'_apply, Prod.mk_add_mk, sub_eq_add_neg]; rfl
    · rw [(f₄ a b c' f).other (by simp)] at n
      exact spent_after (s := .factor) (nm := id) al nofun e₃ (f₃ a b c') (fun _ => rfl) κ n
theorem guards_le (ok : Fine R C Cs C') {D} (fr : Sum.Always C Cs k D {}) : run g C Cs (code₃ g C Cs) D ≤ run g C Cs (code₄ g C Cs keyCells) D := by
  refine run_le_of_pin g isGuard (fun _ => False) fun h => boards_le g (fun B _ m' T _ => Kept Cs h B m' T) ?_ ?_ ?_ ?_
    ⟨fun _ n => (n rfl).elim, fun _ _ _ n => (n.2.ne_empty rfl).elim, fun _ n => (n rfl).elim, fun _ _ _ n => (n.2.ne_empty rfl).elim, fun _ n => (n rfl).elim,
      fun _ n => (n rfl).elim⟩ fr
  · intro B a x J Ω done _ _ T T' _ gd al e
    simp only [Code.via, code₃, code₄, via_map, one_out isGuard h (k := .rows) id, one_out (fun _ => False) h (k := .rows) id, map_pure, lawOf, lawWith_pure]
    have jb {u J'} (du : Done Cs B u) (q : update B.jobs x ((B.jobs x).or (some J)) u.list.coin.1 = some J') : B.jobs u.list.coin.1 = some J' := by
      obtain ⟨l, hl⟩ := du.2
      obtain ⟨J₀, q₀⟩ := Option.ne_none_iff_exists'.1 (gd.who u l hl).2.2.2
      by_cases n : u.list.coin.1 = x
      · rw [n, update_self, ← n, q₀] at q; rw [q₀]; exact q
      · rwa [update_of_ne n] at q
    exact .pure ⟨rfl, e.cover₁, fun u i J' du q hq => e.cover₂ u i J' du q (jb du hq), e.screen₁, fun u i J' du q hq => e.screen₂ u i J' du q (jb du hq),
      e.factor, e.share⟩
  · intro B j v y m m' T T' r gd al e
    have dn {u} : Done Cs (B.after (.step j v y none) r) u ↔ Done Cs B u := (done_step al).trans (or_iff_left fun q => q.2 rfl)
    exact ⟨e.cover₁, fun u i J du => e.cover₂ u i J (dn.1 du), fun κ n => let ⟨u, i, du, o⟩ := e.screen₁ κ n; ⟨u, i, dn.2 du, o⟩,
      fun u i J du => e.screen₂ u i J (dn.1 du), fun κ n => (e.factor κ n).after al, fun z n => (e.share z n).after al⟩
  · exact fun B j v y d J m m' T T' z gd al hJ e => guards_close g ok h gd al hJ e
  · intro B j v i J m m' T T' gd al hJ e
    simp only [Code.via, code₃, code₄, via_late g isGuard h id id, via_late g (fun _ => False) h id id]
    exact of_maps _ fun _ => ⟨rfl, e⟩

end LargeFew.Wire.Fresh
