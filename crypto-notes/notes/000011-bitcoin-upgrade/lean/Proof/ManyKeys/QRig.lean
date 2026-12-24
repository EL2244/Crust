import Proof.ManyKeys.QSteps
/-! Step 3 for quantum queries. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys.Key.Cells
open Scheme
variable {V : Type} {K : Key V} [Nonempty K.Draw] {x y : K.Cells × K.Alt} {s : K.Past} {c : K.Call}

theorem ok_of_noQ {ω : K.Cells} (n : NoQ s) : Ok ω.Bad₂ s := by
  induction s with
  | nil => trivial
  | cons e s ih => exact ⟨ih fun i k => n i (queried_cons.2 (.inr k)), fun ⟨_, i, h, _⟩ => n i (queried_cons.2 (.inl h))⟩

section
variable {ω ω' : K.Cells} {g g' : ∀ i : K.In, K.toScheme.Out i}
omit [Nonempty K.Draw] in
theorem look_paint (i) : (ω.paint g).look i = g i := by
  cases i with
  | hashL r b =>
    by_cases e : ∃ m, b = K.bind .hashL ω.roots m
    · obtain ⟨m, rfl⟩ := e; exact look_hashL (ω := ω.paint g) r m
    · exact (dite_eq_right e).trans (ite_eq_right e)
  | _ => rfl
omit [Nonempty K.Draw] in
theorem paint_paint (h : ∀ i, g' i = ω.look i) : (ω.paint g).paint g' = ω := by
  obtain rfl : g' = ω.look := funext h
  refine Cells.ext rfl (funext fun i => ?_) rfl rfl rfl (funext₂ fun m r => look_hashL (ω := ω) r m) rfl rfl rfl rfl rfl
  cases i with
  | hashL r b =>
    by_cases e : ∃ m, b = K.bind .hashL ω.roots m
    · exact (ite_eq_left e).trans (ite_eq_left e)
    · exact (ite_eq_right e).trans (dite_eq_right e)
  | _ => rfl
omit [Nonempty K.Draw] in
theorem found_paint (h : ∀ i, ω.Own' i → g i = ω.look i) : ω.found = (ω.paint g).found := by
  funext k
  have u : ∀ c, ω.Searched k c → (ω.paint g).bg (.ctr k (ω.msg k) c) = ω.bg (.ctr k (ω.msg k) c) :=
    fun c e => h _ ⟨k, c, rfl, e⟩
  by_cases f : ∃ c₀ y, ω.found k = some (some c₀, y)
  · obtain ⟨c₀, y, f⟩ := f
    have u : ∀ c ≤ c₀, _ := fun c l => u c fun _ _ e => by cases f.symm.trans e; exact l
    obtain ⟨a, b, e, n⟩ := grind_iff.1 f
    refine f.trans (grind_iff.2 ⟨a, ?_, (u _ le_rfl).trans e, fun n' l' => ?_⟩).symm
    · exact (congrArg (K.accept k) (u _ le_rfl)).mpr b
    · exact fun z => n n' l' ((congrArg (K.accept k) (u _ l'.le)).mp z)
  · exact grind_congr fun c => (u c fun _ _ e => (f ⟨_, _, e⟩).elim).symm
theorem sees_paint (n : NoQ s) (h : ∀ i, ω.Own' i → g i = ω.look i) : Sees s ω (ω.paint g) :=
  ⟨rfl, rfl, found_paint h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun i k => (n i k).elim,
    fun k c e => (h _ ⟨k, c, rfl, e⟩).symm⟩
theorem Sees.own (h : Sees s ω ω') : ω.Own' = ω'.Own' := by unfold Own'; rw [h.msg, h.searched]
theorem Sees.target (h : Sees s ω ω') : ω.Target = ω'.Target := by
  funext i
  cases i with
  | hash t a =>
    refine Set.ext fun y => ?_
    simp only [Target, Set.mem_ofPred_eq, ← h.pub]
    exact and_congr_right fun p => by rw [h.val _ p]
  | _ => simp only [Target, h.found, h.roots, h.draw, h.tf]
end

def mixed (x : K.Cells × K.Alt) (i : K.In) : K.toScheme.Out i :=
  if h : ¬ x.1.Own' i ∧ x.1.look i ∉ x.1.Target i then x.2 i ⟨(x.1.Target i)ᶜ, _, h.2⟩ else x.1.look i
omit [Nonempty K.Draw] in
theorem noQ_nil : NoQ (K := K) [] := fun _ ⟨_, h, _⟩ => by cases h
theorem sees_mix (n : NoQ s) : Sees s x.1 (mix x).1 := 
  sees_paint (g := mixed x) n fun _ o => dite_eq_right fun k => k.1 o
theorem look_mix (i) : (mix x).1.look i =
    if h : ¬ x.1.Own' i ∧ x.1.look i ∉ x.1.Target i then (x.2 i ⟨(x.1.Target i)ᶜ, _, h.2⟩).1 else x.1.look i :=
  look_paint (g := mixed x) i
theorem look_mix_mem (i) : (mix x).1.look i ∈ x.1.Target i ↔ x.1.look i ∈ x.1.Target i := by
  rw [look_mix]; split_ifs with h
  exacts [iff_of_false (x.2 i ⟨(x.1.Target i)ᶜ, _, h.2⟩).2 h.2, Iff.rfl]

theorem mix_inv : Involutive (mix (K := K)) := fun x => by
  have o := (sees_mix (x := x) noQ_nil).own
  have t := (sees_mix (x := x) noQ_nil).target
  have c : ∀ i, (¬ (mix x).1.Own' i ∧ (mix x).1.look i ∉ (mix x).1.Target i) ↔ ¬ x.1.Own' i ∧ x.1.look i ∉ x.1.Target i :=
    fun i => by rw [← o, ← t, look_mix_mem]
  have S : ∀ i h h', (⟨((mix x).1.Target i)ᶜ, h⟩ : {S : Set (K.toScheme.Out i) // S.Nonempty}) = ⟨(x.1.Target i)ᶜ, h'⟩ :=
    fun i _ _ => Subtype.ext (congrArg (fun T => (T i)ᶜ) t.symm)
  refine Prod.ext (paint_paint (ω := x.1) (g := mixed x) (g' := mixed (mix x)) fun i => ?_) (funext fun i => ?_)
  · by_cases h : ¬ x.1.Own' i ∧ x.1.look i ∉ x.1.Target i
    · have e : (mix x).2 i = _ := dite_eq_left h
      refine (dite_eq_left ((c i).2 h)).trans ((congrArg (fun T => ((mix x).2 i T).1) (S i _ ⟨_, h.2⟩)).trans ?_)
      rw [e, update_self]
    · rw [mixed, dite_eq_right (mt (c i).1 h), look_mix, dite_eq_right h]
  · by_cases h : ¬ x.1.Own' i ∧ x.1.look i ∉ x.1.Target i
    · refine (dite_eq_left ((c i).2 h)).trans (funext fun T => ?_)
      have e : (mix x).2 i = _ := dite_eq_left h
      by_cases k : T = ⟨(x.1.Target i)ᶜ, _, h.2⟩
      · have k' := k.trans (S i ⟨_, ((c i).2 h).2⟩ _).symm
        apply Subtype.ext
        conv_lhs => rw [k', update_self]
        rw [k]; exact (look_mix i).trans (dite_eq_left h)
      · exact (update_of_ne (fun z => k (z.trans (S i _ _))) ..).trans (by rw [e, update_of_ne k])
    · exact (dite_eq_right (mt (c i).1 h)).trans (dite_eq_right h)

theorem badAt_mix : (mix x).1.BadAt s = x.1.BadAt s := by
  have h := sees_mix (x := x) noQ_nil
  funext i
  have m := look_mix_mem (x := x) i
  cases i with
  | hash t a =>
    simp only [BadAt, ← h.pub]
    exact propext (or_congr Iff.rfl (and_congr_right fun _ => m))
  | ctr k a c =>
    simp only [BadAt, ← h.found, ← h.msg]
    refine propext (exists₂_congr fun c₀ y => and_congr_right fun f => and_congr_right fun _ => ?_)
    have : ∀ z, z ∈ x.1.Target (.ctr k a c) ↔ z = y := fun z =>
      ⟨fun ⟨_, e⟩ => by cases f.symm.trans e; rfl, fun e => ⟨c₀, e ▸ f⟩⟩
    rw [this, this] at m; exact m
  | hashL r b =>
    simp only [BadAt, ← h.draw]
    refine propext (exists_congr fun n => and_congr_right ?_)
    rintro rfl
    refine or_congr Iff.rfl (and_congr_right fun _ => ?_)
    rw [look_hashL (ω := (mix x).1)] at m
    erw [look_hashL (ω := x.1)] at m
    exact ⟨fun k => (m.1 ⟨⟨n, rfl⟩, k⟩).2, fun k => (m.2 ⟨⟨n, rfl⟩, k⟩).2⟩
  | hashF r p b =>
    simp only [BadAt]
    refine propext (exists_congr fun n => and_congr_right fun e => or_congr Iff.rfl (and_congr_right fun _ => ?_))
    exact ⟨fun k => (m.1 ⟨⟨n, e⟩, k⟩).2, fun k => (m.2 ⟨⟨n, e⟩, k⟩).2⟩
  | _ => rfl
theorem bad_mix : (mix x).1.Bad₂ s = x.1.Bad₂ s := by unfold Bad₂; rw [badAt_mix]
theorem ansD_eq {ω : K.Cells} {a} (n : NoQ s) (d : ¬ Demanded (⟨c, a⟩ :: s)) (h : ¬ ω.Bad₂ s c) : ω.ansD s c = ω.ansI s c := by
  rw [← ansT_eq (a := a) ⟨ok_of_noQ n, h⟩ d]
  refine (diff₂ fun ⟨k, i, e, g⟩ => h ⟨k, i, e, ?_⟩).symm
  obtain ⟨_, _, _, _, b⟩ := base_eff ω (⟨c, a⟩ :: s)
  rw [show swap s c (eff s ω) = _ from b] at g
  cases i with
  | hashL => exact g.imp fun _ g => ⟨g.1, .inl g.2⟩
  | hashF => exact g.imp fun _ g => ⟨g.1, .inl g.2⟩
  | hash => exact g.elim
  | ctr => exact g.elim
  | _ => exact g
theorem ansI_congr {ω ω' : K.Cells} {a} (n : NoQ (⟨c, a⟩ :: s)) (d : ¬ Demanded (⟨c, a⟩ :: s))
    (h : Sees (⟨c, a⟩ :: s) ω ω') : ω.ansI s c = ω'.ansI s c := by
  rw [← ansT_eq (ok_of_noQ n) d, ← ansT_eq (ok_of_noQ n) d]
  exact RelB.same ⟨fun k => (d k).elim, h⟩ (ok_of_noQ n) (ok_of_noQ n)
theorem rig_eq {i} (h : x.1.Own' i ∨ x.1.look i ∉ x.1.Target i) : rig x i = (mix x).1.look i := by
  rw [look_mix, rig]
  by_cases o : x.1.Own' i
  · rw [ite_eq_left o, dite_eq_right fun k => k.1 o]
    obtain ⟨k, c, rfl, -⟩ := o; rfl
  · have h := h.resolve_left o
    rw [ite_eq_right o, dite_eq_left (And.intro o h), dite_eq_left (show (x.1.Target i)ᶜ.Nonempty from ⟨_, h⟩)]
omit [Nonempty K.Draw] in
theorem noQ_cons {a} (n : NoQ s) (h : ∀ i, c ≠ .query i) : NoQ (⟨c, a⟩ :: s) :=
  fun i k => (queried_cons.1 k).elim (h i) (n i)

theorem ans₃_eq {a} (n : NoQ s) (d : ¬ Demanded (⟨c, a⟩ :: s)) (h : ¬ x.1.Bad₂ s c) : ans₃ x s c = (mix x).1.ansI s c := by
  have d' : ¬ Demanded s := fun k => d (dem_cons.2 (.inr k))
  rw [ans₃, ite_eq_right d']
  cases c with
  | query i =>
    have nb : ¬ x.1.BadAt s i := fun b => h ⟨d', i, rfl, b⟩
    cases i with
    | hash t v =>
      change (if _ then _ else _) = if x.1.Honest t v then _ else _
      by_cases o : x.1.Honest t v
      · rw [ite_eq_left o, ite_eq_left ⟨o, fun i => by_contra fun k => nb (.inl ⟨o, i, k⟩)⟩]; rfl
      · rw [ite_eq_right o, ite_eq_right fun k => o k.1]; exact rig_eq (.inr fun k => nb (.inr ⟨o, k⟩))
    | ctr k v c =>
      refine rig_eq (or_iff_not_imp_right.2 fun m => ?_)
      obtain ⟨c₀, f⟩ := not_not.1 m
      have e : (v, c) = (x.1.msg k, c₀) := by_contra fun e => nb ⟨c₀, _, f, e, rfl⟩
      cases e
      exact ⟨k, c, rfl, fun _ _ e => by cases f.symm.trans e; rfl⟩
    | hashL r b =>
      by_cases k : ∃ j m, b = K.bind .hashL x.1.roots m ∧ r = x.1.rl m ∧ slotL s m = some j
      · exact (dite_eq_left k).trans (Eq.symm (a := (mix x).1.ansI s (.query (.hashL r b))) (dite_eq_left k))
      refine (dite_eq_right k).trans (.trans (rig_eq (.inr ?_)) (Eq.symm (a := (mix x).1.ansI s (.query (.hashL r b))) (dite_eq_right k)))
      rintro ⟨⟨m, rfl⟩, cov⟩
      rw [look_hashL] at cov
      refine nb ⟨m, rfl, ?_⟩
      by_cases e : r = x.1.rl m
      · refine .inl ⟨?_, e⟩
        cases h : slotL s m with
        | none => rfl
        | some j => exact (k ⟨j, m, rfl, e, h⟩).elim
      · exact .inr ⟨e, cov⟩
    | hashF r p b =>
      change (if _ then _ else _) = if ∃ m, b = K.bind .hashF x.1.roots m ∧ r = x.1.rf p m then _ else _
      by_cases k : ∃ m, b = K.bind .hashF x.1.roots m ∧ r = x.1.rf p m
      · rw [ite_eq_left k, ite_eq_left (k.imp fun m k => ⟨k.1, k.2, by_contra fun z => nb ⟨m, k.1, .inl ⟨z, k.2⟩⟩⟩)]; rfl
      · rw [ite_eq_right k, ite_eq_right fun ⟨m, z⟩ => k ⟨m, z.1, z.2.1⟩]
        exact rig_eq (.inr fun ⟨⟨m, e⟩, z⟩ => nb ⟨m, e, .inr ⟨fun w => k ⟨m, e, w⟩, z⟩⟩)
    | _ => exact rig_eq (.inr id)
  | _ =>
    have n' := noQ_cons (a := a) n fun _ e => by cases e
    exact ansI_congr n' d (sees_mix n')
theorem diff₃ (n : NoQ s) (h : ¬ x.1.Bad₂ s c) : (mix x).1.ansD s c = ans₃ x s c := by
  by_cases d : Demanded s
  · exact (ite_eq_left d).symm
  by_cases e : c = .demand
  · subst e
    obtain ⟨_, _, _, _, b⟩ := base_eff (mix x).1 s
    simp only [ansD, ans₂, ans₃, ite_eq_right d, swap, b]; rfl
  have d' : ¬ Demanded (⟨c, ans₃ x s c⟩ :: s) := fun k => (dem_cons.1 k).elim e d
  rw [ans₃_eq n d' h, ansD_eq n d' (by rw [bad_mix]; exact h)]

theorem rel₃_eqv (s : K.Past) : Equivalence (Rel₃ (K := K) s) :=
  ⟨fun _ => ⟨fun _ => rfl, rfl, .refl⟩, fun h => ⟨fun d => (h.1 d).symm, h.2.1.symm, h.2.2.symm⟩,
    fun h g => ⟨fun d => (h.1 d).trans (g.1 d), h.2.1.trans g.2.1, h.2.2.trans g.2.2⟩⟩
theorem Rel₃.anti {e} (h : Rel₃ (e :: s) x y) : Rel₃ s x y := ⟨fun d => h.1 (dem_cons.2 (.inr d)), h.2.1, h.2.2.anti⟩
theorem Rel₃.rig (h : Rel₃ s x y) (i) : rig x i = rig y i := by
  rw [Cells.rig, Cells.rig, ← h.2.2.own]
  by_cases o : x.1.Own' i
  · rw [ite_eq_left o, ite_eq_left o]
    obtain ⟨k, c, rfl, e⟩ := o; exact h.2.2.ctr k c e
  · rw [ite_eq_right o, ite_eq_right o, ← h.2.1]
    refine congrArg (fun T => (x.2 i T).1) (Subtype.ext ?_)
    have t := congrFun h.2.2.target i
    by_cases k : (x.1.Target i)ᶜ.Nonempty
    · rw [dite_eq_left k, dite_eq_left (t ▸ k)]; exact congrArg (·ᶜ) t
    · rw [dite_eq_right k, dite_eq_right (t ▸ k)]
theorem Rel₃.query (h : Rel₃ s x y) (i) : ans₃ x s (.query i) = ans₃ y s (.query i) := by
  by_cases d : Demanded s
  · rw [h.1 d]
  rw [ans₃, ans₃, ite_eq_right d, ite_eq_right d]
  have r := h.rig i
  replace h := h.2.2
  cases i with
  | hash t v =>
    have key : ∀ {x y : K.Cells}, Sees s x y → (x.Honest t v ∧ ∀ i, x.Pub (K.ins t i)) → y.Honest t v ∧ ∀ i, y.Pub (K.ins t i) :=
      fun h k => ⟨⟨k.1.1, k.1.2.trans (funext fun i => h.val _ (k.2 i))⟩, h.pub ▸ k.2⟩
    simp only [rigged]
    by_cases k : x.1.Honest t v ∧ ∀ i, x.1.Pub (K.ins t i)
    · rw [ite_eq_left k, ite_eq_left (key h k)]; exact h.val _ (.hash k.1.1 k.2)
    · rw [ite_eq_right k, ite_eq_right fun k' => k (key h.symm k'), r]
  | hashL z b =>
    have : (fun j => ∃ m, b = K.bind .hashL x.1.roots m ∧ z = x.1.rl m ∧ slotL s m = some j) =
        fun j => ∃ m, b = K.bind .hashL y.1.roots m ∧ z = y.1.rl m ∧ slotL s m = some j := by
      rw [h.roots]; funext j
      exact propext (exists_congr fun m => and_congr_right fun _ => and_congr_left fun e => by rw [h.rl m (by simp [e])])
    simp only [rigged]
    by_cases k : ∃ j m, b = K.bind .hashL x.1.roots m ∧ z = x.1.rl m ∧ slotL s m = some j
    · rw [dite_eq_left k, dite_eq_left (this ▸ k :), h.tl]; congr 3
    · rw [dite_eq_right k, dite_eq_right (this ▸ k :), r]
  | hashF z p b =>
    have : (∃ m, b = K.bind .hashF x.1.roots m ∧ z = x.1.rf p m ∧ SlotF s p m) ↔
        ∃ m, b = K.bind .hashF y.1.roots m ∧ z = y.1.rf p m ∧ SlotF s p m := by
      rw [h.roots]
      exact exists_congr fun m => and_congr_right fun _ => and_congr_left fun e => by rw [h.rf p m e]
    simp only [rigged, this, h.tf, r]
  | _ => exact r
theorem Rel₃.same {a} (h : Rel₃ (⟨c, a⟩ :: s) x y) : ans₃ x s c = ans₃ y s c := by
  by_cases d : Demanded (⟨c, a⟩ :: s)
  · rw [h.1 d]
  have d' : ¬ Demanded s := fun k => d (dem_cons.2 (.inr k))
  replace h' := h.2.2
  cases c with
  | query i => exact h.anti.query i
  | pub => rw [ans₃, ans₃, ite_eq_right d', ite_eq_right d']; exact h'.roots
  | demand => exact (d (dem_cons.2 (.inl rfl))).elim
  | signL m =>
    simp only [ans₃, ite_eq_right d', rigged, ansI]; split_ifs with k
    swap; · rfl
    obtain ⟨j, e⟩ := slotL_new (m := m) (a := a) k
    rw [← h'.rl m (by simp [e]), ← h'.tl]
    have l := fun k => h'.lay (.inl k)
    simp only [found, msg] at l
    simp only [sigL, l, List.map_congr_left fun p hp => h'.val p (pub_opens _ hp)]
  | signF p m =>
    simp only [ans₃, ite_eq_right d', rigged, ansI]; split_ifs with k
    swap; · rfl
    have l := h'.lay (.inr p)
    simp only [found, msg] at l
    simp only [sigF, l, h'.rf p m (.inr ⟨rfl, k⟩)]
theorem rare₃ [Fintype V] [Inhabited V] (hr : Fintype.card V ≤ Fintype.card K.RF) (hd : Fintype.card V ≤ Fintype.card K.DF)
    (n : NoQ s) (c : K.Call) (g : K.Cells × K.Alt → ℝ≥0∞) (hg : ∀ x y, Rel₃ s x y → g x = g y) :
    Ex (uniform (K.Cells × K.Alt)) (fun x => if x.1.Bad₂ s c then g x else 0) ≤
      weight c * Ex (uniform (K.Cells × K.Alt)) fun x => g x * max (2 / (Fintype.card V : ℝ≥0∞)) (exposure x.1.draw) := by
  rw [ex_prod, ex_prod, ex_comm, ex_comm (uniform K.Cells), ← ex_mul]
  refine ex_le _ fun f => le_trans (ex_le _ fun ω => ?_)
    (rare₂ hr hd s c (fun ω => g (ω, f)) fun x y k => hg _ _ ⟨fun d => by rw [k.1 d], rfl, k.2⟩)
  simp only [ok_of_noQ n, true_and, le_refl]
end Upgrade.ManyKeys.Key.Cells
