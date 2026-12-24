import Proof.ManyKeys.Plans
/-! No forgery exists: an accepting verification without a bad query leads back to an issued signature. -/
open Sylvanite Classical Function
noncomputable section
namespace Upgrade.ManyKeys.Key.Cells
open Scheme
variable {V : Type} {K : Key V} [Nonempty K.Draw] {ω : K.Cells} {s : K.Past}

abbrev Good (ω : K.Cells) (s : K.Past) {α} (c : Comp K.In K.toScheme.Out α) (a : α) : Prop :=
  Runs (fun i => ω.ansI s (.query i)) (fun i => ¬ ω.BadAt s i) c a

theorem eval_desc (v : K.Pos → V) (pl : K.P) (h : Good ω s (eval v pl) (ω.val (pos pl))) (f : Fits pl)
    (p : ω.Pub (pos pl)) : (∀ p, Reads p pl → ω.Pub p ∧ v p = ω.val p) ∧ ∀ t, Calls t pl → K.Own t := by
  induction pl with
  | given q => exact ⟨by rintro _ rfl; exact ⟨p, h.of_pure.symm⟩, fun _ => False.elim⟩
  | hash t k ih =>
    obtain ⟨x, hx, h⟩ := h.of_bind
    obtain ⟨nb, e⟩ := h.of_ask
    have o : ω.Honest t x := by_contra fun n => nb (.inr ⟨n, p, (e.trans (ite_eq_right n)).symm⟩)
    have ih := fun i => ih i (by rw [(f i).1, ← congrFun o.2 i]; exact hx.of_each i) (f i).2
      (by rw [(f i).1]; exact by_contra fun n => nb (.inl ⟨o, i, n⟩))
    exact ⟨fun q ⟨i, r⟩ => (ih i).1 q r, fun t' r => r.elim (· ▸ o.1) fun ⟨i, r⟩ => (ih i).2 t' r⟩

variable [Inhabited V]
theorem root_desc {pl : K.P} {ord pad x} (h : Good ω s (root pl ord pad x).run (some (ω.val (pos pl)))) (f : Fits pl)
    (p : ω.Pub (pos pl)) (r : ∀ q ∈ ord, Reads q pl) :
    x = ord.map ω.val ++ pad ∧ (∀ q ∈ ord, ω.Pub q) ∧ ∀ t, Calls t pl → K.Own t := by
  simp only [root] at h
  split_ifs at h with e
  · obtain ⟨a, b⟩ := eval_desc _ pl h.olift f p
    exact ⟨e.trans (congrArg (· ++ pad) (List.map_congr_left fun q hq => (a q (r q hq)).2)), fun q hq => (a q (r q hq)).1, b⟩
  · exact h.ofail.elim

omit [Inhabited V] [Nonempty K.Draw] in
theorem found_spec {k w} (h : ω.found k = some w) :
    (Grinds k → K.accept k w.2 ∧ ∃ c, w.1 = some c) ∧ (¬ Grinds k → w.1 = none ∧ ω.msg k = .inl w.2) := by
  simp only [found, gr, grind] at h
  split_ifs at h with g
  · obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨fun _ => ⟨(of_decide_eq_true (List.find?_some a :)).2, c, rfl⟩, fun n => (n g).elim⟩
  · obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨fun n => (g n).elim, fun _ => ⟨rfl, Sum.getLeft?_eq_some_iff.1 a⟩⟩

theorem layer_desc {k x l} (h : Good ω s (layer k x l).run (some (ω.val (K.top k)))) (p : ω.Pub (K.top k)) :
    x = ω.msg k ∧ K.Live k ∧ (ω.found k).map (ω.lay k) = some l := by
  obtain ⟨y, hy, h⟩ := Runs.obind h
  obtain ⟨a, b, c, d⟩ := plan_spec (K := K) k y
  rw [← a] at h p
  obtain ⟨e, pub, own⟩ := root_desc h b p c
  have lk := fun c => pub_link (pub (K.link k c (K.digit k y c)) (List.mem_append_left _ (List.mem_ofFn.2 ⟨c, rfl⟩)))
  obtain ⟨w, hw, -⟩ := lk ⟨0, K.chains k⟩
  have same : (Grinds k → K.accept k y) → y = w.2 := fun acc => by_contra fun n => by
    obtain ⟨c, lt⟩ := K.lower k y w.2 (fun g => ⟨acc g, ((found_spec hw).1 g).1⟩) n
    obtain ⟨w', hw', le⟩ := lk c
    cases hw.symm.trans hw'; exact lt.not_ge le
  obtain ⟨c', vs⟩ := l
  suffices x = ω.msg k ∧ y = w.2 ∧ c' = w.1 by
    obtain ⟨u, rfl, rfl⟩ := this
    exact ⟨u, d own, by rw [hw]; exact congrArg some (Prod.ext rfl (by simpa [lay] using e.symm))⟩
  cases c' with
  | none =>
    simp only [digits] at hy
    split_ifs at hy with g
    · exact hy.ofail.elim
    · have := same fun n => (g n).elim
      have f := (found_spec hw).2 g
      exact ⟨by rw [f.2, ← this]; exact Sum.getLeft?_eq_some_iff.1 (Runs.of_pure hy).symm, this, f.1.symm⟩
  | some c' =>
    simp only [digits] at hy
    split_ifs at hy with g
    swap; · exact hy.ofail.elim
    obtain ⟨z, hz, hy⟩ := Runs.obind hy
    obtain ⟨nb, ez⟩ := hz.olift.of_ask
    split_ifs at hy with acc
    swap; · exact hy.ofail.elim
    obtain rfl := hy.opure
    have := same fun _ => acc
    obtain ⟨-, c₀, e₀⟩ := (found_spec hw).1 g.1
    have k' : (x, c') = (ω.msg k, c₀) := by_contra fun n =>
      nb ⟨c₀, y, hw.trans (congrArg some (Prod.ext e₀ this.symm)), n, ez.symm⟩
    cases k'; exact ⟨rfl, this, e₀.symm⟩

theorem layers_desc {p ks x ls r} (st : K.Stacks p ks r) (n : K.Node r)
    (h : Good ω s (layers ks x ls).run (some (ω.val r))) : x = ω.val p ∧ K.Node p ∧ (∀ k ∈ ks, K.Live (.inl k)) ∧
      (ks.mapM fun k => (ω.found (.inl k)).map (ω.lay (.inl k))) = some ls := by
  induction ks generalizing p x ls with
  | nil =>
    cases ls with
    | nil => cases st; exact ⟨h.opure.symm, n, by simp, rfl⟩
    | cons => exact h.ofail.elim
  | cons k ks ih =>
    cases ls with
    | nil => exact h.ofail.elim
    | cons l ls =>
      obtain ⟨y, hy, h⟩ := Runs.obind h
      obtain ⟨rfl, a, b, c⟩ := ih st.2 h
      obtain ⟨d, e, f⟩ := layer_desc hy (pub_node a)
      obtain rfl := st.1
      exact ⟨Sum.inl.inj d, K.nodes.2.2 k, List.forall_mem_cons.2 ⟨e, b⟩, by simp [List.mapM_cons, c, f]⟩

theorem verify_desc {m σ} (h : Good ω s (verify ω.roots m σ) true) :
    (∃ j, slotL s m = some j ∧ ω.sigL (ω.rl m) (ω.tl j) = some σ) ∨
      ∃ p, SlotF s p m ∧ ω.sigF p (ω.rf p m) (ω.tf p) = some σ := by
  cases σ with
  | stateless r opened ls =>
    left
    obtain ⟨d, hd, h⟩ := Runs.of_bind h
    obtain ⟨x, hx, h⟩ := Runs.of_bind h
    obtain rfl : x = some (ω.val K.rootL) := of_decide_eq_true h.of_pure.symm
    obtain ⟨nb, e⟩ := hd.of_ask
    split_ifs at hx with al
    swap; · exact hx.ofail.elim
    obtain ⟨y, hy, hx⟩ := Runs.obind hx
    obtain ⟨rfl, a, b, c⟩ := layers_desc (K.stacked d al) K.nodes.1 hx
    obtain ⟨rfl, pub, own⟩ := root_desc hy (K.fits d al) (pub_node a) fun q hq => (K.reads d q al).1.1 hq
    have cov : Covered ω.draw d := ⟨⟨al, own, b⟩, fun q hq => pub_inner (pub q hq) ((K.reads d q al).2 hq)⟩
    simp only [ansI] at e
    split_ifs at e with k
    · obtain ⟨m', e', rfl, h⟩ := k.choose_spec
      cases (K.bind ..).injective e'
      refine ⟨_, h, ?_⟩
      rw [← e]; simp only [found, msg] at c; simp only [sigL, c, Option.map_some]
    · rw [look_hashL] at e
      refine (nb ⟨m, rfl, ?_⟩).elim
      by_cases hr : r = ω.rl m
      · refine .inl ⟨?_, hr⟩
        cases h : slotL s m with
        | none => rfl
        | some j => exact (k ⟨j, m, rfl, hr, h⟩).elim
      · exact .inr ⟨hr, e ▸ cov⟩
  | stateful p r l =>
    right
    obtain ⟨d, hd, h⟩ := Runs.of_bind h
    obtain ⟨x, hx, h⟩ := Runs.of_bind h
    obtain rfl : x = some (ω.val K.rootF) := of_decide_eq_true h.of_pure.symm
    obtain ⟨nb, e⟩ := hd.of_ask
    rw [← K.topF p] at hx
    obtain ⟨a, -, c⟩ := layer_desc hx (by rw [K.topF]; exact pub_node K.nodes.2.1)
    obtain rfl := Sum.inr.inj a
    have hr : r = ω.rf p m := by_contra fun n => nb ⟨m, rfl, .inr ⟨n, (e.trans (ite_eq_right fun ⟨m', e', k⟩ => by
      cases (K.bind ..).injective e'; exact n k)).symm⟩⟩
    refine ⟨p, by_contra fun n => nb ⟨m, rfl, .inl ⟨n, hr⟩⟩, ?_⟩
    simp only [found, msg] at c; simp only [sigF, c, Option.map_some, hr]

/-- Each request that was answered has the signature that the cells fix. -/
def Kept (ω : K.Cells) (s : K.Past) : Prop := Ok ω.Bad₂ s → ¬ Demanded s →
  (∀ m j, slotL s m = some j → ⟨.signL m, (ω.sigL (ω.rl m) (ω.tl j), false)⟩ ∈ s) ∧
    ∀ p m, SlotF s p m → ⟨.signF p m, ω.sigF p (ω.rf p m) (ω.tf p)⟩ ∈ s
omit [Inhabited V] in
theorem Kept.cons (h : Kept ω s) (c) : Kept ω (⟨c, ω.ansT s c⟩ :: s) := fun ok d => by
  have h := h ok.1 fun k => d (dem_cons.2 (.inr k))
  rw [ansT_eq ok d]
  refine ⟨fun m j e => ?_, fun p m e => ?_⟩
  · cases k : slotL s m with
    | some j' => rw [slotL_mono k] at e; cases e; exact List.mem_cons_of_mem _ (h.1 m _ k)
    | none =>
      simp only [slotL, k, Option.none_or] at e
      split_ifs at e with h'
      obtain ⟨rfl, h'⟩ := h'
      cases e
      simp [ansI, h', k]
  · rcases e with e | ⟨rfl, e⟩
    · exact List.mem_cons_of_mem _ (h.2 p m e)
    · simp [ansI, e]

theorem issued {m σ} (k : Kept ω s) (ok : Ok ω.Bad₂ s) (d : ¬ Demanded s) (h : Good ω s (verify ω.roots m σ) true) :
    Issued s m σ := by
  rcases verify_desc h with ⟨j, a, b⟩ | ⟨p, a, b⟩
  exacts [.inl ⟨_, b ▸ (k ok d).1 m j a⟩, .inr ⟨p, b ▸ (k ok d).2 p m a⟩]
end Upgrade.ManyKeys.Key.Cells
