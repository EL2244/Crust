import Flurry.Proof.StoreOpen
import Common.MLDSA
import Common.Basic
/-! # Stores: the relation after Reveal -/
noncomputable section
open Common
namespace Flurry.Store
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {g : Oracle G} {A : Mat} {m : Mem G} {K K' K₂' : Mid G} {W : Request G → Party G → Cover}
  {Y : Request G → Party G → Pair}
theorem bound_reveal {κ τ} {k : Key G} {pk a msg ct ct' j} :
    (m.afterReveal κ τ k pk a msg ct).Bound ct' j ↔ (ct' = ct ∧ j = k.i) ∨ m.Bound ct' j := by
  refine ⟨fun ⟨r, e, h⟩ => ?_, fun h => h.elim (fun ⟨a, b⟩ => ⟨k.vouch pk, msg, by subst a b; exact List.mem_cons_self⟩)
    fun ⟨r, e, h⟩ => ⟨r, e, List.mem_cons_of_mem _ h⟩⟩
  rcases List.mem_cons.1 h with h | h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨r, e, h⟩
theorem sum_insert_filter {α M : Type} [AddCommMonoid M] (s : Finset α) (p p' : α → Prop) [DecidablePred p] [DecidablePred p']
    (i : α) (hi : i ∈ s) (n : ¬ p i) (e : ∀ j ∈ s, p' j ↔ j = i ∨ p j) (f f' : α → M) (hf : ∀ j ≠ i, f' j = f j) :
    ∑ j ∈ s with p' j, f' j = f' i + ∑ j ∈ s with p j, f j := by
  have : s.filter p' = insert i (s.filter p) := by
    ext j; simp only [mem_filter, mem_insert]
    exact ⟨fun ⟨a, b⟩ => ((e j a).1 b).imp id fun c => ⟨a, c⟩,
      fun h => h.elim (fun c => ⟨c ▸ hi, (e j (c ▸ hi)).2 (.inl c)⟩) fun ⟨a, c⟩ => ⟨a, (e j a).2 (.inr c)⟩⟩
  rw [this, sum_insert (by simp [n])]
  exact congrArg _ (sum_congr rfl fun j hj => hf j fun c => n (c ▸ (mem_filter.1 hj).2))
/-- On a good run no party has answered a request that a party binds now. -/
theorem unanswered (I : m.Inv) (h : Match g A m K K' W Y) {κ τ} {k : Key G} {a : Token G} {ct : Request G}
    (hk : m.keys κ = some k) (kid : ct.kid = k.kid) (hi : k.i ∈ ct.S) (cm : a.cm = ct.L k.i) (sd w) (x : Pair)
    (good : ({ K.write True (k.token k.i) sd (a.cm, w) with x := update K.x τ x } : Mid G).Good) (j) :
    (j, ct) ∉ m.answered := fun y => by
  obtain ⟨sd', hs⟩ := h.seen ct k.grp k.D j (kid ▸ has_key I hk) y k.i hi
  have := good.1 _ (List.mem_cons_of_mem _ hs) _ List.mem_cons_self cm.symm
  rw [kid] at this hs; cases this; exact good.2.2 (.inr ⟨trivial, _, hs⟩)
theorem match_reveal (I : m.Inv) (h : Match g A m K K' W Y) {κ τ} {k : Key G} {pk a msg} {ct : Request G}
    (hk : m.keys κ = some k) (kid : ct.kid = k.kid) (hi : k.i ∈ ct.S) (cm : a.cm = ct.L k.i) (key : a.key = κ)
    (new : ¬ m.Bound ct k.i) (sd w) (x : Pair)
    (good : ({ K.write True (k.token k.i) sd (a.cm, w) with x := update K.x τ x } : Mid G).Good)
    (same : mix { K.write True (k.token k.i) sd (a.cm, w) with x := update K.x τ x } K₂' = K₂')
    (pieces : K₂'.pieces = K'.pieces) (plant : K₂'.plant = K'.plant) (secret : K₂'.secret = K'.secret)
    (count : K₂'.count = K'.count) (debt : K₂'.debt = K'.debt)
    (rest : ∀ c ≠ ct, K₂'.pads c = K'.pads c ∧ K₂'.sum c = K'.sum c ∧ K₂'.z c = K'.z c ∧ K₂'.chal c = K'.chal c)
    (early : ¬ Final ct.S k.i (m.Bound ct) → K₂'.pads ct = update (K'.pads ct) k.i w ∧
      K₂'.sum ct = K'.sum ct + rot₂ (spinAt g ct k.i) x ∧ K₂'.chal ct = K'.chal ct)
    (last : Final ct.S k.i (m.Bound ct) → ∃ p, K'.plant k.kid = some p ∧ K₂'.z ct = modq (scale₂
      (chal g A k.grp k.D ct (update (W ct) k.i w)) (K'.secret p.1) + (rot₂ (spinAt g ct k.i) x + K'.sum ct)).1 ∧
      K₂'.chal ct = some (chal g A k.grp k.D ct (update (W ct) k.i w))) :
    Match g A (m.afterReveal κ τ k pk a msg ct) { K.write True (k.token k.i) sd (a.cm, w) with x := update K.x τ x } K₂'
      (update W ct (update (W ct) k.i w)) (update Y ct (update (Y ct) k.i (rot₂ (spinAt g ct k.i) x))) := by
  have hC : k.i ∈ ct.S \ G.C := mem_sdiff.2 ⟨hi, (I.keys κ k hk).2.1⟩
  have has := has_key I hk
  have unread (d) : (Sum.inl (.commit (k.token k.i) sd), d) ∉ K.log := fun x => good.2.2 (.inr ⟨trivial, d, x⟩)
  have quiet := unanswered I h hk kid hi cm sd w x good
  have undone : ¬ Done m ct := fun d => new (d _ hC)
  have done : Done (m.afterReveal κ τ k pk a msg ct) ct ↔ Final ct.S k.i (m.Bound ct) :=
    ⟨fun d j hj e => (bound_reveal.1 (d j hj)).resolve_left fun x => e x.2,
      fun d j hj => bound_reveal.2 (if e : j = k.i then .inl ⟨rfl, e⟩ else .inr (d j hj e))⟩
  have bound {c} (e : c ≠ ct) : (m.afterReveal κ τ k pk a msg ct).Bound c = m.Bound c :=
    funext fun j => propext (bound_reveal.trans (or_iff_right fun x => e x.1))
  have done' {c} (e : c ≠ ct) : Done (m.afterReveal κ τ k pk a msg ct) c ↔ Done m c := by simp only [Done, bound e]
  refine ⟨same, pieces ▸ h.points, pieces ▸ plant ▸ h.plain, ?_, plant ▸ h.planted,
    fun τ' a' c k' h1 h2 h3 => ?_, fun c grp D j h1 h2 => ?_, fun st sd' v hv => ?_, fun kd j sd' hj => ?_,
    fun c hc => ?_, fun c grp D h1 h2 h3 => ?_, debt ▸ h.quiet, fun c grp D j h1 h2 l hl => ?_,
    fun c grp D p h1 h2 h3 h4 => ?_, fun c e hc => ?_⟩
  · rw [pieces, plant, secret, count]; exact h.lead
  · by_cases e : τ' = τ
    · subst e
      obtain rfl : { a with bound := some ct } = a' := Option.some.inj ((update_self _ _ m.tokens).symm.trans h1)
      cases h2
      obtain rfl : _ = k' := Option.some.inj ((update_self _ _ m.keys).symm.trans (key ▸ h3))
      simp
    · have h4 : m.tokens τ' = some a' := (update_of_ne e _ _).symm.trans h1
      obtain ⟨-, k₀, h5, h6⟩ := I.tokens τ' a' h4
      have h7 : k'.i = k₀.i := by
        by_cases e' : a'.key = κ
        · rw [e'] at h3 h5; cases hk.symm.trans h5
          obtain rfl : _ = k' := Option.some.inj ((update_self _ _ m.keys).symm.trans h3); rfl
        · cases h5.symm.trans ((update_of_ne e' _ _).symm.trans h3); rfl
      have h8 := h.nonce τ' a' c k₀ h4 h2 h5
      show _ = rot₂ _ (update K.x τ x τ')
      rw [update_of_ne e, h7, ← h8]
      by_cases e' : c = ct
      · subst e'; rw [update_self, update_of_ne fun (x : k₀.i = k.i) => new (x ▸ (h6 c h2).2.2.2.2.2.1)]
      · rw [update_of_ne e']
  · rcases bound_reveal.1 h2 with ⟨rfl, rfl⟩ | h3
    · obtain ⟨rfl, rfl⟩ := has_one I h1 (kid ▸ has)
      refine ⟨sd, ?_⟩
      rw [update_self, update_self, ← cm, kid]; exact update_self ..
    · obtain ⟨sd', hs⟩ := h.cell c grp D j h1 h3
      refine ⟨sd', (update_of_ne (fun e => unread (c.L j) ?_) _ _).trans (hs.trans ?_)⟩
      · have := h.logged _ _ _ hs; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at this; exact this
      · by_cases e' : c = ct
        · subst e'; rw [update_self, update_of_ne fun (x : j = k.i) => new (x ▸ h3)]
        · rw [update_of_ne e']
  · by_cases e : (st, sd') = (k.token k.i, sd)
    · cases e; obtain rfl : _ = v := Option.some.inj ((update_self _ _ K.cells).symm.trans hv); exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.logged st sd' v ((update_of_ne e _ _).symm.trans hv))
  · refine (update_of_ne (fun e => ?_) _ _).trans (h.clean kd j sd' hj)
    cases e; exact (mem_sdiff.1 hC).2 hj
  · by_cases e : c = ct
    · subst e
      obtain ⟨h1, h2, -⟩ := early (mt done.2 hc); obtain ⟨h3, h4⟩ := h.part c undone
      simp only [update_self]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [h1]; by_cases e : j = k.i
        · subst e; simp
        · rw [update_of_ne e, update_of_ne e]; exact h3 j ((bound_reveal.1 hj).resolve_left fun x => e x.2)
      · rw [h2, h4, add_comm, sum_insert_filter _ (m.Bound c) ((m.afterReveal κ τ k pk a msg c).Bound c) k.i hC new
          (fun j _ => by simp [bound_reveal]) (Y c) (update (Y c) k.i _) fun j hj => update_of_ne hj _ _, update_self]
    · simp only [update_of_ne e, bound e, (rest c e).1, (rest c e).2.1]; exact h.part c (mt (done' e).2 hc)
  · rw [plant, secret]
    by_cases e : c = ct
    · subst e
      obtain ⟨rfl, rfl⟩ := has_one I h1 (kid ▸ has)
      obtain ⟨p, h4, h5, -⟩ := last (done.1 h3)
      refine ⟨p, kid ▸ h4, ?_⟩
      have := sum_insert_filter _ (m.Bound c) (fun _ => True) k.i hC new
        (fun j hj => iff_of_true trivial ((Classical.em (j = k.i)).imp id (done.1 h3 j hj))) (Y c)
        (update (Y c) k.i (rot₂ (spinAt g c k.i) x)) fun j hj => update_of_ne hj _ _
      rw [filter_true, update_self] at this
      rw [h5, update_self, update_self, (h.part c undone).2, this]
    · simp only [update_of_ne e, (rest c e).2.2.1]; rw [bound e] at h2; exact h.full c grp D h1 h2 ((done' e).1 h3)
  · exact (h.seen c grp D j h1 h2 l hl).imp fun _ => List.mem_cons_of_mem _
  · rw [plant] at h2; rw [debt, secret]
    by_cases e : c = ct
    · subst e
      rw [filter_false_of_mem, sum_empty, add_zero]; exacts [h.quiet c quiet, fun j _ => quiet j]
    · simp only [update_of_ne e]; exact h.owed c grp D p h1 h2 ((done' e).1 h3) h4
  · by_cases e' : c = ct
    · subst e'
      by_cases fin : Final c.S k.i (m.Bound c)
      · obtain ⟨p, -, -, h5⟩ := last fin
        refine ⟨⟨k.i, bound_reveal.2 (.inl ⟨rfl, rfl⟩)⟩, done.2 fin, fun grp D h1 => ?_⟩
        obtain ⟨rfl, rfl⟩ := has_one I h1 (kid ▸ has)
        rw [update_self]; exact Option.some.inj (hc.symm.trans h5)
      · exact (undone (h.fixed c e ((early fin).2.2 ▸ hc)).2.1).elim
    · obtain ⟨h1, h2, h3⟩ := h.fixed c e ((rest c e').2.2.2 ▸ hc)
      rw [bound e', done' e', update_of_ne e']; exact ⟨h1, h2, h3⟩
end Flurry.Store
