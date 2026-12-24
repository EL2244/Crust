import ExactSeeds.SlotBatch.Proof.Joined.KeysGoodGrows
/-! # Many keys: the facts on the ideal step last -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys.Acts
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (put)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {N : Finset S.E.Name} {d d' : Desk S × Tape S}

theorem update_some {α β : Type} {f : α → Option β} {a a' : α} {b : β} (h : f a' ≠ none) : update f a (some b) a' ≠ none := by
  by_cases c : a' = a
  · subst c; simp
  · rwa [update_of_ne c]
theorem of_update {α β : Type} {f : α → Option β} {a a' : α} {b b' : β} (h : update f a (some b) a' = some b') :
    (a' = a ∧ b = b') ∨ (a' ≠ a ∧ f a' = some b') := by
  by_cases c : a' = a
  · subst c; exact .inl ⟨rfl, by simpa using h⟩
  · exact .inr ⟨c, by rwa [update_of_ne c] at h⟩
theorem sane_more {N' : Finset S.E.Name} (h : Sane N d) (l : N ⊆ N') : Sane N' d :=
  ⟨fun rid R e => ⟨l (h.records rid R e).1, (h.records rid R e).2⟩, h.apart, h.order⟩

theorem Act.sane (a : Act d d') (h : Sane N d) : Sane N d' := by
  cases a with
  | soft hr hm _ _ _ hT =>
    refine ⟨fun rid R e => ?_, ?_, ?_⟩
    · obtain ⟨a, b, c, e⟩ := h.records rid R (hr ▸ e)
      exact ⟨a, hT _ _ b, c, hm ▸ e⟩
    · simpa only [hr] using h.apart
    · simpa only [hr] using h.order
  | draw rid y hR hv =>
    refine ⟨fun r R e => ?_, h.apart, ?_, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨a, b, c, e, f⟩ := h.records r R e
      exact ⟨a, b, c, fun z => ⟨(e z).1, update_some (e z).2⟩, fun g y z => ⟨(f g y z).1, update_some (f g y z).2⟩⟩
    · exact List.Nodup.append h.order.1 (List.nodup_singleton _) fun r hr e =>
        (h.order.2.1 r hr).1 (List.mem_singleton.1 e ▸ hv)
    · rcases List.mem_append.1 hr with c | c
      · exact ⟨update_some (h.order.2.1 r c).1, (h.order.2.1 r c).2⟩
      · obtain rfl := List.mem_singleton.1 c; exact ⟨by simp, hR⟩
    · by_cases c : r = rid
      · exact .inl (by simp [c])
      · exact (h.order.2.2 r (by simpa [update_of_ne c] using hr)).imp_left (List.mem_append_left _)
  | spoil rid R y hR hf hv =>
    refine ⟨fun r R' e => ?_, fun r r' R₁ R₂ g y y' e₁ e₂ f₁ f₂ => ?_, h.order.1, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := of_update e
      · obtain ⟨a, b, c, -⟩ := h.records r R hR
        exact ⟨a, b, c, fun _ => ⟨hf, by simp⟩, fun g y z => by simp [hf] at z⟩
      · obtain ⟨a, b, c, e, f⟩ := h.records r R' e
        exact ⟨a, b, c, fun z => ⟨(e z).1, update_some (e z).2⟩, fun g y z => ⟨(f g y z).1, update_some (f g y z).2⟩⟩
    · obtain ⟨rfl, rfl⟩ | ⟨-, e₁⟩ := of_update e₁
      · simp [hf] at f₁
      obtain ⟨rfl, rfl⟩ | ⟨-, e₂⟩ := of_update e₂
      · simp [hf] at f₂
      exact h.apart _ _ _ _ _ _ _ e₁ e₂ f₁ f₂
    · exact ⟨update_some (h.order.2.1 r hr).1, update_some (h.order.2.1 r hr).2⟩
    · by_cases c : r = rid
      · subst c; exact .inr ⟨{ R with spoiled := True }, by simp [SeedEngine.Setting.Func.note], trivial⟩
      · refine (h.order.2.2 r (by simpa [update_of_ne c] using hr)).imp_right fun ⟨R', e, z⟩ => ⟨R', ?_, z⟩
        exact (update_of_ne c ..).trans e
  | pass i n rid r R κ y f out _ hR hv ns _ hf hr _ hm =>
    have other (r' R' y') (e : _ = some R') (z : R'.first = some (out.digest, y')) : r' = rid :=
      hf.elim (fun c => absurd c.2 ((h.records r' R' e).2.2.2.2 _ _ z).1) fun c => h.apart _ _ _ _ _ _ _ e hR z c
    refine ⟨fun r' R' e => ?_, fun r r' R₁ R₂ g y y' e₁ e₂ f₁ f₂ => ?_, h.order.1, fun r hr' => ?_, fun r' hr' => ?_⟩
    · dsimp only at e ⊢
      rw [hr] at e; rw [hm]
      obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := of_update e
      · obtain ⟨a, b, c, -⟩ := h.records r' R hR
        refine ⟨a, b, c, fun z => absurd z ns, fun g y z => ⟨?_, by simp [hv]⟩⟩
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj z)
        simp
      · obtain ⟨a, b, c, e, f⟩ := h.records r' R' e
        exact ⟨a, b, c, e, fun g y z => ⟨update_some (f g y z).1, (f g y z).2⟩⟩
    · dsimp only at e₁ e₂
      rw [hr] at e₁ e₂
      obtain ⟨rfl, rfl⟩ | ⟨-, a₁⟩ := of_update e₁ <;> obtain ⟨rfl, rfl⟩ | ⟨-, a₂⟩ := of_update e₂
      · rfl
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj f₁); exact (other _ _ _ a₂ f₂).symm
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj f₂); exact other _ _ _ a₁ f₁
      · exact h.apart _ _ _ _ _ _ _ a₁ a₂ f₁ f₂
    · exact ⟨(h.order.2.1 r hr').1, hr ▸ update_some (h.order.2.1 r hr').2⟩
    · refine (h.order.2.2 r' hr').imp_right fun ⟨R', e, z⟩ => ⟨R', ?_, z⟩
      have c : r' ≠ rid := fun c => ns (by subst c; exact Option.some.inj (hR.symm.trans e) ▸ z)
      exact (congrFun hr r').trans ((update_of_ne c ..).trans e)

/-- A run keeps its name while its state stays and the step grows. -/
theorem on_same (g : Grows d d') {j n rid} (e : d'.1.1.1.stand j n = d.1.1.1.stand j n) (h : On d.1 j n rid) : On d'.1 j n rid := by
  unfold On at h ⊢
  rw [e]
  split at h <;> first | exact h | exact g.passed h
theorem Act.on (a : Act d d') {j n rid} (h : On d.1 j n rid) : On d'.1 j n rid := by
  have g := a.grows
  cases a with
  | soft _ _ _ _ hs =>
    obtain e | ⟨r, a, b⟩ := hs j n
    · exact on_same g e h
    · have : r = rid := by obtain a | ⟨_, a⟩ := a <;> simpa only [On, a] using h
      obtain b | ⟨_, b⟩ := b <;> simp only [On, b, this]
  | draw | spoil => exact on_same g rfl h
  | pass i n' rid' r R κ y f out hs hR hv _ sh _ hr hp _ _ _ pts =>
    by_cases c : j = i ∧ n = n'
    · obtain ⟨rfl, rfl⟩ := c
      obtain rfl : rid' = rid := by simpa only [On, hs] using h
      simp only [On, hp, put_self]
      exact ⟨_, y, κ, (congrFun hr _).trans (update_self ..), rfl, hv, sh, pts⟩
    · exact on_same g ((congrFun₂ hp j n).trans (put_ne _ _ c)) h
theorem Act.counts (a : Act d d') : d'.1.1.1.count = d.1.1.1.count ∧ d'.1.1.1.salt = d.1.1.1.salt := by
  cases a with
  | soft _ _ c s => exact ⟨c, s⟩
  | draw | spoil => exact ⟨rfl, rfl⟩
  | pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c s => exact ⟨c, s⟩
theorem keys_grow {m : S.Memory} (g : Grows d d') (h : Kept m d.1) (i kid p) (e : m.keys i kid = some p) :
    ∃ y κ, namedOn d'.1 kid.1 = some y ∧ d'.1.1.2 kid.1 = some κ ∧ kid.2 = (κ.1, image (S.K.expandA κ.1) κ.2) ∧
      p = truePoints (S.J (S.K.expandA κ.1)) (S.K.expandA κ.1) κ.2 y i := by
  obtain ⟨y, κ, a, b, c⟩ := h.keys i kid p e
  exact ⟨y, κ, g.named a, g.keys _ _ b, c⟩
theorem Act.kept {m : S.Memory} (a : Act d d') (h : Kept m d.1) : Kept m d'.1 :=
  ⟨fun i => a.counts.1 ▸ h.salts i, fun i y hy => ⟨a.on (h.runs i y hy).1, a.counts.1 ▸ a.counts.2 ▸ (h.runs i y hy).2⟩,
    keys_grow a.grows h⟩

/-- Programs with quiet calls keep the facts. -/
theorem quiet_run {o k} {α : Type} {p : Prog (Ask S) (Told S) α} (hp : p.Calls loud 0) {m : S.Memory} (h : Sane N d ∧ Kept m d.1) :
    ∀ r ∈ (lawWith (base o k) p d).support, Sane N r.2 ∧ Kept m r.2.1 :=
  inv_quiet (Inv := fun d => Sane N d ∧ Kept m d.1) (fun _ _ q h r hr => ⟨(act_base q r hr).sane h.1, (act_base q r hr).kept h.2⟩) hp h

theorem after_draw {o k i} {m : S.Memory} (h : Sane N d ∧ Kept m d.1) : ∀ r ∈ (base o k (.inl (.draw (S.holder i))) d).support,
    Sane N r.2 ∧ Kept (if r.1 = none then m else { m with salts := update m.salts i (m.salts i + 1) }) r.2.1 := by
  intro r hr
  have g := base_grows _ _ r hr
  obtain ⟨a, e⟩ | ⟨_, a, e⟩ := base_draw _ r hr
  · rw [if_pos a, e]; exact h
  rw [if_neg (by simp [a])]
  refine ⟨e ▸ ⟨h.1.records, h.1.apart, h.1.order⟩, fun j => ?_, fun j y hy => ⟨on_same g (e ▸ rfl) (h.2.runs j y hy).1, ?_⟩,
    keys_grow (m := m) g h.2⟩ <;> rw [e] <;> dsimp only <;> by_cases c : j = i
  · subst c; simp [h.2.salts]
  · rw [update_of_ne c, update_of_ne (S.holder.injective.ne c), h.2.salts]
  · subst c; have := (h.2.runs j y hy).2; rw [update_self]; omega
  · rw [update_of_ne (S.holder.injective.ne c), update_of_ne (S.holder.injective.ne c)]; exact (h.2.runs j y hy).2

theorem after_start {o k i x p} {m : S.Memory} (h : Sane N d ∧ Kept m d.1) :
    ∀ r ∈ (base o k (.inl (.start (S.holder i) x p)) d).support, match (r.1 : Option (S.E.Dg × ℕ)) with
      | none => Sane N r.2 ∧ Kept m r.2.1
      | some y => Sane (N ∪ {x}) r.2 ∧ Kept { m with runs := update m.runs i (m.runs i ++ [(m.salts i, y.1, true)]) } r.2.1 := by
  intro r hr
  have g := base_grows _ _ r hr
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  have salt (j) {n} (z : n < s.count j ∨ (n = s.count j ∧ s.salt j = none)) :
      n < s.count j ∨ (n = s.count j ∧ update s.salt (S.holder i) none j = none) := z.imp_right fun z => ⟨z.1, by
    by_cases c : j = S.holder i
    · simp [c]
    · rw [update_of_ne c, z.2]⟩
  have tape {T'} (hT : Within T T') : Sane N (((s, v), l), T') := (Act.soft rfl rfl rfl rfl (fun _ _ => .inl rfl) hT).sane h.1
  obtain ⟨a, T', hT, e | e⟩ | ⟨rid, R, T', a, hT, hx, hs, rfl, old, e⟩ := base_start _ x p r hr <;> rw [a] <;> dsimp only
  · rw [e]; exact ⟨tape hT, h.2⟩
  · exact ⟨e ▸ ⟨(tape hT).records, (tape hT).apart, (tape hT).order⟩, e ▸ h.2.salts,
      fun j y hy => ⟨on_same g (e ▸ rfl) (h.2.runs j y hy).1, e ▸ salt _ (h.2.runs j y hy).2⟩, keys_grow g h.2⟩
  have t := sane_more (N' := N ∪ {R.x}) (tape hT) subset_union_left
  have first (r' R' y) (e : update s.records rid (some { R with priv := update R.priv (S.holder i) (some p) }) r' = some R')
      (z : R'.first = some y) : ∃ R'', s.records r' = some R'' ∧ R''.first = some y := by
    obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := of_update e
    · exact old.elim (fun c => ⟨R, c, z⟩) fun c => by simp [c.2.2.2] at z
    · exact ⟨R', e, z⟩
  refine ⟨e ▸ ⟨fun r' R' e => ?_, fun r r' R₁ R₂ g y y' e₁ e₂ f₁ f₂ => ?_, t.order.1,
    fun r' hr' => ⟨(t.order.2.1 r' hr').1, update_some (t.order.2.1 r' hr').2⟩, fun r' hr' => ?_⟩, e ▸ h.2.salts,
    fun j y hy => ?_, keys_grow (m := m) g h.2⟩
  · obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := of_update e
    · exact old.elim (fun c => t.records _ R c) fun c =>
        ⟨by simp, hx, c.2.1, fun z => absurd z c.2.2.1, fun _ _ z => by simp [c.2.2.2] at z⟩
    · exact t.records _ _ e
  · obtain ⟨_, a, b⟩ := first _ _ _ e₁ f₁
    obtain ⟨_, a', b'⟩ := first _ _ _ e₂ f₂
    exact t.apart _ _ _ _ _ _ _ a a' b b'
  · refine (t.order.2.2 r' hr').imp_right fun ⟨R', a, z⟩ => ?_
    obtain ⟨R'', b, -, -, -, c⟩ := g.records r' R' a
    exact ⟨R'', e ▸ b, c z⟩
  · have former (hy : y ∈ m.runs j) : On r.2.1 (S.holder j) y.1 y.2.1 ∧ (y.1 < r.2.1.1.1.count (S.holder j) ∨
        (y.1 = r.2.1.1.1.count (S.holder j) ∧ r.2.1.1.1.salt (S.holder j) = none)) := by
      have z := h.2.runs j y hy
      refine ⟨on_same g (e ▸ put_ne _ _ fun c => ?_) z.1, e ▸ salt _ z.2⟩
      rw [c.1, c.2] at z
      exact z.2.elim (lt_irrefl _) fun z => hs z.2
    by_cases c : j = i
    · subst c
      dsimp only at hy
      rw [update_self, List.mem_append, List.mem_singleton] at hy
      obtain hy | rfl := hy
      · exact former hy
      · rw [e, h.2.salts]
        exact ⟨by simp only [On, put_self], .inr ⟨rfl, update_self ..⟩⟩
    · exact former (by simpa only [update_of_ne c] using hy)
end ExactSeeds.SlotBatch.Joined.Proof.Keys.Acts
