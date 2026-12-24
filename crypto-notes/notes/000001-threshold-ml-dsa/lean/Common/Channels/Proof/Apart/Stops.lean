import Common.Channels.Proof.Apart.Reads
/-! # A cut side passes a test of tags only by a guess -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
attribute [-instance] instDecidableEqProd instDecidableEqSum
variable {τ : Types} [LinearOrder τ.Id] {O β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}
  (g : (z : Fix Γ) → z.Ans) {i : τ.Id}

theorem law_hear (hi : ¬ bad i) {rest : Prop → Γ.Code Prop} (hr : ∀ ok, Only (· matches .G ..) (rest ok) ∧ Leaves (· → ok) (rest ok)) :
    ∃ μ : Prop → PMF Prop, (∀ ok, ∀ b ∈ (μ ok).support, b → ok) ∧ ∀ (cut : Cut Γ) lab (v : Γ.View) tags (φ : Prop → β) (z : Γ.Net × Points Γ),
      let L := (v.1.2.erase i).sort (· ≤ ·); let x (j) : Γ.Input := (lab j, j, i, v)
      lawWith (prims bad g cut (some i)) (φ <$> (tagged i lab v tags >>= rest)) z =
        (reads (Alone bad cut i v.1) (fun j => (some i, Γ.handle i j (x j), x j)) (fun j => val bad g z.1 i j (x j)) L z.2).bind
          fun r => (μ (L.zipWith (fun _ y => y.2.2) r.1 = L.map tags)).map fun ok => (φ ok, z.1, r.2) := by
  choose μ h using fun ok => law_hashes (bad := bad) g (hr ok).1
  refine ⟨μ, fun ok b hb => lawWith_leaves (h := prims bad g ⊥ none) (hr ok).2 (.init Γ, fun _ => none) (b, .init Γ, fun _ => none) ?_,
    fun cut lab v tags φ z => ?_⟩
  · rw [h]; exact (PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩
  · intro L x
    rw [lawWith_map, lawWith_seq, law_tagged g hi, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => by simp only [comp_apply, h, PMF.map_comp]; rfl)
/-- The calls of a party that makes a message. -/
def Makes (i : τ.Id) : Γ.Prim → Prop | .stream _ x => x.1 = .pad ∨ x.1 = .check ∨ x.2.1 = i | .G .. => True | .key .. => False
theorem only_emit (i n e) (l : Γ.Local) (x) : Only (Makes i) (Suite.emit i n e l x) := by
  have share {M : Type} [AddCommGroup M] (read : Γ.Stream → M) (k v T) (h : k = .pad ∨ k = .check) : Only (Makes i) (zeroShare i read k v T) :=
    .map _ (.mapM fun _ _ => .map _ ⟨h.imp_right .inl, fun _ => trivial⟩)
  have tags (k v T) : Only (Makes (Γ := Γ) i) (tagsTo i k v T) := .mapM fun _ _ => .map _ ⟨.inr (.inr rfl), fun _ => trivial⟩
  cases x <;> simp only [Suite.emit]
  · split_ifs; exacts [(share _ _ _ _ (.inl rfl)).map _, trivial]
  · split_ifs
    exacts [(share _ _ _ _ (.inr rfl)).bind fun _ _ => ⟨trivial, fun _ => (tags ..).bind fun _ => trivial⟩, trivial]
  · split; exacts [(tags ..).map _, trivial]
  · split_ifs; exacts [(tags ..).map _, trivial]
  · trivial
theorem after_dead {V D : Type} (l : Γ.Local) (d n e) (x : Act ρ V D) :
    Local.after i { l with dead := d } n e x = { l.after i n e x with dead := d } ∧ (l.after i n e x).dead = l.dead := by
  rcases x with _ | _ | a | a | _
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · simp only [Local.after]; split <;> exact ⟨rfl, rfl⟩
  · cases e <;> try exact ⟨rfl, rfl⟩
    simp only [Local.after, show Local.basis i { l with dead := d } = l.basis i from rfl]; split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem emit_dead (n e) (l : Γ.Local) (d x) : Suite.emit i n e { l with dead := d } x =
    (fun r => (r.1, { r.2 with dead := d })) <$> Suite.emit i n e l x ∧ Leaves (·.2.dead = l.dead) (Suite.emit i n e l x) := by
  have e {V D : Type} (x : Act ρ V D) := (after_dead (i := i) l d n e x).1
  cases x <;> simp only [Suite.emit, e]
  · split_ifs; exacts [⟨by rw [Functor.map_map], leaves_bind _ fun _ => rfl⟩, ⟨rfl, rfl⟩]
  · split_ifs
    exacts [⟨by simp only [map_bind, map_pure]; rfl, leaves_bind _ fun _ _ _ => leaves_bind _ fun _ => leaves_bind _ fun _ => rfl⟩, ⟨rfl, rfl⟩]
  · split; exacts [⟨by rw [Functor.map_map], leaves_bind _ fun _ => (after_dead l d ..).2⟩, ⟨rfl, rfl⟩]
  · split_ifs; exacts [⟨by rw [Functor.map_map], leaves_bind _ fun _ => (after_dead l d ..).2⟩, ⟨rfl, (after_dead l d ..).2⟩]
  · exact ⟨rfl, rfl⟩
theorem prims_other {cut cut' : Cut Γ} {c} (hc : ∀ i ∈ c, bad i) (y : Γ.Prim) (k : Γ.Net) : ∃ r k', ∀ T T',
    prims bad g cut c y (k, T) = .pure (r, k', T) ∧ prims bad g cut' c y (k, T') = .pure (r, k', T') := by
  rcases y with _ | _ | _
  · refine ⟨(0, 0, default), k, fun _ _ => ?_⟩
    rcases c with _ | j
    · exact ⟨rfl, rfl⟩
    · simp only [prims, opens, if_pos (hc j rfl)]; exact ⟨rfl, rfl⟩
  · exact ⟨_, _, fun _ _ => ⟨rfl, rfl⟩⟩
  · exact ⟨(), _, fun _ _ => by simp only [prims, opens]; exact ⟨rfl, rfl⟩⟩
theorem fixed_prim (s : SplitSt Γ) (c) (y : Γ.Prim) : fixed g (openRun bad s c (.ask y .ret)) =
    (prims bad g s.cut c y (s.net, s.tab)).map fun r => (r.1, { s with net := r.2.1, tab := r.2.2 }) := by
  rw [← id_map (openRun ..), fixed_run, show lawWith (prims bad g s.cut c) (.ask y .ret) _ = _ from lawWith_call ..]; rfl
theorem lonely_mono {c p : Cut Γ} {a} (h : Lonely bad c i a) : Lonely bad (c ⊔ p) i a := let ⟨j, m, h⟩ := h; ⟨j, m, h.1, .inl h.2⟩

/-- A point that a test reads. -/
def Tested (y : Point Γ) : Prop := y.2.2.1 ≠ .pad ∧ y.2.2.1 ≠ .check ∧ y.1 ≠ some y.2.2.2.1
variable (bad) in
structure Near (s s' : SplitSt Γ) : Prop where
  cur : s'.cur = s.cur
  net : s'.net = s.net
  cut : s'.cut = s.cut
  loc : ∀ i, s'.loc i = { s.loc i with dead := (s'.loc i).dead }
  dead : ∀ i a, ¬ Lonely bad s.cut i a → ((s'.loc i).dead a ↔ (s.loc i).dead a)
  tab : ∀ y, ¬ Tested y → s.tab y = s'.tab y
  seen : ∀ i h x, Tested (some i, h, x) → s.tab (some i, h, x) ≠ none → (s.loc i).dead x.2.2.2.1
theorem Near.set {s s' : SplitSt Γ} (N : Near bad s s') (c) {l l' : Γ.Local} {T T'} (h1 : l' = { l with dead := l'.dead })
    (h2 : ∀ a, ¬ Lonely bad s.cut i a → (l'.dead a ↔ l.dead a)) (h3 : ∀ y, ¬ Tested y → T y = T' y) (h4 : ∀ a, (s.loc i).dead a → l.dead a)
    (h5 : ∀ y, Tested y → T y = s.tab y ∨ y.1 = some i ∧ l.dead y.2.2.2.2.2.1) :
    Near bad ⟨update s.loc i l, c, s.net, T, s.cut⟩ ⟨update s'.loc i l', c, s'.net, T', s.cut⟩ := by
  refine ⟨rfl, N.net, rfl, fun j => ?_, fun j a h => ?_, h3, fun j h x t n => ?_⟩ <;> by_cases e : j = i
  · subst e; simpa only [update_self] using h1
  · simpa only [update_of_ne e] using N.loc j
  · subst e; simpa only [update_self] using h2 a h
  · simpa only [update_of_ne e] using N.dead j a h
  · subst e; simp only [update_self]
    exact (h5 _ t).elim (fun q => h4 _ (N.seen _ _ _ t (q ▸ n))) And.right
  · simp only [update_of_ne e]
    exact (h5 _ t).elim (fun q => N.seen _ _ _ t (q ▸ n)) fun q => absurd (Option.some.inj q.1) e
theorem stop_hear {s s' : SplitSt Γ} (N : Near bad s s') (i e) : Coupled (fun r r' => r.1 = r'.1 ∧ Near bad r.2 r'.2) 1 (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹
    (fixed g (openCore bad false (.inl (.hear i e)) s)) (fixed g (openCore bad true (.inl (.hear i e)) s')) := by
  simp only [openCore]
  by_cases hi : bad i
  · simp only [if_pos hi]; exact (Coupled.pure ⟨rfl, N⟩).mono (fun _ _ => id) le_rfl zero_le
  simp only [if_neg hi, Bool.false_eq_true, if_false, if_true, fixed_run, N.cur, N.cut]
  have idle {c c'} (h : c = c') : Cp (fun r r' => r.1 = r'.1 ∧ Near bad r.2 r'.2)
      (PMF.pure (False, (⟨update s.loc i (s.loc i), c, s.net, s.tab, s.cut⟩ : SplitSt Γ)))
      (PMF.pure (False, (⟨update s'.loc i (s'.loc i), c', s'.net, s'.tab, s.cut⟩ : SplitSt Γ))) := by
    exact Coupled.pure ⟨rfl, h ▸ N.set _ (N.loc i) (N.dead i) N.tab (fun _ => id) fun _ _ => .inl rfl⟩
  have own : (s'.loc i).own = (s.loc i).own ∧ (s'.loc i).got = (s.loc i).got := by rw [N.loc i]; exact ⟨rfl, rfl⟩
  by_cases b : ∃ a ∈ place e, Lonely bad s.cut i a
  · rw [screen, if_pos b]
    erw [show lawWith (prims bad g s.cut (some i)) (hear i (s'.loc i) .none) (s'.net, s'.tab) = .pure ((False, s'.loc i), s'.net, s'.tab) from rfl,
      PMF.pure_map]
    rcases hear_cases i (s.loc i) e with h | ⟨a, ha, d, lab, h, tags, rest, hl, hr, -, h'⟩
    · rw [h _ ⟨rfl, rfl, fun _ _ => .rfl⟩]; erw [PMF.pure_map]
      exact (idle (by simp)).mono (fun _ _ => id) le_rfl zero_le
    obtain ⟨μ, hμ, law⟩ := law_hear g hi hr
    obtain ⟨_, ha', j, hj, al⟩ := b
    obtain rfl := Option.mem_unique ha ha'
    rw [h' _ ⟨rfl, rfl, fun _ _ => .rfl⟩, law]
    intro F F' h1 hF
    have inj : Injective fun j => ((some i, Γ.handle i j (lab j, j, i, a, h), lab j, j, i, a, h) : Point Γ) := fun _ _ q => congrArg (·.2.2.2.1) q
    have tested (k) (hk : k ∈ a.2.erase i) : Tested ((some i, Γ.handle i k (lab k, k, i, a, h), lab k, k, i, a, h) : Point Γ) :=
      ⟨(hl k).1, (hl k).2, fun q => ne_of_mem_erase hk (Option.some.inj q).symm⟩
    rw [mean_map, mean_bind, mean_pure, one_mul]
    refine (mean_le_add_bad _ (g' := fun _ => F' _) (fun _ => mean_le_one _ fun _ => h1 _) fun r hr q => ?_).trans (add_le_add (mean_const ..).le
      (reads_guess unif_tag inj tags al _ ((mem_sort _).2 hj) (by_contra fun n => d (N.seen _ _ _ (tested j hj) n))))
    rw [mean_map]
    refine mean_le _ fun ok m => hF _ _ ?_
    obtain rfl : ok = False := eq_false fun o => q (hμ _ _ m o)
    simp only [if_false]
    refine ⟨trivial, N.set _ (N.loc i) (fun a' n => (N.dead i a' n).trans ⟨Or.inl, fun o => o.resolve_right fun o => n (o.1 ▸ ⟨j, hj, al⟩)⟩)
      (fun y t => (reads_frame _ _ r hr y fun k hk o => t (o ▸ tested k ((mem_sort _).1 hk))).trans (N.tab y t)) (fun _ => Or.inl) fun y _ => ?_⟩
    by_cases o : ∃ k ∈ (a.2.erase i).sort (· ≤ ·), y = (some i, Γ.handle i k (lab k, k, i, a, h), lab k, k, i, a, h)
    · obtain ⟨k, -, rfl⟩ := o; exact .inr ⟨rfl, .inr ⟨rfl, id⟩⟩
    · exact .inl (reads_frame _ _ r hr y fun k hk q => o ⟨k, hk, q⟩)
  rw [screen, if_neg b]
  have like : ∀ a ∈ place e, (s'.loc i).dead a ↔ (s.loc i).dead a := fun a ha => N.dead i a fun q => b ⟨a, ha, q⟩
  refine Coupled.mono (k := 1) (ε := 0) ?_ (fun _ _ => id) le_rfl zero_le
  rcases hear_cases i (s.loc i) e with h | ⟨a, ha, d, lab, h, tags, rest, hl, hr, -, h'⟩
  · rw [h _ ⟨rfl, rfl, fun _ _ => .rfl⟩, h _ ⟨own.1, own.2, like⟩]; erw [PMF.pure_map, PMF.pure_map]
    exact idle rfl
  obtain ⟨μ, -, law⟩ := law_hear g hi hr
  have free : ∀ j ∈ (a.2.erase i).sort (· ≤ ·), ¬ Alone bad s.cut i a j := fun j hj q => b ⟨a, ha, j, (mem_sort _).1 hj, q⟩
  rw [h' _ ⟨rfl, rfl, fun _ _ => .rfl⟩, h' _ ⟨own.1, own.2, like⟩, law, law, reads_none _ free, reads_none _ free, PMF.pure_bind, PMF.pure_bind,
    PMF.map_comp, PMF.map_comp, N.net]
  refine Cp.maps _ fun ok _ => ⟨rfl, ?_⟩
  have := N.set (i := i) (update s.cur i (if ok then some e else none)) (l := { s.loc i with dead := fun b => (s.loc i).dead b ∨ b = a ∧ ¬ ok })
    (l' := { s'.loc i with dead := fun b => (s'.loc i).dead b ∨ b = a ∧ ¬ ok }) (by rw [N.loc i]) (fun a' n => or_congr_left (N.dead i a' n))
    N.tab (fun _ => Or.inl) fun _ _ => .inl rfl
  rwa [N.net] at this
theorem stop_emit {s s' : SplitSt Γ} (N : Near bad s s') (i n x) : Cp (fun r r' => r.1 = r'.1 ∧ Near bad r.2 r'.2)
    (fixed g (openCore bad false (.inl (.emit i n x)) s)) (fixed g (openCore bad true (.inl (.emit i n x)) s')) := by
  have al : Allowed (s.cur i) (s'.loc i) x = Allowed (s.cur i) (s.loc i) x := by rw [N.loc i]; cases x <;> rfl
  simp only [openCore, N.cur, al]
  split_ifs with c
  · exact Coupled.pure ⟨rfl, N⟩
  obtain ⟨e, d⟩ := emit_dead (i := i) n ((s.cur i).getD .none) (s.loc i) (s'.loc i).dead x
  rw [fixed_run, fixed_run, N.loc i, e, lawWith_map, PMF.map_comp, N.cut]
  refine Coupled.map (((Cp.run (I := fun z z' => z.1 = s.net ∧ z'.1 = s'.net ∧ (∀ y, ¬ Tested y → z.2 y = z'.2 y) ∧ ∀ y, Tested y → z.2 y = s.tab y)
    ?_ (only_emit ..) ⟨rfl, rfl, N.tab, fun _ _ => rfl⟩).left (lawWith_leaves d _)).imp ?_)
  · rintro (⟨j, y⟩ | _ | _) ⟨_, T⟩ ⟨_, T'⟩ m ⟨rfl, rfl, h, h'⟩
    · have t : ¬ Tested (some i, Γ.handle i j y, y) := fun t => m.elim t.1 fun m => m.elim t.2.1 fun m => t.2.2 (congrArg some m.symm)
      rw [prims_stream g (not_or.1 c).1, prims_stream g (not_or.1 c).1, N.net]
      refine Coupled.map ?_
      split_ifs
      · rw [peek_eq, peek_eq, ← h _ t]
        refine Cp.maps _ fun v _ => ⟨rfl, rfl, rfl, fun z q => ?_, fun z q => (update_of_ne (fun o : z = (some i, Γ.handle i j y, y) => t (o ▸ q)) ..).trans (h' z q)⟩
        by_cases o : z = (some i, Γ.handle i j y, y)
        · subst o; simp only [update_self]
        · simpa only [update_of_ne o] using h z q
      · exact Coupled.pure ⟨rfl, rfl, rfl, h, h'⟩
    · exact Coupled.pure ⟨rfl, rfl, rfl, h, h'⟩
    · exact m.elim
  · rintro ⟨⟨m, l⟩, _, T⟩ ⟨_, _, T'⟩ ⟨⟨⟨⟩, rfl, rfl, h, h'⟩, q⟩
    have := N.set (i := i) s.cur (l := l) (l' := { l with dead := (s'.loc i).dead }) rfl (fun a n => q ▸ N.dead i a n) h (fun _ o => q ▸ o)
      fun y t => .inl (h' y t)
    rw [N.cur]
    exact ⟨rfl, this⟩
theorem stops (E : Env O RO) : Stops E Γ := fun bad Z n hZ => by
  rw [← splitOf_init]
  refine chance_le E (opens_split bad false) (opens_split bad true) fun g s => ?_
  have := Coupled.run_mean (h := under' E g (openCore bad false)) (h' := under' E g (openCore bad true)) (c := fun x => (hears x).toNat) (κ := 1)
    (δ := (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹) (Inv := fun _ u u' => u.1 = u'.1 ∧ Near bad u.2 u'.2) le_rfl ?_ (.of_calls hZ) (s := (s, .init))
    (t := (s, .init)) ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => .rfl, fun _ _ => rfl, fun _ _ _ _ n => absurd rfl n⟩ (F := ind) ind_le_one
  · rwa [one_pow, one_mul, ← div_eq_mul_inv] at this
  rintro x ⟨u, t⟩ ⟨_, t'⟩ _ - ⟨rfl, N⟩
  rw [one_pow]
  have lift {x : Call Γ} {ε} (c : Coupled (fun r r' => r.1 = r'.1 ∧ Near bad r.2 r'.2) 1 ε (fixed g (openCore bad false x t))
      (fixed g (openCore bad true x t'))) : Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Near bad r.2.2 r'.2.2) 1 ε
      (under' E g (openCore bad false) (.inr x) (u, t)) (under' E g (openCore bad true) (.inr x) (u, t')) :=
    .map (c.mono (fun _ _ h => ⟨h.1, rfl, h.2⟩) le_rfl le_rfl)
  rcases x with y | (⟨i, e⟩ | ⟨i, n, x⟩ | ⟨c, y⟩) | p
  · exact (Cp.maps _ fun _ _ => ⟨rfl, rfl, N⟩).mono (fun _ _ => id) le_rfl zero_le
  · exact (lift (stop_hear g N i e)).mono (fun _ _ => id) le_rfl (by simp [hears])
  · exact (lift (stop_emit g N i n x)).mono (fun _ _ => id) le_rfl zero_le
  · refine (lift ?_).mono (fun _ _ => id) le_rfl zero_le
    simp only [openCore]
    split_ifs with h
    · obtain ⟨r, k, e⟩ := prims_other g (cut := t.cut) (cut' := t'.cut) h y t.net
      rw [fixed_prim, fixed_prim, N.net, (e t.tab t'.tab).1, (e t.tab t'.tab).2, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, N.cur, rfl, N.cut, N.loc, N.dead, N.tab, N.seen⟩
    · exact Coupled.pure ⟨rfl, N⟩
  · refine (lift (Coupled.pure ⟨rfl, N.cur, N.net, congrArg (· ⊔ p) N.cut, N.loc, fun i a h => N.dead i a fun q => h (lonely_mono q), N.tab,
      N.seen⟩)).mono (fun _ _ => id) le_rfl zero_le
end Common.Channels.Apart
