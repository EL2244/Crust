import SeedEngine.Specified.Proof.CipherSizedNamesTools
/-! A solver that finds programs in its table asks for each part with one program, and each name pays for its own program. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open SeedEngine.Setting (asks Few)
open Setup.Setting (Serves Gate Look Draw hiddenSets)
open Setup.Proof.Sets (leaves_result Held)
open Keyed.Proof (Named seedLabels Ends.mono Ends.and)
open Join JoinSets
namespace Names

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α : Type} {RB : B → Type}
  (X : E.Profile) (I : Intake E) (T : Serves E S.short P) (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets)

theorem up_same {ι : Type} {β : ι → Type} (f : (i : ι) → β i) (a : ι) : update f a (f a) = f := update_eq_self ..

/-- A start that is taken holds a request. -/
theorem taken_parsed (c t) (u : (Z.σ × P.Func) × E.Real) (w d) :
    Common.Leaves (fun r => ∀ x, Top.taken c r.1.1.1.1 = some x → (X.parse x).isSome) (layered X I T F opens Z C c t u w d) := by
  by_cases hc : ∃ i x priv, c = .inr (.run (.start i x priv)) ∧ X.parse x = none
  · obtain ⟨i, x, priv, rfl, hx⟩ := hc
    have h : asks X (.start i x priv) u.2 = pure (none, u.2) := by simp only [asks, Setting.engine, hx]; rfl
    have e (g) (hg : step X I S (fun z => (.ask (.inl (.inl z)) .ret : Open S P _))
          (fun j l => (t.runs j).elim (pure (Classical.arbitrary _)) (request T F C u.1.2 j · l)) (.start i x priv) u.2 =
          (asks X (.start i x priv) u.2).via g) :
        (gate (RB := RB) T (.inr (.run (.start i x priv))) t).serve (both X I T F opens Z C) u =
          ((fun r => (r.1, u.1, r.2)) <$> (asks X (.start i x priv) u.2).via g) >>= fun r => pure ((r.1, t), r.2) := by
      rw [← hg]; rfl
    unfold layered
    rw [e _ rfl, h]
    exact nofun
  · refine Ends.mono (Keyed.Proof.Ends.triv _) fun r _ x e => ?_
    rcases c with c | c | _ | _ | _ | _ | _ <;> try cases e
    generalize r.1.1.1.1 = a at e
    cases c <;> try cases e
    cases a <;> cases e
    exact Option.isSome_iff_ne_none.2 fun n => hc ⟨_, _, _, rfl, n⟩

/-- The map g gives for each name in W an input in s that has this name in the table. -/
def Gives (g : E.Dg → Option E.Name) (d : Y.Table) (s : Finset E.Name) (W : Finset E.Dg) : Prop :=
  ∀ n ∈ W, ∃ x ∈ s, g n = some x ∧ d (.inl x) = some n

/-- The labels that may be asked, with tables that hold the inputs of their names. -/
def Tagged (g : E.Dg → Option E.Name) (m : Option P.Dg) (a : E.KeyName) (W : Finset E.Dg) (V : Finset S.Other) :
    Set ((P.Dg × S.short.Label) × Y.Table) :=
  {y | y.1 ∈ m.toFinset ×ˢ labels a W V ∧ ∀ n U, y.1.2 = .inl (.seed n U) → ∃ x, g n = some x ∧ y.2 (.inl x) = some n}

omit [E.Chosen] in
theorem seed_mem {a W} {V : Finset S.Other} {n U} (h : .inl (.seed n U) ∈ labels a W V) : n ∈ W := by
  rcases mem_union.1 h with h | h
  · obtain ⟨_, k, _, e, -⟩ := (mem_filter.1 h).2
    cases e; exact k
  · obtain ⟨_, -, e⟩ := mem_image.1 h
    cases e

/-- The sets at the end of a path. -/
def Fine (a : E.KeyName) (β : E.Name → ℝ) (γ : S.Other → ℝ) (n o : ℕ) (K K' : ℝ) (y : Set ((P.Dg × S.short.Label) × Y.Table)) : Prop :=
  ∃ g, ∃ d : Y.Table, ∃ s m W V, Gives g d s W ∧ (∀ x ∈ s, (X.parse x).isSome) ∧ #s ≤ n ∧ ∑ x ∈ s, β x ≤ K ∧ #V ≤ o ∧ ∑ x ∈ V, γ x ≤ K' ∧
    y ⊆ Tagged g m a W V

theorem served_walks (U : E.Sets) {β : E.Name → ℝ} {γ : S.Other → ℝ} {n o : ℕ} {K K' : ℝ} (A : Joint S P B RB α) {s V}
    (h₀ : Sums Top.taken β K A s) (h₁ : Few Top.taken n A s) (h₂ : Few (Top.under U) o A V) (h₃ : Sums (Top.under U) γ K' A V) (t)
    (u : (Z.σ × P.Func) × E.Real) (w d) {W : Finset E.Dg} (hs : Named W u.2) (ht : Held t u.1.2) {g} (hg : Gives g d s W)
    (hp : ∀ x ∈ s, (X.parse x).isSome) {r} (sub : r ⊆ Tagged g t.name (.inl U) W V) :
    Walks (Under (.inl U)) (Fine X (.inl U) β γ n o K K')
      (((A.serve (gate T) t).serve (both X I T F opens Z C) u).serve (keeps (Draw.law P)) w) d r := by
  induction A generalizing s V t u w d W g r with
  | ret x => exact ⟨g, d, s, _, W, V, hg, hp, h₁, h₀, h₂, h₃, sub⟩
  | draw l k ih => exact fun b => ih b (h₀ b) (h₁ b) (h₂ b) (h₃ b) t u w d hs ht hg hp sub
  | ask c k ih =>
    rw [show (Prog.ask c k).serve (gate T) t = gate T c t >>= fun r => (k r.1).serve (gate T) r.2 from rfl, serve_seq, serve_seq]
    have hk : Knows d s W := fun n hn => let ⟨x, a, _, b⟩ := hg n hn; ⟨x, a, b⟩
    have go (V') (a : V ⊆ V') (b : ∀ i x, c = .inr (.stream i (.inl U) x) → x ∈ V')
        (e : Common.Leaves (fun r => V' ⊆ V ∪ (Top.under U c r.1).toFinset) (gate (RB := RB) T c t)) :
        Walks (Under (.inl U)) (Fine X (.inl U) β γ n o K K') (((gate T c t).serve (both X I T F opens Z C) u).serve (keeps (Draw.law P)) w >>=
          fun r => (((k r.1.1.1).serve (gate T) r.1.1.2).serve (both X I T F opens Z C) r.1.2).serve (keeps (Draw.law P)) r.2) d r := by
      refine walks_bind (J := Tagged g t.name (.inl U) W V') (u₀ := d) (fun _ _ => id) (fun z hz u' gr => ⟨hz, fun n U' e => ?_⟩)
        ((seeded_layered X I T F opens Z C (.inl U) c t u w d hs ht b).of_le
          fun x => by cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq, imp_self])
        (Ends.and (Ends.and (Ends.and (named_layered X I T F opens Z C c t u w d hs ht hk)
          (leaves_result (leaves_result (gate_leaves X I T F opens Z C c t u hs ht) w) d))
          (leaves_result (leaves_result (leaves_result e u) w) d)) (Ends.and (taken_parsed X I T F opens Z C c t u w d) (served_grows _ d)))
        (fun r ⟨⟨⟨⟨W', z₁, hs', hk'⟩, nm, ht', _⟩, e⟩, tp, gr⟩ _ sub' => ?_)
        (sub.trans fun y hy => ⟨product_subset_product_right (labels_mono _ Subset.rfl a) hy.1, hy.2⟩)
      · obtain ⟨x, -, p, q⟩ := hg n (seed_mem (e ▸ (mem_product.1 hz).2))
        exact ⟨x, p, gr _ _ q⟩
      · have hp' : ∀ x ∈ s ∪ (Top.taken c r.1.1.1.1).toFinset, (X.parse x).isSome := fun x hx =>
          (mem_union.1 hx).elim (hp x) fun h => tp x (Option.mem_toFinset.1 h)
        let g' (n : E.Dg) : Option E.Name := if h : n ∉ W ∧ n ∈ W' then some (hk' n h.2).choose else g n
        have old {n} (h : n ∈ W) : g' n = g n := dif_neg fun k => k.1 h
        refine ih r.1.1.1.1 (h₀ _) (h₁ _) (h₂ _) (h₃ _) r.1.1.1.2 r.1.1.2 r.1.2 r.2 hs' ht' (g := g') (fun n hn => ?_) hp'
          (sub'.trans fun y hy => ⟨product_subset_product (fun x hx => Option.mem_toFinset.2 (nm x (Option.mem_toFinset.1 hx)))
            (labels_mono _ z₁ e) hy.1, fun n U' k => old (seed_mem (k ▸ (mem_product.1 hy.1).2)) ▸ hy.2 n U' k⟩)
        by_cases h : n ∈ W
        · obtain ⟨x, p, q, v⟩ := hg n h
          exact ⟨x, mem_union_left _ p, (old h).trans q, gr _ _ v⟩
        · exact ⟨_, (hk' n hn).choose_spec.1, dif_pos ⟨h, hn⟩, (hk' n hn).choose_spec.2⟩
    by_cases hc : ∃ i x, c = .inr (.stream i (.inl U) x)
    · obtain ⟨i, x, rfl⟩ := hc
      rcases gate_top (RB := RB) T (c := .stream i (.inl U) x) nofun t with ⟨a, e⟩ | ⟨d', f, p, e⟩
      · rw [e]
        exact ih a (h₀ a) (h₁ a) (h₂ a) (h₃ a) t u w d hs ht (fun m hm => let ⟨y, p, q⟩ := hg m hm; ⟨y, mem_union_left _ p, q⟩)
          (fun x hx => hp x (by simpa [Top.taken] using hx))
          (sub.trans fun y hy => ⟨product_subset_product_right (labels_mono _ Subset.rfl subset_union_left) hy.1, hy.2⟩)
      · refine go (insert x V) (subset_insert _ _) (by rintro _ _ ⟨⟩; exact mem_insert_self _ _) ?_
        rw [e]
        cases p
        exact fun r => insert_subset (mem_union_right _ (by simp [Top.under])) subset_union_left
    · exact go V Subset.rfl (fun i x e => absurd ⟨i, x, e⟩ hc) (Ends.mono (Keyed.Proof.Ends.triv _) fun _ _ => subset_union_left)

theorem solver_walks (U : E.Sets) {β : E.Name → ℝ} {γ : S.Other → ℝ} {n o : ℕ} {K K' : ℝ} {A : Joint S P B RB Prop}
    (h₀ : Sums Top.taken β K A ∅) (h₁ : Few Top.taken n A ∅) (h₂ : Few (Top.under U) o A ∅) (h₃ : Sums (Top.under U) γ K' A ∅) :
    Walks (fun _ => True) (Fine X (.inl U) β γ n o K K') (setSolver T X I F opens Z C (.inl U) A) (fun _ => none) ∅ := by
  refine fun k => Walks.map (walks_around _ (fun z : P.Dg × S.short.Label => S.short.keyOf z.2) _ _ _ k ?_ _) _
  rw [show (fun z : P.Dg × S.short.Label => S.short.keyOf z.2 = .inl U) = Under (.inl U) from
    funext fun z => propext ⟨fun h => ⟨⟨U, h⟩, h⟩, And.right⟩, revealed_eq]
  intro s
  show Walks _ _ (aside _ _) _ _
  rw [aside, gated, serve_map, serve_map, serve_map]
  refine Walks.map (Walks.map (Walks.map (served_walks X I T F opens Z C U A h₀ h₁ h₂ h₃ _ _ _ _ (W := ∅) ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
    (fun _ _ h => by cases h) (g := fun _ => none) (fun _ h => absurd h (notMem_empty _))
    (fun _ h => absurd h (notMem_empty _)) (Set.empty_subset _)) _) _) _
  · rcases h with h | h <;> cases h
  · cases h

/-! ## Parts with programs -/
variable (L : Form S P)

/-- The parts of labels that were asked before a clash, each with the program that the table gave. -/
def marks (y : Set ((P.Dg × S.short.Label) × Y.Table)) : Set L.Piece :=
  {l | ∃ z u i, (z, u) ∈ y ∧ ¬ Hashing.Table.Clash u ∧ l = (L.π.part z i, Hashing.Table.owner X u z.2)}

theorem lands_sizing {ok} {D : Solving S P α} {u y} (h : Walks (fun _ => True) ok D u y) {t : Finset L.Piece} (ht : ↑t ⊆ marks X L y) :
    Lands (fun _ => True) (fun t => ∃ y, ok y ∧ ↑t ⊆ marks X L y) (D.serve (L.sizing X) u) t := by
  induction D generalizing u y t with
  | ret a => exact ⟨y, h, ht⟩
  | draw p k ih => exact fun b => ih b (h b) ht
  | ask c k ih =>
    rcases c with x | z
    · rcases e : u x with _ | v
      · simp only [Prog.serve, Form.sizing, noting, e]
        exact fun r => ih r (h r fun v c => nomatch e.symm.trans c) ht
      · have := h v fun w c => Option.some.inj (c.symm.trans e)
        rw [← e, up_same] at this
        simp only [Prog.serve, Form.sizing, noting, e]
        exact ih v this ht
    · simp only [Walks, if_true] at h
      have sub : marks X L y ⊆ marks X L (insert (z, u) y) := fun l ⟨a, b, i, c, d⟩ => ⟨a, b, i, Set.mem_insert_of_mem _ c, d⟩
      rw [Prog.ask_eq, serve_seq, serve_call]
      simp only [Form.sizing]
      split_ifs with c
      · exact ih _ (h _) (ht.trans sub)
      · rw [bind_map_left]
        exact lands_all (J := marks X L (insert (z, u) y)) _ _ (fun i => ⟨z, u, i, Set.mem_insert _ _, c, rfl⟩)
          (fun v s hs => ih _ (h _) hs) (ht.trans sub)

/-- The program of a label, by the inputs that g gives. -/
def markOf (g : E.Dg → Option E.Name) : S.short.Label → Option E.Program
  | .inl (.seed n _) => ((g n).bind X.parse).map (·.prog)
  | _ => none

/-- The parts of the labels in s with these programs. -/
def markedParts (g : E.Dg → Option E.Name) (s : Finset (P.Dg × S.short.Label)) : Finset L.Piece :=
  (s.sigma fun z => (univ : Finset (Fin (L.π.count z)))).image fun x => (L.π.part x.1 x.2, markOf X g x.1.2)

theorem marks_sub {g m a W} {V : Finset S.Other} {y} (h : y ⊆ Tagged (P := P) g m a W V) :
    marks X L y ⊆ markedParts X L g (m.toFinset ×ˢ labels a W V) := by
  rintro _ ⟨z, u, i, hz, c, rfl⟩
  refine mem_coe.2 (mem_image.2 ⟨⟨z, i⟩, mem_sigma.2 ⟨(h hz).1, mem_univ _⟩, Prod.ext rfl ?_⟩)
  obtain ⟨n, (⟨r, U⟩ | _ | _ | _ | _) | _⟩ := z
  · obtain ⟨x, p, q⟩ := (h hz).2 r U rfl
    refine Eq.trans ?_ (owner_eq (S := S) (X := X) c q U).symm
    simp only [markOf, p, Option.bind_some]
  all_goals rfl

theorem marked_one {g s b o o'} (h : (b, o) ∈ markedParts X L g s) (h' : (b, o') ∈ markedParts X L g s) : o = o' := by
  obtain ⟨x, -, e⟩ := mem_image.1 h
  obtain ⟨x', -, e'⟩ := mem_image.1 h'
  obtain rfl : x = x' := L.π.apart ((congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)
  exact (congrArg Prod.snd e).symm.trans (congrArg Prod.snd e')

theorem card_marked (g s) : #(markedParts X L g s) ≤ L.parts * #s := by
  refine card_image_le.trans ?_
  rw [card_sigma, mul_comm]
  exact sum_le_card_nsmul _ _ _ fun z _ => by simpa using L.count z

theorem sum_marked (N : L.Rules) (g s) : ∑ l ∈ markedParts X L g s, N.cost l = ∑ z ∈ s, L.costFor N (markOf X g z.2) z := by
  rw [markedParts, sum_image fun x _ y _ h => L.π.apart (congrArg Prod.fst h), sum_sigma]
  rfl

variable {X L} {N : L.Rules}

omit [E.Chosen] in
theorem rule_nonneg (h : N.Rare) (b : L.Piece) : 0 ≤ N.cost b := by
  unfold Probes.cost
  split_ifs with e
  · have a : 0 ≤ N.beyond := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (h ⟨b, e⟩)) (Nat.cast_pos.2 (@Fintype.card_pos _ (_) _))
    rw [← Nat.cast_choose_two]
    positivity
  · exact le_rfl

omit [E.Chosen] in
theorem Gives.inj {g} {d : Y.Table} {s W} (h : Gives g d s W) : Set.InjOn g W := fun n a n' b e => by
  obtain ⟨x, -, p, q⟩ := h n a
  obtain ⟨x', -, p', q'⟩ := h n' b
  obtain rfl : x = x' := Option.some.inj (p.symm.trans (e.trans p'))
  exact Option.some.inj (q.symm.trans q')

omit [E.Chosen] in
theorem Gives.sub {g} {d : Y.Table} {s W} (h : Gives g d s W) : W.image g ⊆ s.image some :=
  image_subset_iff.2 fun n hn => let ⟨x, a, p, _⟩ := h n hn; mem_image.2 ⟨x, a, p.symm⟩

theorem labels_price {β γ} (p : L.SparesFor X N β γ) {g} {d : Y.Table} {s W} (h : Gives g d s W) (hp : ∀ x ∈ s, (X.parse x).isSome)
    (m : Option P.Dg) (U : E.Sets) (V : Finset S.Other) :
    ∑ z ∈ m.toFinset ×ˢ labels (.inl U) W V, L.costFor N (markOf X g z.2) z ≤
      ∑ x ∈ s, ((X.parse x).map fun y => β y.prog).getD 0 + ∑ x ∈ V, γ x := by
  have pos (o z) : 0 ≤ L.costFor N o z := sum_nonneg fun _ _ => rule_nonneg p.rare _
  have one (m : P.Dg) : ∑ z ∈ {m} ×ˢ labels (.inl U) W V, L.costFor N (markOf X g z.2) z ≤
      ∑ x ∈ s, ((X.parse x).map fun y => β y.prog).getD 0 + ∑ x ∈ V, γ x := by
    rw [sum_product, sum_singleton]
    refine (le_add_of_nonneg_right (sum_nonneg fun _ _ => pos _ _)).trans (sum_union_inter.le.trans (add_le_add ?_ ?_))
    · have e : seedLabels S.short (.inl U) W = W.image fun n => (.inl (.seed n U) : S.short.Label) := by
        ext l
        simp only [seedLabels, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨n, a, _, b, c⟩ => ⟨n, a, by cases c; exact b.symm⟩, fun ⟨n, a, b⟩ => ⟨n, a, U, b.symm, rfl⟩⟩
      rw [e, sum_image fun x _ y _ e => by cases e; rfl]
      refine (sum_le_sum (g := fun n => (((g n).bind X.parse).map fun y => β y.prog).getD 0) fun n hn => ?_).trans
        (((sum_image (f := fun x : Option E.Name => ((x.bind X.parse).map fun y => β y.prog).getD 0) h.inj).symm.trans_le
          (sum_le_sum_of_subset_of_nonneg h.sub fun x hx _ => ?_)).trans_eq (sum_image fun _ _ _ _ => Option.some.inj))
      · obtain ⟨x, a, b, -⟩ := h n hn
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hp x a)
        simp only [markOf, b, hy, Option.bind_some, Option.map_some, Option.getD_some]
        exact p.name _ y hy m n U
      · obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hp x hx')
        rw [Option.bind_some, hy]
        exact (pos _ _).trans (p.name _ y hy m (Classical.arbitrary _) U)
    · exact (sum_image (g := fun x : S.Other => (.inr (.inl U, x) : S.short.Label)) fun x _ y _ e => by cases e; rfl).le.trans
        (sum_le_sum fun x _ => p.other m U x)
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pos _ _) (one (m.getD (Classical.arbitrary _)))
  exact product_subset_product_left (by cases m <;> simp)
end Names
open Names

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B : Type} {RB : B → Type}
  (T : Serves E S.short P) (X : E.Profile) (I : Intake E) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (C : Finset E.Sets) {L : Form S P} {N : L.Rules}

/-- The solver for a hidden seed asks for few long parts, each with one program, and their prices sum to at most the bound. -/
theorem sized_few {β γ} (p : L.SparesFor X N β γ) {A : Joint S P B RB Prop} {n o V W} (h : L.BringsFor X C N β γ A n o V W) {U} (hU : U ∈ C) :
    Few (longAsked fun l : L.Piece => L.long l.1) (L.parts * (n + o))
      (Prod.fst <$> (setSolver T X I L.fn opens Z C (.inl U) A).serve (L.sizing X) fun _ => none) ∅ ∧
    Sums (longAsked fun l : L.Piece => L.long l.1) N.cost (V + W)
      (Prod.fst <$> (setSolver T X I L.fn opens Z C (.inl U) A).serve (L.sizing X) fun _ => none) ∅ ∧
    Stable (Prod.fst <$> (setSolver T X I L.fn opens Z C (.inl U) A).serve (L.sizing X) fun _ => none) fun _ => none := by
  have (y : Y.Raw) : Nonempty (Y.Ans y) := (Y.law y).support_nonempty.to_type
  have k := (lands_sizing X L (solver_walks X I T L.fn opens Z C U h.2.1 h.1 (h.2.2.1 U hU).1 (h.2.2.1 U hU).2) (t := ∅) (by simp)).map Prod.fst
  have k' := k.weaken (long := fun l : L.Piece => L.long l.1) Subset.rfl
  refine ⟨k'.few ?_, k'.sums ?_, k.stable ?_ nofun⟩
  · rintro t ⟨t', ⟨y, ⟨g, d, s, m, W', V', a, -, b, -, c, -, e⟩, f⟩, sub⟩
    refine (card_le_card (sub.trans (coe_subset.1 (f.trans (marks_sub X L e))))).trans ((card_marked ..).trans (Nat.mul_le_mul_left _ ?_))
    exact Ok.card (γ := fun _ => 0) (K := 0) ⟨m, W', V', ((card_image_of_injOn a.inj).symm.trans_le ((card_le_card a.sub).trans card_image_le)).trans b, c, by simp, Subset.rfl⟩
  · rintro t ⟨t', ⟨y, ⟨g, d, s, m, W', V', a, hp, -, b, -, c, e⟩, f⟩, sub⟩
    refine (sum_le_sum_of_subset_of_nonneg (sub.trans (coe_subset.1 (f.trans (marks_sub X L e)))) fun _ _ _ => rule_nonneg p.rare _).trans ?_
    rw [sum_marked]
    exact (labels_price p a hp m U V').trans (add_le_add b c)
  · rintro t ⟨y, ⟨g, d, s, m, W', V', -, -, -, -, -, -, e⟩, f⟩ l a b ha hb
    exact marked_one X L (f.trans (marks_sub X L e) ha) (f.trans (marks_sub X L e) hb)

end SeedEngine.Specified.Proof
