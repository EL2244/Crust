import SeedEngine.Specified.Proof.CipherNamesTools
/-! Behind the table of answers a solver asks for one label of a seed for each name that is taken and each label of another step. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open SeedEngine.Setting (asks Few)
open Setup.Setting (Serves Gate Look Draw hiddenSets)
open Setup.Proof (calls_fetch)
open Setup.Proof.Sets (serve_none leaves_result Held)
open Keyed.Proof (Named Going seedLabels Ends.bind Ends.seq Ends.map Ends.map' Ends.via Ends.mono Ends.and)
open Common.Prog (Calls)
open Join JoinSets
namespace Names

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α : Type} {RB : B → Type}
  (X : E.Profile) (I : Intake E)

/-- A start is refused, or it asks for the name first and is taken. -/
theorem start_shape {W : Finset E.Dg} (i x priv) {s : E.Real} (hs : Named W s) : asks X (.start i x priv) s = pure (none, s) ∨
    ∃ q : E.Dg → E.Asking _, asks X (.start i x priv) s = .ask (.inl (.name x)) q ∧
      ∀ n, Common.Leaves (fun r => r.1.isSome ∧ Named (insert n W) r.2) (q n) := by
  simp only [asks, Setting.engine]
  rcases X.parse x with _ | y
  · exact .inl rfl
  · dsimp only
    split_ifs
    · refine .inr ⟨_, rfl, fun n => Ends.seq (Setting.reading i y.prog fun u => ∃ v, u = .join n i v) fun t => ⟨rfl, fun j k L h => ?_, fun j k z h => mem_insert_of_mem (hs.2 j k z h)⟩⟩
      by_cases e : j = i ∧ k = s.count i
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Setting.put, update_self] at h
        rcases h with h | h <;> cases h
        exact mem_insert_self _ _
      · refine mem_insert_of_mem (hs.1 j k L ?_)
        by_cases d : j = i
        · subst d
          simpa only [Setting.put, update_self, update_of_ne (fun h => e ⟨rfl, h⟩)] using h
        · simpa only [Setting.put, update_of_ne d] using h
    · exact .inl rfl

variable (T : Serves E S.short P) (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (C : Finset E.Sets)

/-- Each name in W is the answer of the table to an input in s. -/
def Knows (t : (y : Y.Raw) → Option (Y.Ans y)) (s : Finset E.Name) (W : Finset E.Dg) : Prop := ∀ n ∈ W, ∃ x ∈ s, t (.inl x) = some n

omit [E.Chosen] in
theorem Knows.card {t : (y : Y.Raw) → Option (Y.Ans y)} {s W} (h : Knows t s W) : #W ≤ #s :=
  (card_le_card (t := s.image fun x => ((t (.inl x) : Option E.Dg)).getD (Classical.arbitrary _)) fun n hn =>
    let ⟨x, a, b⟩ := h n hn; mem_image.2 ⟨x, a, by rw [b]; rfl⟩).trans card_image_le

/-- One call of the environment through all layers. -/
abbrev layered (c : (B ⊕ P.Look) ⊕ Top S P) (t : Gate E P) (u : (Z.σ × P.Func) × E.Real) (w) (d) :=
  (((gate (RB := RB) T c t).serve (both X I T F opens Z C) u).serve (keeps (Draw.law P)) w).serve noting d

theorem named_layered (c t) (u : (Z.σ × P.Func) × E.Real) (w d) {W : Finset E.Dg} {s} (hs : Named W u.2) (ht : Held t u.1.2)
    (hk : Knows d s W) : Common.Leaves (fun r => ∃ W', W ⊆ W' ∧ Named W' r.1.1.2.2 ∧ Knows r.2 (s ∪ (Top.taken c r.1.1.1.1).toFinset) W')
      (layered X I T F opens Z C c t u w d) := by
  have old {d'} (g : Grows d d') (s') : Knows d' (s ∪ s') W := fun n hn =>
    let ⟨x, a, b⟩ := hk n hn; ⟨x, mem_union_left _ a, g _ _ b⟩
  have same (h : Common.Leaves (fun r => Named W r.2.2) ((gate (RB := RB) T c t).serve (both X I T F opens Z C) u)) :
      Common.Leaves (fun r => ∃ W', W ⊆ W' ∧ Named W' r.1.1.2.2 ∧ Knows r.2 (s ∪ (Top.taken c r.1.1.1.1).toFinset) W')
        (layered X I T F opens Z C c t u w d) :=
    Ends.mono (Ends.and (leaves_result (leaves_result h w) d) (served_grows _ d)) fun r k => ⟨W, Subset.rfl, k.1, old k.2 _⟩
  by_cases hc : ∃ i x priv, c = .inr (.run (.start i x priv))
  · obtain ⟨i, x, priv, rfl⟩ := hc
    have e (g) (hg : step X I S (fun z => (.ask (.inl (.inl z)) .ret : Open S P _))
          (fun j l => (t.runs j).elim (pure (Classical.arbitrary _)) (request T F C u.1.2 j · l)) (.start i x priv) u.2 =
          (asks X (.start i x priv) u.2).via g) :
        (gate (RB := RB) T (.inr (.run (.start i x priv))) t).serve (both X I T F opens Z C) u =
          ((fun r => (r.1, u.1, r.2)) <$> (asks X (.start i x priv) u.2).via g) >>= fun r => pure ((r.1, t), r.2) := by
      rw [← hg]; rfl
    rcases start_shape X i x priv hs with h | ⟨q, h, k⟩
    · refine same ?_
      rw [e _ rfl, h]
      exact hs
    · refine Ends.mono (Ends.and ?_ (served_grows _ d)) fun r (⟨⟨n, a, b⟩, g⟩ :
        (∃ n : E.Dg, (r.1.1.1.1.isSome ∧ Named (insert n W) r.1.1.2.2) ∧ r.2 (.inl x) = some n) ∧ _) =>
          ⟨insert n W, subset_insert _ _, a.2, fun m hm => ?_⟩
      · unfold layered
        rw [e _ rfl, h]
        refine served_first (y := .inl x) (Z := fun (n : E.Dg) (r : ((Option (E.Dg × (E.H → E.Mac)) × Gate E P) × (Z.σ × P.Func) × E.Real) × _) =>
          r.1.1.1.isSome ∧ Named (insert n W) r.1.2.2) (fun n => ?_) d
        exact leaves_result (Z := fun r : (Option (E.Dg × (E.H → E.Mac)) × Gate E P) × (Z.σ × P.Func) × E.Real =>
          r.1.1.isSome ∧ Named (insert n W) r.2.2) (Ends.bind (Ends.map' (P' := fun r : Option (E.Dg × (E.H → E.Mac)) × (Z.σ × P.Func) × E.Real =>
            r.1.isSome ∧ Named (insert n W) r.2.2) (Ends.via (k n) _) fun _ => id) fun _ => id) w
      · rcases mem_insert.1 hm with rfl | hm
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 a.1
          exact ⟨x, mem_union_right _ (by rw [hv]; exact Option.mem_toFinset.2 rfl), b⟩
        · exact old g _ m hm
  · refine same (Ends.mono (gate_leaves X I T F opens Z C c t u hs ht) fun r ⟨_, _, W', a, b, k⟩ => ?_)
    have : Top.mark starts c = false := by
      rcases c with c | c | _ | _ | _ | _ | _ <;> try rfl
      cases c <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hc
    rw [this] at b
    exact eq_of_subset_of_card_le a b ▸ k

/-- The labels under the key a: its seed under the names in W, and the labels of other steps in V. -/
def labels (a : E.KeyName) (W : Finset E.Dg) (V : Finset S.Other) : Finset S.short.Label :=
  seedLabels S.short a W ∪ V.image fun x => .inr (a, x)

theorem labels_mono (a : E.KeyName) {W W' : Finset E.Dg} {V V' : Finset S.Other} (h : W ⊆ W') (h' : V ⊆ V') :
    labels a W V ⊆ labels (S := S) a W' V' := union_subset_union (Keyed.Proof.seedLabels_mono a h) (image_subset_image h')

/-- The labels of seeds under the key a. -/
def Under (a : E.KeyName) (z : P.Dg × S.short.Label) : Prop := S.OfSeed z.2 ∧ S.short.keyOf z.2 = a

theorem seeded_layered (a : E.KeyName) (c t) (u : (Z.σ × P.Func) × E.Real) (w d) {W : Finset E.Dg} {V : Finset S.Other} (hs : Named W u.2)
    (ht : Held t u.1.2) (hV : ∀ i x, c = .inr (.stream i a x) → x ∈ V) :
    (layered X I T F opens Z C c t u w d).Calls (Sum.elim (fun _ => false) fun z => Under a z ∧ z ∉ t.name.toFinset ×ˢ labels a W V) 0 := by
  refine served_none (serve_none (fun x w e => ?_) ((gate_seeded X I T F opens Z C a c t u hs ht (L := labels a W V ∪ extra c)
    (subset_union_left.trans subset_union_left) subset_union_right).of_le (o₁ := Sum.elim (Sum.elim (fun _ => false) fun z =>
      Under a z ∧ z ∉ t.name.toFinset ×ˢ labels a W V) fun _ => false) ?_) w) d
  · rcases x with x | z
    · exact (Calls.call_zero (by cases x; exacts [rfl, by simpa using e]) 0).map
    · exact calls_fetch (Draw.law P) z w _
  · rintro ((y | z) | y)
    · exact id
    · simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq, mem_product, mem_union]
      refine fun h => ⟨h.1, fun k => h.2 ⟨k.1, k.2.elim id fun e => ?_⟩⟩
      rcases c with c | c | _ | _ | ⟨i, b, x⟩ | _ | _ <;> try exact absurd e (notMem_empty _)
      obtain ⟨n, l⟩ := z
      cases mem_singleton.1 e
      cases h.1.2
      exact mem_union_right _ (mem_image_of_mem _ (hV i x rfl))
    · exact id

/-- The sets of labels at the end of a path. -/
def Ok (a : E.KeyName) (γ : S.Other → ℝ) (n o : ℕ) (K : ℝ) (s : Finset (P.Dg × S.short.Label)) : Prop :=
  ∃ (m : Option P.Dg) (W : Finset E.Dg) (V : Finset S.Other), #W ≤ n ∧ #V ≤ o ∧ ∑ x ∈ V, γ x ≤ K ∧ s ⊆ m.toFinset ×ˢ labels a W V

theorem served_lands (U : E.Sets) {γ : S.Other → ℝ} {n o : ℕ} {K : ℝ} (A : Joint S P B RB α) {s V} (h₁ : Few Top.taken n A s)
    (h₂ : Few (Top.under U) o A V) (h₃ : Sums (Top.under U) γ K A V) (t) (u : (Z.σ × P.Func) × E.Real) (w d) {W : Finset E.Dg}
    (hs : Named W u.2) (ht : Held t u.1.2) (hk : Knows d s W) {r} (sub : r ⊆ t.name.toFinset ×ˢ labels (.inl U) W V) :
    Lands (Under (.inl U)) (Ok (.inl U) γ n o K)
      ((((A.serve (gate T) t).serve (both X I T F opens Z C) u).serve (keeps (Draw.law P)) w).serve noting d) r := by
  induction A generalizing s V t u w d W r with
  | ret x => exact ⟨_, W, V, hk.card.trans h₁, h₂, h₃, sub⟩
  | draw l k ih => exact fun b => ih b (h₁ b) (h₂ b) (h₃ b) t u w d hs ht hk sub
  | ask c k ih =>
    rw [show (Prog.ask c k).serve (gate T) t = gate T c t >>= fun r => (k r.1).serve (gate T) r.2 from rfl, serve_seq, serve_seq, serve_seq]
    have go (V') (a : V ⊆ V') (b : ∀ i x, c = .inr (.stream i (.inl U) x) → x ∈ V')
        (e : Common.Leaves (fun r => V' ⊆ V ∪ (Top.under U c r.1).toFinset) (gate (RB := RB) T c t)) :=
      lands_bind (ok := Ok (.inl U) γ n o K) ((seeded_layered X I T F opens Z C (.inl U) c t u w d hs ht b).of_le
          fun x => by cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq, imp_self])
        (Ends.and (Ends.and (named_layered X I T F opens Z C c t u w d hs ht hk)
          (leaves_result (leaves_result (gate_leaves X I T F opens Z C c t u hs ht) w) d))
          (leaves_result (leaves_result (leaves_result e u) w) d))
        (fun r ⟨⟨⟨W', z₁, hs', hk'⟩, nm, ht', _⟩, e⟩ _ sub' => ih r.1.1.1.1 (h₁ _) (h₂ _) (h₃ _) r.1.1.1.2 r.1.1.2 r.1.2 r.2 hs' ht' hk'
          (sub'.trans (product_subset_product (fun x hx => Option.mem_toFinset.2 (nm x (Option.mem_toFinset.1 hx))) (labels_mono _ z₁ e))))
        (sub.trans (product_subset_product_right (labels_mono _ Subset.rfl a)))
    by_cases hc : ∃ i x, c = .inr (.stream i (.inl U) x)
    · obtain ⟨i, x, rfl⟩ := hc
      rcases gate_top (RB := RB) T (c := .stream i (.inl U) x) nofun t with ⟨a, e⟩ | ⟨d', f, p, e⟩
      · rw [e]
        exact ih a (h₁ a) (h₂ a) (h₃ a) t u w d hs ht (fun m hm => let ⟨y, p, q⟩ := hk m hm; ⟨y, mem_union_left _ p, q⟩)
          (sub.trans (product_subset_product_right (labels_mono _ Subset.rfl subset_union_left)))
      · refine go (insert x V) (subset_insert _ _) (by rintro _ _ ⟨⟩; exact mem_insert_self _ _) ?_
        rw [e]
        cases p
        exact fun r => insert_subset (mem_union_right _ (by simp [Top.under])) subset_union_left
    · exact go V Subset.rfl (fun i x e => absurd ⟨i, x, e⟩ hc) (Ends.mono (Keyed.Proof.Ends.triv _) fun _ _ => subset_union_left)

theorem solver_lands (U : E.Sets) {γ : S.Other → ℝ} {n o : ℕ} {K : ℝ} {A : Joint S P B RB Prop} (h₁ : Few Top.taken n A ∅)
    (h₂ : Few (Top.under U) o A ∅) (h₃ : Sums (Top.under U) γ K A ∅) :
    Lands (fun z => S.OfSeed z.2) (Ok (.inl U) γ n o K) (tableSolver T X I opens Z C F (.inl U) A) ∅ := by
  refine lands_toKey _ (fun z : P.Dg × S.short.Label => S.short.keyOf z.2) _ _ _ ?_
  rw [noted, revealed_eq]
  refine Lands.map (fun s => ?_) _
  show Lands _ _ (Prog.serve noting (aside _ _) _) _
  rw [aside, gated, serve_map, serve_map, serve_map, serve_map, serve_map, serve_map]
  refine Lands.map (Lands.map (Lands.map (served_lands X I T F opens Z C U A h₁ h₂ h₃ _ _ _ _ (W := ∅) ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
    (fun _ _ h => by cases h) (fun _ h => absurd h (notMem_empty _)) (empty_subset _)) _) _) _
  · rcases h with h | h <;> cases h
  · cases h

/-! ## Counts and prices -/
section Price
variable {L : Form S P} {N : Probes L.counter}

omit [E.Chosen] in
theorem cost_nonneg (h : N.Rare) (b : L.π.B) : 0 ≤ N.cost b := by
  unfold Probes.cost
  split_ifs with e
  · have a : 0 ≤ N.beyond := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (h ⟨b, e⟩)) (Nat.cast_pos.2 (@Fintype.card_pos _ (_) _))
    rw [← Nat.cast_choose_two]
    positivity
  · exact le_rfl

omit [E.Chosen] in
theorem label_nonneg (h : N.Rare) (z) : 0 ≤ L.cost N z := sum_nonneg fun _ _ => cost_nonneg h _

theorem Ok.card {k γ n o K} {s : Finset (P.Dg × S.short.Label)} (h : Ok k γ n o K s) : #s ≤ n + o := by
  obtain ⟨m, W, V, a, b, -, sub⟩ := h
  refine (card_le_card sub).trans ((card_product _ _).trans_le ?_)
  refine le_trans (b := #(labels k W V)) (by cases m <;> simp) ((card_union_le _ _).trans ?_)
  exact add_le_add ((Keyed.Proof.card_seedLabels _ W).trans a) (card_image_le.trans b)
end Price

theorem Ok.sum {X : E.Profile} {L : Form S P} {N : Probes L.counter} {β γ n o K} (p : L.Spares X N β γ) {U : E.Sets}
    {s : Finset (P.Dg × S.short.Label)} (h : Ok (.inl U) γ n o K s) : ∑ z ∈ s, L.cost N z ≤ n * β + K := by
  obtain ⟨m, W, V, a, -, c, sub⟩ := h
  have pos := label_nonneg p.rare
  have one (m : P.Dg) : ∑ z ∈ {m} ×ˢ labels (.inl U) W V, L.cost N z ≤ n * β + K := by
    rw [sum_product, sum_singleton]
    refine (le_add_of_nonneg_right (sum_nonneg fun _ _ => pos _)).trans (sum_union_inter.le.trans (add_le_add ?_ ?_))
    · refine (sum_le_card_nsmul _ _ β fun l hl => ?_).trans ?_
      · obtain ⟨r, -, U', rfl, -⟩ := (mem_filter.1 hl).2
        exact p.name m r U'
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Keyed.Proof.card_seedLabels _ W).trans a)
          ((pos _).trans (p.name m (Classical.arbitrary _) U))
    · exact (sum_image (g := fun x : S.Other => (.inr (.inl U, x) : S.short.Label)) fun x _ y _ e => by cases e; rfl).le.trans
        ((sum_le_sum fun x _ => p.other m U x).trans c)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (sub.trans ?_) fun _ _ _ => pos _) (one (m.getD (Classical.arbitrary _)))
  exact product_subset_product_left (by cases m <;> simp)
end Names
open Names

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B : Type} {RB : B → Type}
  (T : Serves E S.short P) (X : E.Profile) (I : Intake E) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (C : Finset E.Sets) {L : Form S P} {N : Probes L.counter}

/-- The solver for a hidden seed asks for few long parts, and their prices sum to at most the bound. -/
theorem table_few {β γ} (p : L.Spares X N β γ) {A : Joint S P B RB Prop} {n o W} (h : L.Brings C N γ A n o W) {U} (hU : U ∈ C) :
    Few (longAsked L.long) (L.parts * (n + o)) ((tableSolver T X I opens Z C L.fn (.inl U) A).via L.π.asking) ∅ ∧
    Sums (longAsked L.long) N.cost (n * β + W) ((tableSolver T X I opens Z C L.fn (.inl U) A).via L.π.asking) ∅ := by
  have k := lands_asking L.π (long' := L.long) L.seeds
    (solver_lands X I T L.fn opens Z C U h.1 (h.2.1 U hU).1 (h.2.1 U hU).2) (empty_subset _)
  refine ⟨k.few fun t ⟨s, a, b⟩ => (card_le_card b).trans ((card_partsOf _ L.count s).trans (Nat.mul_le_mul_left _ a.card)),
    k.sums fun t ⟨s, a, b⟩ => (sum_le_sum_of_subset_of_nonneg b fun _ _ _ => cost_nonneg p.rare _).trans ?_⟩
  rw [sum_partsOf]
  exact a.sum p

/-- The solver for another key asks for no long part. -/
theorem table_none (A : Joint S P B RB Prop) (a) :
    Few (longAsked L.long) 0 ((tableSolver T X I opens Z C L.fn (.inr a) A).via L.π.asking) ∅ ∧
    Sums (longAsked L.long) N.cost 0 ((tableSolver T X I opens Z C L.fn (.inr a) A).via L.π.asking) ∅ := by
  have kc := Keyed.Proof.keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × S.short.Label) => L.fn z.1 k z.2) (fun z => S.short.keyOf z.2) ∅
    (hiddenSets C) (.inr a) (noted (revealed T X I L.fn opens Z C A)) 0
  have z : Lands (fun z => S.OfSeed z.2) (· = ∅) (tableSolver T X I opens Z C L.fn (.inr a) A) ∅ := lands_none (kc.1.of_le fun x => by
    rcases x with y | ⟨m, l⟩
    · simp
    · simp only [Sum.elim_inr, decide_eq_true_eq]
      rintro ⟨U, k⟩ e
      cases k.symm.trans e)
  have k := lands_asking L.π (long' := L.long) L.seeds z (empty_subset _)
  refine ⟨k.few ?_, k.sums ?_⟩ <;> rintro t ⟨s, rfl, b⟩ <;> obtain rfl : t = ∅ := subset_empty.1 b <;> simp

end SeedEngine.Specified.Proof
