import Graupel.Flat.Proof.Last.Moves
import Graupel.Flat.Proof.Last.Algebra
/-! # The last lock secret: each sample serves one lock -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
variable {t t' : Trials} {s : Late}
/-- No further attempt starts at the position p of a block with the identifier id. -/
def Taken (t : Trials) (id : Seed) (p : Fin 7) : Prop := ∀ no b, t.blocks[no]? = some b → b.1 = id → (no, p) ∈ t.used
/-- What holds while no identifier repeats. -/
structure Good (t : Trials) (s : Late) : Prop where
  keys : ∀ b ∈ t.blocks, s.keys b.1 = some (gateKey b.2.1)
  apart : (t.blocks.map (·.1)).Nodup
  held : ∀ τ d, live (t.stage τ) = some d → (∃ gk, s.keys d.id = some gk ∧ gk d.k = d.gk) ∧ Taken t d.id d.k
  alone : ∀ τ τ' d d', live (t.stage τ) = some d → live (t.stage τ') = some d' → d.id = d'.id → d.k = d'.k → τ = τ'
  told : ∀ τ μ d, t.stage τ = .told μ d → d.report.Formed
  fits : ∀ z X y, s.read z = some (X, some y) → ∃ gk, s.keys z.1 = some gk ∧ Fits (gk z.2.1 - z.2.2.key) X y
  spent : ∀ z X, s.read z = some (X, none) → z.2.2.Formed →
    Taken t z.1 z.2.1 ∧ ∀ τ d, live (t.stage τ) = some d → d.id = z.1 → d.k ≠ z.2.1
/-- F holds each identifier that the state names. -/
def Covers (F : Finset Seed) (s : Late) : Prop := (∀ id, s.keys id ≠ none → id ∈ F) ∧ ∀ z, s.read z ≠ none → z.1 ∈ F
theorem Good.shrinks (g : Good t s) (h : Shrinks t t') : Good t' s := by
  have taken {id p} (e : Taken t id p) : Taken t' id p := by rwa [Taken, h.blocks, h.used]
  refine ⟨h.blocks ▸ g.keys, h.blocks ▸ g.apart, fun τ d' e => ?_, fun τ τ' d d' e e' i p => ?_,
    fun τ μ d e => (h.told τ μ d e).elim id (g.told τ μ d), g.fits, fun z X e f => ⟨taken (g.spent z X e f).1, fun τ d' e' => ?_⟩⟩
  · obtain ⟨d, l, a, b, c⟩ := h.data τ d' e
    rw [a, b, c]; exact ⟨(g.held τ d l).1, taken (g.held τ d l).2⟩
  · obtain ⟨c, l, a, b, -⟩ := h.data τ d e
    obtain ⟨c', l', a', b', -⟩ := h.data τ' d' e'
    exact g.alone τ τ' c c' l l' (by rw [← a, ← a', i]) (by rw [← b, ← b', p])
  · obtain ⟨d, l, a, b, -⟩ := h.data τ d' e'
    rw [a, b]; exact (g.spent z X e f).2 τ d l
theorem Good.index (g : Good t s) {i j : ℕ} {b b' : Named} (h : t.blocks[i]? = some b) (h' : t.blocks[j]? = some b')
    (e : b.1 = b'.1) : i = j := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 h'
  refine (List.Nodup.getElem_inj_iff g.apart (i := i) (j := j) (hi := by simpa using l) (hj := by simpa using l')).1 ?_
  simpa using e
theorem Good.starts (g : Good t s) (h : Starts t t') : Good t' s := by
  obtain ⟨blocks, τ, no, b, d, hb, new, i, gk, used, stage⟩ := h
  have taken {id p} (e : Taken t id p) : Taken t' id p := fun n c hc ec => by
    rw [used]; exact List.mem_cons_of_mem _ (e n c (blocks ▸ hc) ec)
  have cases {τ' d'} (e : live (t'.stage τ') = some d') : τ' = τ ∧ d' = d ∨ τ' ≠ τ ∧ live (t.stage τ') = some d' := by
    rw [stage] at e
    by_cases c : τ' = τ
    · subst c; rw [update_self] at e; exact .inl ⟨rfl, (Option.some.inj e).symm⟩
    · rw [update_of_ne c] at e; exact .inr ⟨c, e⟩
  have free {id p} (e : Taken t id p) (a : d.id = id) : d.k ≠ p := fun c => new (c ▸ e no b hb (i ▸ a))
  refine ⟨blocks ▸ g.keys, blocks ▸ g.apart, fun τ' d' e => ?_, fun τ₁ τ₂ d₁ d₂ e₁ e₂ a c => ?_, fun τ' μ d' e => ?_, g.fits,
    fun z X e f => ⟨taken (g.spent z X e f).1, fun τ' d' e' => ?_⟩⟩
  · obtain ⟨-, rfl⟩ | ⟨-, l⟩ := cases e
    · refine ⟨⟨_, i ▸ g.keys b (List.mem_of_getElem? hb), gk.symm⟩, fun n c hc ec => ?_⟩
      obtain rfl : n = no := g.index (blocks ▸ hc) hb (ec.trans i)
      rw [used]; exact List.mem_cons_self
    · exact ⟨(g.held τ' d' l).1, taken (g.held τ' d' l).2⟩
  · obtain ⟨rfl, rfl⟩ | ⟨-, l₁⟩ := cases e₁ <;> obtain ⟨h₂, h₂'⟩ | ⟨-, l₂⟩ := cases e₂
    · exact h₂.symm
    · exact (free (g.held _ _ l₂).2 a c).elim
    · subst h₂'; exact (free (g.held _ _ l₁).2 a.symm c.symm).elim
    · exact g.alone _ _ _ _ l₁ l₂ a c
  · rw [stage] at e
    by_cases c : τ' = τ
    · subst c; rw [update_self] at e; cases e
    · rw [update_of_ne c] at e; exact g.told τ' μ d' e
  · obtain ⟨-, rfl⟩ | ⟨-, l⟩ := cases e'
    · exact free (g.spent z X e f).1
    · exact (g.spent z X e f).2 τ' d' l

/-! ## Reads of the last stream -/
theorem mem_first {K : Option (Fin 7 → GateKey)} {z : Point} {y} (h : y ∈ (first K z).support) :
    (∃ gk a, K = some gk ∧ y.2 = some a ∧ Fits (gk z.2.1 - z.2.2.key) y.1 a) ∨ y.2 = none ∧ (K = none ∨ ¬ z.2.2.Formed) := by
  rw [first, PMF.mem_support_bind_iff] at h
  obtain ⟨U, -, h⟩ := h
  cases K with
  | none => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .inr ⟨rfl, .inl rfl⟩
  | some gk =>
    dsimp only at h
    split_ifs at h with f
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact .inl ⟨gk, a, rfl, rfl, sown_fits _ _ _⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .inr ⟨rfl, .inr f⟩
/-- A new entry at z keeps the invariant if it meets the two clauses on entries. -/
theorem Good.put (g : Good t s) (z : Point) (y : LastStream × Option Halves)
    (fits : ∀ a, y.2 = some a → ∃ gk, s.keys z.1 = some gk ∧ Fits (gk z.2.1 - z.2.2.key) y.1 a)
    (spent : y.2 = none → z.2.2.Formed → Taken t z.1 z.2.1 ∧ ∀ τ d, live (t.stage τ) = some d → d.id = z.1 → d.k ≠ z.2.1) :
    Good t { s with read := update s.read z (some y) } := by
  refine ⟨g.keys, g.apart, g.held, g.alone, g.told, fun z' X a e => ?_, fun z' X e => ?_⟩ <;> dsimp only at e <;>
    by_cases c : z' = z
  · subst c; rw [update_self] at e; obtain rfl := Option.some.inj e; exact fits a rfl
  · rw [update_of_ne c] at e; exact g.fits z' X a e
  · subst c; rw [update_self] at e; obtain rfl := Option.some.inj e; exact spent rfl
  · rw [update_of_ne c] at e; exact g.spent z' X e
theorem Covers.put {F : Finset Seed} (c : Covers F s) {z : Point} (m : z.1 ∈ F) (y) :
    Covers F { s with read := update s.read z y } := ⟨c.1, fun z' e => by
  by_cases h : z' = z
  · exact h ▸ m
  · exact c.2 z' (by simpa [update_of_ne h] using e)⟩
theorem Covers.mono {F F' : Finset Seed} (c : Covers F s) (h : F ⊆ F') : Covers F' s :=
  ⟨fun i e => h (c.1 i e), fun z e => h (c.2 z e)⟩
theorem mem_look {z : Point} {y} (h : y ∈ (s.look z).support) : y.2.read z = some y.1 ∧ y.2.keys = s.keys ∧
    (Good t s → Good t y.2) ∧ ∀ F, Covers F s → z.1 ∈ F → Covers F y.2 := by
  unfold Late.look at h
  cases e : s.read z with
  | some v => rw [e] at h; obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨e, rfl, id, fun _ c _ => c⟩
  | none =>
    rw [e] at h
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    refine ⟨update_self .., rfl, fun g => g.put z v (fun a ea => ?_) fun ev f => ?_, fun _ c m => c.put m _⟩
    · obtain ⟨gk, a', eK, ea', fit⟩ | ⟨ev, -⟩ := mem_first hv
      · obtain rfl : a' = a := Option.some.inj (ea'.symm.trans ea)
        exact ⟨gk, eK, fit⟩
      · cases ev.symm.trans ea
    · obtain ⟨gk, a', -, ea', -⟩ | ⟨-, eK | nf⟩ := mem_first hv
      · cases ev.symm.trans ea'
      · refine ⟨fun no b hb eb => ?_, fun τ d l ed => ?_⟩
        · cases eK.symm.trans (eb ▸ g.keys b (List.mem_of_getElem? hb))
        · obtain ⟨gk, e', -⟩ := (g.held τ d l).1
          cases eK.symm.trans (ed ▸ e')
      · exact (nf f).elim
/-- An attempt that asks for its lock finds unused samples that fit its key. -/
theorem Good.ready (g : Good t s) {τ μ d y} (h : t.stage τ = .told μ d) (e : s.read (spot d) = some y) :
    ∃ a, y.2 = some a ∧ Fits (d.gk - d.report.key) y.1 a := by
  have l : live (t.stage τ) = some d := by rw [h]; rfl
  obtain ⟨X, _ | a⟩ := y
  · exact ((g.spent _ X e (g.told τ μ d h)).2 τ d l rfl rfl).elim
  · obtain ⟨gk, eK, fit⟩ := g.fits _ X a e
    obtain ⟨gk', eK', e'⟩ := (g.held τ d l).1
    obtain rfl : gk = gk' := Option.some.inj (eK.symm.trans eK')
    exact ⟨a, rfl, e' ▸ fit⟩
theorem Good.spend (g : Good t s) {x : Close} {μ d} (h : t.stage x.τ = .told μ d) (X : LastStream) :
    Good (closed t x μ d) (s.spend (spot d) X) := by
  have l : live (t.stage x.τ) = some d := by rw [h]; rfl
  refine (g.shrinks (shrinks_closed t x μ d)).put _ _ (fun _ e => nomatch e) fun _ _ => ⟨(g.held _ d l).2, fun τ d' e i p => ?_⟩
  change live (update t.stage x.τ .over τ) = _ at e
  by_cases c : τ = x.τ
  · subst c; rw [update_self] at e; cases e
  · rw [update_of_ne c] at e; exact c (g.alone _ _ _ _ e l i p)

/-! ## New blocks -/
theorem noted_old {l : List Named} {id : Seed} (h : id ∉ l.map (·.1)) (K : KeyMap) : noted K l id = K id := by
  induction l generalizing K with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    exact (ih h.2 _).trans (update_of_ne h.1 ..)
theorem noted_new {l : List Named} (nd : (l.map (·.1)).Nodup) {K : KeyMap} (new : ∀ b ∈ l, K b.1 = none) :
    ∀ b ∈ l, noted K l b.1 = some (gateKey b.2.1) := by
  induction l generalizing K with
  | nil => exact fun _ h => nomatch h
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    intro b hb
    obtain rfl | hb := List.mem_cons.1 hb
    · exact (noted_old nd.1 _).trans ((update_self ..).trans (by rw [new b List.mem_cons_self]; rfl))
    · refine ih nd.2 (fun b' h' => ?_) b hb
      exact (update_of_ne (fun e : b'.1 = c.1 => nd.1 (e ▸ List.mem_map_of_mem h')) ..).trans (new b' (List.mem_cons_of_mem _ h'))
theorem Good.grown (g : Good t s) {F : Finset Seed} (c : Covers F s) {l : List Named} (nd : (l.map (·.1)).Nodup)
    (new : ∀ b ∈ l, b.1 ∉ F) : Good (grown t l) ⟨noted s.keys l, s.read⟩ := by
  have old {id} (m : id ∈ F) : noted s.keys l id = s.keys id := noted_old (fun h => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h; exact new b hb m) _
  have keyed {id gk} (e : s.keys id = some gk) : id ∈ F := c.1 id (by simp [e])
  have taken {id p} (m : id ∈ F) (e : Taken t id p) : Taken (Fifth.grown t l) id p := fun no b hb eb => by
    change (t.blocks ++ l)[no]? = _ at hb
    rw [List.getElem?_append] at hb
    split_ifs at hb
    · exact e no b hb eb
    · exact (new b (List.mem_of_getElem? hb) (eb ▸ m)).elim
  refine ⟨fun b hb => ?_, ?_, fun τ d e => ?_, g.alone, g.told, fun z X y e => ?_, fun z X e f => ?_⟩
  · obtain hb | hb := List.mem_append.1 hb
    · exact (old (keyed (g.keys b hb))).trans (g.keys b hb)
    · exact noted_new nd (fun b h => by_contra fun n => new b h (c.1 _ n)) b hb
  · show (List.map _ (t.blocks ++ l)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨g.apart, nd, fun i hi j hj e => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hj
    exact new b' hb' (e ▸ keyed (g.keys b hb))
  · obtain ⟨⟨gk, eK, e'⟩, tk⟩ := g.held τ d e
    exact ⟨⟨gk, (old (keyed eK)).trans eK, e'⟩, taken (keyed eK) tk⟩
  · obtain ⟨gk, eK, fit⟩ := g.fits z X y e
    exact ⟨gk, (old (keyed eK)).trans eK, fit⟩
  · exact ⟨taken (c.2 z (by simp [show s.read z = _ from e])) (g.spent z X e f).1, (g.spent z X e f).2⟩
theorem Covers.grown {F : Finset Seed} (c : Covers F s) (l : List Named) :
    Covers (F ∪ (l.map (·.1)).toFinset) ⟨noted s.keys l, s.read⟩ := by
  refine ⟨fun id e => ?_, fun z e => mem_union_left _ (c.2 z e)⟩
  by_cases m : id ∈ l.map (·.1)
  · exact mem_union_right _ (List.mem_toFinset.2 m)
  · exact mem_union_left _ (c.1 id (by rwa [← noted_old m s.keys]))
/-- New identifiers repeat, or meet a set of named ones, with small chance. -/
theorem clash (F : Finset Seed) (nb : Fin 8) :
    mean (unif (Fin 8 → Seed)) (fun ids => ind (¬ (Injective (fun b : Fin (nb + 1) => ids (b.castLE nb.2)) ∧
      ∀ b : Fin (nb + 1), ids (b.castLE nb.2) ∉ F))) ≤ (nb + 1 : ℕ) * ((#F + nb : ℕ) / 2 ^ 384) := by
  let near (b : Fin (nb + 1)) (ids : Fin 8 → Seed) : Finset Seed := F ∪ (univ.erase b).image fun c => ids (c.castLE nb.2)
  refine (mean_ind_mono _ (E' := fun ids => ∃ b ∈ univ, ids (b.castLE nb.2) ∈ near b ids) fun ids _ h => ?_).trans
    ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ _ fun b _ => ?_).trans (by rw [nsmul_eq_mul, card_univ, Fintype.card_fin])))
  · by_contra n
    push Not at n
    refine h ⟨fun b c e => by_contra fun ne => n b (mem_univ _) (mem_union_right _ (mem_image.2
      ⟨c, mem_erase.2 ⟨Ne.symm ne, mem_univ _⟩, e.symm⟩)), fun b m => n b (mem_univ _) (mem_union_left _ m)⟩
  rw [Lock.unif_each, mean_each_update _ (b.castLE nb.2), mean_comm]
  refine mean_le _ fun ids _ => ?_
  have same (a : Seed) : near b (update ids (b.castLE nb.2) a) = near b ids := congrArg (F ∪ ·) (image_congr fun c hc =>
    update_of_ne (fun e => (mem_erase.1 hc).1 (Fin.castLE_injective _ e)) ..)
  simp only [update_self, same]
  rw [← card_Seed]
  refine mean_unif_set (near b ids : Set Seed) _ ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  refine (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
  simp
end Graupel.Flat.Signer.Fifth
