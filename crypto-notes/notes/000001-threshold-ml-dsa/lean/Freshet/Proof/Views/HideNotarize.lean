import Freshet.Proof.Views.HideMove
/-! # Two locks: the coupling of a notarize vote

A notarize vote reads the block's digest and multipliers, marks the digest's salt points if the vote makes it full,
makes the names of its tags and check, reads its row, and if the digest is full reads the key and calls `G` at the salt
point and `H`. The coupling of its lock calls (`coupledL`) gives related outcomes. On those that are not bad, the game's
flag is down: the salt point of a digest that becomes full was not in the table before (else `preFullB`'s guess of the
key hits, `preFull_hit`, since the key is not in the span of the reads, `fst_key_hidden`), and no other honest vote gave
the digest to another block or table (`Apart`). The facts of `MInv` are kept. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- A run of guesses over a list of any type: a guess that hits makes a hit. -/
theorem guesses_run' {β : Type} (v : ℕ) (k : Module.Dual St.F (Free St)) (g : β → St.F) (σ : NB St) :
    ∀ (l : List β) (ls : Lin.LState St.F (Free St) ℕ), ∀ r ∈ (lawWith (Lin.both (hostNB St))
      (l.forM fun e => (call (Sum.inr (Lin.LCall.guess v k (g e))) : ON St Unit)) (σ, ls)).support,
      r.2.1 = σ ∧ r.2.2.vec = ls.vec ∧ r.2.2.seen = ls.seen ∧ ((∃ e ∈ l, Lin.Hit ls v k (g e)) → 0 < r.2.2.hits v)
  | [], ls, r, hr => by
    change r ∈ (lawWith (Lin.both (hostNB St)) (pure () : ON St Unit) (σ, ls)).support at hr
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact ⟨rfl, rfl, rfl, fun ⟨e, he, _⟩ => by simp at he⟩
  | e :: l, ls, r, hr => by
    change r ∈ (lawWith (Lin.both (hostNB St)) ((call (Sum.inr (Lin.LCall.guess v k (g e))) : ON St Unit) >>= fun _ =>
      l.forM fun e => (call (Sum.inr (Lin.LCall.guess v k (g e))) : ON St Unit)) (σ, ls)).support at hr
    rw [lawWith_seq, lawWith_call] at hr
    simp only [Lin.both, Lin.lockHost, PMF.pure_map, PMF.pure_bind] at hr
    obtain ⟨h1, h2, h3, h4⟩ := guesses_run' v k g σ l _ r hr
    simp only at h2 h3 h4
    refine ⟨h1, h2, h3, fun ⟨e', he', hh⟩ => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · have hp := hits_mono _ _ r hr v
      simp only [update_self] at hp
      rw [if_pos hh] at hp; omega
    · refine h4 ⟨e', he', ?_⟩
      simpa [Lin.Hit] using hh

/-- **The guess of the key before a digest is full hits** when the true salt point is in the named table and unmarked,
and the key is not in the span of the reads. -/
theorem preFull_hit (hV : St.Valid) (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) (σ : NB St) (ls : Lin.LState St.F (Free St) ℕ)
    (hnc : ¬ σ.coll) {ψ : Known St} (hψ : σ.ψs v = some ψ) {φ : Free St} (hφ : ls.vec v = some φ)
    (hk : fstFun α 0 ∉ Lin.spanOf (ls.seen v))
    (hz : σ.T (.g (.salt dig (keyFrom (knownP ψ) α (fstFun α 0 φ)))) ≠ none)
    (hm : GIn.salt dig (keyFrom (knownP ψ) α (fstFun α 0 φ)) ∉ σ.marked) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (preFullB v dig α) (σ, ls)).support, 0 < r.2.2.hits v := by
  intro r hr
  unfold preFullB at hr
  rw [lawWith_seq, both_inl] at hr
  simp only [hostNB, PMF.pure_map, PMF.pure_bind, hnc, if_false] at hr
  rw [lawWith_seq] at hr
  simp only [PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain ⟨-, -, -, hh⟩ := guesses_run' v (fstFun α 0) _ σ _ ls y hy
  have hpos : 0 < y.2.2.hits v := by
    refine hh ⟨keyFrom (knownP ψ) α (fstFun α 0 φ), ?_, ⟨φ, hφ, hk, ?_⟩⟩
    · simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Option.ne_none_iff_isSome.1 hz, hm⟩
    · rw [keyFrom_top hV]; simp only [hψ]; field_simp [Zc_zero_ne hV]; ring
  exact lt_of_lt_of_le hpos (hits_mono _ y.2 r hr v)

/-! ## What a run of the named game keeps -/

/-- The named game's state only grows: tables, names, known parts, marks, the collision flag, vectors, reads and hits. -/
def Grow (τ τ' : NB St × Lin.LState St.F (Free St) ℕ) : Prop :=
  ExtT τ.1.T τ'.1.T ∧ (∀ n x, τ.1.TN n = some x → τ'.1.TN n = some x) ∧ (∀ v ψ, τ.1.ψs v = some ψ → τ'.1.ψs v = some ψ) ∧
  τ.1.marked ⊆ τ'.1.marked ∧ (τ.1.coll → τ'.1.coll) ∧ (∀ v x, τ.2.vec v = some x → τ'.2.vec v = some x) ∧
  (∀ v r, r ∈ τ.2.seen v → r ∈ τ'.2.seen v) ∧ (∀ v, τ.2.hits v ≤ τ'.2.hits v)

theorem grow_refl (τ : NB St × Lin.LState St.F (Free St) ℕ) : Grow τ τ :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, subset_rfl, id, fun _ _ h => h, fun _ _ h => h, fun _ => le_rfl⟩

theorem grow_trans {τ τ' τ'' : NB St × Lin.LState St.F (Free St) ℕ} (h : Grow τ τ') (h' : Grow τ' τ'') : Grow τ τ'' :=
  ⟨fun z b hz => h'.1 z b (h.1 z b hz), fun n x hn => h'.2.1 n x (h.2.1 n x hn),
    fun v ψ hv => h'.2.2.1 v ψ (h.2.2.1 v ψ hv), h.2.2.2.1.trans h'.2.2.2.1, fun c => h'.2.2.2.2.1 (h.2.2.2.2.1 c),
    fun v x hv => h'.2.2.2.2.2.1 v x (h.2.2.2.2.2.1 v x hv), fun v r hr => h'.2.2.2.2.2.2.1 v r (h.2.2.2.2.2.2.1 v r hr),
    fun v => (h.2.2.2.2.2.2.2 v).trans (h'.2.2.2.2.2.2.2 v)⟩

/-- Every call of the named game grows its state. -/
theorem grow_call (c : ZB St ⊕ Lin.LCall St.F (Free St) ℕ) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (Lin.both (hostNB St) c τ).support, Grow τ r.2 := by
  intro r hr
  obtain ⟨σ, ls⟩ := τ
  rcases c with c | c
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    cases c with
    | snap => simp [hostNB] at hy; subst hy; exact grow_refl _
    | pt z =>
      simp only [hostNB] at hy
      split at hy
      · simp at hy; subst hy; exact grow_refl _
      · rename_i hz
        simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy
        exact ⟨extends_update hz a, fun _ _ h => h, fun _ _ h => h, subset_rfl, Or.inl, fun _ _ h => h, fun _ _ h => h,
          fun _ => le_rfl⟩
    | mkName n v α copy =>
      simp only [hostNB] at hy
      split at hy
      · simp at hy; subst hy; exact grow_refl _
      · rename_i hn
        have g : ∀ (x : n.1.Ans × ℕ × (Fin 2 → St.F)) (c' : Prop), (σ.coll → c') →
            Grow (σ, ls) ({ σ with TN := update σ.TN n (some x), coll := c' }, ls) := fun x c' hc =>
          ⟨fun _ _ h => h, fun m y hm => by
            by_cases e : m = n
            · subst e; rw [hn] at hm; cases hm
            · simp only [update_of_ne e]; exact hm, fun _ _ h => h, subset_rfl, hc, fun _ _ h => h, fun _ _ h => h,
            fun _ => le_rfl⟩
        split at hy
        · simp at hy; subst hy; exact g _ _ id
        · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; exact g _ _ Or.inl
    | mark ms =>
      simp [hostNB] at hy; subst hy
      exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, Set.subset_union_left, id, fun _ _ h => h, fun _ _ h => h,
        fun _ => le_rfl⟩
    | dealK v ψ =>
      simp [hostNB] at hy; subst hy
      refine ⟨fun _ _ h => h, fun _ _ h => h, fun w ψ' hw => ?_, subset_rfl, id, fun _ _ h => h, fun _ _ h => h,
        fun _ => le_rfl⟩
      simp only; split_ifs with h
      · rw [hw] at h; exact absurd h.2 (by simp)
      · exact hw
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    cases c with
    | deal w =>
      simp only [Lin.lockHost] at hy
      split at hy
      · simp at hy; subst hy; exact grow_refl _
      · rename_i hw
        simp only [PMF.mem_support_map_iff] at hy; obtain ⟨x, -, rfl⟩ := hy
        refine ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, subset_rfl, id, fun u y hu => ?_, fun _ _ h => h,
          fun _ => le_rfl⟩
        by_cases e : u = w
        · subst e; rw [hw] at hu; cases hu
        · simp only [update_of_ne e]; exact hu
    | read w k =>
      simp only [Lin.lockHost] at hy
      split at hy
      · simp at hy; subst hy
        refine ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, subset_rfl, id, fun _ _ h => h, fun u r hr => ?_,
          fun _ => le_rfl⟩
        by_cases e : u = w
        · subst e; simp only [update_self]; exact List.mem_cons_of_mem _ hr
        · simp only [update_of_ne e]; exact hr
      · simp at hy; subst hy; exact grow_refl _
    | guess w k e =>
      simp [Lin.lockHost] at hy; subst hy
      refine ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, subset_rfl, id, fun _ _ h => h, fun _ _ h => h, fun u => ?_⟩
      by_cases e' : u = w
      · subst e'; simp
      · simp [update_of_ne e']
    | span w k => simp [Lin.lockHost] at hy; subst hy; exact grow_refl _

theorem grow_run {β : Type} (p : ON St β) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support, Grow τ r.2 :=
  lawWith_inv (Inv := Grow τ) (fun c t ht r hr => grow_trans ht (grow_call c t r hr)) p (grow_refl τ)

/-! ## The pieces of a notarize vote in the named game -/

theorem pt_trace (z : Point St) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.pt z)) : ON St _) τ).support,
      r.2.1.T z = some r.1 ∧ r.2.1.TN = τ.1.TN ∧ r.2.1.marked = τ.1.marked ∧ r.2.1.ψs = τ.1.ψs ∧ r.2.2 = τ.2 := by
  intro r hr
  rw [both_inl] at hr
  simp only [hostNB] at hr
  split at hr
  · rename_i a ha
    simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨ha, rfl, rfl, rfl, rfl⟩
  · simp only [PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact ⟨by simp, rfl, rfl, rfl, rfl⟩

theorem mkName_trace (n : NameK St) (v : ℕ) (α : Fin 2 → St.F) (copy : Option n.1.Ans)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.mkName n v α copy)) : ON St _) τ).support,
      r.2.1.T = τ.1.T ∧ r.2.1.marked = τ.1.marked ∧ r.2.1.ψs = τ.1.ψs ∧ r.2.2 = τ.2 ∧
      (∃ v' α', r.2.1.TN n = some (r.1, v', α') ∧ (τ.1.TN n = none → v' = v ∧ α' = α)) ∧
      (∀ m x, r.2.1.TN m = some x → m = n ∨ τ.1.TN m = some x) := by
  intro r hr
  rw [both_inl] at hr
  simp only [hostNB] at hr
  split at hr
  · rename_i a v' α' hn
    simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨rfl, rfl, rfl, rfl, ⟨v', α', hn, fun h => by rw [hn] at h; cases h⟩, fun m x h => Or.inr h⟩
  · rename_i hn
    have key : ∀ (a : n.1.Ans) (c' : Prop) (r' : n.1.Ans × NB St × Lin.LState St.F (Free St) ℕ),
        r' = (a, { τ.1 with TN := update τ.1.TN n (some (a, v, α)), coll := c' }, τ.2) →
        r'.2.1.T = τ.1.T ∧ r'.2.1.marked = τ.1.marked ∧ r'.2.1.ψs = τ.1.ψs ∧ r'.2.2 = τ.2 ∧
        (∃ v' α', r'.2.1.TN n = some (r'.1, v', α') ∧ (τ.1.TN n = none → v' = v ∧ α' = α)) ∧
        (∀ m x, r'.2.1.TN m = some x → m = n ∨ τ.1.TN m = some x) := by
      rintro a c' r' rfl
      refine ⟨rfl, rfl, rfl, rfl, ⟨v, α, by simp, fun _ => ⟨rfl, rfl⟩⟩, fun m x h => ?_⟩
      by_cases e : m = n
      · exact Or.inl e
      · simp only [update_of_ne e] at h; exact Or.inr h
    split at hr
    · simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hr
      exact key _ _ r hr
    · simp only [PMF.map_comp, PMF.mem_support_map_iff] at hr
      obtain ⟨a, -, rfl⟩ := hr
      exact key a _ _ rfl
theorem span_trace (v : ℕ) (k : Module.Dual St.F (Free St)) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inr (Lin.LCall.span v k)) : ON St _) τ).support,
      r.2 = τ ∧ (r.1 = true ↔ k ∈ Lin.spanOf (τ.2.seen v)) := by
  intro r hr
  rw [both_inr] at hr
  simp only [Lin.lockHost, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr; exact ⟨rfl, by simp⟩

theorem read_trace (v : ℕ) (k : Module.Dual St.F (Free St)) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inr (Lin.LCall.read v k)) : ON St _) τ).support,
      r.2.1 = τ.1 ∧ r.2.2.vec = τ.2.vec ∧ r.2.2.hits = τ.2.hits ∧
      (∀ w q, q ∈ r.2.2.seen w → q ∈ τ.2.seen w ∨ (w = v ∧ q = k)) ∧
      (∀ φ, τ.2.vec v = some φ → r.1 = k φ ∧ k ∈ r.2.2.seen v) := by
  intro r hr
  rw [both_inr] at hr
  simp only [Lin.lockHost] at hr
  split at hr
  · rename_i φ hφ
    simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hr; subst hr
    refine ⟨rfl, rfl, rfl, fun w q hq => ?_, fun φ' h => ?_⟩
    · by_cases e : w = v
      · subst e; simp only [update_self, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl hq
      · simp only [update_of_ne e] at hq; exact Or.inl hq
    · rw [hφ] at h; cases h; exact ⟨rfl, by simp⟩
  · rename_i hφ
    simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨rfl, rfl, rfl, fun w q hq => Or.inl hq, fun φ h => by rw [h] at hφ; cases hφ⟩

/-- **An honest call of `G` at a lock point in the named game**: the tables and marks stay, its reads are in the span of
the earlier ones, and its answer is the name's value. -/
theorem namedB_trace (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (namedB v α lab dig i) τ).support,
      r.2.1.T = τ.1.T ∧ r.2.1.marked = τ.1.marked ∧ r.2.1.ψs = τ.1.ψs ∧ r.2.2.vec = τ.2.vec ∧
      (∀ w q, q ∈ r.2.2.seen w → q ∈ Lin.spanOf (τ.2.seen w)) ∧
      (∃ v' α', r.2.1.TN (lab, dig, i) = some (r.1, v', α') ∧ (τ.1.TN (lab, dig, i) = none → v' = v ∧ α' = α)) ∧
      (∀ m x, r.2.1.TN m = some x → m = (lab, dig, i) ∨ τ.1.TN m = some x) := by
  intro r hr
  obtain ⟨σ, ls⟩ := τ
  have sub : ∀ w q, q ∈ ls.seen w → q ∈ Lin.spanOf (ls.seen w) := fun w q hq => Submodule.subset_span hq
  unfold namedB at hr
  rw [lawWith_seq, both_inl] at hr
  simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
  rcases hn : σ.TN (lab, dig, i) with _ | ⟨a, v', α'⟩
  · rw [hn] at hr
    simp only at hr
    split_ifs at hr with hz
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mkName_trace (lab, dig, i) v α _ (σ, ls) r hr
      obtain ⟨v'', α'', h5a, h5b⟩ := h5
      exact ⟨h1, h2, h3, by rw [h4], fun w q hq => by rw [h4] at hq; exact sub w q hq, ⟨v'', α'', h5a, fun _ => h5b hn⟩, h6⟩
    · rw [lawWith_seq] at hr
      simp only [PMF.mem_support_bind_iff] at hr
      obtain ⟨y, hy, hr⟩ := hr
      obtain ⟨hy1, hy2⟩ := span_trace v _ (σ, ls) y hy
      rw [hy1] at hr
      split_ifs at hr with hdet
      · rw [lawWith_seq] at hr
        simp only [PMF.mem_support_bind_iff] at hr
        obtain ⟨y', hy', hr⟩ := hr
        obtain ⟨e1, e2, -, e4, -⟩ := read_trace v _ (σ, ls) y' hy'
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mkName_trace (lab, dig, i) v α _ y'.2 r hr
        rw [e1] at h1 h2 h3 h5 h6
        obtain ⟨v'', α'', h5a, h5b⟩ := h5
        refine ⟨h1, h2, h3, by rw [h4, e2], fun w q hq => ?_, ⟨v'', α'', h5a, fun _ => h5b hn⟩, h6⟩
        rw [h4] at hq
        rcases e4 w q hq with hq | ⟨rfl, rfl⟩
        · exact sub w q hq
        · simpa using hy2.1 hdet
      · rw [lawWith_seq] at hr
        simp only [PMF.mem_support_bind_iff] at hr
        obtain ⟨y', hy', hr⟩ := hr
        obtain ⟨e1, e2, e3, -⟩ := guesses_run' v _ _ σ _ ls y' hy'
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mkName_trace (lab, dig, i) v α _ y'.2 r hr
        rw [e1] at h1 h2 h3 h5 h6
        obtain ⟨v'', α'', h5a, h5b⟩ := h5
        exact ⟨h1, h2, h3, by rw [h4, e2], fun w q hq => by rw [h4, e3] at hq; exact sub w q hq,
          ⟨v'', α'', h5a, fun _ => h5b hn⟩, h6⟩
  · rw [hn] at hr
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl, rfl, rfl, sub, ⟨v', α', hn, fun h => absurd h (by simp)⟩, fun m x h => Or.inr h⟩

theorem each_rel {β : Type} (P : NB St × Lin.LState St.F (Free St) ℕ → NB St × Lin.LState St.F (Free St) ℕ → Prop)
    (hrefl : ∀ t, P t t) (htrans : ∀ a b c, P a b → P b c → P a c) :
    ∀ (n : ℕ) (f : Fin n → ON St β), (∀ j t, ∀ r ∈ (lawWith (Lin.both (hostNB St)) (f j) t).support, P t r.2) →
      ∀ t, ∀ r ∈ (lawWith (Lin.both (hostNB St)) (each n f) t).support, P t r.2
  | 0, f, _, t, r, hr => by
    simp only [each, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hrefl t
  | n + 1, f, hf, t, r, hr => by
    simp only [each] at hr
    rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨z, hz, hr⟩ := hr
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact htrans _ _ _ (hf 0 t y hy) (each_rel P hrefl htrans n (fun j => f j.succ) (fun j => hf j.succ) y.2 z hz)

/-- What the tags of a notarize vote keep: tables, marks, known parts and vectors; reads within the span of the earlier
ones; and names of its own digest and party. -/
def TagsKeep (dig : Dig) (i : Fin St.N) (τ τ' : NB St × Lin.LState St.F (Free St) ℕ) : Prop :=
  τ'.1.T = τ.1.T ∧ τ'.1.marked = τ.1.marked ∧ τ'.1.ψs = τ.1.ψs ∧ τ'.2.vec = τ.2.vec ∧
  (∀ w q, q ∈ τ'.2.seen w → q ∈ Lin.spanOf (τ.2.seen w)) ∧
  (∀ m x, τ'.1.TN m = some x → (∃ j, m = (.tag false j, dig, i)) ∨ τ.1.TN m = some x)

theorem spanOf_mono {l l' : List (Module.Dual St.F (Free St))} (h : ∀ q ∈ l', q ∈ Lin.spanOf l) :
    Lin.spanOf l' ≤ Lin.spanOf l := Submodule.span_le.2 fun q hq => h q hq

theorem tagsKeep_trans (dig : Dig) (i : Fin St.N) (a b c : NB St × Lin.LState St.F (Free St) ℕ)
    (h1 : TagsKeep dig i a b) (h2 : TagsKeep dig i b c) : TagsKeep dig i a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun w q hq => spanOf_mono (a5 w) (b5 w q hq),
    fun m x hm => ?_⟩
  rcases b6 m x hm with h | h
  · exact Or.inl h
  · exact a6 m x h

theorem tags_trace (v : ℕ) (α : Fin 2 → St.F) (dig : Dig) (i : Fin St.N) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (each St.N fun j => namedB v α (.tag false j) dig i) τ).support,
      TagsKeep dig i τ r.2 :=
  each_rel (TagsKeep dig i) (fun t => ⟨rfl, rfl, rfl, rfl, fun w q hq => Submodule.subset_span hq, fun m x h => Or.inr h⟩)
    (tagsKeep_trans dig i) St.N _ (fun j t r hr => by
      obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := namedB_trace v α (.tag false j) dig i t r hr
      exact ⟨h1, h2, h3, h4, h5, fun m x hm => (h7 m x hm).imp (fun e => ⟨j, e⟩) id⟩) τ

theorem preFullB_trace (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (preFullB v dig α) τ).support,
      r.2.1.T = τ.1.T ∧ r.2.1.TN = τ.1.TN ∧ r.2.1.ψs = τ.1.ψs ∧ r.2.2.vec = τ.2.vec ∧ r.2.2.seen = τ.2.seen ∧
      ∀ z ∈ r.2.1.marked, z ∈ τ.1.marked ∨ (∃ φq, z = GIn.salt dig φq) ∨ ∃ j e, z = GIn.check dig j e := by
  intro r hr
  obtain ⟨σ, ls⟩ := τ
  unfold preFullB at hr
  rw [lawWith_seq, both_inl] at hr
  simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
  split_ifs at hr with hc
  · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun z hz => Or.inl hz⟩
  · rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨e1, e2, e3, -⟩ := guesses_run' v _ _ σ _ ls y hy
    rw [lawWith_seq, both_inl] at hr
    simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
    rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y', hy', hr⟩ := hr
    obtain ⟨f1, f2, f3, -⟩ := guesses_run' v _ _ _ _ _ y' hy'
    rw [both_inl] at hr
    simp only [hostNB, PMF.pure_map, PMF.mem_support_pure_iff] at hr
    subst hr
    refine ⟨by simp [f1, e1], by simp [f1, e1], by simp [f1, e1], by rw [f2, e2], by rw [f3, e3], fun z hz => ?_⟩
    simp only [f1, e1] at hz
    rcases hz with (hz | ⟨φq, -, rfl⟩) | ⟨p, -, rfl⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl ⟨φq, rfl⟩)
    · exact Or.inr (Or.inr ⟨p.1, p.2, rfl⟩)

/-- **D honest rows of a digest put its key in their span**: the row is a polynomial of degree below `D` in its
point, so its value at 0 is a combination of its values at `D` distinct points. -/
theorem key_in_span (hV : St.Valid) (α : Fin 2 → St.F) (s : Finset (Fin St.N)) (hs : St.D ≤ s.card)
    (L : Submodule St.F (Module.Dual St.F (Free St))) (h : ∀ j ∈ s, fstFun α (St.x j) ∈ L) : fstFun α 0 ∈ L := by
  obtain ⟨s', hs', hc⟩ := Finset.exists_subset_card_eq hs
  have hinj : Set.InjOn St.x (s' : Set (Fin St.N)) := fun a _ b _ e => hV.2.2.1 e
  have key : ∀ φ : Free St, fstFun α 0 φ =
      ∑ j ∈ s', (Polynomial.eval 0 (Lagrange.basis s' St.x j)) * fstFun α (St.x j) φ := by
    intro φ
    set p : Polynomial St.F := ∑ l : Fin (St.N - 2 * St.f),
      Polynomial.C (φ 0 l 0 + α 0 * φ 1 l 0 + α 1 * φ 2 l 0) * Polynomial.X ^ (l : ℕ) with hp
    have hev : ∀ a, fstFun α a φ = p.eval a := fun a => by
      simp [hp, fstFun, Polynomial.eval_finsetSum]
    have hdeg : p.degree < (s'.card : WithBot ℕ) := by
      rw [hc]; exact Polynomial.degree_sum_fin_lt _
    have e := Lagrange.eq_interpolate hinj hdeg
    rw [hev 0]
    conv_lhs => rw [e]
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hev]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e : fstFun α 0 = ∑ j ∈ s', (Polynomial.eval 0 (Lagrange.basis s' St.x j)) • fstFun α (St.x j) := by
    apply LinearMap.ext; intro φ
    rw [key φ, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [e]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (h j (hs' hj))

/-- The plain calls of the named game. -/
def isPtC : ZB St ⊕ Lin.LCall St.F (Free St) ℕ → Bool | .inl (.pt _) => true | _ => false

/-- A run of plain calls only grows the named table. -/
theorem ptOnly_run {β : Type} (p : ON St β) (hp : p.Calls (fun c => !isPtC c) 0) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support,
      r.2.1.TN = τ.1.TN ∧ r.2.1.marked = τ.1.marked ∧ r.2.1.ψs = τ.1.ψs ∧ r.2.2 = τ.2 ∧ ExtT τ.1.T r.2.1.T := by
  refine lawWith_inv_ok isPtC (fun t : NB St × Lin.LState St.F (Free St) ℕ => t.1.TN = τ.1.TN ∧ t.1.marked = τ.1.marked ∧
    t.1.ψs = τ.1.ψs ∧ t.2 = τ.2 ∧ ExtT τ.1.T t.1.T) (fun c t hc ht r hr => ?_) p hp
    ⟨rfl, rfl, rfl, rfl, fun _ _ h => h⟩
  rcases c with c | c
  · cases c with
    | pt z =>
      have hr' : r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.pt z)) : ON St _) t).support := by
        rw [lawWith_call]; exact hr
      obtain ⟨-, e2, e3, e4, e5⟩ := pt_trace z t r hr'
      have hg := (grow_call _ t r hr).1
      exact ⟨e2.trans ht.1, e3.trans ht.2.1, e4.trans ht.2.2.1, e5.trans ht.2.2.2.1, fun y b hy => hg y b (ht.2.2.2.2 y b hy)⟩
    | _ => simp [isPtC] at hc
  · simp [isPtC] at hc

theorem digest_pt (pk : PK) (m : Bytes) : ((digest (lH (St := St)) pk m).via tB).Calls (fun c => !isPtC c) 0 := by
  simp only [digest, lH, via_bind, via_call, via_pure, tB]
  exact hz_bind (hz_call (by simp [isPtC])) fun _ => hz_bind (hz_call (by simp [isPtC])) fun _ => hz_pure _

theorem challengeOf_pt (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    ((challengeOf (lH (St := St)) mu w1).via tB).Calls (fun c => !isPtC c) 0 := by
  simp only [challengeOf, lH, via_bind, via_call, via_pure, tB]
  exact hz_bind (hz_call (by simp [isPtC])) fun _ => hz_bind (hz_call (by simp [isPtC])) fun _ => hz_pure _

/-- **The reads when a digest becomes full, in the named game**: the names, marks and vectors stay, the table grows, and
the one read is the digest's key. -/
theorem touch_traceL (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) ((touchL a s i v M dig).via tB) τ).support,
      r.2.1.TN = τ.1.TN ∧ r.2.1.marked = τ.1.marked ∧ r.2.1.ψs = τ.1.ψs ∧ r.2.2.vec = τ.2.vec ∧ ExtT τ.1.T r.2.1.T ∧
      (∀ w q, q ∈ r.2.2.seen w → q ∈ τ.2.seen w ∨ (w = v ∧ ∃ α', r.2.1.T (.g (.mult dig)) = some α' ∧ q = fstFun α' 0)) := by
  intro r hr
  unfold touchL at hr
  split at hr
  · rename_i P k n w1 hl hk he
    simp only [via_bind, via_call, via_pure, lG, tB] at hr
    rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y1, hy1, hr⟩ := hr
    obtain ⟨m1, t1, k1, p1, l1⟩ := pt_trace (.g (.mult dig)) τ y1 hy1
    rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y2, hy2, hr⟩ := hr
    obtain ⟨n2, v2, -, s2, -⟩ := read_trace v _ y1.2 y2 hy2
    rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y3, hy3, hr⟩ := hr
    obtain ⟨-, t3, k3, p3, l3⟩ := pt_trace (.g (.salt dig (keyFrom P y1.1 y2.1))) y2.2 y3 hy3
    have g3 := (grow_run _ y2.2 y3 hy3).1
    rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y4, hy4, hr⟩ := hr
    obtain ⟨t4, k4, p4, l4, e4⟩ := ptOnly_run _ (digest_pt _ _) y3.2 y4 hy4
    rw [lawWith_seq] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y5, hy5, hr⟩ := hr
    obtain ⟨t5, k5, p5, l5, e5⟩ := ptOnly_run _ (challengeOf_pt _ _) y4.2 y5 hy5
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    have g1 := (grow_run _ τ y1 hy1).1
    have hm : y5.2.1.T (.g (.mult dig)) = some y1.1 := e5 _ _ (e4 _ _ (g3 _ _ (by rw [n2]; exact m1)))
    refine ⟨by rw [t5, t4, t3, n2, t1], by rw [k5, k4, k3, n2, k1], by rw [p5, p4, p3, n2, p1],
      by rw [l5, l4, l3, v2, l1], fun z b hz => e5 _ _ (e4 _ _ (g3 _ _ (by rw [n2]; exact g1 _ _ hz))),
      fun w q hq => ?_⟩
    rw [l5, l4, l3] at hq
    rcases s2 w q hq with hq | ⟨rfl, rfl⟩
    · left; rwa [l1] at hq
    · right; exact ⟨rfl, y1.1, hm, rfl⟩
  · simp only [via_pure, lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun w q hq => Or.inl hq⟩

/-- Calls that are well formed wherever an invariant of the first host holds make a well-formed run. -/
theorem allWF_of_inv {β : Type} (Inv : SA St → Prop) (hpres : ∀ c σ', Inv σ' → ∀ r ∈ (hostA St c σ').support, Inv r.2)
    (p : OL St β) (hp : p.Calls (fun c => !decide (∀ σ', Inv σ' → WFC c σ')) 0) {σA : SA St} (hI : Inv σA) :
    AllWF (hostA St) WFC p σA := by
  induction p generalizing σA with
  | ret b => trivial
  | draw l k ih => exact fun b _ => ih b (hp b) hI
  | ask c k ih =>
    have h0 : ∀ σ', Inv σ' → WFC c σ' := by simpa using hp.1
    refine ⟨h0 σA hI, fun r hr => ih r.1 ?_ (hpres c σA hI r hr)⟩
    have := hp.2 r.1
    simp only [show (!decide (∀ σ', Inv σ' → WFC c σ')) = false by simpa using h0, Bool.toNat_false, Nat.sub_zero] at this
    exact this

theorem hostA_pt_trace (z : Point St) (σA : SA St) :
    ∀ r ∈ (hostA St (.pt z) σA).support, r.2.1 z = some r.1 ∧ r.2.2 = σA.2 ∧ ExtT σA.1 r.2.1 := by
  intro r hr
  obtain ⟨T, ψs, φs⟩ := σA
  simp only [hostA, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  rcases hz : T z with _ | b
  · rw [ro_none _ hz] at hy
    simp only [PMF.mem_support_map_iff] at hy
    obtain ⟨a, -, rfl⟩ := hy
    exact ⟨by simp, rfl, extends_update hz a⟩
  · rw [ro_some _ hz] at hy
    simp only [PMF.mem_support_pure_iff] at hy; subst hy
    exact ⟨hz, rfl, fun _ _ h => h⟩

/-- Every call of `hostA` grows its table and keeps the known parts it has. -/
theorem hostA_grow (c : LC St) (σA : SA St) :
    ∀ r ∈ (hostA St c σA).support, ExtT σA.1 r.2.1 ∧ ∀ w, σA.2.1 w ≠ none → r.2.2.1 w ≠ none := by
  intro r hr
  obtain ⟨T, ψs, φs⟩ := σA
  have ro_ext : ∀ (z : Point St) (y : z.Ans × PTab St), y ∈ (ro Point.law z T).support → ExtT T y.2 := by
    intro z y hy
    rcases hz : T z with _ | b
    · rw [ro_none _ hz] at hy; simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy
      exact extends_update hz a
    · rw [ro_some _ hz] at hy; simp only [PMF.mem_support_pure_iff] at hy; subst hy; exact fun _ _ h => h
  cases c with
  | pt z =>
    simp only [hostA, PMF.mem_support_map_iff] at hr; obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨ro_ext z y hy, fun _ h => h⟩
  | deal v ψ =>
    simp only [hostA] at hr
    split at hr
    · simp at hr; subst hr; exact ⟨fun _ _ h => h, fun _ h => h⟩
    · simp only [PMF.mem_support_map_iff] at hr; obtain ⟨φ, -, rfl⟩ := hr
      refine ⟨fun _ _ h => h, fun w hw => ?_⟩
      by_cases e : w = v
      · subst e; simp
      · simpa [update_of_ne e] using hw
  | rowVal v b α i => simp [hostA] at hr; subst hr; exact ⟨fun _ _ h => h, fun _ h => h⟩
  | keyVal v α => simp [hostA] at hr; subst hr; exact ⟨fun _ _ h => h, fun _ h => h⟩
  | named v α lab dig i =>
    cases lab
    all_goals simp only [hostA, PMF.mem_support_map_iff] at hr
    all_goals obtain ⟨y, hy, rfl⟩ := hr
    all_goals exact ⟨ro_ext _ y hy, fun _ h => h⟩
  | preFull v dig α => simp [hostA] at hr; subst hr; exact ⟨fun _ _ h => h, fun _ h => h⟩
  | adv z =>
    simp only [hostA, PMF.mem_support_map_iff] at hr; obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨ro_ext _ y hy, fun _ h => h⟩

theorem digest_lH_calls (o : LC St → Bool) (ho : ∀ x, o (.pt (.h x)) = false) (pk : PK) (m : Bytes) :
    (digest (lH (St := St)) pk m).Calls o 0 := by
  simp only [digest, lH]
  exact hz_bind (hz_call (ho _)) fun _ => hz_bind (hz_call (ho _)) fun _ => hz_pure _

theorem challengeOf_lH_calls (o : LC St → Bool) (ho : ∀ x, o (.pt (.h x)) = false) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (challengeOf (lH (St := St)) mu w1).Calls o 0 := by
  simp only [challengeOf, lH]
  exact hz_bind (hz_call (ho _)) fun _ => hz_bind (hz_call (ho _)) fun _ => hz_pure _

/-- **The notarize step's lock calls are well formed.** -/
theorem notarize_wf (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (sL : State St) (σA : SA St)
    (hl : LocksInv σA.2.1 σA.2.2 sL) : AllWF (hostA St) WFC (stepL St a (.notarize i v M) sL) σA := by
  simp only [stepL]
  split
  · rename_i P tab ent hP ht
    split_ifs with hc
    · obtain ⟨ψ, hψ⟩ : ∃ ψ, σA.2.1 v = some ψ := by
        rcases hl v with ⟨h1, -, -⟩ | ⟨ψ, φ, -, h2, -⟩
        · rw [hP] at h1; cases h1
        · exact ⟨ψ, h2⟩
      refine ⟨by simp [WFC, LockPt], fun r1 hr1 => ⟨by simp [WFC, LockPt], fun r2 hr2 => ?_⟩⟩
      obtain ⟨d1, s1, e1⟩ := hostA_pt_trace _ σA r1 hr1
      obtain ⟨d2, s2, e2⟩ := hostA_pt_trace _ r1.2 r2 hr2
      have hlen : (List.ofFn tab).length = 64 := by simp
      have hdrop : (List.ofFn tab ++ M).drop 64 = M := List.drop_left' hlen
      refine allWF_of_inv (fun σ' => ExtT r2.2.1 σ'.1 ∧ σ'.2.1 v ≠ none)
        (fun c σ' hσ r hr => ⟨fun z b hz => (hostA_grow c σ' r hr).1 z b (hσ.1 z b hz), (hostA_grow c σ' r hr).2 v hσ.2⟩)
        _ ?_ ⟨fun _ _ h => h, by rw [s2, s1, hψ]; simp⟩
      have hnw : ∀ (lab : LLab St), lab.second = false → ∀ σ' : SA St, ExtT r2.2.1 σ'.1 ∧ σ'.2.1 v ≠ none →
          WFC (.named v r2.1 lab r1.1 i) σ' := fun lab hs σ' hσ =>
        ⟨⟨List.ofFn tab ++ M, hσ.1 _ _ (e2 _ _ d1), by rw [hdrop]; exact hc.2.1⟩, fun _ => hσ.1 _ _ d2,
          (fun h => absurd (hs ▸ h : (false : Bool) = true) (by simp)), hσ.2⟩
      have ho : ∀ x, (fun c => !decide (∀ σ' : SA St, ExtT r2.2.1 σ'.1 ∧ σ'.2.1 v ≠ none → WFC c σ')) (LC.pt (.h x)) = false :=
        fun x => by
          have hw : ∀ σ' : SA St, WFC (.pt (.h x)) σ' := fun _ => trivial
          simp [hw]
      have wt : ∀ c : LC St, (∀ σ' : SA St, ExtT r2.2.1 σ'.1 ∧ σ'.2.1 v ≠ none → WFC c σ') →
          (fun c => !decide (∀ σ' : SA St, ExtT r2.2.1 σ'.1 ∧ σ'.2.1 v ≠ none → WFC c σ')) c = false :=
        fun c h => by simpa using h
      show Prog.Calls _ (if #(notarizers sL v r1.1) + 1 = St.D then _ else _) 0
      unfold touchL
      simp only [digest, challengeOf, lH, lG]
      repeat (first
        | exact hz_pure _
        | (refine hz_call ?_; apply wt; intro σ' hσ'; first | exact hnw _ rfl σ' hσ' | trivial | simp [WFC, LockPt])
        | refine hz_bind ?_ fun _ => ?_
        | refine hz_each fun _ => ?_
        | split)
    · trivial
  · trivial

/-- The step state after a notarize vote. -/
def sNot (sL : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig) (chk : Fin 32 → Fin 256) : State St :=
  { sL with v1 := update sL.v1 i (update (sL.v1 i) v (some (M, dig, chk))) }

/-- The named game's run of a notarize vote after its digest, multipliers and mark. -/
def restN (a : Rho × Mat) (sL : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (P : Fin 4 → St.F → St.F → St.F)
    (dig : Dig) (α : Fin 2 → St.F) : ON St ((Move.notarize (St := St) i v M).Reply × State St) := do
  let tags ← each St.N fun j => namedB v α (.tag false j) dig i
  let chk ← namedB v α .check dig i
  let L ← (call (Sum.inr (Lin.LCall.read v (lockFun false α (St.x i)))) : ON St St.F)
  if (notarizers (sNot sL i v M dig chk) v dig).card = St.D then (touchL a (sNot sL i v M dig chk) i v M dig).via tB
    else pure ()
  pure (some ⟨fun b => firstLock P α (St.x i) b + Zc (St.x i) * Zc b * L, tags, chk⟩, sNot sL i v M dig chk)

/-- **A notarize vote in the named game**, when it is accepted. -/
theorem notarize_via (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (sL : State St) {P : Fin 4 → St.F → St.F → St.F}
    {tab : Dig} {ent : Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))} (hP : sL.locks v = some P)
    (ht : sL.tabs i (v / St.L) = some (tab, ent))
    (hc : i ∉ St.C ∧ St.view M = v ∧ sL.v1 i v = none ∧ (entAt ent v).isSome) :
    (stepL St a (.notarize i v M) sL).via tB = (do
      let dig ← (call (Sum.inl (ZB.pt (.g (.digest (List.ofFn tab ++ M))))) : ON St Dig)
      let α ← (call (Sum.inl (ZB.pt (.g (.mult dig)))) : ON St (Fin 2 → St.F))
      if (notarizers sL v dig).card + 1 = St.D then preFullB v dig α else pure ()
      restN a sL i v M P dig α) := by
  simp only [stepL, hP, ht, hc, not_false_eq_true, and_self, if_true, via_bind, via_call, lG, tB]
  refine congrArg _ (funext fun dig => congrArg _ (funext fun α => ?_))
  split_ifs <;> simp [restN, sNot, via_bind, via_call, via_pure, via_each, via_ite, tB]

/-! ## Check points in a notarize vote -/

/-- **A new check name**: its value is fresh (no check point of its digest and party held it), or it was copied from
the true point while the key was in the span of the reads; else a collision is flagged. -/
theorem namedB_check_trace (v : ℕ) (α : Fin 2 → St.F) (dig : Dig) (i : Fin St.N) (τ : NB St × Lin.LState St.F (Free St) ℕ)
    (hn : τ.1.TN (.check, dig, i) = none) (hz : zcOf (St := St) .check i ≠ 0) {φ : Free St} (hφ : τ.2.vec v = some φ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (namedB v α .check dig i) τ).support,
      r.2.1.coll ∨ (∀ e, τ.1.T (.g (.check dig i e)) ≠ some r.1) ∨
      (τ.1.T (.g (.check dig i (knownOf τ.1 v .check α i + zcOf .check i * fstFun α 0 φ))) = some r.1 ∧
        fstFun α 0 ∈ Lin.spanOf (τ.2.seen v)) := by
  intro r hr
  obtain ⟨σ, ls⟩ := τ
  simp only at hn hφ ⊢
  -- a fresh name, or a copy
  have mk : ∀ (copy : Option (LLab.check (St := St)).Ans) (ls' : Lin.LState St.F (Free St) ℕ) (r : _ × NB St × _),
      r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.mkName (.check, dig, i) v α copy)) : ON St _) (σ, ls')).support →
      r.2.1.coll ∨ (∀ e, σ.T (.g (.check dig i e)) ≠ some r.1) ∨ copy = some r.1 := by
    intro copy ls' r hr
    rw [both_inl] at hr
    simp only [hostNB, hn] at hr
    split at hr
    · simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hr; subst hr; exact Or.inr (Or.inr rfl)
    · simp only [PMF.map_comp, PMF.mem_support_map_iff] at hr
      obtain ⟨a, -, rfl⟩ := hr
      by_cases hc : σ.coll ∨ nameColl σ (.check, dig, i) a
      · exact Or.inl hc
      · simp only [not_or, nameColl, not_exists] at hc
        exact Or.inr (Or.inl hc.2)
  unfold namedB at hr
  rw [lawWith_seq, both_inl] at hr
  simp only [hostNB, PMF.pure_map, PMF.pure_bind, hn] at hr
  simp only [hz, if_false] at hr
  rw [lawWith_seq] at hr; simp only [PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain ⟨hy1, hy2⟩ := span_trace v _ (σ, ls) y hy
  rw [hy1] at hr
  split_ifs at hr with hdet
  · rw [lawWith_seq] at hr; simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y', hy', hr⟩ := hr
    obtain ⟨e6, -, -, -, f6⟩ := read_trace v _ (σ, ls) y' hy'
    obtain ⟨L, -⟩ := f6 φ hφ
    have hk : lockFun (LLab.check (St := St)).second α (ptOf LLab.check.at) = fstFun α 0 := rfl
    have hy'2 : y'.2 = (σ, y'.2.2) := Prod.ext (by simpa using e6) rfl
    rw [hy'2] at hr
    rcases mk _ _ r hr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨?_, by have := hy2.1 hdet; rw [hk] at this; simpa using this⟩)
      rw [L, hk] at h; exact h
  · rw [lawWith_seq] at hr; simp only [PMF.mem_support_bind_iff] at hr
    obtain ⟨y', hy', hr⟩ := hr
    obtain ⟨e1, -, -, -⟩ := guesses_run' v _ _ σ _ ls y' hy'
    have hy'2 : y'.2 = (σ, y'.2.2) := Prod.ext e1 rfl
    rw [hy'2] at hr
    rcases mk _ _ r hr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · cases h

/-- The calls of the named game that leave its check points as they are. -/
def keepsChk : ZB St ⊕ Lin.LCall St.F (Free St) ℕ → Bool
  | .inl (.pt (.g (.check ..))) => false
  | _ => true

theorem keepsChk_run {β : Type} (p : ON St β) (hp : p.Calls (fun c => !keepsChk c) 0)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) p τ).support, ∀ d j e,
      r.2.1.T (.g (.check d j e)) = τ.1.T (.g (.check d j e)) := by
  refine lawWith_inv_ok keepsChk (fun t : NB St × Lin.LState St.F (Free St) ℕ => ∀ d j e,
    t.1.T (.g (.check d j e)) = τ.1.T (.g (.check d j e))) (fun c t hc ht r hr d j e => ?_) p hp (fun _ _ _ => rfl)
  rw [← ht d j e]
  rcases c with c | c
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    cases c with
    | snap => simp [hostNB] at hy; subst hy; rfl
    | pt z =>
      simp only [hostNB] at hy
      split at hy
      · simp at hy; subst hy; rfl
      · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy
        simp only
        rw [update_of_ne]
        rintro rfl; simp [keepsChk] at hc
    | mkName n v α copy =>
      simp only [hostNB] at hy
      split at hy
      · simp at hy; subst hy; rfl
      · split at hy
        · simp at hy; subst hy; rfl
        · simp only [PMF.mem_support_map_iff] at hy; obtain ⟨a, -, rfl⟩ := hy; rfl
    | mark ms => simp [hostNB] at hy; subst hy; rfl
    | dealK v ψ => simp [hostNB] at hy; subst hy; rfl
  · simp only [Lin.both, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr; rfl

theorem namedB_keeps (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N) :
    (namedB v α lab dig i).Calls (fun c => !keepsChk c) 0 := by
  unfold namedB
  refine hz_bind (hz_call (by simp [keepsChk])) fun σ => ?_
  split
  · exact hz_pure _
  · simp only
    split_ifs
    · exact hz_call (by simp [keepsChk])
    · refine hz_bind (hz_call (by simp [keepsChk])) fun d => ?_
      split_ifs
      · exact hz_bind (hz_call (by simp [keepsChk])) fun _ => hz_call (by simp [keepsChk])
      · exact hz_bind (calls_forM _ _ fun _ _ => hz_call (by simp [keepsChk])) fun _ => hz_call (by simp [keepsChk])

theorem preFullB_keeps (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) : (preFullB (St := St) v dig α).Calls (fun c => !keepsChk c) 0 := by
  unfold preFullB
  refine hz_bind (hz_call (by simp [keepsChk])) fun σ => ?_
  split
  · exact hz_pure _
  · refine hz_bind (calls_forM _ _ fun _ _ => hz_call (by simp [keepsChk])) fun _ => ?_
    refine hz_bind (hz_call (by simp [keepsChk])) fun _ => ?_
    exact hz_bind (calls_forM _ _ fun _ _ => hz_call (by simp [keepsChk])) fun _ => hz_call (by simp [keepsChk])

theorem restN_keeps (a : Rho × Mat) (sL : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (P : Fin 4 → St.F → St.F → St.F)
    (dig : Dig) (α : Fin 2 → St.F) : (restN a sL i v M P dig α).Calls (fun c => !keepsChk c) 0 := by
  unfold restN
  refine hz_bind (hz_each fun j => namedB_keeps _ _ _ _ _) fun _ => ?_
  refine hz_bind (namedB_keeps _ _ _ _ _) fun _ => ?_
  refine hz_bind (hz_call (by simp [keepsChk])) fun _ => ?_
  split
  · refine hz_bind ?_ fun _ => hz_pure _
    unfold touchL
    split
    · simp only [via_bind, via_call, via_pure, lG, lH, tB, digest, challengeOf]
      repeat (first | exact hz_pure _ | exact hz_call (by simp [keepsChk]) | refine hz_bind ?_ fun _ => ?_)
    · exact hz_pure _
  · exact hz_pure _

/-- **The guess of the key before a digest is full hits at an unnamed party's true check point** when it is in the
named table and unmarked, and the key is not in the span of the reads. -/
theorem preFull_hit_chk (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) (σ : NB St)
    (ls : Lin.LState St.F (Free St) ℕ) (hnc : ¬ σ.coll) {φ : Free St} (hφ : ls.vec v = some φ)
    (hk : fstFun α 0 ∉ Lin.spanOf (ls.seen v)) (j : Fin St.N) (hzc : zcOf (St := St) .check j ≠ 0)
    (hn : σ.TN (.check, dig, j) = none)
    (hz : σ.T (.g (.check dig j (knownOf σ v .check α j + zcOf .check j * fstFun α 0 φ))) ≠ none)
    (hm : GIn.check dig j (knownOf σ v .check α j + zcOf .check j * fstFun α 0 φ) ∉ σ.marked) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (preFullB v dig α) (σ, ls)).support, 0 < r.2.2.hits v := by
  intro r hr
  unfold preFullB at hr
  rw [lawWith_seq, both_inl] at hr
  simp only [hostNB, PMF.pure_map, PMF.pure_bind, hnc, if_false] at hr
  rw [lawWith_seq] at hr
  simp only [PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain ⟨e1, e2, e3, -⟩ := guesses_run' v (fstFun α 0) _ σ _ ls y hy
  rw [lawWith_seq, both_inl] at hr
  simp only [hostNB, PMF.pure_map, PMF.pure_bind] at hr
  rw [lawWith_seq] at hr
  simp only [PMF.mem_support_bind_iff] at hr
  obtain ⟨y', hy', hr⟩ := hr
  obtain ⟨-, -, -, hh⟩ := guesses_run' v (fstFun α 0) _ _ _ y.2.2 y' hy'
  have hpos : 0 < y'.2.2.hits v := by
    refine hh ⟨(j, knownOf σ v .check α j + zcOf .check j * fstFun α 0 φ), ?_, ⟨φ, by rw [e2]; exact hφ, by rw [e3]; exact hk, ?_⟩⟩
    · simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Option.ne_none_iff_isSome.1 hz, hn, hm⟩
    · field_simp; ring
  exact lt_of_lt_of_le hpos (hits_mono _ y'.2 r hr v)

/-- **The rest of a notarize vote in the named game**: the check name holds the vote's check, its reads are the row
and perhaps the key, and its names are its tags' and check's. -/
theorem restN_trace (a : Rho × Mat) (sL : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (P : Fin 4 → St.F → St.F → St.F)
    (dig : Dig) (α : Fin 2 → St.F) (τ : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (restN a sL i v M P dig α) τ).support, ∃ chk : Fin 32 → Fin 256,
      r.1.2 = sNot sL i v M dig chk ∧ r.2.1.marked = τ.1.marked ∧ r.2.1.ψs = τ.1.ψs ∧ r.2.2.vec = τ.2.vec ∧
      ExtT τ.1.T r.2.1.T ∧
      (∃ v' α', r.2.1.TN (.check, dig, i) = some (chk, v', α') ∧ (τ.1.TN (.check, dig, i) = none → v' = v ∧ α' = α)) ∧
      (∀ m x, r.2.1.TN m = some x → (∃ j, m = (.tag false j, dig, i)) ∨ m = (.check, dig, i) ∨ τ.1.TN m = some x) ∧
      (∀ w q, q ∈ r.2.2.seen w → q ∈ Lin.spanOf (τ.2.seen w) ∨
        (w = v ∧ (q = fstFun α (St.x i) ∨ ((notarizers (sNot sL i v M dig chk) v dig).card = St.D ∧
          ∃ α', r.2.1.T (.g (.mult dig)) = some α' ∧ q = fstFun α' 0)))) ∧
      (∀ φ, τ.2.vec v = some φ → fstFun α (St.x i) ∈ r.2.2.seen v) ∧
      (∀ φ, τ.2.vec v = some φ → zcOf (St := St) .check i ≠ 0 → τ.1.TN (.check, dig, i) = none →
        r.2.1.coll ∨ (∀ e, τ.1.T (.g (.check dig i e)) ≠ some chk) ∨
        (τ.1.T (.g (.check dig i (knownOf τ.1 v .check α i + zcOf .check i * fstFun α 0 φ))) = some chk ∧
          fstFun α 0 ∈ Lin.spanOf (τ.2.seen v))) := by
  intro r hr
  unfold restN at hr
  rw [lawWith_seq] at hr; simp only [PMF.mem_support_bind_iff] at hr
  obtain ⟨y4, hy4, hr⟩ := hr
  obtain ⟨t4, k4, p4, v4, s4, n4⟩ := tags_trace v α dig i τ y4 hy4
  rw [lawWith_seq] at hr; simp only [PMF.mem_support_bind_iff] at hr
  obtain ⟨y5, hy5, hr⟩ := hr
  obtain ⟨t5, k5, p5, v5, s5, ⟨v', α', c5, c5'⟩, n5⟩ := namedB_trace v α .check dig i y4.2 y5 hy5
  rw [lawWith_seq] at hr; simp only [PMF.mem_support_bind_iff] at hr
  obtain ⟨y6, hy6, hr⟩ := hr
  obtain ⟨e6, v6, -, s6, f6⟩ := read_trace v _ y5.2 y6 hy6
  have hk : lockFun false α (St.x i) = fstFun α (St.x i) := rfl
  -- the touch, or nothing
  obtain ⟨t7, hr1, hr2, n7, k7, p7, v7, e7, s7, g7, c7⟩ : ∃ t7 : NB St × Lin.LState St.F (Free St) ℕ, r.1.2 = sNot sL i v M dig y5.1 ∧
      r.2 = t7 ∧ t7.1.TN = y6.2.1.TN ∧ t7.1.marked = y6.2.1.marked ∧ t7.1.ψs = y6.2.1.ψs ∧ t7.2.vec = y6.2.2.vec ∧
      ExtT y6.2.1.T t7.1.T ∧ (∀ w q, q ∈ t7.2.seen w → q ∈ y6.2.2.seen w ∨
        (w = v ∧ (notarizers (sNot sL i v M dig y5.1) v dig).card = St.D ∧
          ∃ α', t7.1.T (.g (.mult dig)) = some α' ∧ q = fstFun α' 0)) ∧ (∀ w q, q ∈ y6.2.2.seen w → q ∈ t7.2.seen w) ∧
      (y6.2.1.coll → t7.1.coll) := by
    split_ifs at hr with hfull
    · rw [lawWith_seq] at hr; simp only [PMF.mem_support_bind_iff] at hr
      obtain ⟨y7, hy7, hr⟩ := hr
      simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := touch_traceL a _ i v M dig y6.2 y7 hy7
      exact ⟨y7.2, rfl, rfl, a1, a2, a3, a4, a5, fun w q hq => (a6 w q hq).imp id fun ⟨h1, h2⟩ => ⟨h1, hfull, h2⟩,
        fun w q hq => (grow_run _ y6.2 y7 hy7).2.2.2.2.2.2.1 w q hq, (grow_run _ y6.2 y7 hy7).2.2.2.2.1⟩
    · simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
      exact ⟨y6.2, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun w q hq => Or.inl hq, fun _ _ h => h, id⟩
  rw [hr2]
  refine ⟨y5.1, hr1, by rw [k7, e6, k5, k4], by rw [p7, e6, p5, p4], by rw [v7, v6, v5, v4],
    fun z b hz => e7 _ _ (by rw [e6, t5, t4]; exact hz), ⟨v', α', by rw [n7, e6]; exact c5, fun h => c5' ?_⟩,
    fun m x hm => ?_, fun w q hq => ?_, fun φ hφ => ?_, fun φ hφ hz hn => ?_⟩
  · rcases hy : y4.2.1.TN (.check, dig, i) with _ | x
    · rfl
    · rcases n4 _ x hy with ⟨j, e⟩ | h'
      · simp at e
      · rw [h] at h'; cases h'
  · rw [n7, e6] at hm
    rcases n5 m x hm with h | h
    · exact Or.inr (Or.inl h)
    · rcases n4 m x h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  · rcases s7 w q hq with h | ⟨rfl, h⟩
    · rcases s6 w q h with h' | ⟨rfl, rfl⟩
      · exact Or.inl (spanOf_mono (s4 w) (s5 w q h'))
      · exact Or.inr ⟨rfl, Or.inl hk⟩
    · exact Or.inr ⟨rfl, Or.inr h⟩
  · have hφ' : y5.2.2.vec v = some φ := by rw [v5, v4]; exact hφ
    exact g7 v _ (hk ▸ (f6 φ hφ').2)
  · have hn4 : y4.2.1.TN (.check, dig, i) = none := by
      rcases hy : y4.2.1.TN (.check, dig, i) with _ | x
      · rfl
      · rcases n4 _ x hy with ⟨j, e⟩ | h'
        · simp at e
        · rw [hn] at h'; cases h'
    have hφ4 : y4.2.2.vec v = some φ := by rw [v4]; exact hφ
    have hkn : knownOf y4.2.1 v .check α i = knownOf τ.1 v .check α i := by simp only [knownOf, p4]
    rcases namedB_check_trace v α dig i y4.2 hn4 hz hφ4 y5 hy5 with h | h | ⟨h1, h2⟩
    · left; exact c7 (by rw [e6]; exact h)
    · right; left; intro e; rw [← t4]; exact h e
    · right; right
      exact ⟨by rw [← t4, ← hkn]; exact h1, spanOf_mono (s4 v) h2⟩

theorem mem_not' {s : State St} {v : ℕ} {d : Dig} {j : Fin St.N} :
    j ∈ notarizers s v d ↔ j ∉ St.C ∧ ∃ M c, s.v1 j v = some (M, d, c) := by simp [notarizers]

theorem honest_card' (hV : St.Valid) : (univ.filter fun j : Fin St.N => j ∉ St.C).card = St.N - St.f := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin St.N))) (fun j => j ∈ St.C)
  have h2 : (univ.filter fun j : Fin St.N => j ∈ St.C) = St.C := by ext; simp
  rw [h2, card_univ, Fintype.card_fin, hV.2.1] at h1
  omega

/-- **Before the vote that makes a digest full, its key is not in the span of the reads** of its view: the reads are
honest rows (of fewer than `D` votes on it, at most `f` on others) and second-lock rows, and the other digests'
multipliers are apart. -/
theorem key_hidden_pre (hV : St.Valid) (sL : State St) (T Tm : PTab St) (ls : Lin.LState St.F (Free St) ℕ) (v : ℕ)
    (dig : Dig) (α : Fin 2 → St.F) (i : Fin St.N)
    (hreads : ∀ r ∈ ls.seen v, r ∈ Submodule.span St.F (Seen sL T v))
    (hi : i ∉ St.C) (h0 : sL.v1 i v = none) (hcard : (notarizers sL v dig).card + 1 = St.D)
    (hTm : ExtT T Tm) (hα : Tm (.g (.mult dig)) = some α)
    (hap : ∀ d d' a, Tm (.g (.mult d)) = some a → Tm (.g (.mult d')) = some a → d = d')
    (hmult : ∀ j M d c, sL.v1 j v = some (M, d, c) → (T (.g (.mult d))).isSome)
    (hhon : ∀ j, j ∈ St.C → sL.v1 j v = none) :
    fstFun α 0 ∉ Lin.spanOf (ls.seen v) := by
  intro hmem
  have h1 : fstFun α 0 ∈ Submodule.span St.F (Seen sL T v) := Submodule.span_le.2 hreads hmem
  let αs : Dig → Fin 2 → St.F := fun g => (Tm (.g (.mult g))).getD 0
  let vote : Fin St.N → Option Dig := fun j => (sL.v1 j v).map fun r => r.2.1
  have hvote : ∀ j g, vote j = some g ↔ j ∉ St.C ∧ ∃ M c, sL.v1 j v = some (M, g, c) := by
    intro j g
    constructor
    · intro h
      simp only [vote, Option.map_eq_some_iff] at h
      obtain ⟨⟨M, d, c⟩, hv, rfl⟩ := h
      exact ⟨(fun hc => by rw [hhon j hc] at hv; cases hv), M, c, hv⟩
    · rintro ⟨-, M, c, hv⟩; simp [vote, hv]
  have hvn : ∀ j, vote j = some dig ↔ j ∈ notarizers sL v dig := fun j => by
    rw [hvote, mem_not']
  -- the honest voters other than i
  let A := univ.filter fun j => vote j ≠ none
  have hA : A ⊆ (univ.filter fun j : Fin St.N => j ∉ St.C).erase i := by
    intro j hj
    simp only [A, mem_filter, mem_univ, true_and] at hj
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 hj
    obtain ⟨hjc, M, c, hv⟩ := (hvote j g).1 hg
    refine mem_erase.2 ⟨fun e => ?_, by simp [hjc]⟩
    subst e; rw [h0] at hv; cases hv
  have hAc : A.card ≤ St.N - St.f - 1 := by
    have := card_le_card hA; rw [card_erase_of_mem (by simp [hi]), honest_card' hV] at this; exact this
  have hDf : St.f + 1 ≤ St.D := by have := hV.1; simp only [Setting.D]; omega
  have hB : (univ.filter fun j => vote j = some dig) = notarizers sL v dig := by ext j; simp [hvn]
  have hBA : (univ.filter fun j => vote j = some dig) ⊆ A := fun j hj => by
    simp only [A, mem_filter, mem_univ, true_and] at hj ⊢; rw [hj]; simp
  -- no other digest of the view is full
  have hfull : ∀ g, St.D ≤ (notarizers sL v g).card → False := by
    intro g hg
    have hgd : g ≠ dig := fun e => by subst e; omega
    have hdisj : Disjoint (notarizers sL v g) (notarizers sL v dig) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨-, M, c, hv⟩ := mem_not'.1 hj
      obtain ⟨-, M', c', hv'⟩ := mem_not'.1 hj'
      rw [hv] at hv'; simp only [Option.some.injEq, Prod.mk.injEq] at hv'; exact hgd hv'.2.1
    have hsub : notarizers sL v g ∪ notarizers sL v dig ⊆ A := by
      intro j hj
      rcases mem_union.1 hj with hj | hj
      · obtain ⟨-, M, c, hv⟩ := mem_not'.1 hj
        simp only [A, mem_filter, mem_univ, true_and]; simp [vote, hv]
      · exact hBA (by rw [hB]; exact hj)
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at this
    have := hV.1; simp only [Setting.D] at hg hcard hDf; omega
  -- the reads lie in the span of the rows and the second-lock rows
  have hle : Submodule.span St.F (Seen sL T v) ≤ Submodule.span St.F
      ({r | ∃ j g, vote j = some g ∧ r = fstFun (αs g) (St.x (id j))} ∪
        {r | ∃ j ∈ {j : Fin St.N | j ∉ St.C ∧ sL.v3 j v ≠ none}, r = sndFun (St.x j)}) := by
    refine Submodule.span_mono fun r hr => ?_
    rcases hr with (⟨j, M, d, c, a, hj, hv, hm, rfl⟩ | ⟨g, a, hg, -, -⟩) | ⟨j, M, hj, hv, rfl⟩
    · refine Or.inl ⟨j, d, (hvote j d).2 ⟨hj, M, c, hv⟩, ?_⟩
      simp [αs, hTm _ _ hm]
    · exact (hfull g hg).elim
    · exact Or.inr ⟨j, ⟨hj, by rw [hv]; simp⟩, rfl⟩
  have hα' : αs dig = α := by simp [αs, hα]
  refine fst_key_hidden hV (ι := Fin St.N) (G := Dig) id injective_id vote αs dig ?_ ?_ ?_ _ (hα' ▸ hle h1)
  · rw [hB]; simp only [Setting.D] at hcard ⊢; omega
  · have e : (univ.filter fun j => vote j ≠ none ∧ vote j ≠ some dig) = A \ (univ.filter fun j => vote j = some dig) := by
      ext j; simp [A]
    rw [e, card_sdiff_of_subset hBA, hB]
    have := hV.1; simp only [Setting.D] at hcard hAc ⊢; omega
  · intro j g hj hg e
    obtain ⟨-, M, c, hv⟩ := (hvote j g).1 hj
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hmult j M g c hv)
    have ha' := hTm _ _ ha
    simp only [αs, ha', hα, Option.getD_some] at e
    exact hg (hap g dig a ha' (e ▸ hα))

theorem zc_ne (hV : St.Valid) {j : Fin St.N} (hj : j ∉ St.C) : zcOf (St := St) .check j ≠ 0 := by
  refine mul_ne_zero (Zc_zero_ne hV) ?_
  simp only [Zc, Locks.Z]
  exact prod_ne_zero_iff.2 fun c hc => sub_ne_zero.2 fun e => hj (hV.2.2.1 e ▸ hc)

/-- The runs under `hostA` of a step that does not deal keep the known and free parts and grow the table. -/
theorem hostA_run_nodeal {β : Type} (p : OL St β) (hp : p.Calls LC.isDeal 0) (σA : SA St) :
    ∀ r ∈ (lawWith (hostA St) p σA).support, r.2.2 = σA.2 ∧ ExtT σA.1 r.2.1 := by
  intro r hr
  obtain ⟨T, ψs, φs⟩ := σA
  refine ⟨?_, lawWith_inv (Inv := fun σ' : SA St => ExtT T σ'.1)
    (fun c σ' h r hr => fun z b hz => (hostA_grow c σ' r hr).1 z b (h z b hz)) p (fun _ _ h => h) r hr⟩
  rw [lawWith_hostA p hp] at hr
  simp only [PMF.mem_support_map_iff] at hr
  obtain ⟨y, -, rfl⟩ := hr; rfl

/-- **On related outcomes of a notarize vote that are not bad, the game's flag is down and the facts are kept.** -/
theorem notarize_post (hV : St.Valid) (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (sL : State St) (σA : SA St)
    (τ : NB St × Lin.LState St.F (Free St) ℕ) (hR : RelC σA τ) (hI : MInv sL σA τ) :
    ∀ r ∈ (lawWith (hostA St) (stepL St a (.notarize i v M) sL) σA).support,
      ∀ r' ∈ (lawWith (Lin.both (hostNB St)) ((stepL St a (.notarize i v M) sL).via tB) τ).support, r.1 = r'.1 →
      RelC r.2 r'.2 → ¬ BadT r'.2 →
      ¬ badStep (.notarize i v M) (absS σA.2.1 σA.2.2 sL) σA.1 (absS r.2.2.1 r.2.2.2 r.1.2) r.2.1 ∧
        MInv r.1.2 r.2 r'.2 := by
  intro r hr r' hr' e1 e2 hb
  obtain ⟨hA2, hAT⟩ := hostA_run_nodeal _ (stepL_nodeal a _ (by simp) sL) σA r hr
  -- the refused votes
  have refused : stepL St a (.notarize i v M) sL = pure (none, sL) →
      ¬ badStep (.notarize i v M) (absS σA.2.1 σA.2.2 sL) σA.1 (absS r.2.2.1 r.2.2.2 r.1.2) r.2.1 ∧
        MInv r.1.2 r.2 r'.2 := by
    intro hp
    rw [hp, lawWith_pure, PMF.mem_support_pure_iff] at hr
    rw [hp, via_pure, lawWith_pure, PMF.mem_support_pure_iff] at hr'
    subst hr; subst hr'
    refine ⟨?_, hI⟩
    rintro ⟨h0, dig, c, hv, -⟩
    simp only [absS_v1] at hv h0; rw [h0] at hv; cases hv
  rcases hP : sL.locks v with _ | P
  · exact refused (by simp [stepL, hP])
  rcases ht : sL.tabs i (v / St.L) with _ | ⟨tab, ent⟩
  · exact refused (by simp [stepL, hP, ht])
  by_cases hc : i ∉ St.C ∧ St.view M = v ∧ sL.v1 i v = none ∧ (entAt ent v).isSome
  swap
  · exact refused (by simp only [stepL, hP, ht]; rw [if_neg hc])
  obtain ⟨T, ψs, φs⟩ := σA
  obtain ⟨σ, ls⟩ := τ
  simp only at hA2 hAT
  obtain ⟨hi, hvM, h0, hent⟩ := hc
  -- the view's polynomials
  obtain ⟨ψ, φ, hP', hψ, hφ⟩ : ∃ ψ φ, P = knownP ψ ∧ ψs v = some ψ ∧ φs v = some φ := by
    rcases hI.locks v with ⟨h1, -, -⟩ | ⟨ψ, φ, h1, h2, h3⟩
    · rw [hP] at h1; cases h1
    · rw [hP] at h1; exact ⟨ψ, φ, Option.some.inj h1, h2, h3⟩
  -- the named run, piece by piece
  rw [notarize_via a i v M sL hP ht ⟨hi, hvM, h0, hent⟩] at hr'
  rw [lawWith_seq] at hr'; simp only [PMF.mem_support_bind_iff] at hr'
  obtain ⟨y1, hy1, hr'⟩ := hr'
  obtain ⟨d1, n1, k1, p1, l1⟩ := pt_trace _ (σ, ls) y1 hy1
  rw [lawWith_seq] at hr'; simp only [PMF.mem_support_bind_iff] at hr'
  obtain ⟨y2, hy2, hr'⟩ := hr'
  obtain ⟨d2, n2, k2, p2, l2⟩ := pt_trace _ y1.2 y2 hy2
  obtain ⟨y3, hy3, hr'⟩ : ∃ y3 : Unit × NB St × Lin.LState St.F (Free St) ℕ,
      (if (notarizers sL v y1.1).card + 1 = St.D then
        y3 ∈ (lawWith (Lin.both (hostNB St)) (preFullB v y1.1 y2.1) y2.2).support else y3.2 = y2.2) ∧
      r' ∈ (lawWith (Lin.both (hostNB St)) (restN a sL i v M P y1.1 y2.1) y3.2).support := by
    split_ifs at hr' with hc'
    · rw [lawWith_seq] at hr'; simp only [PMF.mem_support_bind_iff] at hr'
      obtain ⟨y3, hy3, hr'⟩ := hr'
      exact ⟨y3, by rw [if_pos hc']; exact hy3, hr'⟩
    · exact ⟨((), y2.2), by rw [if_neg hc'], hr'⟩
  obtain ⟨chk, hs', k4, p4, v4, e4, c4, n4, s4, r4, cr4⟩ := restN_trace a sL i v M P y1.1 y2.1 y3.2 r' hr'
  have g1 := grow_run _ (σ, ls) y1 hy1
  have g2 := grow_run _ y1.2 y2 hy2
  have g3 : Grow y2.2 y3.2 := by
    split_ifs at hy3
    · exact grow_run _ y2.2 y3 hy3
    · rw [hy3]; exact grow_refl _
  have g4 := grow_run _ y3.2 r' hr'
  have g24 : Grow y2.2 r'.2 := grow_trans g3 g4
  have gall : Grow (σ, ls) r'.2 := grow_trans g1 (grow_trans g2 g24)
  -- the outcome is good
  have hnc : ¬ r'.2.1.coll := fun h => hb (Or.inl h)
  have hh0 : ∀ w, r'.2.2.hits w = 0 := fun w => by
    by_contra h; exact hb (Or.inr ⟨w, Nat.pos_of_ne_zero h⟩)
  have hAp : Apart r'.2.1.T := e2.apart hnc
  have hrs : r.1.2 = sNot sL i v M y1.1 chk := by rw [e1, hs']
  obtain ⟨hT', hψs'⟩ : r.2.2 = (ψs, φs) ∧ ExtT T r.2.1 := ⟨hA2, hAT⟩
  -- the digest and multipliers in the tables at the end
  have hdigE : r'.2.1.T (.g (.digest (List.ofFn tab ++ M))) = some y1.1 := (grow_trans g2 g24).1 _ _ d1
  have hmulE : r'.2.1.T (.g (.mult y1.1)) = some y2.1 := g24.1 _ _ d2
  -- the start table's digests, multipliers and tables are in the named table at the end
  have hstart : ∀ w : GIn St, ¬ LockPt w → ∀ b, T (.g w) = some b → r'.2.1.T (.g w) = some b := fun w hw b h =>
    gall.1 _ _ (relC_plain hR hw h)
  have hlen : ∀ t : Dig, (List.ofFn t).length = 64 := fun t => by simp
  have hinp : ∀ (t t' : Dig) (m m' : Bytes), List.ofFn t ++ m = List.ofFn t' ++ m' → t = t' ∧ m = m' := by
    intro t t' m m' h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hlen, hlen])
    exact ⟨List.ofFn_injective h1, h2⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨-, dig', c', hv, hF⟩
    rw [absS_v1, hrs] at hv
    simp only [sNot, update_self, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨-, rfl, rfl⟩ := hv
    rcases hF with ⟨hfull, z, hz, hzT⟩ | ⟨j, M', c'', hj, hjv, hne⟩
    · -- the vote makes the digest full, so the mark before it ran
      have hnot_i : i ∉ notarizers sL v y1.1 := fun h => by
        obtain ⟨-, M'', c'', h'⟩ := mem_not'.1 h; rw [h0] at h'; cases h'
      have hins : notarizers (sNot sL i v M y1.1 chk) v y1.1 = insert i (notarizers sL v y1.1) := by
        ext j; simp only [mem_not', mem_insert, sNot]
        by_cases e : j = i
        · subst e; simp [hi]
        · simp [e]
      have hcard : (notarizers sL v y1.1).card + 1 = St.D := by
        have : notarizers (absS r.2.2.1 r.2.2.2 r.1.2) v y1.1 = notarizers (sNot sL i v M y1.1 chk) v y1.1 := by
          simp only [notarizers, absS_v1, hrs]
        rw [this, hins, card_insert_of_notMem hnot_i] at hfull; exact hfull
      rw [if_pos hcard] at hy3
      -- the salt point is the key's
      have hα' : r.2.1 (.g (.mult y1.1)) = some y2.1 := e2.sub _ _ hmulE
      have hz' : z = GIn.salt y1.1 (keyFrom (knownP ψ) y2.1 (fstFun y2.1 0 φ)) := by
        simp only [saltPoint, absS_locks, hA2, fullLocks, hψ, hφ, hα', Option.some.injEq] at hz
        rw [← hz, keyFrom_eq]
      subst hz'
      -- the guess hits
      have hσz : σ.T (.g (GIn.salt y1.1 (keyFrom (knownP ψ) y2.1 (fstFun y2.1 0 φ)))) ≠ none := by
        obtain ⟨b, hbz⟩ := Option.ne_none_iff_exists'.1 hzT
        rw [relC_plain hR (w := .salt _ _) (by simp [LockPt]) hbz]; simp
      have hnc2 : ¬ y2.2.1.coll := fun h => hnc (g24.2.2.2.2.1 h)
      have hψ2 : y2.2.1.ψs v = some ψ := by rw [p2, p1]; simp only; rw [hR.known]; exact hψ
      have hφ2 : y2.2.2.vec v = some φ := by rw [l2, l1]; simp only; rw [hR.free]; exact hφ
      have hk : fstFun y2.1 0 ∉ Lin.spanOf (y2.2.2.seen v) := by
        rw [l2, l1]
        refine key_hidden_pre hV sL T r.2.1 ls v y1.1 y2.1 i (hI.reads v) hi h0 hcard hAT hα' ?_ ?_ ?_
        · intro d d' b h1 h2
          exact hAp.2.1 d d' b (relC_plain e2 (w := .mult d) (by simp [LockPt]) h1)
            (relC_plain e2 (w := .mult d') (by simp [LockPt]) h2)
        · intro j M' d c h; exact (hI.v1dig j v M' d c h).2.1
        · intro j hj; exact (hI.honest j v hj).1
      have hz2 : y2.2.1.T (.g (GIn.salt y1.1 (keyFrom (knownP ψ) y2.1 (fstFun y2.1 0 φ)))) ≠ none := by
        obtain ⟨b, hbz⟩ := Option.ne_none_iff_exists'.1 hσz
        rw [(grow_trans g1 g2).1 _ _ hbz]; simp
      have hm2 : GIn.salt y1.1 (keyFrom (knownP ψ) y2.1 (fstFun y2.1 0 φ)) ∉ y2.2.1.marked := by
        rw [k2, k1]
        intro hm
        obtain ⟨v', hv'⟩ := hI.marked _ _ hm
        by_cases e : v' = v
        · subst e; omega
        · have hD1 : 0 < St.D := by simp only [Setting.D]; have := hV.1; omega
          obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le hD1 hv')
          obtain ⟨-, Mj, cj, hjv⟩ := mem_not'.1 hj
          obtain ⟨hvj, -, tj, ej, -, hdj⟩ := hI.v1dig j v' Mj y1.1 cj hjv
          have e' := hAp.1 _ _ _ (hstart _ (by simp [LockPt]) _ hdj) hdigE
          obtain ⟨-, rfl⟩ := hinp _ _ _ _ e'
          exact e (hvj.symm.trans hvM)
      have hpos := preFull_hit hV v y1.1 y2.1 y2.2.1 y2.2.2 hnc2 hψ2 hφ2 hk hz2 hm2 y3 hy3
      have := lt_of_lt_of_le hpos (g4.2.2.2.2.2.2.2 v)
      rw [hh0 v] at this; exact absurd this (lt_irrefl 0)
    · simp only [absS_v1] at hjv
      obtain ⟨-, -, tj, ej, htj, hdj⟩ := hI.v1dig j v M' y1.1 c'' hjv
      have e := hAp.1 _ _ _ (hstart _ (by simp [LockPt]) _ hdj) hdigE
      obtain ⟨rfl, rfl⟩ := hinp _ _ _ _ e
      simp only [absS_tabs] at hne
      rcases hne with hne | hne
      · exact hne rfl
      · obtain ⟨ex, es, hes, hx⟩ := hI.tabs j _ _ _ htj
        obtain ⟨ex', es', hes', hx'⟩ := hI.tabs i _ _ _ ht
        have e' := hAp.2.2 _ _ _ _ _ (hstart (.table ex es) (by simp [LockPt]) _ hx)
          (hstart (.table ex' es') (by simp [LockPt]) _ hx')
        simp only [Prod.mk.injEq] at e'
        obtain ⟨-, e''⟩ := e'
        rw [htj, ht, ← hes, ← hes', e''] at hne
        exact hne rfl
  · -- the facts after the vote
    have hr2 : r.2 = (r.2.1, ψs, φs) := Prod.ext rfl hA2
    rw [hrs, hr2]
    -- the step state after the vote
    have hv1 : ∀ j w, (sNot sL i v M y1.1 chk).v1 j w = if j = i ∧ w = v then some (M, y1.1, chk) else sL.v1 j w := by
      intro j w
      simp only [sNot]
      by_cases e1 : j = i
      · subst e1; by_cases e2 : w = v
        · subst e2; simp
        · simp [e2]
      · simp [e1]
    have hnot_i : i ∉ notarizers sL v y1.1 := fun h => by
      obtain ⟨-, M'', c'', h'⟩ := mem_not'.1 h; rw [h0] at h'; cases h'
    have hsub : ∀ w d, notarizers sL w d ⊆ notarizers (sNot sL i v M y1.1 chk) w d := by
      intro w d j hj
      obtain ⟨hjc, M', c', hv⟩ := mem_not'.1 hj
      refine mem_not'.2 ⟨hjc, M', c', ?_⟩
      rw [hv1]; split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; rw [h0] at hv; cases hv
      · exact hv
    have hins : notarizers (sNot sL i v M y1.1 chk) v y1.1 = insert i (notarizers sL v y1.1) := by
      ext j; simp only [mem_not', mem_insert]
      rw [hv1]
      by_cases e : j = i
      · subst e; simp [hi]
      · simp [e]
    have hfullN : ∀ w d, St.D ≤ (notarizers (sNot sL i v M y1.1 chk) w d).card →
        St.D ≤ (notarizers sL w d).card ∨ (w = v ∧ d = y1.1 ∧ (notarizers sL v y1.1).card + 1 = St.D) := by
      intro w d hD
      by_cases e : w = v ∧ d = y1.1
      · obtain ⟨hw, hd⟩ := e
        rw [hw, hd] at hD ⊢
        have hins : notarizers (sNot sL i v M y1.1 chk) v y1.1 = insert i (notarizers sL v y1.1) := by
          ext j; simp only [mem_not', mem_insert]
          rw [hv1]
          by_cases e : j = i
          · subst e; simp [hi]
          · simp [e]
        rw [hins, card_insert_of_notMem hnot_i] at hD
        by_cases h : St.D ≤ (notarizers sL v y1.1).card
        · exact Or.inl h
        · exact Or.inr ⟨rfl, rfl, by omega⟩
      · left
        have : notarizers (sNot sL i v M y1.1 chk) w d = notarizers sL w d := by
          ext j; simp only [mem_not']
          rw [hv1]
          split_ifs with e'
          · obtain ⟨rfl, rfl⟩ := e'
            simp only [Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨-, M', c', -, rfl, -⟩; exact absurd ⟨rfl, rfl⟩ e
            · rintro ⟨-, M', c', h⟩; rw [h0] at h; cases h
          · rfl
        rw [← this]; exact hD
    -- the named run up to the rest
    have hy3f : y3.2.1.T = y2.2.1.T ∧ y3.2.1.TN = y2.2.1.TN ∧ y3.2.1.ψs = y2.2.1.ψs ∧ y3.2.2.vec = y2.2.2.vec ∧
        y3.2.2.seen = y2.2.2.seen ∧ ∀ z ∈ y3.2.1.marked, z ∈ y2.2.1.marked ∨
          ((notarizers sL v y1.1).card + 1 = St.D ∧ ((∃ φq, z = GIn.salt y1.1 φq) ∨ ∃ j e, z = GIn.check y1.1 j e)) := by
      split_ifs at hy3 with hc'
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := preFullB_trace v y1.1 y2.1 y2.2 y3 hy3
        exact ⟨a1, a2, a3, a4, a5, fun z hz => (a6 z hz).imp id fun h => ⟨hc', h⟩⟩
      · rw [hy3]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun z hz => Or.inl hz⟩
    obtain ⟨t3, n3, p3, v3, s3, m3⟩ := hy3f
    have hTN3 : y3.2.1.TN = σ.TN := by rw [n3, n2, n1]
    have hseen3 : y3.2.2.seen = ls.seen := by rw [s3, l2, l1]
    have hvec3 : y3.2.2.vec = ls.vec := by rw [v3, l2, l1]
    have hψ3 : y3.2.1.ψs = σ.ψs := by rw [p3, p2, p1]
    have hmk2 : y2.2.1.marked = σ.marked := by rw [k2, k1]
    have hφls : ls.vec v = some φ := by rw [hR.free]; exact hφ
    -- check points keep their values through the named run
    have kpt : ∀ (z : Point St) (t : NB St × Lin.LState St.F (Free St) ℕ), (∀ d j e, z ≠ .g (.check d j e)) →
        ∀ y ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.pt z)) : ON St _) t).support,
          ∀ d j e, y.2.1.T (.g (.check d j e)) = t.1.T (.g (.check d j e)) := fun z t hz =>
      keepsChk_run _ (hz_call (by
        cases z with
        | h x => rfl
        | g w =>
          cases w with
          | check d j e => exact absurd rfl (hz d j e)
          | _ => rfl)) t
    have hchk3 : ∀ d j e, y3.2.1.T (.g (.check d j e)) = σ.T (.g (.check d j e)) := by
      intro d j e
      rw [t3, kpt _ y1.2 (fun _ _ _ h => by cases h) y2 hy2, kpt _ (σ, ls) (fun _ _ _ h => by cases h) y1 hy1]
    have hchk : ∀ d j e, r'.2.1.T (.g (.check d j e)) = σ.T (.g (.check d j e)) := by
      intro d j e
      rw [keepsChk_run _ (restN_keeps a sL i v M P y1.1 y2.1) y3.2 r' hr' d j e, hchk3]
    -- the start and end tables
    have hT'd : r.2.1 (.g (.digest (List.ofFn tab ++ M))) = some y1.1 := e2.sub _ _ hdigE
    have hT'm : r.2.1 (.g (.mult y1.1)) = some y2.1 := e2.sub _ _ hmulE
    have hSeen : ∀ w, Seen sL T w ⊆ Seen (sNot sL i v M y1.1 chk) r.2.1 w := by
      intro w q hq
      rcases hq with (⟨j, M', d, c, β, hj, hv, hm, rfl⟩ | ⟨d, β, hD, hm, rfl⟩) | ⟨j, M', hj, hv, rfl⟩
      · refine Or.inl (Or.inl ⟨j, M', d, c, β, hj, ?_, hAT _ _ hm, rfl⟩)
        rw [hv1]; split_ifs with e
        · obtain ⟨rfl, rfl⟩ := e; rw [h0] at hv; cases hv
        · exact hv
      · exact Or.inl (Or.inr ⟨d, β, le_trans hD (card_le_card (hsub w d)), hAT _ _ hm, rfl⟩)
      · exact Or.inr ⟨j, M', hj, hv, rfl⟩
    -- the rows at the end
    have hrows : ∀ j w M' d c β, (sNot sL i v M y1.1 chk).v1 j w = some (M', d, c) → r.2.1 (.g (.mult d)) = some β →
        fstFun β (St.x j) ∈ r'.2.2.seen w := by
      intro j w M' d c β hv hm
      rw [hv1] at hv
      split_ifs at hv with e
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨-, rfl, -⟩ := hv
        rw [hT'm] at hm; cases hm
        exact r4 φ (by rw [hvec3]; exact hφls)
      · obtain ⟨-, hmi, -⟩ := hI.v1dig j w M' d c hv
        obtain ⟨β', hβ'⟩ := Option.isSome_iff_exists.1 hmi
        have e : β = β' := by have := hAT _ _ hβ'; rw [hm] at this; exact Option.some.inj this
        rw [e]; exact gall.2.2.2.2.2.2.1 w _ (hI.rows j w M' d c β' hv hβ')
    -- before a vote that makes the digest full, its key is hidden and it is full in no view
    have keyHid : (notarizers sL v y1.1).card + 1 = St.D → fstFun y2.1 0 ∉ Lin.spanOf (ls.seen v) := fun hcard =>
      key_hidden_pre hV sL T r.2.1 ls v y1.1 y2.1 i (hI.reads v) hi h0 hcard hAT hT'm
        (fun d d' b h1 h2 => hAp.2.1 d d' b (relC_plain e2 (w := .mult d) (by simp [LockPt]) h1)
          (relC_plain e2 (w := .mult d') (by simp [LockPt]) h2))
        (fun j M' d c h => (hI.v1dig j v M' d c h).2.1) (fun j hj => (hI.honest j v hj).1)
    have noFull : (notarizers sL v y1.1).card + 1 = St.D → ∀ w, St.D ≤ (notarizers sL w y1.1).card → False := by
      intro hcard w hw
      by_cases e : w = v
      · subst e; omega
      · have hD1 : 0 < St.D := by simp only [Setting.D]; have := hV.1; omega
        obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le hD1 hw)
        obtain ⟨-, Mj, cj, hjv⟩ := mem_not'.1 hj
        obtain ⟨hvj, -, tj, ej, -, hdj⟩ := hI.v1dig j w Mj y1.1 cj hjv
        have e' := hAp.1 _ _ _ (hstart _ (by simp [LockPt]) _ hdj) hdigE
        obtain ⟨-, rfl⟩ := hinp _ _ _ _ e'
        exact e (hvj.symm.trans hvM)
    have hmfull : ∀ w d β, St.D ≤ (notarizers sL w d).card → r.2.1 (.g (.mult d)) = some β → T (.g (.mult d)) = some β := by
      intro w d β hD hm
      have hD1 : 0 < St.D := by simp only [Setting.D]; have := hV.1; omega
      obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le hD1 hD)
      obtain ⟨-, Mj, cj, hjv⟩ := mem_not'.1 hj
      obtain ⟨β', hβ'⟩ := Option.isSome_iff_exists.1 (hI.v1dig j w Mj d cj hjv).2.1
      have hβ'' : T (.g (.mult d)) = some β' := hβ'
      have := hAT _ _ hβ''; rw [hm] at this
      rw [hβ'', Option.some.inj this]
    have hσψ : σ.ψs = ψs := hR.known
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrows, ?_, ?_, ?_, ?_, ?_⟩
    · -- locks
      intro w; exact hI.locks w
    · -- honest
      intro j w hj
      refine ⟨?_, (hI.honest j w hj).2⟩
      rw [hv1]; split_ifs with e
      · exact absurd (e.1 ▸ hj) hi
      · exact (hI.honest j w hj).1
    · -- reads
      intro w q hq
      rcases s4 w q hq with h | ⟨rfl, h | ⟨hfull, β, hβ, rfl⟩⟩
      · rw [hseen3] at h
        exact Submodule.span_le.2 (fun q' hq' => Submodule.span_mono (hSeen w) (hI.reads w q' hq')) h
      · subst h
        exact Submodule.subset_span (Or.inl (Or.inl ⟨i, M, y1.1, chk, y2.1, hi, by rw [hv1]; simp, hT'm, rfl⟩))
      · exact Submodule.subset_span (Or.inl (Or.inr ⟨y1.1, β, hfull.ge, e2.sub _ _ hβ, rfl⟩))
    · -- keys
      intro w d β hD hm
      exact key_in_span hV β _ hD _ fun j hj => by
        obtain ⟨-, M', c, hv⟩ := mem_not'.1 hj
        exact Submodule.subset_span (hrows j w M' d c β hv hm)
    · -- marked
      intro d φq hm
      rw [k4] at hm
      rcases m3 _ hm with h | ⟨hc', h | ⟨j, e, h⟩⟩
      · rw [hmk2] at h
        obtain ⟨w, hw⟩ := hI.marked d φq h
        exact ⟨w, le_trans hw (card_le_card (hsub w d))⟩
      · obtain ⟨φq', h⟩ := h; simp only [GIn.salt.injEq] at h; obtain ⟨rfl, -⟩ := h
        exact ⟨v, by rw [hins, card_insert_of_notMem hnot_i]; omega⟩
      · cases h
    · -- v1dig
      intro j w M' d c hv
      rw [hv1] at hv
      split_ifs at hv with e
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, -⟩ := hv
        exact ⟨hvM, by rw [hT'm]; rfl, tab, ent, ht, hT'd⟩
      · obtain ⟨h1, h2, tb, en, h3, h4⟩ := hI.v1dig j w M' d c hv
        obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 h2
        exact ⟨h1, by rw [hAT _ _ hβ]; rfl, tb, en, h3, hAT _ _ h4⟩
    · -- tabs
      intro j κ tb en h
      obtain ⟨ex, es, h1, h2⟩ := hI.tabs j κ tb en h
      exact ⟨ex, es, h1, hAT _ _ h2⟩
    · -- checks
      intro j w M' d c hv
      rw [hv1] at hv
      split_ifs at hv with e
      · obtain ⟨rfl, rfl⟩ := e
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, rfl⟩ := hv
        obtain ⟨v', α', hc, -⟩ := c4
        have hwf := e2.wf _ _ _ _ hc
        rw [hA2] at hwf
        have hwf' : NameWF r.2.1 ψs (.check, y1.1, j) w y2.1 :=
          ⟨⟨List.ofFn tab ++ M, hT'd, by rw [List.drop_left' (hlen tab)]; exact hvM⟩, fun _ => hT'm,
            fun h => by simp [LLab.second] at h, by rw [hψ]; simp⟩
        obtain ⟨e1', -⟩ := nameWF_unique hAp (fun b d h => relC_plain e2 (w := .digest b) (by simp [LockPt]) h)
          (fun d a h => relC_plain e2 (w := .mult d) (by simp [LockPt]) h) hwf' hwf
        exact ⟨α', by rw [hc, e1']⟩
      · obtain ⟨β, hβ⟩ := hI.checks j w M' d c hv
        exact ⟨β, gall.2.1 _ _ hβ⟩
    · -- pads
      intro j w M' hv
      obtain ⟨d, a, h1, h2⟩ := hI.pads j w M' hv
      exact ⟨d, a, digOf_mono rfl hAT h1, gall.2.1 _ _ h2⟩
    · -- fin
      intro j w M' hv
      obtain ⟨d, h1, h2, h3⟩ := hI.fin j w M' hv
      exact ⟨d, digOf_mono rfl hAT h1, le_trans h2 (card_le_card (hsub w d)), h3⟩
    · -- padNames
      intro d j a w β hn
      rcases n4 _ _ hn with ⟨j', e⟩ | e | h
      · simp at e
      · simp at e
      · rw [hTN3] at h; exact hI.padNames d j a w β h
    · -- v1locks
      intro j w x hv
      rw [hv1] at hv
      split_ifs at hv with e
      · obtain ⟨rfl, rfl⟩ := e; show sL.locks _ ≠ none; rw [hP]; simp
      · exact hI.v1locks j w x hv
    · -- chkSep
      have e2' : RelC (r.2.1, ψs, φs) r'.2 := hr2 ▸ e2
      intro d j c w β hj hn hpre e he hT'
      rcases e2'.rest _ _ hT' with hσ' | ⟨n', a', w', β', hn', hz⟩
      swap
      · simp only [truePt, Point.g.injEq] at hz
        obtain ⟨e1', e2'', e3', e4'⟩ := point_inj (lab := LLab.check) hz
        obtain ⟨l', d', j'⟩ := n'
        simp only at e1' e2'' e3' e4'
        subst e1' e2'' e3'
        rw [hn] at hn'; simp only [Option.some.injEq, Prod.mk.injEq] at hn'
        obtain ⟨-, rfl, rfl⟩ := hn'
        exact he e4'
      have hσ : σ.T (.g (.check d j e)) = some c := by rw [← hchk]; exact hσ'
      have hk3 : y3.2.1.ψs = ψs := by rw [hψ3, hσψ]
      rcases hn0 : σ.TN (.check, d, j) with _ | ⟨c0, w0, β0⟩
      · rcases n4 _ _ hn with ⟨j', e'⟩ | e' | h'
        · simp at e'
        · simp only [Prod.mk.injEq] at e'
          obtain ⟨-, hd, hji⟩ := e'
          subst hd
          rw [hji] at hn hσ hn0
          obtain ⟨v', α', hc4, hc4'⟩ := c4
          have hvα := hc4' (by rw [hTN3]; exact hn0)
          rw [hn] at hc4
          simp only [Option.some.injEq, Prod.mk.injEq] at hc4
          obtain ⟨hcc, hww, hββ⟩ := hc4
          rw [hww, hvα.1, hββ, hvα.2] at hpre
          rcases cr4 φ (by rw [hvec3]; exact hφls) (zc_ne hV hi) (by rw [hTN3]; exact hn0) with hcol | hall | ⟨hcopy, hspan⟩
          · exact hnc hcol
          · exact hall e (by rw [hchk3, hσ, hcc])
          · rw [hseen3] at hspan
            rcases hpre with hk | hfull
            · exact hk (spanOf_mono (fun q hq => Submodule.subset_span (gall.2.2.2.2.2.2.1 _ q hq)) hspan)
            · rcases hfullN _ _ hfull with hold | ⟨-, -, hcard⟩
              · have hmT := hmfull _ _ _ hold hT'm
                have habs := hI.chkFull _ _ _ _ hi hold hmT hn0
                have hsplit := elem_split hψ hφ y3.2.1 hk3 .check y2.1 i
                have hlk : lockFun (LLab.check (St := St)).second y2.1 (ptOf LLab.check.at) = fstFun y2.1 0 := rfl
                rw [hlk] at hsplit
                have hσ0 : σ.T (.g (.check y1.1 i (elemN ψs φs (.check, y1.1, i) v y2.1))) = none := by
                  rcases h : σ.T (.g (.check y1.1 i (elemN ψs φs (.check, y1.1, i) v y2.1))) with _ | x
                  · rfl
                  · have := hR.sub _ _ h; simp only at this habs; rw [habs] at this; cases this
                have h3 := hchk3 y1.1 i (elemN ψs φs (.check, y1.1, i) v y2.1)
                rw [hσ0] at h3
                simp only [elemN] at h3
                rw [hsplit] at h3
                rw [h3] at hcopy; cases hcopy
              · exact keyHid hcard hspan
        · rw [hTN3, hn0] at h'; cases h'
      · have hn' : r'.2.1.TN (.check, d, j) = some (c0, w0, β0) := gall.2.1 _ _ hn0
        rw [hn] at hn'; simp only [Option.some.injEq, Prod.mk.injEq] at hn'
        obtain ⟨rfl, rfl, rfl⟩ := hn'
        refine hI.chkSep d j c w β hj hn0 ?_ e he (hR.sub _ _ hσ)
        rcases hpre with hk | hfull
        · exact Or.inl fun h => hk (spanOf_mono (fun q hq => Submodule.subset_span (gall.2.2.2.2.2.2.1 _ q hq)) h)
        · rcases hfullN w d hfull with hold | ⟨hw, hd, hcard⟩
          · exact Or.inr hold
          · left
            subst hd
            have hw' := hw.symm
            subst hw'
            have hwf := (hR.wf _ _ _ _ hn0).2.1 rfl
            have := hAT _ _ hwf; rw [hT'm] at this; cases this
            exact keyHid hcard
    · -- chkFull
      have e2' : RelC (r.2.1, ψs, φs) r'.2 := hr2 ▸ e2
      intro d j w β hj hD hm hn
      by_contra hne
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
      have hσ' : r'.2.1.T (.g (.check d j (elemN ψs φs (.check, d, j) w β))) = some b := by
        rcases e2'.rest _ _ hb with h | ⟨n', a', w', β', hn', hz⟩
        · exact h
        · simp only [truePt, Point.g.injEq] at hz
          obtain ⟨e1', e2'', e3', -⟩ := point_inj (lab := LLab.check) hz
          obtain ⟨l', d', j'⟩ := n'
          simp only at e1' e2'' e3'
          subst e1' e2'' e3'
          rw [hn] at hn'; cases hn'
      have hσ : σ.T (.g (.check d j (elemN ψs φs (.check, d, j) w β))) = some b := by rw [← hchk]; exact hσ'
      have hn0 : σ.TN (.check, d, j) = none := by
        rcases h : σ.TN (.check, d, j) with _ | x
        · rfl
        · rw [gall.2.1 _ _ h] at hn; cases hn
      rcases hfullN w d hD with hold | ⟨hw, hd, hcard⟩
      · have habs := hI.chkFull d j w β hj hold (hmfull w d β hold hm) hn0
        have := hR.sub _ _ hσ; simp only at this habs; rw [habs] at this; cases this
      · subst hd
        have hw' := hw.symm
        subst hw'
        rw [hT'm] at hm; cases hm
        rw [if_pos hcard] at hy3
        have hk3 : y2.2.1.ψs = ψs := by rw [p2, p1]; exact hσψ
        have hsplit := elem_split hψ hφ y2.2.1 hk3 .check y2.1 j
        have hlk : lockFun (LLab.check (St := St)).second y2.1 (ptOf LLab.check.at) = fstFun y2.1 0 := rfl
        rw [hlk] at hsplit
        have hnc2 : ¬ y2.2.1.coll := fun h => hnc (g24.2.2.2.2.1 h)
        have hφ2 : y2.2.2.vec v = some φ := by rw [l2, l1]; exact hφls
        have hk2 : fstFun y2.1 0 ∉ Lin.spanOf (y2.2.2.seen v) := by rw [l2, l1]; exact keyHid hcard
        have hn2 : y2.2.1.TN (.check, y1.1, j) = none := by rw [n2, n1]; exact hn0
        have hz2 : y2.2.1.T (.g (.check y1.1 j (knownOf y2.2.1 v .check y2.1 j + zcOf .check j * fstFun y2.1 0 φ))) ≠ none := by
          have := (grow_trans g1 g2).1 _ _ hσ
          simp only [elemN] at this; rw [hsplit] at this; rw [this]; simp
        have hm2 : GIn.check y1.1 j (knownOf y2.2.1 v .check y2.1 j + zcOf .check j * fstFun y2.1 0 φ) ∉ y2.2.1.marked := by
          rw [hmk2]; intro h
          obtain ⟨w', hw'⟩ := hI.chkMarked _ _ _ h
          exact noFull hcard w' hw'
        have hpos := preFull_hit_chk v y1.1 y2.1 y2.2.1 y2.2.2 hnc2 hφ2 hk2 j (zc_ne hV hj) hn2 hz2 hm2 y3 hy3
        have := lt_of_lt_of_le hpos (g4.2.2.2.2.2.2.2 v)
        rw [hh0 v] at this; exact absurd this (lt_irrefl 0)
    · -- chkMarked
      intro d j e hm
      rw [k4] at hm
      rcases m3 _ hm with h | ⟨hc', h | ⟨j', e', h⟩⟩
      · rw [hmk2] at h
        obtain ⟨w, hw⟩ := hI.chkMarked d j e h
        exact ⟨w, le_trans hw (card_le_card (hsub w d))⟩
      · obtain ⟨φq', h⟩ := h; cases h
      · simp only [GIn.check.injEq] at h; obtain ⟨rfl, -, -⟩ := h
        exact ⟨v, by rw [hins, card_insert_of_notMem hnot_i]; omega⟩

/-- The coupling of a notarize vote. -/
theorem moveC_notarize (hV : St.Valid) (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (u : LA St) (w : LN St)
    (hM : RelM u w) (hB : ¬ BadN w) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelM r.2 r'.2) ∨ BadN r'.2) 1 0 (hLA St a (.notarize i v M) u)
      (hLN St a (.notarize i v M) w) := by
  obtain ⟨sL, σA, fl⟩ := u
  obtain ⟨sL', τ⟩ := w
  obtain ⟨e0, hfl, hR, hI⟩ := hM
  simp only at e0 hfl hR hI
  subst e0
  exact moveC_gen a _ (sL, σA, fl) (sL, τ) ⟨rfl, hfl, hR, hI⟩ (notarize_wf a i v M sL σA hI.locks)
    (fun r hr r' hr' e1 e2 hb => notarize_post hV a i v M sL σA τ hR hI r hr r' hr' e1 e2 hb)

end Freshet.Views
