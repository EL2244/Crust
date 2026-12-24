import Graupel.Adaptive.Quantum.Proof.FetchBelow
/-! # Unlock strings may be fetched when their party is corrupted -/
noncomputable section
namespace Graupel.Falls.Sums.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
variable {Z κ β σ α α' : Type} {V : Z → Type}

/-! ## The relation -/
abbrev Kept' := Option (Fin P4) × Vec 5 Fq
/-- The table W of the second layer holds the coins that the first has written, and the strings of corrupted parties. -/
structure Inv (n : ℕ) (t : Tries Kept') (s : Held) (W : Tab Place.Ans) (sl : Sealed) (u u' : Shown) : Prop where
  few : #t.fallen < n
  shown : ∀ τ, u τ ⊆ t.fallen
  shown' : ∀ τ, u' τ ⊆ t.fallen
  wide : ∀ τ H sd, sl τ = some (H, sd) → n ≤ #(H ∪ t.fallen)
  kept : ∀ τ h, t.kept τ = some h → h.x.τ = τ ∧ n ≤ #h.x.S
  once : ∀ z τ, s.string z = some τ → t.sealed τ ≠ none ∧ z ∈ t.taken
  plain : ∀ z : Place, z.u ≠ .unlock → W z = s.written z
  unlock : ∀ j x c, s.written ⟨j, x, .unlock, c⟩ = none ∧
    W ⟨j, x, .unlock, c⟩ = if j ∈ t.fallen then (s.string ⟨j, x, .unlock, c⟩).map (stringOf sl j) else none
variable {n : ℕ} {t t' : Tries Kept'} {s s' : Held} {W : Tab Place.Ans} {sl : Sealed} {u u' : Shown}
theorem Inv.more (k : Inv n t s W sl u u') (τ H sd) (e : sl τ = some (H, sd)) : ∃ i ∈ H, i ∉ t.fallen := by
  by_contra c
  have : H ∪ t.fallen ⊆ t.fallen := union_subset (fun i a => by_contra fun b => c ⟨i, a, b⟩) Subset.rfl
  exact absurd ((k.wide τ H sd e).trans (card_le_card this)) (not_le.2 k.few)
theorem Inv.keep (k : Inv n t s W sl u u') (f : t'.fallen = t.fallen) (kept : ∀ τ h, t'.kept τ = some h → h.x.τ = τ ∧ n ≤ #h.x.S)
    (sealed : t'.sealed = t.sealed) (taken : t.taken ⊆ t'.taken) (a : s'.string = s.string) (b : s'.written = s.written) :
    Inv n t' s' W sl u u' :=
  ⟨f ▸ k.few, f ▸ k.shown, f ▸ k.shown', f ▸ k.wide, kept, fun z τ e => let c := k.once z τ (a ▸ e); ⟨sealed ▸ c.1, taken c.2⟩,
    b ▸ k.plain, f ▸ a ▸ b ▸ k.unlock⟩
theorem take_eq {H f} (e : t.take H f = some t') : t' = { t with taken := (f.flatMap fun g => H.toList.map g) ++ t.taken } := by
  simp only [Tries.take] at e
  split_ifs at e
  exact (Option.some.inj e).symm
theorem use_ne (k : Kind) : k.use ≠ .unlock := by cases k <;> nofun
theorem links_sim (E : Evaluator) (j v) : ∀ (l : List Chain) (A B : Tab Place.Ans), (∀ z : Place, z.u ≠ .unlock → B z = A z) →
    Sim (fun a b => a.1 = b.1 ∧ (∀ z : Place, z.u ≠ .unlock → b.2 z = a.2 z) ∧ ∀ z : Place, z.u = .unlock → a.2 z = A z ∧ b.2 z = B z)
      (links E j v l A) (links E j v l B)
  | [], _, _, h => .pure ⟨rfl, h, fun _ _ => ⟨rfl, rfl⟩⟩
  | a :: l, A, B, h => by
    simp only [links]
    split_ifs
    · refine .draw _ fun r _ => .map ((links_sim E j v l _ _ fun z q => ?_).mono fun _ _ e => ⟨by rw [e.1], e.2.1, fun z q => ?_⟩)
      · by_cases c : z = a.y.place j
        · subst c; rw [update_self, update_self]
        · rw [update_of_ne c, update_of_ne c]; exact h z q
      · have c : z ≠ a.y.place j := fun c => use_ne a.k (by rw [c] at q; exact q)
        simpa only [update_of_ne c] using e.2.2 z q
    · exact .map ((links_sim E j v l A B h).mono fun _ _ e => ⟨by rw [e.1], e.2⟩)

/-! ## The steps -/
variable (code : κ → Signer.Code V (Sign.Top.Ans engine) β Batch Dig σ) (last : κ → Signer.Last caps V) (key : κ → PK)
  (g : (z : Z) → V z) (g₀ : (z : Place) → z.Ans)
theorem fetch_all (i : Party) (D : Finset Party) (m : i ∈ D) (more : ∀ τ H sd, sl τ = some (H, sd) → ∃ k ∈ H, k ∉ D) :
    ∀ (l : List Place) (W : Tab Place.Ans) (b : Signer.State κ β σ), b.2.2.sealed = sl → (∀ τ, b.2.2.shown τ ⊆ D) →
    ∃ W' u', (∀ τ, u' τ ⊆ D) ∧
      lawWith (host code last key g g₀) (l.foldlM (fetch i) { s with written := W }) b = .pure ({ s with written := W' }, reshown u' b) ∧
      (∀ z : Place, z.u ≠ .unlock ∨ z.j ≠ i ∨ s.string z = none → W' z = W z) ∧
      ∀ x c τ, s.string ⟨i, x, .unlock, c⟩ = some τ → ⟨i, x, .unlock, c⟩ ∈ l ∨ W ⟨i, x, .unlock, c⟩ = some (stringOf sl i τ) →
        W' ⟨i, x, .unlock, c⟩ = some (stringOf sl i τ)
  | [], W, b, _, sub => ⟨W, _, sub, rfl, fun _ _ => rfl, fun _ _ _ _ h => h.resolve_left nofun⟩
  | z :: l, W, b, e, sub => by
    by_cases c : ∃ x c τ, z = ⟨i, x, .unlock, c⟩ ∧ s.string z = some τ
    · obtain ⟨x, c, τ, rfl, q⟩ := c
      obtain ⟨y, u₁, a1, a2, a3⟩ := hosting_string code last key τ i b D m sub fun H sd d => more τ H sd (e ▸ d)
      obtain ⟨W', u', b1, b2, b3, b4⟩ := fetch_all i D m more l (update W ⟨i, x, .unlock, c⟩ (some (y.getD 0))) (reshown u₁ b) e a1
      refine ⟨W', u', b1, ?_, fun z h => (b3 z h).trans (update_of_ne ?_ ..), fun x' c' τ' q' h => b4 x' c' τ' q' ?_⟩
      · rw [List.foldlM_cons, lawWith_seq]
        simp only [fetch, q, if_true]
        erw [lawWith_map, law_string code last key g g₀ a3]
        rw [PMF.pure_map, PMF.pure_bind]; exact b2
      · rintro rfl; simp [q] at h
      · by_cases d : (⟨i, x', .unlock, c'⟩ : Place) = ⟨i, x, .unlock, c⟩
        · cases d; cases q.symm.trans q'; exact .inr ((update_self ..).trans (congrArg some (e ▸ a2)))
        · rw [update_of_ne d]; exact h.imp_left fun h => (List.mem_cons.1 h).resolve_left d
    · obtain ⟨W', u', b1, b2, b3, b4⟩ := fetch_all i D m more l W b e sub
      refine ⟨W', u', b1, ?_, b3, fun x c' τ q h => b4 x c' τ q (h.imp_left fun h => (List.mem_cons.1 h).resolve_left fun d =>
        c ⟨x, c', τ, d.symm, d ▸ q⟩)⟩
      have : fetch i { s with written := W } z = pure { s with written := W } := by
        unfold fetch
        split
        · rename_i j x c' τ q
          exact if_neg fun d => c ⟨x, c', τ, by rw [d], q⟩
        · rfl
      rw [List.foldlM_cons, this, pure_bind]; exact b2
variable {code last key g g₀}
theorem both_sample {γ : Type} (d : PMF γ) {w} {f : γ → Below α} {f' : γ → Below α'} {post}
    (h : ∀ a, (judge code last key g g₀).J w (f a) (f' a) post) : (judge code last key g g₀).J w (sample d >>= f) (sample d >>= f') post :=
  Judge.draw _ d fun a _ => h a
theorem both_draw {k : Kind} (y : Family k) (H e c) {w} {f : _ → Below α} {f' : _ → Below α'} {post}
    (h : ∀ r ch, (judge code last key g g₀).J w (f (r, { s with chains := ch })) (f' (r, { s with chains := ch, written := W })) post) :
    (judge code last key g g₀).J w (sample (s.draw y H e c) >>= f) (sample (Held.draw { s with written := W } y H e c) >>= f') post :=
  fun F F' l => by
    show avg (PMF.bind _ _) _ ≤ avg (PMF.bind _ _) _
    simp only [Held.draw, PMF.bind_map, avg_bind]
    exact avg_le_avg fun r _ => h r _ F F' l
/-- Equal replies and related states. -/
def Post (n : ℕ) {ρ : Type} (a b : ρ × Tries Kept' × Held) (w : Signer.State κ β σ × Signer.State κ β σ) : Prop :=
  a.1 = b.1 ∧ ∃ W sl u u', b.2 = (a.2.1, { a.2.2 with written := W }) ∧ Tied sl u u' w ∧ Inv n a.2.1 a.2.2 W sl u u'
variable (E : Evaluator) (T : Table) {w : Signer.State κ β σ × Signer.State κ β σ} (r : Tied sl u u' w) (k : Inv n t s W sl u u')
include r k
theorem serve_both (x : Call) (h1 : ∀ z, x ≠ .look z) (h2 : ∀ i, x ≠ .fall i) : (judge code last key g g₀).J w ((calling E T).serve E T n x (t, s))
    ((calling E T).serve E T n x (t, { s with written := W })) (Post n) := by
  have le : ∀ (k k' : ℕ) (w : Signer.State κ β σ × Signer.State κ β σ), k ≤ k' → Tied sl u u' w → Tied sl u u' w := fun _ _ _ _ => id
  have up (z) : (judge code last key g g₀).Still (fun _ => Tied sl u u') 0 ((calling E T).up z) ((calling E T).up z) :=
    below_still code last key g g₀ nofun nofun
  have no {ρ : Type} (a : ρ) : (judge code last key g g₀).J w (pure (a, t, s)) (pure (a, t, { s with written := W })) (Post n) :=
    Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
  cases x
  case look z => exact absurd rfl (h1 z)
  case fall i => exact absurd rfl (h2 i)
  all_goals simp only [Code.serve]
  case ora z => exact Judge.map _ (up z 0 w r) fun _ _ _ e => ⟨e.1, W, sl, u, u', rfl, e.2, k⟩
  case more pre nb =>
    split_ifs; swap; · exact no _
    refine Judge.bind _ (((below_still code last key g g₀ (x := .more _) nofun nofun).map _) 0 w r) ?_
    rintro a _ w ⟨rfl, r⟩
    refine Judge.bind _ (up _ 0 w r) ?_
    rintro a _ w ⟨rfl, r⟩
    exact Judge.map _ (Still.streams le up _ _ 0 w r) fun _ _ _ e =>
      ⟨rfl, W, sl, u, u', e.1 ▸ rfl, e.2, k.keep rfl k.kept rfl (List.Subset.refl _) rfl rfl⟩
  case moment x =>
    split; swap; · exact no _
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    split_ifs with c; swap; · exact no _
    refine Judge.bind _ (mid := fun a b w => ∃ ch, a.2.2 = { s with chains := ch } ∧
      b = (a.1, a.2.1, { s with chains := ch, written := W }) ∧ Tied sl u u' w) ?_ ?_
    · refine Judge.draw _ _ fun ⟨e, o⟩ _ => Judge.draw _ _ fun ⟨e', o'⟩ _ => both_draw _ _ _ _ fun y ch => both_draw _ _ _ _ fun y' ch' => ?_
      refine Judge.bind _ (below_still code last key g g₀ (x := .moment _) nofun nofun 0 w r) ?_
      rintro a _ w ⟨rfl, r⟩
      exact Judge.ret _ ⟨ch', rfl, rfl, r⟩
    rintro ⟨a, y, _⟩ _ w ⟨ch, rfl, rfl, r⟩
    refine Judge.bind _ (Still.digest le up _ _ 0 w r) ?_
    rintro mu _ w ⟨rfl, r⟩
    refine Judge.bind _ (Still.steer le up _ _ _ 0 w r) ?_
    rintro o _ w ⟨rfl, r⟩
    refine Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl (fun τ h e => ?_) rfl (List.subset_append_right ..) rfl rfl⟩
    dsimp only at e
    by_cases q : τ = x.τ
    · subst q
      rw [update_self] at e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨rfl, c.2.2.2.1⟩
    · rw [update_of_ne q] at e; exact k.kept τ h e
  case tell τ j x =>
    split; swap; · exact no _
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    split_ifs with c; · exact no _
    refine Judge.map _ (mid := fun a b w => ∃ ch, a.2 = { s with chains := ch } ∧
      b = (a.1, { s with chains := ch, written := W }) ∧ Tied sl u u' w) ?_ ?_
    · exact Judge.draw _ _ fun ⟨e, o⟩ _ => both_draw _ _ _ _ fun y ch => Judge.ret _ ⟨ch, rfl, rfl, r⟩
    rintro ⟨a, _⟩ _ w ⟨ch, rfl, rfl, r⟩
    exact ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl k.kept rfl (List.subset_append_right ..) rfl rfl⟩
  case «seal» τ x keys =>
    split; swap; · exact no _
    rename_i h e₁ e₂
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    obtain ⟨rfl, big⟩ := k.kept τ h e₁
    let H := h.x.S \ t.fallen
    let f (z : Place) := if z.j ∈ H ∧ z = h.string keys z.j then some h.x.τ else s.string z
    refine Judge.map _ (mid := fun a b w => ∃ ch sl', a.2 = { s with chains := ch, string := f } ∧
      b = (a.1, { s with chains := ch, written := W, string := f }) ∧ Tied sl' u u' w ∧
      (sl' = sl ∨ ∃ sd, sl' = update sl h.x.τ (some (H, sd)))) ?_ ?_
    · refine Judge.draw _ _ fun ⟨e, o⟩ _ => both_draw _ _ _ _ fun y ch => ?_
      refine Judge.bind _ (below_both code last key g g₀ (x := .round (.seal _ _)) nofun r) ?_
      rintro a _ w ⟨rfl, sl', r, c⟩
      exact Judge.ret _ ⟨ch, sl', rfl, rfl, r, c.imp_right fun ⟨_, _, sd, q, _, d⟩ => by cases q; exact ⟨sd, d⟩⟩
    rintro ⟨a, _⟩ _ w ⟨ch, sl', rfl, rfl, r, c⟩
    have off (υ) (q : υ ≠ h.x.τ) : sl' υ = sl υ := by rcases c with rfl | ⟨_, rfl⟩; exacts [rfl, update_of_ne q ..]
    refine ⟨rfl, W, sl', u, u', rfl, r, k.few, k.shown, k.shown', fun υ H' sd d => ?_, k.kept, fun z υ d => ?_, k.plain, fun j y c' => ?_⟩
    · rcases c with rfl | ⟨sd', rfl⟩
      · exact k.wide υ H' sd d
      by_cases q : υ = h.x.τ
      · subst q
        obtain ⟨rfl, -⟩ : H = H' ∧ sd' = sd := by simpa using d
        exact big.trans (card_le_card fun i m => by by_cases b : i ∈ t.fallen <;> simp [H, m, b])
      · exact k.wide υ H' sd ((update_of_ne q ..).symm.trans d)
    · dsimp only [f] at d ⊢
      split_ifs at d with q
      · cases d
        refine ⟨by simp, List.mem_append_left _ (List.mem_flatMap.2 ⟨h.string keys, by simp, List.mem_map.2 ⟨z.j, mem_toList.2 q.1, q.2.symm⟩⟩)⟩
      · have := k.once z υ d
        refine ⟨fun b => this.1 ?_, List.mem_append_right _ this.2⟩
        by_cases q' : υ = h.x.τ
        · subst q'; simp at b
        · rwa [update_of_ne q'] at b
    · refine ⟨(k.unlock j y c').1, (k.unlock j y c').2.trans ?_⟩
      dsimp only [f]
      split_ifs with a b
      · exact absurd a (mem_sdiff.1 b.1).2
      · rcases d : s.string ⟨j, y, .unlock, c'⟩ with _ | υ
        · rfl
        · have q : υ ≠ h.x.τ := fun q => (k.once _ υ d).1 (q ▸ e₂)
          simp only [Option.map_some, stringOf, off υ q]
      · rfl
  case lock τ j l' x =>
    split; swap; · exact no _
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    split_ifs with c; · exact no _
    refine Judge.bind _ (Still.multipliers le up _ _ _ 0 w r) ?_
    rintro B _ w ⟨rfl, r⟩
    refine Judge.map _ (mid := fun a b w => ∃ ch, a.2 = { s with chains := ch } ∧
      b = (a.1, { s with chains := ch, written := W }) ∧ Tied sl u u' w) ?_ ?_
    · refine both_sample _ fun ⟨e, o⟩ => Judge.bind _ (below_still code last key g g₀ (x := .round (.lock _ l' _ _)) nofun nofun 0 w r) ?_
      rintro a _ w ⟨rfl, r⟩
      exact Judge.draw _ _ fun _ _ => both_draw _ _ _ _ fun y ch => Judge.ret _ ⟨ch, rfl, rfl, r⟩
    rintro ⟨a, _⟩ _ w ⟨ch, rfl, rfl, r⟩
    exact ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl k.kept rfl (List.subset_append_right ..) rfl rfl⟩
/-- A look at coins. The first layer may ask for a string that the second holds already. -/
theorem look_both (z : Place) (m : z.j ∈ t.fallen) : (judge code last key g g₀).J w ((calling E T).look z s)
    ((W z).elim (call (Sum.inr z)) pure) fun a b w => a = b ∧ ∃ u, Tied sl u u' w ∧ ∀ τ, u τ ⊆ t.fallen := by
  have same (p : Below z.Ans) (e : p = (W z).elim (call (Sum.inr z)) pure) : (judge code last key g g₀).J w p
      ((W z).elim (call (Sum.inr z)) pure) fun a b w => a = b ∧ ∃ u, Tied sl u u' w ∧ ∀ τ, u τ ⊆ t.fallen := by
    subst e
    cases W z
    · exact Judge.mono _ (side_same (T := Tied sl u u') z rfl 0 w r) fun _ _ _ e => ⟨e.1, u, e.2, k.shown⟩
    · exact Judge.ret _ ⟨rfl, u, r, k.shown⟩
  by_cases c : z.u = .unlock
  swap
  · refine same _ ?_
    rw [k.plain z c]
    obtain ⟨j, x, v, y⟩ := z
    cases v <;> first | rfl | exact absurd rfl c
  obtain ⟨j, x, _, y⟩ := z
  obtain rfl : _ = Use.unlock := c
  obtain ⟨a, b⟩ := k.unlock j x y
  rw [if_pos m] at b
  rcases e : s.string ⟨j, x, .unlock, y⟩ with _ | τ
  · refine same _ ?_
    rw [b, e]; simp only [calling, a, e]; rfl
  obtain ⟨s₁, s₂⟩ := w
  obtain ⟨r₁, rfl, rfl⟩ := r
  obtain ⟨v, u₁, a1, a2, a3⟩ := hosting_string code last key τ j s₁ t.fallen m k.shown (k.more τ)
  rw [b, e]
  simp only [calling, a, e]
  refine sim_of (.pure ()) (fun _ => (v.getD 0, reshown u₁ s₁)) (fun _ => (stringOf s₁.2.2.sealed j τ, s₂)) ?_ ((lawWith_pure ..).trans (PMF.pure_map (fun _ => (stringOf s₁.2.2.sealed j τ, s₂)) ()).symm)
    fun _ => ⟨a2, u₁, ⟨r₁, rfl, rfl⟩, a1⟩
  erw [lawWith_map, law_string code last key g g₀ a3]
  rw [PMF.pure_map, PMF.pure_map]
/-- A corruption, after which the second layer fetches the party's strings. -/
theorem fall_both (i : Party) (c : i ∉ t.fallen ∧ #t.fallen + 1 < n) : (judge code last key g g₀).J w ((calling E T).fall i s)
    ((calling E T).fall i { s with written := W } >>= fun y => (y.1, ·) <$> t.taken.foldlM (fetch i) y.2)
    fun a b w => a.1 = b.1 ∧ ∃ W u', b.2 = { a.2 with written := W } ∧ Tied sl u u' w ∧
      Inv n { t with fallen := insert i t.fallen } a.2 W sl u u' := fun F F' l => by
  obtain ⟨s₁, s₂⟩ := w
  obtain ⟨r, r₁, r₂⟩ := r
  obtain rfl : s₂ = reshown u' s₁ := r
  have few : #(insert i t.fallen) < n := (card_insert_le ..).trans_lt c.2
  have wide (τ H sd) (e : sl τ = some (H, sd)) : n ≤ #(H ∪ insert i t.fallen) :=
    (k.wide τ H sd e).trans (card_le_card (union_subset_union_right (subset_insert ..)))
  have more (τ H sd) (e : sl τ = some (H, sd)) : ∃ j ∈ H, j ∉ insert i t.fallen := by
    by_contra d
    have : H ∪ insert i t.fallen ⊆ insert i t.fallen := union_subset (fun i a => by_contra fun b => d ⟨i, a, b⟩) Subset.rfl
    exact absurd ((wide τ H sd e).trans (card_le_card this)) (not_le.2 few)
  show avg (PMF.bind _ fun v => PMF.bind _ _) _ ≤ avg (PMF.bind _ fun v => PMF.bind _ _) _
  rw [avg_bind, avg_bind]
  refine avg_le_avg fun v _ => ?_
  rw [avg_bind, avg_bind]
  refine links_sim E i v s.chains s.written W k.plain _ _ ?_
  rintro ⟨ch, A⟩ ⟨_, B⟩ ⟨rfl, e₁, e₂⟩
  obtain ⟨W', u₂, b1, b2, b3, b4⟩ := fetch_all (s := { s with share := update s.share i (some v), chains := ch, written := A })
    code last key g g₀ i (insert i t.fallen) (mem_insert_self ..) more t.taken B (reshown u' s₁) r₁
    fun τ => (k.shown' τ).trans (subset_insert ..)
  refine (avg_pure ..).trans_le (le_of_le_of_eq (l _ ((v, { s with share := update s.share i (some v), chains := ch, written := W' }),
    reshown u₂ s₁) ⟨rfl, W', u₂, rfl, ⟨rfl, r₁, r₂⟩, few,
    fun τ => (k.shown τ).trans (subset_insert ..), b1, wide, k.kept, k.once, fun z q => (b3 z (.inl q)).trans (e₁ z q), fun j x y => ?_⟩) ?_)
  · obtain ⟨d₁, d₂⟩ := k.unlock j x y
    obtain ⟨d₃, d₄⟩ := e₂ ⟨j, x, .unlock, y⟩ rfl
    refine ⟨d₃.trans d₁, ?_⟩
    by_cases q : j = i
    · subst q
      rw [if_neg c.1] at d₂
      rw [if_pos (mem_insert_self ..)]
      rcases e : s.string ⟨j, x, .unlock, y⟩ with _ | τ
      · exact (b3 _ (.inr (.inr e))).trans (d₄.trans d₂)
      · exact b4 x y τ e (.inl (k.once _ τ e).2)
    · simp only [mem_insert, q, false_or]
      exact (b3 _ (.inr (.inl q))).trans (d₄.trans d₂)
  · refine Eq.trans ?_ (congrArg (avg · F') ((lawWith_map ..).trans (congrArg _ b2))).symm
    rw [PMF.pure_map, avg_pure]; rfl

/-! ## The two layers -/
omit r k
/-- The states of the two layers, with those of the signer below them. -/
def Both (n : ℕ) (a b : Table × Tries Kept' × Held) (w : Signer.State κ β σ × Signer.State κ β σ) : Prop :=
  ∃ W sl u u', b = (a.1, a.2.1, { a.2.2 with written := W }) ∧ Tied sl u u' w ∧ Inv n a.2.1 a.2.2 W sl u u'
theorem host_both (x : Call) (a b) (r : Both n a b w) : (judge code last key g g₀).J w ((Sums.toSign E n).host x a)
    ((toSign E n).host x b) fun a b w => a.1 = b.1 ∧ Both n a.2 b.2 w := by
  obtain ⟨T, t, s⟩ := a
  obtain ⟨W, sl, u, u', rfl, r, k⟩ := r
  dsimp only at k ⊢
  have plain (h1 : ∀ z, x ≠ .look z) (h2 : ∀ i, x ≠ .fall i) : (judge code last key g g₀).J w ((Sums.toSign E n).host x (T, t, s))
      ((Sums.toSign E n).host x (T, t, { s with written := W })) fun a b w => a.1 = b.1 ∧ Both n a.2 b.2 w := by
    refine Judge.map _ (serve_both E T r k x h1 h2) ?_
    rintro a ⟨_, _⟩ _ ⟨e, W, sl, u, u', rfl, v⟩
    exact ⟨e, W, sl, u, u', rfl, v⟩
  cases x
  case look z =>
    simp only [Sums.toSign, toSign, Code.serve]
    split_ifs with m
    · refine Judge.map _ (mid := fun a b w => ∃ u, a = (b, t, s) ∧ Tied sl u u' w ∧ ∀ τ, u τ ⊆ t.fallen)
        (Judge.map _ (look_both E T r k z m) ?_) ?_
      · rintro _ _ _ ⟨rfl, u, r, v⟩
        exact ⟨u, rfl, r, v⟩
      · rintro _ _ _ ⟨u, rfl, r, v⟩
        exact ⟨rfl, W, sl, u, u', rfl, r, { k with shown := v }⟩
    · exact Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
  case fall i =>
    simp only [Sums.toSign, toSign, Code.serve]
    split_ifs with c
    · have := Judge.map _ (f := fun y => (some y.1, T, { t with fallen := insert i t.fallen }, y.2))
        (f' := fun y => (some y.1, T, { t with fallen := insert i t.fallen }, y.2)) (fall_both (code := code) (last := last) (key := key)
        (g := g) (g₀ := g₀) E T r k i c) (post := fun a b w => a.1 = b.1 ∧ Both n a.2 b.2 w) (by
          rintro ⟨_, _⟩ ⟨_, _⟩ _ ⟨rfl, W, u', rfl, v⟩
          exact ⟨rfl, W, sl, u, u', rfl, v⟩)
      erw [Functor.map_map, Functor.map_map, bind_map_left]
      simp only [Functor.map_map, _root_.map_bind] at this
      exact this
    · exact Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
  all_goals exact plain nofun nofun
variable (code last key g g₀ n) in
theorem worth (first : PMF (Public engine × Signer.State κ β σ)) (fin : Output → Signer.State κ β σ → ENNReal) (one : 1 ≤ n)
    (start : ∀ y ∈ first.support, y.2.2.2 = .start) (same : ∀ o s u, fin o (reshown u s) = fin o s) (B) :
    let M : Up.Fix (Public engine) (Signer.Reply caps engine) Output :=
      ⟨_, first, fun x s => fixed g (Signer.hosting caps code last key x s), fin⟩
    (M.under (Sums.toSign E n) g₀).worth B ≤ (M.under (toSign E n) g₀).worth B := by
  intro M
  let j := judge code last key g g₀
  let L := Sums.toSign E n; let L' := toSign E n
  refine (Up.first_under M L g₀ _).trans_le (le_of_le_of_eq (avg_le_avg fun y m => ?_) (Up.first_under M L' g₀ _).symm)
  have r : Tied (fun _ => none) (fun _ => ∅) (fun _ => ∅) (y.2, y.2) := by
    obtain ⟨i, a, b, _⟩ := y
    obtain rfl := start _ m
    exact ⟨rfl, rfl, rfl⟩
  have up (z) : j.Still (fun _ => Tied (fun _ => none) (fun _ => ∅) fun _ => ∅) 0 (below (.ora z)) (below (.ora z)) :=
    below_still code last key g g₀ nofun nofun
  have first : j.J (y.2, y.2) (L.first y.1) (L'.first y.1) fun a b w => a.1 = b.1 ∧ Both n a.2 b.2 w := by
    refine j.bind (up _ 0 _ r) ?_
    rintro a _ w ⟨rfl, r⟩
    refine j.bind (up _ 0 _ r) ?_
    rintro a _ w ⟨rfl, r⟩
    refine j.bind (up _ 0 _ r) ?_
    rintro a _ w ⟨rfl, r⟩
    exact j.ret ⟨rfl, _, _, _, _, rfl, r, one, fun _ => Subset.rfl, fun _ => Subset.rfl, nofun, nofun, nofun, fun _ _ => rfl,
      fun _ _ _ => ⟨rfl, (ite_self _).symm⟩⟩
  refine first _ _ ?_
  rintro ⟨⟨i, a⟩, t⟩ ⟨⟨_, b⟩, t'⟩ ⟨rfl, r⟩
  refine val_le_rel (h := (M.under L g₀).host) (fin := (M.under L g₀).fin) (h' := (M.under L' g₀).host) (fin' := (M.under L' g₀).fin)
    (fun a b => Both n a.1 b.1 (a.2, b.2)) (fun o a b ⟨_, _, _, u', _, r, _⟩ => ?_)
    (fun x a b G G' r l => (Up.avg_under M L g₀ ..).trans_le (le_of_le_of_eq (host_both E x a.1 b.1 r (fun a => G (a.1.1, a.1.2, a.2))
      (fun a => G' (a.1.1, a.1.2, a.2)) fun a b r => by rw [← r.1]; exact l _ _ _ r.2) (Up.avg_under M L' g₀ ..).symm)) _ _ _ r
  refine (val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret ..).symm)
  exact ((congrArg (fin o) r.1).trans (same o _ u')).ge
theorem fetches : Fetches := fun E n rel B one _ => by
  have : ∀ z : Place ⊕ Top, Countable (Two Place.Ans (Sign.Top.Ans engine) z) := fun
    | .inl z => Wide.prf_countable (.coins z.j z.string z.u z.x)
    | .inr z => Up.Sums.top_countable z
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (ν := laws Place.law (Sign.Top.dist engine)) ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩
    ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g => ?_
  have e (L : Common.Layer (Public engine) Call.Reply Output _ _ _) (g) := (Up.fix_comp L (Signer.sign caps engine rel) g).trans
    (congrArg (Up.Fix.under · L _) (Up.fix_on ..))
  refine (congrArg (·.worth B) (e _ _)).trans_le (le_of_le_of_eq ?_ (congrArg (·.worth B) (e _ _)).symm)
  refine worth n _ _ _ _ _ E _ _ one (fun y m => ?_) (fun _ _ _ => rfl) B
  erw [fixed_map] at m
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rfl
end Graupel.Falls.Sums.Steady
