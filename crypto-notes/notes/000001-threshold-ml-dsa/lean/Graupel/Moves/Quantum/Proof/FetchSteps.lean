import Graupel.Moves.Quantum.Proof.FetchBase
/-! # Across resharing: each request keeps the relation between the two layers on sums -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums.Steady.Fetch
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Graupel.Falls.Judge
open Graupel.Falls.Sums.Steady (Sealed Shown reshown stringOf Tied)
variable {Z κ β σ : Type} {V : Z → Type} {L : Line} {code : κ → Signer.Code V (Sign.Top.Ans engine) β Batch Dig σ}
  {last : κ → Signer.Last caps V} {key : κ → PK} {g : (z : Z) → V z} {g₀ : (z : Own L) → z.Ans}
  {t : Tries L Kept'} {s : Held L} {W : Tab (Place.Ans (L := L))} {sl : Sealed} {u u' : Shown}

/-- Equal replies and related states. -/
def Post {ρ : Type} (a b : ρ × Summing L) (w : Signer.State κ β σ × Signer.State κ β σ) : Prop :=
  a.1 = b.1 ∧ ∃ W sl u u', b.2 = (a.2.1, { a.2.2 with written := W }) ∧ Tied sl u u' w ∧ Inv a.2.1 a.2.2 W sl u u'
variable (E : Evaluator) (T : Table) {w : Signer.State κ β σ × Signer.State κ β σ} (r : Tied sl u u' w) (k : Inv t s W sl u u')
include r k
set_option exponentiation.threshold 500 in
theorem serve_both (x : Call L) (h1 : ∀ z, x ≠ .look z) (h2 : ∀ i, x ≠ .fall i) : (judge code last key g g₀).J w
    ((calling E T).serve E T x (t, s)) ((calling E T).serve E T x (t, { s with written := W })) Post := by
  have le : ∀ (k k' : ℕ) (w : Signer.State κ β σ × Signer.State κ β σ), k ≤ k' → Tied sl u u' w → Tied sl u u' w := fun _ _ _ _ => id
  have up (z) : (judge code last key g g₀).Still (fun _ => Tied sl u u') 0 ((calling E T).up z) ((calling E T).up z) :=
    below_still nofun nofun
  have no {ρ : Type} (a : ρ) : (judge code last key g g₀).J w (pure (a, t, s)) (pure (a, t, { s with written := W })) Post :=
    Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
  cases x
  case look z => exact absurd rfl (h1 z)
  case fall i => exact absurd rfl (h2 i)
  all_goals simp only [Code.serve]
  case ora z => exact Judge.map _ (up z 0 w r) fun _ _ _ e => ⟨e.1, W, sl, u, u', rfl, e.2, k⟩
  case more pre nb =>
    split_ifs; swap; · exact no _
    refine Judge.bind _ (((below_still (x := .more _) nofun nofun).map _) 0 w r) ?_
    rintro a _ w ⟨rfl, r⟩
    refine Judge.bind _ (up _ 0 w r) ?_
    rintro a _ w ⟨rfl, r⟩
    exact Judge.map _ (Still.streams le up _ _ 0 w r) fun _ _ _ e =>
      ⟨rfl, W, sl, u, u', e.1 ▸ rfl, e.2, k.keep rfl (fun _ _ => id) k.kept rfl (List.Subset.refl _) rfl rfl⟩
  case moment x =>
    split; swap; · exact no _
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    split_ifs with c; swap; · exact no _
    refine Judge.bind _ (mid := fun a b w => ∃ ch, a.2.2 = { s with chains := ch } ∧
      b = (a.1, a.2.1, { s with chains := ch, written := W }) ∧ Tied sl u u' w) ?_ ?_
    · refine Judge.draw _ _ fun ⟨e, o⟩ _ => Judge.draw _ _ fun ⟨e', o'⟩ _ => both_draw _ _ _ _ fun y ch => both_draw _ _ _ _ fun y' ch' => ?_
      refine Judge.bind _ (below_still (x := .moment _) nofun nofun 0 w r) ?_
      rintro a _ w ⟨rfl, r⟩
      exact Judge.ret _ ⟨ch', rfl, rfl, r⟩
    rintro ⟨a, y, _⟩ _ w ⟨ch, rfl, rfl, r⟩
    refine Judge.bind _ (Still.digest le up _ _ 0 w r) ?_
    rintro mu _ w ⟨rfl, r⟩
    refine Judge.bind _ (Still.steer le up _ _ _ 0 w r) ?_
    rintro o _ w ⟨rfl, r⟩
    have old {τ h} (e : t.kept τ = some h) : τ ≠ x.τ := fun q => c.1 (q ▸ (k.kept τ h e).2.2)
    refine Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl (fun τ h e => (update_of_ne (old e) ..).trans e) (fun τ h e => ?_) rfl
      (List.subset_append_right ..) rfl rfl⟩
    dsimp only at e ⊢
    by_cases q : τ = x.τ
    · subst q
      rw [update_self] at e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨rfl, c.2.2.2.1, update_self ..⟩
    · rw [update_of_ne q] at e ⊢; exact k.kept τ h e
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
    exact ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl (fun _ _ => id) k.kept rfl (List.subset_append_right ..) rfl rfl⟩
  case «seal» τ x keys =>
    split; swap; · exact no _
    rename_i h e₁ e₂
    split; swap; · exact no _
    rename_i t' e
    obtain rfl := take_eq e
    obtain ⟨rfl, -⟩ := k.kept τ h e₁
    let H := h.x.S \ t.deal.fallen h.x.c
    let f (z : Place L) := if z.j ∈ H ∧ z = h.string keys z.j then some h.x.τ else s.string z
    refine Judge.map _ (mid := fun a b w => ∃ ch sl', a.2 = { s with chains := ch, string := f } ∧
      b = (a.1, { s with chains := ch, written := W, string := f }) ∧ Tied sl' u u' w ∧
      (sl' = sl ∨ ∃ sd, sl' = update sl h.x.τ (some (H, sd)))) ?_ ?_
    · refine Judge.draw _ _ fun ⟨e, o⟩ _ => both_draw _ _ _ _ fun y ch => ?_
      refine Judge.bind _ (below_both (x := .round (.seal _ _)) nofun r) ?_
      rintro a _ w ⟨rfl, sl', r, c⟩
      exact Judge.ret _ ⟨ch, sl', rfl, rfl, r, c.imp_right fun ⟨_, _, sd, q, _, d⟩ => by cases q; exact ⟨sd, d⟩⟩
    rintro ⟨a, _⟩ _ w ⟨ch, sl', rfl, rfl, r, c⟩
    have off (υ) (q : υ ≠ h.x.τ) : sl' υ = sl υ := by rcases c with rfl | ⟨_, rfl⟩; exacts [rfl, update_of_ne q ..]
    refine ⟨rfl, W, sl', u, u', rfl, r, k.few, k.shown, k.shown', fun υ H' sd d => ?_, k.kept, fun z υ d => ?_, k.plain, fun c' j y x' => ?_⟩
    · rcases c with rfl | ⟨sd', rfl⟩
      · exact k.wide υ H' sd d
      by_cases q : υ = h.x.τ
      · subst q
        obtain ⟨rfl, -⟩ : H = H' ∧ sd' = sd := by simpa using d
        exact ⟨h, e₁, le_sdiff_sup⟩
      · exact k.wide υ H' sd ((update_of_ne q ..).symm.trans d)
    · dsimp only [f] at d ⊢
      split_ifs at d with q
      · cases d
        exact ⟨by simp, List.mem_append_left _ (List.mem_flatMap.2 ⟨h.string keys, by simp, List.mem_map.2 ⟨z.j, mem_toList.2 q.1, q.2.symm⟩⟩),
          h, e₁, (congrArg Place.c q.2).symm⟩
      · have := k.once z υ d
        refine ⟨fun b => this.1 ?_, List.mem_append_right _ this.2.1, this.2.2⟩
        by_cases q' : υ = h.x.τ
        · subst q'; simp at b
        · rwa [update_of_ne q'] at b
    · refine ⟨(k.unlock c' j y x').1, (k.unlock c' j y x').2.trans ?_⟩
      dsimp only [f]
      split_ifs with a b
      · obtain rfl : c' = h.x.c := congrArg Place.c b.2
        exact absurd a (mem_sdiff.1 b.1).2
      · rcases d : s.string ⟨c', j, y, .unlock, x'⟩ with _ | υ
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
    · refine both_sim (.same _ (Rel := Eq) fun _ _ => rfl) ?_
      rintro ⟨e, o⟩ _ rfl
      refine Judge.bind _ (below_still (x := .round (.lock _ l' _ _)) nofun nofun 0 w r) ?_
      rintro a _ w ⟨rfl, r⟩
      exact Judge.draw _ _ fun _ _ => both_draw _ _ _ _ fun y ch => Judge.ret _ ⟨ch, rfl, rfl, r⟩
    rintro ⟨a, _⟩ _ w ⟨ch, rfl, rfl, r⟩
    exact ⟨rfl, W, sl, u, u', rfl, r, k.keep rfl (fun _ _ => id) k.kept rfl (List.subset_append_right ..) rfl rfl⟩
  case deal y =>
    have a := cells_still (code := code) (last := last) (key := key) (g := g) (g₀ := g₀) (T := Tied sl u u')
      (Deal.serve T call ((some fun _ => Deal.flooding).map fun f w => sample (f w)) y (t.deal, s.stock)) 0 w r
    rw [← Deal.serve_via] at a
    refine Judge.map _ (Judge.map _ (leaves_post a (Deal.serve_onward T cell _ y t.deal s.stock)) (post := fun a b w =>
      a.2.1.fallen = t.deal.fallen ∧ (∃ st, a.2.2 = { s with stock := st } ∧ b = (a.1, a.2.1, { s with stock := st, written := W })) ∧
        Tied sl u u' w) ?_) ?_
    · rintro a _ w ⟨e, rfl, r⟩
      exact ⟨e.1 ▸ Deal.onward_fallen .., ⟨_, rfl, rfl⟩, r⟩
    · rintro ⟨a, d, _⟩ _ w ⟨e, ⟨st, rfl, rfl⟩, r⟩
      exact ⟨rfl, W, sl, u, u', rfl, r, k.keep e (fun _ _ => id) k.kept rfl (List.Subset.refl _) rfl rfl⟩
/-- A look at coins. The first layer may ask for a string that the second holds already. -/
theorem look_both (z : Place L) (m : z.j ∈ t.deal.fallen z.c) : (judge code last key g g₀).J w ((calling E T).look z s)
    ((W z).elim (coins z) pure) fun a b w => a = b ∧ ∃ u, Tied sl u u' w ∧ ∀ τ, u τ ⊆ lost t τ := by
  have same (p : Below L z.Ans) (e : p = (W z).elim (coins z) pure) : (judge code last key g g₀).J w p
      ((W z).elim (coins z) pure) fun a b w => a = b ∧ ∃ u, Tied sl u u' w ∧ ∀ τ, u τ ⊆ lost t τ := by
    subst e
    cases W z
    · exact Judge.mono _ (side_same (g := g₀) (g' := g₀) (T := Tied sl u u') (Sum.inl z) rfl 0 w r) fun _ _ _ e => ⟨e.1, u, e.2, k.shown⟩
    · exact Judge.ret _ ⟨rfl, u, r, k.shown⟩
  by_cases c : z.u = .unlock
  swap
  · refine same _ ?_
    rw [k.plain z c]
    obtain ⟨_, j, x, v, y⟩ := z
    cases v <;> first | rfl | exact absurd rfl c
  obtain ⟨d, j, x, _, y⟩ := z
  obtain rfl : _ = Use.unlock := c
  obtain ⟨a, b⟩ := k.unlock d j x y
  rw [if_pos m] at b
  rcases e : s.string ⟨d, j, x, .unlock, y⟩ with _ | τ
  · refine same _ ?_
    rw [b, e]; simp only [calling, a, e]; rfl
  obtain ⟨s₁, s₂⟩ := w
  obtain ⟨r₁, rfl, rfl⟩ := r
  obtain ⟨-, -, h, e₁, rfl⟩ := k.once _ τ e
  obtain ⟨v, u₁, a1, a2, a3⟩ := hosting_string code last key τ j s₁ (lost t) (lost_eq e₁ ▸ m) k.shown
    (k.more rfl (fun _ => Subset.rfl) k.few τ)
  rw [b, e]
  simp only [calling, a, e]
  refine sim_of (.pure ()) (fun _ => (v.getD 0, reshown u₁ s₁)) (fun _ => (stringOf s₁.2.2.sealed j τ, s₂)) ?_
    ((lawWith_pure ..).trans (PMF.pure_map (fun _ => (stringOf s₁.2.2.sealed j τ, s₂)) ()).symm) fun _ => ⟨a2, u₁, ⟨r₁, rfl, rfl⟩, a1⟩
  erw [lawWith_map, law_string a3]
  rw [PMF.pure_map, PMF.pure_map]
/-- The pass of the second layer after the corruption of the machine (c, i), from the tables A and B after the links. -/
theorem fetch_both {c i} (n : t.deal.Falls (c, i)) (st ch) {A B : Tab (Place.Ans (L := L))} (e₁ : ∀ z : Place L, z.u ≠ .unlock → B z = A z)
    (e₂ : ∀ z : Place L, z.u = .unlock → A z = s.written z ∧ B z = W z) : (judge code last key g g₀).J w (pure ())
      (t.taken.foldlM (fetch (c, i)) ⟨st, ch, B, s.string⟩) fun _ b w => ∃ W u', b = ⟨st, ch, W, s.string⟩ ∧ Tied sl u u' w ∧
        Inv { t with deal := t.deal.fall (c, i) } ⟨st, ch, A, s.string⟩ W sl u u' := by
  obtain ⟨s₁, s₂⟩ := w
  obtain ⟨r, r₁, r₂⟩ := r
  obtain rfl : s₂ = reshown u' s₁ := r
  let t' : Tries L Kept' := { t with deal := t.deal.fall (c, i) }
  have mem (d j) : j ∈ t'.deal.fallen d ↔ (d, j) = (c, i) ∨ j ∈ t.deal.fallen d := by
    by_cases q : d = c
    · subst q; simp [t', Deal.Record.fall]
    · simp [t', Deal.Record.fall, q]
  have sub (d) : t.deal.fallen d ⊆ t'.deal.fallen d := fun j a => (mem d j).2 (.inr a)
  have few (d) : #(t'.deal.fallen d) < L.t d := by
    by_cases q : d = c
    · subst q; simpa [t', Deal.Record.fall] using (card_insert_le ..).trans_lt n.2
    · simpa [t', Deal.Record.fall, q] using k.few d
  have mono := lost_mono (t := t) (t' := t') (fun _ _ => id) sub
  obtain ⟨W', u₂, b1, b2, b3, b4⟩ := fetch_all (s := ⟨st, ch, A, s.string⟩) code last key g g₀ c i (lost t')
    (fun x y τ e => let ⟨_, _, h, a, b⟩ := k.once _ τ e; lost_eq (t := t') a ▸ (mem ..).2 (.inl (congrArg (·, i) b)))
    (k.more rfl sub few) t.taken B (reshown u' s₁) r₁ fun τ => (k.shown' τ).trans (mono τ)
  refine sim_of (.pure ()) (fun _ => ((), s₁)) (fun _ => (⟨st, ch, W', s.string⟩, reshown u₂ s₁))
    ((lawWith_pure ..).trans (Eq.symm (PMF.pure_map ..))) (b2.trans (Eq.symm (PMF.pure_map ..))) fun _ =>
    ⟨W', u₂, rfl, ⟨rfl, r₁, r₂⟩, few, fun τ => (k.shown τ).trans (mono τ), b1,
      fun τ H sd e => let ⟨h, a, b⟩ := k.wide τ H sd e; ⟨h, a, b.trans (union_subset_union_right (sub _))⟩, k.kept, k.once,
      fun z q => (b3 z (.inl q)).trans (e₁ z q), fun d j x y => ?_⟩
  obtain ⟨d₁, d₂⟩ := k.unlock d j x y
  obtain ⟨d₃, d₄⟩ := e₂ ⟨d, j, x, .unlock, y⟩ rfl
  refine ⟨d₃.trans d₁, ?_⟩
  by_cases q : (d, j) = (c, i)
  · cases q
    rw [if_neg n.1] at d₂
    rw [if_pos ((mem ..).2 (.inl rfl))]
    rcases e : s.string ⟨c, i, x, .unlock, y⟩ with _ | τ
    · exact (b3 _ (.inr (.inr e))).trans (d₄.trans d₂)
    · exact b4 x y τ e (.inl (k.once _ τ e).2.1)
  · refine (b3 _ (.inr (.inl q))).trans (d₄.trans (d₂.trans (if_congr ?_ rfl rfl)))
    exact ⟨fun a => sub _ a, fun a => ((mem ..).1 a).resolve_left q⟩
theorem step_both (x : Call L) :
    (judge code last key g g₀).J w ((calling E T).serve E T x (t, s)) (summing E T x (t, { s with written := W })) Post := by
  cases x
  case look z =>
    simp only [summing, Code.serve]
    split_ifs with m
    · refine Judge.mapR _ (mid := fun a b w => ∃ y u, a = (some y, t, s) ∧ b = some y ∧ Tied sl u u' w ∧ ∀ τ, u τ ⊆ lost t τ)
        (Judge.map _ (look_both E T r k z m) ?_) ?_
      · rintro _ _ _ ⟨rfl, u, r, a⟩
        exact ⟨_, u, rfl, rfl, r, a⟩
      · rintro _ _ _ ⟨_, u, rfl, rfl, r, a⟩
        exact ⟨rfl, W, sl, u, u', rfl, r, { k with shown := a }⟩
    · exact Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
  case fall m =>
    obtain ⟨c, i⟩ := m
    simp only [summing, Code.serve]
    by_cases n : t.deal.Falls (c, i)
    swap; · rw [if_neg n, if_neg n]; exact Judge.ret _ ⟨rfl, W, sl, u, u', rfl, r, k⟩
    have fall : (judge code last key g g₀).J w ((calling E T).fall t.deal (c, i) s) ((calling E T).fall t.deal (c, i) { s with written := W })
        fun a b w => ∃ v st ch A B, a = (v, ⟨st, ch, A, s.string⟩) ∧ b = (v, ⟨st, ch, B, s.string⟩) ∧ Tied sl u u' w ∧
          (∀ z : Place L, z.u ≠ .unlock → B z = A z) ∧ ∀ z : Place L, z.u = .unlock → A z = s.written z ∧ B z = W z := by
      refine both_sim (links_sim E (c, i) _ s.chains s.written W k.plain) ?_
      rintro ⟨ch, A⟩ ⟨_, B⟩ ⟨rfl, e⟩
      have a := cells_still (code := code) (last := last) (key := key) (g := g) (g₀ := g₀) (T := Tied sl u u')
        (s.stock.fall T call t.deal (c, i)) 0 w r
      rw [← Deal.fall_via] at a
      refine Judge.bind _ a ?_
      rintro st _ w ⟨rfl, r⟩
      exact Judge.ret _ ⟨_, st, ch, A, B, rfl, rfl, r, e⟩
    rw [if_pos n, if_pos n, bind_map_left]
    refine Judge.bind _ fall ?_
    rintro _ _ w ⟨v, st, ch, A, B, rfl, rfl, r, e₁, e₂⟩
    refine Judge.map _ (f := fun _ : Unit => (some v, _, _)) (fetch_both r k n st ch e₁ e₂) ?_
    rintro _ _ w ⟨W, u', rfl, r, k⟩
    exact ⟨rfl, W, sl, u, u', rfl, r, k⟩
  all_goals exact serve_both E T r k _ nofun nofun
end Graupel.Reshare.Moves.Sums.Steady.Fetch
