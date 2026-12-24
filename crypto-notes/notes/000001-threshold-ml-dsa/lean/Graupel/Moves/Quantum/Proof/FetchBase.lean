import Graupel.Adaptive.Quantum.Proof.FetchBelow
import Graupel.Moves.Proof.SumDeal
import Graupel.Moves.Quantum.Proof.LowerPlan
/-! # Across resharing: the ideal signer at two records of shown strings, and the relation between the two layers on sums -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums.Steady.Fetch
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Graupel.Falls.Judge
open Graupel.Falls.Sums.Steady (Sealed Shown reshown stringOf Tied hosting_reshown hosting_leaves)
variable {Z κ β σ α α' : Type} {V : Z → Type} {L : Line}

/-! ## The signer below -/
section
variable (code : κ → Signer.Code V (Sign.Top.Ans engine) β Batch Dig σ) (last : κ → Signer.Last caps V) (key : κ → PK)
/-- A string is shown if another signer's string can stay unshown. D bounds the strings shown in each attempt. -/
theorem hosting_string (τ j) (s : Signer.State κ β σ) (D : Name → Finset Party) (m : j ∈ D τ) (sub : ∀ τ, s.2.2.shown τ ⊆ D τ)
    (more : ∀ H sd, s.2.2.sealed τ = some (H, sd) → ∃ k ∈ H, k ∉ D τ) : ∃ (y : Option Key) (u : Shown), (∀ τ, u τ ⊆ D τ) ∧
      y.getD 0 = stringOf s.2.2.sealed j τ ∧ Signer.hosting caps code last key (.round (.string τ j)) s = pure (y, reshown u s) := by
  simp only [Signer.hosting, Signer.serve, Signer.Last.serve, stringOf]
  rcases e : s.2.2.sealed τ with _ | ⟨H, sd⟩
  · exact ⟨none, _, sub, rfl, rfl⟩
  by_cases c : j ∈ H
  · obtain ⟨k, a, b⟩ := more H sd e
    refine ⟨some (sd j), update s.2.2.shown τ (insert j (s.2.2.shown τ)), fun υ => ?_, (if_pos c).symm, ?_⟩
    · by_cases q : υ = τ
      · subst q; rw [update_self]; exact insert_subset m (sub _)
      · rw [update_of_ne q]; exact sub _
    · dsimp only
      rw [if_pos ⟨c, k, mem_erase.2 ⟨fun q => b (q ▸ m), a⟩, fun q => b (sub _ q)⟩]; rfl
  · refine ⟨none, _, sub, (if_neg c).symm, ?_⟩
    dsimp only
    rw [if_neg fun q => c q.1]; rfl
variable (g : (z : Z) → V z) (g₀ : (z : Own L) → z.Ans)
/-- The signer at the table g, beside the private tables g₀. -/
abbrev host := Up.beside g₀ fun x s => fixed g (Signer.hosting caps code last key x s)
abbrev judge := simJudge (host code last key g g₀) (host code last key g g₀)
variable {code last key g g₀} {sl : Sealed} {u u' : Shown}
theorem below_both {x : Signer.Call Top Batch} (hx : ∀ τ j, x ≠ .round (.string τ j)) {w} (r : Tied sl u u' w) :
    (judge code last key g g₀).J w (below x) (below x) fun a b w' => a = b ∧ ∃ sl', Tied sl' u u' w' ∧
      (sl' = sl ∨ ∃ τ H sd, x = .round (.seal τ H) ∧ sl τ = none ∧ sl' = update sl τ (some (H, sd))) := by
  obtain ⟨s, s'⟩ := w
  obtain ⟨r, rfl, rfl⟩ := r
  obtain rfl : s' = reshown u' s := r
  intro F F' l
  rw [below, lawWith_call, lawWith_call]
  show avg (fixed g _) F ≤ avg (fixed g (Signer.hosting caps code last key x (reshown u' s))) F'
  rw [hosting_reshown code last key hx, fixed_map, avg_map]
  exact avg_le_avg fun a m => let e := Falls.Wide.Wait.fixed_leaves g (hosting_leaves code last key hx s) a m
    l _ _ ⟨rfl, _, ⟨rfl, rfl, e.1⟩, e.2⟩
theorem below_still {x : Signer.Call Top Batch} (hx : ∀ τ j, x ≠ .round (.string τ j)) (hx' : ∀ τ H, x ≠ .round (.seal τ H)) :
    (judge code last key g g₀).Still (fun _ => Tied sl u u') 0 (below x) (below x) := fun _ _ r =>
  Judge.mono _ (below_both hx r) fun _ _ _ ⟨e, _, t, c⟩ => ⟨e, c.elim (· ▸ t) fun ⟨τ, H, _, q, _⟩ => absurd q (hx' τ H)⟩
theorem law_string {τ j} {s : Signer.State κ β σ} {y t} (e : Signer.hosting caps code last key (.round (.string τ j)) s = pure (y, t)) :
    lawWith (host code last key g g₀) (below (.round (.string τ j))) s = .pure (y, t) :=
  (lawWith_call ..).trans (congrArg (fixed g) e)
/-- A program on the tables of resharing gives equal values. -/
theorem cells_still {T} (p : Prog (Deal.Cell L) Deal.Cell.Ans α) :
    (judge code last key g g₀).Still (fun _ => T) 0 (p.via cell) (p.via cell) :=
  Still.routed (r := cell) (r' := cell) (fun z => side_same (g := g₀) (g' := g₀) (Sum.inr z) rfl) p
theorem both_sim {γ γ' : Type} {d : PMF γ} {d' : PMF γ'} {Rel} (c : Sim Rel d d') {w} {f : γ → Below L α} {f' : γ' → Below L α'} {post}
    (h : ∀ a b, Rel a b → (judge code last key g g₀).J w (f a) (f' b) post) :
    (judge code last key g g₀).J w (sample d >>= f) (sample d' >>= f') post := fun F F' l => by
  show avg (PMF.bind _ _) _ ≤ avg (PMF.bind _ _) _
  rw [avg_bind, avg_bind]; exact c _ _ fun a b r => h a b r F F' l
theorem both_draw {k : Falls.Sums.Kind} {s : Held L} {W} (y : Family L k) (H e c) {w} {f : _ → Below L α} {f' : _ → Below L α'} {post}
    (h : ∀ r ch, (judge code last key g g₀).J w (f (r, { s with chains := ch })) (f' (r, { s with chains := ch, written := W })) post) :
    (judge code last key g g₀).J w (sample (s.draw y H e c) >>= f) (sample (Held.draw { s with written := W } y H e c) >>= f') post :=
  both_sim (Rel := fun a b => ∃ r ch, a = (r, { s with chains := ch }) ∧ b = (r, { s with chains := ch, written := W }))
    (.map (.same _ fun _ _ => ⟨_, _, rfl, rfl⟩)) fun _ _ ⟨r, ch, a, b⟩ => a ▸ b ▸ h r ch
end

/-! ## The relation -/
abbrev Kept' := Option (Fin P4) × Vec 5 Fq
/-- The corrupted parties of the committee of the attempt τ. -/
def lost (t : Tries L Kept') (τ : Name) : Finset Party := (t.kept τ).elim ∅ fun h => t.deal.fallen h.x.c
/-- The table W of the second layer holds the coins that the first has written, and the strings of corrupted parties. -/
structure Inv (t : Tries L Kept') (s : Held L) (W : Tab (Place.Ans (L := L))) (sl : Sealed) (u u' : Shown) : Prop where
  few : ∀ c, #(t.deal.fallen c) < L.t c
  shown : ∀ τ, u τ ⊆ lost t τ
  shown' : ∀ τ, u' τ ⊆ lost t τ
  wide : ∀ τ H sd, sl τ = some (H, sd) → ∃ h, t.kept τ = some h ∧ h.x.S ⊆ H ∪ t.deal.fallen h.x.c
  kept : ∀ τ h, t.kept τ = some h → h.x.τ = τ ∧ L.t h.x.c ≤ #h.x.S ∧ t.opened τ
  once : ∀ z τ, s.string z = some τ → t.sealed τ ≠ none ∧ z ∈ t.taken ∧ ∃ h, t.kept τ = some h ∧ h.x.c = z.c
  plain : ∀ z : Place L, z.u ≠ .unlock → W z = s.written z
  unlock : ∀ c j x y, s.written ⟨c, j, x, .unlock, y⟩ = none ∧
    W ⟨c, j, x, .unlock, y⟩ = if j ∈ t.deal.fallen c then (s.string ⟨c, j, x, .unlock, y⟩).map (stringOf sl j) else none
variable {t t' : Tries L Kept'} {s s' : Held L} {W : Tab (Place.Ans (L := L))} {sl : Sealed} {u u' : Shown}
theorem lost_eq {τ h} (e : t.kept τ = some h) : lost t τ = t.deal.fallen h.x.c := by rw [lost, e]; rfl
theorem lost_mono (a : ∀ τ h, t.kept τ = some h → t'.kept τ = some h) (b : ∀ c, t.deal.fallen c ⊆ t'.deal.fallen c) (τ) :
    lost t τ ⊆ lost t' τ := by
  rcases e : t.kept τ with _ | h
  · rw [lost, e]; exact empty_subset _
  · rw [lost_eq e, lost_eq (a τ h e)]; exact b _
/-- One signer of a sealed attempt stays honest, as long as fewer than t of each committee are corrupted. -/
theorem Inv.more (k : Inv t s W sl u u') (a : t'.kept = t.kept) (b : ∀ c, t.deal.fallen c ⊆ t'.deal.fallen c)
    (few : ∀ c, #(t'.deal.fallen c) < L.t c) (τ H sd) (e : sl τ = some (H, sd)) : ∃ i ∈ H, i ∉ lost t' τ := by
  obtain ⟨h, e, d⟩ := k.wide τ H sd e
  rw [lost_eq (a ▸ e)]
  by_contra c
  have : h.x.S ⊆ t'.deal.fallen h.x.c := d.trans (union_subset (fun i a => by_contra fun b => c ⟨i, a, b⟩) (b _))
  exact absurd ((k.kept τ h e).2.1.trans (card_le_card this)) (not_le.2 (few _))
theorem Inv.keep (k : Inv t s W sl u u') (f : t'.deal.fallen = t.deal.fallen) (old : ∀ τ h, t.kept τ = some h → t'.kept τ = some h)
    (kept : ∀ τ h, t'.kept τ = some h → h.x.τ = τ ∧ L.t h.x.c ≤ #h.x.S ∧ t'.opened τ)
    (sealed : t'.sealed = t.sealed) (taken : t.taken ⊆ t'.taken) (a : s'.string = s.string) (b : s'.written = s.written) :
    Inv t' s' W sl u u' :=
  have m := lost_mono old fun c => (congrFun f c).ge
  ⟨f ▸ k.few, fun τ => (k.shown τ).trans (m τ), fun τ => (k.shown' τ).trans (m τ),
    fun τ H sd e => let ⟨h, c, d⟩ := k.wide τ H sd e; ⟨h, old τ h c, f ▸ d⟩, kept,
    fun z τ e => let ⟨c, d, h, x, y⟩ := k.once z τ (a ▸ e); ⟨sealed ▸ c, taken d, h, old τ h x, y⟩, b ▸ k.plain, f ▸ a ▸ b ▸ k.unlock⟩
theorem take_eq {H f} (e : t.take H f = some t') : t' = { t with taken := (f.flatMap fun g => H.toList.map g) ++ t.taken } := by
  simp only [Tries.take] at e
  split_ifs at e
  exact (Option.some.inj e).symm
theorem use_ne (k : Falls.Sums.Kind) : k.use ≠ .unlock := by cases k <;> nofun
theorem links_sim (E : Evaluator) (m v) : ∀ (l : List (Chain L)) (A B : Tab (Place.Ans (L := L))),
    (∀ z : Place L, z.u ≠ .unlock → B z = A z) → Sim (fun a b => a.1 = b.1 ∧ (∀ z : Place L, z.u ≠ .unlock → b.2 z = a.2 z) ∧
      ∀ z : Place L, z.u = .unlock → a.2 z = A z ∧ b.2 z = B z) (links E m v l A) (links E m v l B)
  | [], _, _, h => .pure ⟨rfl, h, fun _ _ => ⟨rfl, rfl⟩⟩
  | a :: l, A, B, h => by
    simp only [links]
    split_ifs
    · refine .draw _ fun r _ => .map ((links_sim E m v l _ _ fun z q => ?_).mono fun _ _ e => ⟨by rw [e.1], e.2.1, fun z q => ?_⟩)
      · by_cases c : z = a.y.place m.2
        · subst c; rw [update_self, update_self]
        · rw [update_of_ne c, update_of_ne c]; exact h z q
      · have c : z ≠ a.y.place m.2 := fun c => use_ne a.k (by rw [c] at q; exact q)
        simpa only [update_of_ne c] using e.2.2 z q
    · exact .map ((links_sim E m v l A B h).mono fun _ _ e => ⟨by rw [e.1], e.2⟩)
variable (code : κ → Signer.Code V (Sign.Top.Ans engine) β Batch Dig σ) (last : κ → Signer.Last caps V) (key : κ → PK)
  (g : (z : Z) → V z) (g₀ : (z : Own L) → z.Ans)
/-- The pass through the list l writes the strings of the machine (c, i) and nothing else. -/
theorem fetch_all (c : L.Place) (i : Party) (D : Name → Finset Party) (m : ∀ x y τ, s.string ⟨c, i, x, .unlock, y⟩ = some τ → i ∈ D τ)
    (more : ∀ τ H sd, sl τ = some (H, sd) → ∃ k ∈ H, k ∉ D τ) :
    ∀ (l : List (Place L)) (W : Tab Place.Ans) (b : Signer.State κ β σ), b.2.2.sealed = sl → (∀ τ, b.2.2.shown τ ⊆ D τ) →
    ∃ W' u', (∀ τ, u' τ ⊆ D τ) ∧
      lawWith (host code last key g g₀) (l.foldlM (fetch (c, i)) { s with written := W }) b = .pure ({ s with written := W' }, reshown u' b) ∧
      (∀ z : Place L, z.u ≠ .unlock ∨ (z.c, z.j) ≠ (c, i) ∨ s.string z = none → W' z = W z) ∧
      ∀ x y τ, s.string ⟨c, i, x, .unlock, y⟩ = some τ → ⟨c, i, x, .unlock, y⟩ ∈ l ∨ W ⟨c, i, x, .unlock, y⟩ = some (stringOf sl i τ) →
        W' ⟨c, i, x, .unlock, y⟩ = some (stringOf sl i τ)
  | [], W, b, _, sub => ⟨W, _, sub, rfl, fun _ _ => rfl, fun _ _ _ _ h => h.resolve_left nofun⟩
  | z :: l, W, b, e, sub => by
    by_cases n : ∃ x y τ, z = ⟨c, i, x, .unlock, y⟩ ∧ s.string z = some τ
    · obtain ⟨x, y, τ, rfl, q⟩ := n
      obtain ⟨v, u₁, a1, a2, a3⟩ := hosting_string code last key τ i b D (m x y τ q) sub fun H sd d => more τ H sd (e ▸ d)
      obtain ⟨W', u', b1, b2, b3, b4⟩ := fetch_all c i D m more l (update W ⟨c, i, x, .unlock, y⟩ (some (v.getD 0))) (reshown u₁ b) e a1
      refine ⟨W', u', b1, ?_, fun z h => (b3 z h).trans (update_of_ne ?_ ..), fun x' y' τ' q' h => b4 x' y' τ' q' ?_⟩
      · rw [List.foldlM_cons, lawWith_seq]
        simp only [fetch, q, if_true]
        erw [lawWith_map, law_string a3]
        rw [PMF.pure_map, PMF.pure_bind]; exact b2
      · rintro rfl; simp [q] at h
      · by_cases d : (⟨c, i, x', .unlock, y'⟩ : Place L) = ⟨c, i, x, .unlock, y⟩
        · cases d; cases q.symm.trans q'; exact .inr ((update_self ..).trans (congrArg some (e ▸ a2)))
        · rw [update_of_ne d]; exact h.imp_left fun h => (List.mem_cons.1 h).resolve_left d
    · obtain ⟨W', u', b1, b2, b3, b4⟩ := fetch_all c i D m more l W b e sub
      refine ⟨W', u', b1, ?_, b3, fun x y τ q h => b4 x y τ q (h.imp_left fun h => (List.mem_cons.1 h).resolve_left fun d =>
        n ⟨x, y, τ, d.symm, d ▸ q⟩)⟩
      have : fetch (c, i) { s with written := W } z = pure { s with written := W } := by
        unfold fetch
        split
        · rename_i c' j x y τ q
          exact if_neg fun d => by cases d; exact n ⟨x, y, τ, rfl, q⟩
        · rfl
      rw [List.foldlM_cons, this, pure_bind]; exact b2
end Graupel.Reshare.Moves.Sums.Steady.Fetch
