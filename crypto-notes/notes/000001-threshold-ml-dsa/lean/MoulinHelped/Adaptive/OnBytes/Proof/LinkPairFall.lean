import MoulinHelped.Adaptive.OnBytes.Proof.LinkPairRel
/-! # A fall at levels 2 and 3 -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pair
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Name
open MoulinHelped.Linking.Pair (xor_back of_known avg_any)
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {t : HiddenStore G} {φ : Fix} {pend : List ℕ} {U : ℕ × Bytes → Prop}

/-- The parts of the store that the relation reads. -/
def view (t : HiddenStore G) := (t.edges, t.halves, t.pairs, t.made, t.shownKems, t.shownPairs, t.fixed)
theorem Sym.congr (h : Sym t φ pend) {t₁ : HiddenStore G} (e : view t₁ = view t) : Sym t₁ φ pend := by
  simp only [view, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  exact ⟨e1 ▸ h.edges, e1 ▸ e2 ▸ h.halves, e2 ▸ h.wide, e1 ▸ e3 ▸ h.pairs, e1 ▸ e4 ▸ h.made, e1 ▸ e5 ▸ e6 ▸ h.shown, e1 ▸ e6 ▸ h.known,
    e7 ▸ h.other, e7 ▸ h.left, e1 ▸ e2 ▸ e6 ▸ h.right⟩
theorem At.congr {T T'} (u : At t U T T') {t₁ : HiddenStore G} (e : view t₁ = view t) : At t₁ U T T' := by
  simp only [view, Prod.mk.injEq] at e
  obtain ⟨e1, e2, -, -, -, e6, -⟩ := e
  unfold At; rw [e1, e2, e6]; exact u
/-- The two stores with their tables, while the pair keys in pend are still to be shown. -/
def Both (t₀ : HiddenStore G) (U : ℕ × Bytes → Prop) (pend : List ℕ) (s : HiddenStore G) (T : TR) (s' : HiddenStore G) (T' : TR) : Prop :=
  ∃ φ, s' = fx s φ ∧ Sym s φ pend ∧ At s U T T' ∧ s.edges = t₀.edges ∧ s.shownKems = t₀.shownKems
theorem lookup_end {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (a x : α) (b : β) :
    (l ++ [(a, b)]).lookup x = (l.lookup x).or (if x = a then some b else none) := by
  rw [List.lookup_append]; congr 1
  by_cases e : x = a
  · subst e; simp
  · rw [if_neg e, List.lookup_cons, show (x == a) = false from by simpa using e]; rfl
theorem edge_eq (h : Sym t φ pend) {p p' : ℕ × Bytes} (m : p ∈ t.edges.map (·.1)) (m' : p' ∈ t.edges.map (·.1)) (e : p.1 = p'.1) : p = p' := by
  obtain ⟨x, o, rfl⟩ := List.mem_map.1 m; obtain ⟨x', o', rfl⟩ := List.mem_map.1 m'
  rw [List.inj_on_of_nodup_map h.edges o o' e]
def showAt (L : ℕ) (s : HiddenStore G) (e : (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) : Lv (HiddenStore G) := if e.1.1 ∈ s.shownPairs.map (·.1) then pure s else
  (fun b => if L < 3 then { s with shownPairs := s.shownPairs ++ [(e.1.1, b)] } else s.showPair e b) <$> if L < 4 then pairKey L s e.1.1 else fresh 64
theorem show_step (t₀ : HiddenStore G) (e) (l : Edges) (s s' : HiddenStore G) :
    Couples νR νR (fun T T' => (∀ x ∈ e :: l, x ∈ t₀.edges) ∧ Both t₀ U ((e :: l).map (·.1.1)) s T s' T')
      (fun s T s' T' => (∀ x ∈ l, x ∈ t₀.edges) ∧ Both t₀ U (l.map (·.1.1)) s T s' T') (showAt 2 s e) (showAt 3 s' e) := by
  intro T T' F F' ⟨sub, φ, e', h, u, e1, e2⟩ w
  subst e'
  have sub' : ∀ x ∈ l, x ∈ t₀.edges := fun x m => sub x (List.mem_cons_of_mem _ m)
  unfold showAt
  by_cases m : e.1.1 ∈ s.shownPairs.map (·.1)
  · rw [if_pos m, if_pos m, avg_lazy_pure, avg_lazy_pure]
    refine w _ _ _ _ ⟨sub', φ, rfl, { h with shown := fun c a b => ?_ }, u, e1, e2⟩
    rcases h.shown c a b with o | o
    · exact .inl o
    · exact (List.mem_cons.1 o).elim (fun o => .inl (o ▸ m)) .inr
  have me : e.1 ∈ s.edges.map (·.1) := List.mem_map.2 ⟨e, e1 ▸ sub e List.mem_cons_self, rfl⟩
  obtain ⟨d, hd, k₁, k₂⟩ := keyT h (fst_mem me) T T' u
  rw [if_neg m, if_neg m, if_pos (by decide), if_pos (by decide), avg_lazy_map, avg_lazy_map, k₁ T (Ext.refl T), k₂ T' (Ext.refl T'), avg_pure, avg_pure]
  simp only [show (2 : ℕ) < 3 from by decide, if_true, lt_irrefl, if_false]
  have n := lookup_none m
  refine w _ _ _ _ ⟨sub', φ ++ [(place e.1, .head (xorBytes (List.ofFn d) (half s.halves e.1.1)), 0)], rfl,
    ⟨h.edges, h.halves, h.wide, h.pairs, h.made, fun c a b => ?_, fun c a => ?_, fun x a => ?_, h.left, fun p => ?_⟩, ⟨u.same, fun p a => ?_, u.none, u.fresh⟩, e1, e2⟩
  · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
    rcases h.shown c a b with o | o
    · exact .inl (.inl o)
    · exact (List.mem_cons.1 o).imp .inr id
  · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at a
    exact a.elim (h.known c) fun o => o ▸ fst_mem me
  · rw [lookup_end, if_neg fun o => a (by rw [o]; rfl), Option.or_none]; exact h.other x a
  · rw [lookup_end, h.right p]
    show _ = if p ∈ s.edges.map (·.1) then ((s.shownPairs ++ [(e.1.1, List.ofFn d)]).lookup p.1).map _ else none
    rw [lookup_end]
    by_cases o : p = e.1
    · subst o; rw [if_pos me, if_pos me, n, if_pos rfl, if_pos rfl]; rfl
    · rw [if_neg fun q => o (place_inj q), Option.or_none]
      split_ifs with a b
      exacts [(o (edge_eq h a me b)).elim, by rw [Option.or_none], rfl]
  · obtain ⟨v, d', a1, a2, a3, a4⟩ := u.key p a
    refine ⟨v, d', a1, a2, a3, fun b q => ?_⟩
    change (s.shownPairs ++ [(e.1.1, List.ofFn d)]).lookup p.1 = _ at q
    rw [lookup_end] at q
    by_cases o : p.1 = e.1.1
    · rw [o] at q a2; rw [n, if_pos rfl] at q
      rw [← Option.some.inj q, Option.some.inj (hd.symm.trans a2)]
    · rw [if_neg o, Option.or_none] at q; exact a4 b q
def openAt (L : ℕ) (s : HiddenStore G) (x : Source G × ℕ) : Lv (HiddenStore G) := do
  let b ← x.1.items.mapM (·.elim (nameOf L s) pure); (s.showSource x.2 x.1 · b.flatten) <$> fresh 64
theorem freshT {Φ : TR → TR → Prop} (n : ℕ) : Twins νR νR Φ (fresh n) (fresh n) := (Twins.sample _).map List.ofFn
theorem open_step (t₀ : HiddenStore G) (x) (s s' : HiddenStore G) :
    Couples νR νR (fun T T' => Both t₀ U [] s T s' T') (Both t₀ U []) (openAt 2 s x) (openAt 3 s' x) := by
  intro T T' F F' ⟨φ, e', h, u, e1, e2⟩ w
  subst e'
  refine ((tmapM (nameT h) _).bind fun b => (freshT 64).maps fun c T T' u => ?_) T T' F F' u w
  refine ⟨φ ++ [_], rfl, ⟨h.edges, h.halves, h.wide, h.pairs, h.made, h.shown, h.known,
    fun y a => ?_, fun p => ?_, fun p => ?_⟩, u, e1, e2⟩
  · show _ = (s.fixed ++ _).lookup y
    rw [lookup_end, lookup_end, h.other y a]
  · show (s.fixed ++ _).lookup _ = none
    rw [lookup_end, h.left, if_neg (by simp [place])]; rfl
  · rw [lookup_end, if_neg (by simp [place]), Option.or_none]; exact h.right p
theorem fallAt_eq (L : ℕ) (s : HiddenStore G) (i : Party G) : fallAt L s i =
    ((s.edges.filter (·.1.1 ∈ s.falling i)).foldlM (showAt L) { s with down := s.down ++ [i], shownKems := s.shownKems ++ s.falling i, pos := 2 ^ 25 } >>= fun s₁ =>
      (s.unopened i).foldlM (openAt L) s₁ >>= fun s₂ => (s₂.leak i ·, s₂) <$> (ownedBy s₂.names s₂.namesOf i).mapM (·.elim (nameOf L s₂) pure)) := rfl
theorem fall_step (h : Sym t φ []) (i : Party G) : Couples νR νR (At t U) (fun b T b' T' => b.1 = b'.1 ∧
    Both { t with shownKems := t.shownKems ++ t.falling i } U [] b.2 T b'.2 T') (fallAt 2 t i) (fallAt 3 (fx t φ) i) := by
  rw [fallAt_eq, fallAt_eq]
  let t₀ : HiddenStore G := { t with shownKems := t.shownKems ++ t.falling i }
  refine cbind (cmono (cfold (fun l s T s' T' => (∀ x ∈ l, x ∈ t₀.edges) ∧ Both t₀ U (l.map (·.1.1)) s T s' T') (show_step t₀) _ _ _)
    (fun T T' u => ⟨fun x m => List.mem_of_mem_filter m, φ, rfl, { h with shown := fun c a b => ?_ }, u, rfl, rfl⟩) fun _ _ _ _ u => u.2) fun s s' =>
    cbind (cfold (fun _ => Both t₀ U []) (fun a _ => open_step t₀ a) _ s s') fun s s' => ?_
  · rcases List.mem_append.1 b with b | b
    · exact .inl ((h.shown c a b).resolve_right List.not_mem_nil)
    · obtain ⟨x, o, rfl⟩ := List.mem_map.1 a
      exact .inr (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨o, by simpa using b⟩, rfl⟩)
  · intro T T' F F' ⟨φ, e', h, u, e1, e2⟩ w
    subst e'
    exact ((tmapM (nameT h) _).maps fun c T T' u => ⟨rfl, φ, rfl, h, u, e1, e2⟩) T T' F F' u w
theorem fall_cts (L : ℕ) (s : HiddenStore G) (i : Party G) : Leaves (fun r => r.2.cts = s.cts) (fallAt L s i) := by
  rw [fallAt_eq]
  have a (r : HiddenStore G) (e) (u : r.cts = s.cts) : Leaves (fun r => r.cts = s.cts) (showAt L r e) := by
    unfold showAt; split_ifs
    exacts [u, leaves_map _ fun _ => u, leaves_map _ fun _ => u, leaves_map _ fun _ => u, leaves_map _ fun _ => u]
  have b (r : HiddenStore G) (x) (u : r.cts = s.cts) : Leaves (fun r => r.cts = s.cts) (openAt L r x) :=
    leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => u
  exact leaves_bind (leaves_fold a _ _ rfl) fun s₁ u => leaves_bind (leaves_fold b _ _ u) fun s₂ u => leaves_map _ fun _ => u
end MoulinHelped.Adaptive.OnBytes.Linking.Pair
