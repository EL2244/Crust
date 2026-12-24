import MoulinHelped.Adaptive.OnBytes.Proof.LinkNameStep
/-! # The fall of a host -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Name
open Shared.Gauss hiding Dig
open scoped ENNReal
variable {G : Setup} {k : Kit G} {s : Safe G} {ρ : Ring G} {t : HiddenStore G} {tr : List (ℕ × Bytes)}

def showKey (t : HiddenStore G) (e : Edge) : Lv (HiddenStore G) := if e.1.1 ∈ t.shownPairs.map (·.1) then pure t else
  (fun b => { t with shownPairs := t.shownPairs ++ [(e.1.1, b)] }) <$> keyOf t e.1.1
def showCall (t : HiddenStore G) (x : Source G × ℕ) : Lv (HiddenStore G) := do
  let b ← x.1.items.mapM (·.elim (nameOf 2 t) pure); (t.showSource x.2 x.1 · b.flatten) <$> fresh 64
def opening (t : HiddenStore G) (h : Party G) : HiddenStore G := { t with down := t.down ++ [h], shownKems := t.shownKems ++ t.falling h, pos := 2 ^ 25 }
theorem right_fall (h a b) : level k 2 t (.fall h a b) = (t.edges.filter (·.1.1 ∈ t.falling h)).foldlM showKey (opening t h) >>= fun t₁ =>
    (t.unopened h).foldlM showCall t₁ >>= fun t₂ => (t₂.leak h ·, t₂) <$> (ownedBy t₂.names t₂.namesOf h).mapM (·.elim (nameOf 2 t₂) pure) := rfl
theorem keys_shown {T' : TR} (es : List Edge) : ∀ t : HiddenStore G, (∀ e ∈ es, ∃ b, Known νR (keyOf t e.1.1) b T') →
    ∃ sp, Known νR (es.foldlM showKey t) { t with shownPairs := sp } T' ∧ (∀ c b, Known νR (keyOf t c) b T' → Known νR (pk sp t.edges t.halves c) b T') ∧
      ∀ c, c ∈ sp.map (·.1) ↔ c ∈ t.shownPairs.map (·.1) ∨ c ∈ es.map (·.1.1) := by
  induction es with
  | nil => exact fun t _ => ⟨t.shownPairs, Known.pure _ _, fun _ _ r => r, by simp⟩
  | cons e es ih =>
    intro t kn; rw [List.foldlM_cons]; unfold showKey
    split_ifs with m
    · obtain ⟨sp, a, b, c⟩ := ih t fun e m => kn e (List.mem_cons_of_mem _ m)
      refine ⟨sp, (Known.pure _ _).bind a, b, fun x => (c x).trans ?_⟩
      rw [List.map_cons, List.mem_cons]; constructor <;> rintro (q | q) <;> first | tauto | (rcases q with rfl | q <;> tauto)
    obtain ⟨b₀, k₀⟩ := kn e List.mem_cons_self
    have ns : t.shownPairs.lookup e.1.1 = none := List.lookup_eq_none_iff.2 fun p mp => by
      simpa using fun q : e.1.1 = p.1 => m (List.mem_map.2 ⟨p, mp, q.symm⟩)
    have mv (c b) (r : Known νR (keyOf t c) b T') : Known νR (pk (t.shownPairs ++ [(e.1.1, b₀)]) t.edges t.halves c) b T' := by
      by_cases q : c = e.1.1
      · subst q; obtain rfl := known_one r k₀
        unfold pk; simp only [List.lookup_append, ns, List.lookup_cons_self, Option.none_or]; exact Known.pure _ _
      · have : (t.shownPairs ++ [(e.1.1, b₀)]).lookup c = t.shownPairs.lookup c := by
          have : (c == e.1.1) = false := by simpa using q
          simp [List.lookup_append, List.lookup_cons, this]
        unfold pk; rw [this]; exact r
    obtain ⟨sp, a, b, c⟩ := ih { t with shownPairs := t.shownPairs ++ [(e.1.1, b₀)] } fun e m => (kn e (List.mem_cons_of_mem _ m)).imp (mv _)
    exact ⟨sp, (k₀.map _).bind a, fun c' b' r => b _ _ (mv _ _ r), fun x => (c x).trans (by simp [or_assoc])⟩
theorem known_mapM {α β : Type} {f : α → Lv β} {T' : TR} {l l'} (r : List.Forall₂ (fun b e => Known νR (f e) b T') l l') : Known νR (l'.mapM f) l T' := by
  induction r with
  | nil => exact Known.pure _ _
  | cons a _ ih => rw [List.mapM_cons]; exact a.bind (ih.bind (Known.pure _ _))
theorem set_rel {α γ : Type} {Rl : α → γ → Prop} {l l'} (r : List.Forall₂ Rl l l') {a b} (d : Rl a b) (n : ℕ) : List.Forall₂ Rl (l.set n a) (l'.set n b) := by
  induction r generalizing n with
  | nil => exact .nil
  | cons x r ih => cases n; exacts [.cons d r, .cons x (ih _)]
theorem get_rel {α γ : Type} {Rl : α → γ → Prop} {l l'} (r : List.Forall₂ Rl l l') (n : ℕ) :
    l[n]? = none ∧ l'[n]? = none ∨ ∃ a b, l[n]? = some a ∧ l'[n]? = some b ∧ Rl a b := by
  induction r generalizing n with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x r ih => cases n; exacts [.inr ⟨_, _, rfl, rfl, x⟩, ih _]
theorem owned_rel {α γ : Type} {Rl : α → γ → Prop} {l l'} (r : List.Forall₂ Rl l l') (o : List (Option (Party G))) (h) :
    List.Forall₂ (fun a b => Rl a b ∧ (b, some h) ∈ l'.zip o) (ownedBy l o h) (ownedBy l' o h) := by
  unfold ownedBy
  induction r generalizing o with
  | nil => exact .nil
  | @cons a₀ b₀ l₁ l₂ x r ih =>
    cases o with
    | nil => exact .nil
    | cons y o =>
      have := (ih o).imp (S := fun a b => Rl a b ∧ (b, some h) ∈ (b₀, y) :: l₂.zip o) fun _ _ q => ⟨q.1, List.mem_cons_of_mem _ q.2⟩
      simp only [List.zip_cons_cons, List.filterMap_cons]
      by_cases c : y = some h
      · simp only [if_pos c]; exact .cons ⟨x, by simp [c]⟩ this
      · simp only [if_neg c]; exact this
theorem coins_eq {md len name T'} {l l' : List (Source G)} (r : List.Forall₂ (SrcRel md len name T') l l') (h) : coinsOf l h = coinsOf l' h := by
  unfold coinsOf
  induction r with
  | nil => rfl
  | cons x _ ih => simp only [List.filter_cons, x.1]; split_ifs <;> simp [ih, x.2.1, x.2.2.1]
theorem zipIdx_range {α : Type} (l : List α) : l.zipIdx = (List.range l.length).filterMap fun n => l[n]?.map (·, n) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.zipIdx_append, ih, List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
    congr 1
    · exact List.filterMap_congr fun n m => by rw [List.getElem?_append_left (List.mem_range.1 m)]
    · simp
theorem calls_shown (h : Party G) (l₀ l₀' : List (Source G)) (ns : List ℕ) (nd : ns.Nodup) : ∀ (s : Safe G) (t : HiddenStore G),
    (∀ n ∈ ns, s.sources[n]? = l₀[n]? ∧ t.sources[n]? = l₀'[n]?) → Sym { s with pos := 2 ^ 25 } ρ t tr →
    Couples νL νR (Tabs s ρ t) (fun s T t T' => Sym { s with pos := 2 ^ 25 } ρ t tr ∧ Tabs s ρ t T T')
      ((ns.filter fun n => ∃ x ∈ l₀[n]?, x.owner = some h).foldlM (revealL (coins0 ρ h)) s)
      (((ns.filterMap fun n => l₀'[n]?.map (·, n)).filter fun x => x.1.owner = some h ∧ x.1.coin = none).foldlM showCall t) := by
  induction ns with
  | nil => intro s t _ y T T' F F' u w; exact (avg_lazy_pure ..).trans_le ((w _ _ _ _ ⟨y, u⟩).trans_eq (avg_lazy_pure ..).symm)
  | cons n ns ih =>
    intro s t same y T T' F F' u w
    obtain ⟨fresh', nd⟩ := List.nodup_cons.1 nd
    have rest := ih nd s t (fun m q => same m (List.mem_cons_of_mem _ q)) y T T' F F' u w
    obtain ⟨e, e'⟩ := same n List.mem_cons_self
    rw [List.filter_cons, List.filterMap_cons, ← e, ← e']
    rcases get_rel u.know.sources n with ⟨a, b⟩ | ⟨x, x', a, b, r⟩
    · simpa [a, b] using rest
    simp only [a, b, Option.map_some, List.filter_cons, r.1, r.2.2.1, Option.mem_def, Option.some.injEq, exists_eq_left']
    by_cases o : x.owner = some h
    swap
    · simpa [o] using rest
    by_cases c : x.coin = none
    swap
    · have : revealL (coins0 ρ h) s n = pure s := by unfold revealL; rw [a, Option.filter_some, if_neg (by simpa using c)]; rfl
      simpa [o, c, this] using rest
    have one : revealL (coins0 ρ h) s n = (fun c => { s with
        sources := s.sources.set n { x with coin := some c }
        opened := s.opened ++ [(c, n, encode x.rest, x.items.flatMap (·.elim (coins0 ρ h) id))] }) <$> fresh 64 := by
      unfold revealL; rw [a, Option.filter_some, if_pos (by simpa using c)]; rfl
    simp only [o, c, decide_true, and_self, if_true, List.foldlM_cons]; rw [one]
    have kn : Known νR (x'.items.mapM (·.elim (nameOf 2 t) pure)) (x.items.map (·.elim (coins0 ρ h) id)) T' := by
      refine known_mapM (List.forall₂_map_left_iff.2 (r.2.2.2.imp fun i i' q => ?_))
      cases i with
      | inr b => exact NameVal.known q
      | inl m =>
        obtain ⟨z, mz, so, rfl⟩ := q
        have : coins0 ρ h m = z.coins := by
          unfold coins0; rw [Option.mem_def.1 mz, Option.filter_some, if_pos (by simpa using Option.some.inj (so.symm.trans o))]; rfl
        exact this ▸ Known.pure _ _
    unfold showCall
    rw [avg_lazy_bind, avg_lazy_bind, avg_lazy_bind, kn T' (Ext.refl _), avg_pure, avg_lazy_map, avg_lazy_map]
    refine (show Twins νL νR (fun a b => a = T ∧ b = T') (fresh 64) (fresh 64) from (Twins.sample _).map List.ofFn) T T' _ _ ⟨rfl, rfl⟩ ?_
    rintro v _ _ _ ⟨rfl, rfl, rfl⟩
    have l : n < s.sources.length := (List.getElem?_eq_some_iff.1 a).1
    refine ih nd _ (t.showSource n x' v _) (fun m q => ?_) ?_ _ _ F F' ⟨u.same, u.nameNone, { u.know with sources := set_rel u.know.sources (a := { x with coin := some v }) (b := { x' with coin := some v }) ⟨r.1, r.2.1, rfl, r.2.2.2⟩ n }⟩ w
    · have : n ≠ m := fun q' => fresh' (q' ▸ q)
      simp only [HiddenStore.showSource, List.getElem?_set_ne this]; exact same m (List.mem_cons_of_mem _ q)
    · refine { y with opened := ?_, fixed := ?_, once := ⟨?_, fun z m => ?_⟩, last := fun q => (lt_irrefl _ q).elim }
      · simp [HiddenStore.showSource, y.opened]
      · simp [HiddenStore.showSource, y.fixed, Source.rest, r.2.1, List.flatMap_def]
      · rw [List.map_append]
        refine (y.once.1.concat (a := n) fun q => ?_).perm (by simp)
        obtain ⟨z, m, rfl⟩ := List.mem_map.1 q
        obtain ⟨x₀, m₀, c₀⟩ := y.once.2 z m
        exact c₀ (Option.some.inj ((Option.mem_def.1 m₀).symm.trans a) ▸ c)
      · by_cases q : z.2.1 = n
        · exact ⟨{ x with coin := some v }, by rw [q]; exact List.getElem?_set_self l, nofun⟩
        · rcases List.mem_append.1 m with m | m
          · simpa only [Option.mem_def, List.getElem?_set_ne (Ne.symm q)] using y.once.2 z m
          · exact (q (by rw [List.mem_singleton.1 m])).elim
variable {g : Log} (h : Sym s ρ t g.tried) {T : TL} {T' : TR} (u : Tabs s ρ t T T')
include h
theorem falling_eq (i) : t.shownKems ++ t.falling i = (fallen ρ i).shown := by
  unfold HiddenStore.falling fallen
  rw [h.shownK, h.cts, h.caps, List.length_map]
  refine congrArg (ρ.shown ++ List.filter · _) (funext fun n => ?_)
  rw [List.getElem?_map, List.getElem?_map]; cases ρ.made[n]? <;> simp
include u
theorem step_fall (i a b) {F F'} (w : ∀ r T r' T', Post k t g (.fall i a b) r T r' T' → F (r, T) ≤ F' (r', T')) :
    avg (lazyT νL (left k (.fall i a b) (s, ρ)) T) F ≤ avg (lazyT νR (level k 2 t (.fall i a b)) T') F' := by
  obtain ⟨sp, kn, mv, sh⟩ := keys_shown (T' := T') (t.edges.filter (·.1.1 ∈ t.falling i)) (opening t i) fun e m =>
    u.know.keyed _ (List.mem_map.2 ⟨e, (List.mem_filter.1 m).1, rfl⟩)
  have kp : ∀ e < t.names.length, ∀ b, Known νR (nameAt t e) b T' → Known νR (nm (pk sp t.edges t.halves) t.made e) b T' := fun e _ b =>
    nm_move (fun z m => (u.know.keyed _ (h.made z m).1).imp fun _ r => ⟨r, mv _ _ r⟩) rfl
  have h₁ : Sym { s with pos := 2 ^ 25 } (fallen ρ i) { opening t i with shownPairs := sp } g.tried := { h with
    down := congrArg (· ++ [i]) h.down, shownK := falling_eq h i, pos := rfl, last := fun q => (lt_irrefl _ q).elim
    keysShown := fun c => (sh c).trans (by
      have := h.keysShown c
      simp only [opening, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at this ⊢
      rw [this]; constructor
      · rintro (⟨p, q⟩ | ⟨e, ⟨p, q⟩, rfl⟩); exacts [⟨p, .inl q⟩, ⟨⟨e, p, rfl⟩, .inr q⟩]
      · rintro ⟨⟨e, p, rfl⟩, q | q⟩; exacts [.inl ⟨⟨e, p, rfl⟩, q⟩, .inr ⟨e, ⟨p, q⟩, rfl⟩]) }
  have u₁ : Tabs s (fallen ρ i) { opening t i with shownPairs := sp } T T' := ⟨u.same, u.nameNone,
    fun c m => (u.know.keyed c m).imp (mv c), fun e m a ea n => u.know.half e m a ea fun q => n (List.mem_append_left _ q),
    u.know.pairs.imp fun _ _ r => r.move (fun _ m => m) fun c _ => mv c, u.know.names.imp fun _ _ r => r.move le_rfl kp,
    u.know.sources.imp fun _ _ r => r.move (List.prefix_refl _) le_rfl kp⟩
  rw [left_fall, right_fall, avg_lazy_map, avg_lazy_bind, kn T' (Ext.refl _), avg_pure, avg_lazy_bind, HiddenStore.unopened, zipIdx_range,
    ← u.know.sources.length_eq]
  refine calls_shown (ρ := fallen ρ i) i s.sources t.sources _ List.nodup_range s { opening t i with shownPairs := sp } (fun _ _ => ⟨rfl, rfl⟩) h₁ T T' _ _ u₁ ?_
  rintro s T t T' ⟨y, u⟩
  have kn := known_mapM (f := (·.elim (nameOf 2 t) pure)) ((owned_rel u.know.names t.namesOf i).imp fun _ _ r => r.1.known)
  rw [avg_lazy_map, kn T' (Ext.refl _), avg_pure]
  refine w _ _ _ _ (.inl ⟨?_, y, u.same, u.nameNone, { u.know with }⟩)
  have pe : (ownedBy t.pairs t.pairsOf i).map (·.elim (fun c => (t.shownPairs.lookup c).getD []) id) = ownedBy s.pairs t.pairsOf i := by
    refine (List.forall₂_eq_eq_eq ▸ List.forall₂_map_right_iff.2 ((owned_rel u.know.pairs t.pairsOf i).imp fun b e r => ?_) : _ = _).symm
    cases e with
    | inr _ => exact r.1.symm
    | inl c =>
      obtain ⟨z, mz, o⟩ := y.owned _ r.2 c rfl
      have sc : c ∈ t.shownKems := by
        rw [y.shownK]; by_cases q : c ∈ ρ.shown
        · exact List.mem_append_left _ q
        · refine List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 mz).1, ?_⟩)
          exact decide_eq_true ⟨q, z, mz, o.imp (fun o => (Option.some.inj o).symm) fun o => (Option.some.inj o).symm⟩
      obtain ⟨p, mp, ep⟩ := List.mem_map.1 ((y.keysShown c).2 ⟨r.1.1, sc⟩)
      obtain ⟨b₀, e₀⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨p, mp, by simp [ep]⟩ : (t.shownPairs.lookup c).isSome)
      have := r.1.2
      unfold keyOf pk at this; rw [e₀] at this
      simp only [Sum.elim_inl, e₀, Option.getD_some]; exact known_one this (Known.pure _ _)
  unfold HiddenStore.leak; dsimp only; rw [pe, y.seeds, ← coins_eq u.know.sources i, y.pairsOf, y.namesOf]; rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Name
