-- Counterpart under static corruption: `MoulinHelped.Proof.LinkMachActs`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepRun
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachBase
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.OnBytes.Linking.Keep
variable {G : Setup} {α β : Type} (k : Kit G) (g : Fix')

def clean (s : HiddenStore G) : HiddenStore G := { s with
  disclosed := [], fixed := [], halves := [], caps := s.caps.map (·.1, []), shownPairs := s.shownPairs.map (·.1, []), hedge := ([], 0), pos := 0
  sources := [], opened := [] }
abbrev onCells (c : Cell) : c.Ans := g (.inr c)
theorem clean_note (s : HiddenStore G) (n x) : clean (s.note n x) = clean s := by unfold HiddenStore.note; split_ifs <;> rfl
theorem clean_keys (s : HiddenStore G) : (clean s).shownPairs.map (·.1) = s.shownPairs.map (·.1) := by simp [clean, List.map_map, Function.comp_def]
theorem clean_falling (s : HiddenStore G) (h) : (clean s).falling h = s.falling h := by
  unfold HiddenStore.falling
  refine List.filter_congr fun c _ => ?_
  have : (∃ x ∈ (clean s).caps[c]?, x.1 = h) ↔ ∃ x ∈ s.caps[c]?, x.1 = h := by
    simp only [clean, List.getElem?_map]; cases s.caps[c]? <;> simp
  exact decide_eq_decide.2 (and_congr Iff.rfl (or_congr this Iff.rfl))
theorem at_draws (s : HiddenStore G) (x h) : At (onCells g) (fun r => clean r.2 = clean s) (s.draws x h) := by
  unfold HiddenStore.draws; split
  · exact at_pure rfl
  · split_ifs
    · exact at_map (at_any fun _ => rfl)
    · exact at_map (at_any fun _ => rfl)
theorem at_foldlM {Z ι γ : Type} {V : Z → Type} {g : (z : Z) → V z} {f : γ → ι → Prog Z V γ} (I : List ι → γ → Prop)
    (step : ∀ done i b, I done b → At g (I (done ++ [i])) (f b i)) (l : List ι) : ∀ done b, I done b → At g (I (done ++ l)) (l.foldlM f b) := by
  induction l with
  | nil => exact fun done b h => at_pure (by simpa using h)
  | cons i l ih =>
    intro done b h
    rw [List.foldlM_cons]
    exact at_bind (step done i b h) fun b' h' => by simpa using ih _ b' h'
theorem at_foldlM' {Z ι γ : Type} {V : Z → Type} {g : (z : Z) → V z} {f : γ → ι → Prog Z V γ} (I : γ → Prop)
    (step : ∀ i b, I b → At g I (f b i)) (l : List ι) (b) (h : I b) : At g I (l.foldlM f b) :=
  at_foldlM (fun _ => I) (fun _ => step) l [] b h
/-- The store with no shown pair keys. -/
def bare' (s : HiddenStore G) : HiddenStore G := { clean s with shownPairs := [] }
theorem at_name (s : HiddenStore G) (c) {δ : Type} (part : HiddenStore G → δ) (u : ∀ l, part { s with disclosed := l } = part s) :
    At (onCells g) (fun r => part r = part s) (s.name c : Sh _) := by
  unfold HiddenStore.name; split_ifs
  exacts [at_pure rfl, at_map (at_any fun _ => u _)]
theorem acts_fall (s : HiddenStore G) (h) : At (onCells g) (fun r => Acts k g (clean s) (.fall h [] []) r.1 (clean r.2)) (s.fall h [] [] : Sh _) := by
  unfold HiddenStore.fall
  let s₁ : HiddenStore G := { s with down := s.down ++ [h], shownKems := s.shownKems ++ s.falling h, fixed := s.fixed ++ s.stated [] [], pos := 2 ^ 25 }
  let I (done : List ((ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes)) (t : HiddenStore G) : Prop :=
    bare' t = bare' s₁ ∧ ∀ c, c ∈ t.shownPairs.map (·.1) ↔ c ∈ s.shownPairs.map (·.1) ∨ c ∈ done.map (·.1.1)
  refine at_bind (at_foldlM I (fun done e t u => ?_) _ [] s₁ ⟨rfl, fun c => by simp [s₁]⟩) fun t u => ?_
  · split_ifs with m
    · refine at_pure ⟨u.1, fun c => ?_⟩
      rw [List.map_append, List.mem_append, ← or_assoc, ← u.2, List.map_singleton, List.mem_singleton]
      exact ⟨.inl, fun v => v.elim id fun v => v ▸ m⟩
    · refine at_map (at_any fun b => ⟨u.1, fun c => ?_⟩)
      rw [List.map_append, List.mem_append, ← or_assoc, ← u.2]
      simp [HiddenStore.showPair]
  refine at_bind (at_foldlM' (fun t' => clean t' = clean t) (fun c b v => (at_name g b c clean fun _ => rfl).mono fun _ w => w.trans v) _ t rfl) fun t₂ v => ?_
  refine at_bind (at_foldlM' (fun t' => clean t' = clean t) (fun x b w => ?_) _ _ ?_) fun t₃ w => at_pure ⟨(clean t).shownPairs, ?_, fun c => ?_⟩
  · exact at_map (at_any fun _ => w)
  · exact v
  · show clean t₃ = _
    rw [w, clean_falling]
    show { bare' t with shownPairs := (clean t).shownPairs } = _
    rw [u.1]; rfl
  · rw [clean_keys, clean_keys, u.2, clean_falling]
    refine or_congr_right ?_
    simp only [List.nil_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨e, ⟨m, n⟩, q⟩ => ⟨q ▸ n, e, m, q⟩, fun ⟨n, e, m, q⟩ => ⟨e, ⟨m, q ▸ n⟩, q⟩⟩
theorem source_audit : label "audit" ≠ label "source" := by decide +kernel
theorem acts (ok : k.Ok) (s : HiddenStore G) (x : SecretCall G) : At (onCells g) (fun r => Acts k g (clean s) x r.1 (clean r.2)) (plain k s x) := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (h | key) | ⟨h, ct, n, x, y⟩ | ⟨h, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, h⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x | ⟨y, h⟩⟩ | ⟨h, _, _⟩
  · refine at_map fun y m => ⟨rfl, ?_⟩
    rintro p rfl
    have e : s.ask (.g (label "audit") p) = call (Cell.pub (.g (label "audit") p)) := by
      simp only [HiddenStore.ask]
      rw [List.find?_eq_none.2 (by simp [source_audit])]
      dsimp only
      rw [List.find?_eq_none.2 (by simp)]
    rw [e] at m
    exact heq_of_eq ((PMF.mem_support_pure_iff _ _).1 m)
  · exact at_map fun y m => ⟨rfl, congrArg (List.ofFn (n := 64)) ((PMF.mem_support_pure_iff _ _).1 m)⟩
  · exact at_pure rfl
  · exact at_pure rfl
  · exact at_map (at_map (at_any fun _ => ⟨clean_note .., List.length_ofFn⟩))
  · exact at_pure ⟨rfl, (clean_note ..).trans rfl⟩
  · show At _ _ (Option.elim _ _ _)
    rcases e : s.owner with _ | o
    · exact at_pure (.inl ⟨rfl, rfl⟩)
    · refine at_map (at_any fun m => ?_)
      dsimp only
      split_ifs with c
      · refine .inr ⟨_, ok.2.2.2 _ m, rfl, o, e, c.2.2.1, c.2.2.2.1, (clean_note ..).trans ?_⟩
        simp only [clean, List.map_append, List.map_cons, List.map_nil, e]
      · exact .inl ⟨rfl, clean_note ..⟩
  · exact at_map (at_any fun m => .inr ⟨_, ok.2.2.2 _ m, rfl, _, (clean_note ..).trans rfl⟩)
  · simp only [plain, HiddenStore.answer, Acts]
    refine at_map ?_
    have e : (clean s).hiddenKem n = s.hiddenKem n := rfl
    have e' : HiddenStore.hiddenKem { s with pairsOf := s.pairsOf ++ [some h] } n = s.hiddenKem n := rfl
    rw [e, e']
    rcases s.hiddenKem n with _ | a
    · exact at_bind (at_true _) fun _ _ => at_bind (at_true _) fun _ _ => at_pure ⟨rfl, _, rfl⟩
    · dsimp only
      have q : (∃ c, (clean s).dec k h ct = .inl c ∧ c ∉ (clean s).shownKems ∧ ((c, encode y), Sum.inl a, encode x) ∈ (clean s).edges) ↔
        ∃ c, s.dec k h ct = .inl c ∧ c ∉ s.shownKems ∧ ((c, encode y), Sum.inl a, encode x) ∈ s.edges := Iff.rfl
      split_ifs with c c' c'
      · exact at_pure ⟨rfl, rfl⟩
      · exact (c' (q.2 c)).elim
      · exact (c (q.1 c')).elim
      · exact at_map (at_any fun _ => ⟨rfl, rfl⟩)
  · exact at_map (at_any fun _ => rfl)
  · simp only [plain, HiddenStore.answer, Acts]
    refine at_map ?_
    have e : (clean s).pairs = s.pairs := rfl
    rw [e, clean_keys]
    rcases s.pairs.getD n (.inr []) with a | a
    · dsimp only
      split_ifs with c
      · rw [show (Sum.inl a : ℕ ⊕ Bytes).getLeft?.filter (· ∉ s.shownPairs.map (·.1)) = none by simp only [Sum.getLeft?_inl, Option.filter_some, c]; simp]
        exact at_map (at_any fun _ => ⟨rfl, _, rfl⟩)
      · rw [show (Sum.inl a : ℕ ⊕ Bytes).getLeft?.filter (· ∉ s.shownPairs.map (·.1)) = some a by simp only [Sum.getLeft?_inl, Option.filter_some, c]; simp]
        exact at_pure ⟨rfl, rfl⟩
    · exact at_map (at_any fun _ => ⟨rfl, _, rfl⟩)
  · exact at_map (at_any fun _ => rfl)
  · show At _ _ (if _ then _ else _)
    split_ifs with c
    · exact at_pure ⟨rfl, fun u => by cases u⟩
    · exact at_map (at_any fun _ => ⟨rfl, fun _ c' e m => by_contra fun n => c ⟨c', e, clean_keys s ▸ m, n⟩⟩)
  · exact at_map (at_any fun _ => rfl)
  · show At _ _ (Sum.elim _ _ _)
    rcases s.pairs.getD n (.inr []) with a | a
    · exact at_draws g s _ _
    · exact at_map (at_any fun _ => rfl)
  · show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    · exact at_pure rfl
    · show At _ _ (Sum.elim _ _ _)
      rcases s.names.getD n (.inr []) with a | a
      · exact at_draws g s _ _
      · exact at_map (at_any fun _ => rfl)
  · show At _ _ (if _ then _ else _)
    split_ifs <;> exact at_map (at_any fun _ => rfl)
  · show At _ _ (if _ then _ else _)
    split_ifs <;> exact at_map (at_any fun _ => rfl)
  · simp only [plain, HiddenStore.answer]
    rcases s.names.getD n (.inr []) with a | a
    · exact at_map (at_any fun _ => rfl)
    · exact at_pure rfl
  · show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    exacts [at_pure rfl, at_map (at_any fun _ => rfl)]
  · exact at_map (at_any fun _ => rfl)
  · exact acts_fall k g s h
/-- The names among the items of a call of the source belong to the host that made the call. -/
structure Sourced (s : HiddenStore G) : Prop where
  len : s.namesOf.length = s.names.length
  items : ∀ x ∈ s.sources, ∀ c, .inl c ∈ x.items → s.names[c]? = some (.inl c) ∧ s.namesOf[c]? = some x.owner
  last : s.pos < 2 ^ 25 → ∀ x ∈ s.sources[s.sources.length - 1]?, x.owner = s.owner
def src (s : HiddenStore G) := (s.names, s.namesOf, s.sources, s.pos, s.owner)
variable {k g} in
theorem Sourced.of {s s' : HiddenStore G} (h : Sourced s) (e : src s' = src s) : Sourced s' := by
  simp only [src, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  exact ⟨by rw [e1, e2]; exact h.len, by rw [e1, e2, e3]; exact h.items, by rw [e3, e4, e5]; exact h.last⟩
theorem sourced_source (s : HiddenStore G) (len : s.namesOf.length = s.names.length)
    (items : ∀ x ∈ s.sources, ∀ c, .inl c ∈ x.items → s.names[c]? = some (.inl c) ∧ s.namesOf[c]? = some x.owner) :
    Sourced s.source ∧ ∀ x ∈ s.source.sources[s.source.sources.length - 1]?, x.owner = s.owner := by
  have l : ∀ x ∈ s.source.sources[s.source.sources.length - 1]?, x.owner = s.owner := by
    intro x m; simp [HiddenStore.source] at m; rw [← m]
  refine ⟨⟨len, fun x m c u => ?_, fun _ => l⟩, l⟩
  rcases List.mem_append.1 m with m | m
  · exact items x m c u
  · rw [List.mem_singleton.1 m] at u; cases u
theorem Sourced.note {s : HiddenStore G} (h : Sourced s) {n : ℕ} (n0 : 0 < n) {x : ℕ ⊕ Bytes}
    (hx : ∀ c, x = .inl c → s.names[c]? = some (.inl c) ∧ s.namesOf[c]? = some s.owner) : Sourced (s.note n x) := by
  have key (t : HiddenStore G) (ht : Sourced t) (l : ∀ y ∈ t.sources[t.sources.length - 1]?, y.owner = t.owner)
      (hx : ∀ c, x = .inl c → t.names[c]? = some (.inl c) ∧ t.namesOf[c]? = some t.owner) : Sourced { t with
        pos := t.pos + n, sources := t.sources.modify (t.sources.length - 1) fun y => { y with items := y.items ++ [x] } } := by
    refine ⟨ht.len, fun y m c u => ?_, fun _ y m => ?_⟩
    · obtain ⟨i, m⟩ := List.getElem?_of_mem m
      simp only [List.getElem?_modify] at m
      obtain ⟨z, mz, e⟩ := Option.map_eq_some_iff.1 m
      split_ifs at e with q
      · subst e q
        rcases List.mem_append.1 u with u | u
        · exact ht.items z (List.mem_of_getElem? mz) c u
        · have := hx c (List.mem_singleton.1 u).symm
          exact ⟨this.1, by rw [show _ = z.owner from rfl, l z mz]; exact this.2⟩
      · subst e; exact ht.items z (List.mem_of_getElem? mz) c u
    · simp only [List.length_modify, Option.mem_def, List.getElem?_modify] at m
      obtain ⟨z, mz, e⟩ := Option.map_eq_some_iff.1 m
      simp only [if_true] at e
      subst e; exact l z mz
  unfold HiddenStore.note
  split_ifs with c
  · exact key _ (sourced_source s h.len h.items).1 (sourced_source s h.len h.items).2 hx
  · exact key _ h (h.last (by omega)) hx
theorem Sourced.push {s : HiddenStore G} (h : Sourced s) (e : ℕ ⊕ Bytes) (o) {s' : HiddenStore G}
    (u : src s' = src { s with names := s.names ++ [e], namesOf := s.namesOf ++ [o] }) : Sourced s' := by
  refine Sourced.of (s := { s with names := s.names ++ [e], namesOf := s.namesOf ++ [o] }) ⟨by simp [h.len], fun x m c v => ?_, h.last⟩ u
  obtain ⟨a, b⟩ := h.items x m c v
  exact ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1).trans a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1).trans b⟩
theorem at_draws' (s : HiddenStore G) (x h) : At (onCells g) (fun r => src r.2 = src s) (s.draws x h) := by
  unfold HiddenStore.draws; split
  · exact at_pure rfl
  · split_ifs
    · exact at_map (at_any fun _ => rfl)
    · exact at_map (at_any fun _ => rfl)
theorem sourced_fall {s : HiddenStore G} (u : Sourced s) (h) : At (onCells g) (fun r => Sourced r.2) (s.fall h [] [] : Sh _) := by
  unfold HiddenStore.fall
  let I (t : HiddenStore G) : Prop := t.names = s.names ∧ t.namesOf = s.namesOf ∧ t.pos = 2 ^ 25 ∧
    ∀ x ∈ t.sources, ∃ y ∈ s.sources, x.items = y.items ∧ x.owner = y.owner
  refine at_bind (at_foldlM' I (fun e t v => ?_) _ _ ⟨rfl, rfl, rfl, fun x m => ⟨x, m, rfl, rfl⟩⟩) fun t v => ?_
  · split_ifs
    exacts [at_pure v, at_map (at_any fun _ => v)]
  refine at_bind (at_foldlM' I (fun c b v => ?_) _ t v) fun t₂ v => ?_
  · unfold HiddenStore.name; split_ifs
    exacts [at_pure v, at_map (at_any fun _ => v)]
  let J (done : List (Source G × ℕ)) (t : HiddenStore G) : Prop := (∀ x ∈ done, x.1 ∈ s.sources) → I t
  refine at_bind (at_foldlM J (fun done x b w => ?_) _ [] _ ?_) fun t₃ w => at_pure ?_
  · refine at_map (at_any fun c d => ?_)
    have w' := w fun y m => d y (List.mem_append_left _ m)
    refine ⟨w'.1, w'.2.1, w'.2.2.1, fun y m => ?_⟩
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    exacts [w'.2.2.2 y m, ⟨x.1, d x (by simp), rfl, rfl⟩]
  · exact fun _ => v
  · obtain ⟨e1, e2, e3, e4⟩ := w fun x m => List.fst_mem_of_mem_zipIdx (List.mem_filter.1 m).1
    refine ⟨by rw [e1, e2]; exact u.len, fun x m c v => ?_, fun l => absurd l (by rw [e3]; omega)⟩
    obtain ⟨y, my, a, b⟩ := e4 x m
    rw [e1, e2, b]; exact u.items y my c (a ▸ v)
theorem sourced {s : HiddenStore G} (u : Sourced s) (x : SecretCall G) : At (onCells g) (fun r => Sourced r.2) (plain k s x) := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (h | key) | ⟨h, ct, n, x, y⟩ | ⟨h, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, h⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x | ⟨y, h⟩⟩ | ⟨h, _, _⟩
  · exact at_map (at_any fun _ => u)
  · exact at_map (at_any fun _ => u)
  · exact at_pure (u.of rfl)
  · refine at_pure (sourced_source _ ?_ ?_).1
    exacts [u.len, u.items]
  · exact at_map (at_any fun _ => u.note (by omega) nofun)
  · refine at_pure (Sourced.note (u.push _ _ rfl) (by omega) ?_)
    rintro c ⟨⟩
    exact ⟨by simp, by simp [← u.len]⟩
  · show At _ _ (Option.elim _ _ _)
    rcases e : s.owner with _ | o
    · exact at_pure u
    · refine at_map (at_any fun m => ?_)
      dsimp only
      split_ifs with c
      · refine Sourced.note ?_ (by omega) (fun _ e => by cases e); exact u.of (by simp only [src, e])
      · exact u.note (by omega) nofun
  · refine at_map (at_any fun m => ?_)
    dsimp only
    refine Sourced.note ?_ (by omega) (fun _ e => by cases e); exact u.of rfl
  · simp only [plain, HiddenStore.answer]
    refine at_map ?_
    split
    · exact at_bind (at_true _) fun _ _ => at_bind (at_true _) fun _ _ => at_pure (u.of rfl)
    · split_ifs
      exacts [at_pure (u.of rfl), at_map (at_any fun _ => u.of rfl)]
  · exact at_map (at_any fun _ => u)
  · simp only [plain, HiddenStore.answer]
    refine at_map ?_
    split
    · exact at_map (at_any fun _ => u.push _ _ rfl)
    · split_ifs
      exacts [at_map (at_any fun _ => u.push _ _ rfl), at_pure (u.push _ _ rfl)]
  · exact at_map (at_any fun _ => u.of rfl)
  · show At _ _ (if _ then _ else _)
    split_ifs with c
    exacts [at_pure u, at_map (at_any fun _ => u)]
  · exact at_map (at_any fun _ => u)
  · show At _ _ (Sum.elim _ _ _)
    rcases s.pairs.getD n (.inr []) with a | a
    exacts [(at_draws' g s _ _).mono fun _ => u.of, at_map (at_any fun _ => u)]
  · show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    · exact at_pure u
    · show At _ _ (Sum.elim _ _ _)
      rcases s.names.getD n (.inr []) with a | a
      exacts [(at_draws' g s _ _).mono fun _ => u.of, at_map (at_any fun _ => u)]
  · show At _ _ (if _ then _ else _)
    split_ifs
    exacts [at_map (at_any fun _ => u.of rfl), at_map (at_any fun _ => u)]
  · show At _ _ (if _ then _ else _)
    split_ifs
    exacts [at_map (at_any fun _ => u.of rfl), at_map (at_any fun _ => u)]
  · simp only [plain, HiddenStore.answer]
    rcases s.names.getD n (.inr []) with a | a
    exacts [at_map (at_any fun _ => u.of rfl), at_pure u]
  · show At _ _ (Option.elim _ _ _)
    rcases x.input with _ | y
    exacts [at_pure u, at_map (at_any fun _ => u)]
  · exact at_map (at_any fun _ => u)
  · exact sourced_fall g u h
theorem Sourced.naming {s : HiddenStore G} (u : Sourced s) (h c) : c ∈ (clean s).naming h ↔ c ∈ s.naming h := by
  unfold HiddenStore.naming
  rw [clean_falling]
  simp only [List.mem_append, List.filterMap_append]
  refine or_congr Iff.rfl ⟨fun m => .inr (m.resolve_left (by simp [clean, HiddenStore.unopened])), fun m => .inr (m.elim (fun m => ?_) id)⟩
  obtain ⟨e, m, q⟩ := List.mem_filterMap.1 m
  obtain rfl := Sum.getLeft?_eq_some_iff.1 q
  obtain ⟨x, mx, m⟩ := List.mem_flatMap.1 m
  obtain ⟨mx, o⟩ := List.mem_filter.1 mx
  obtain ⟨a, b⟩ := u.items _ (List.fst_mem_of_mem_zipIdx mx) c m
  rw [(of_decide_eq_true o).1] at b
  refine List.mem_filterMap.2 ⟨.inl c, List.mem_filterMap.2 ⟨(.inl c, some h), ?_, if_pos rfl⟩, rfl⟩
  exact List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨a, b⟩)
def cl (σ : Low' G) : Low' G := (σ.1, clean σ.2.1, σ.2.2)
theorem note_clean (l : Log) (s : HiddenStore G) (x : SecretCall G) (y) : l.note k (clean s) x y = l.note k s x y := by
  cases x <;> try rfl
  rename_i h ct n x y'
  have q (a : ℕ) : (∀ z ∈ (clean s).caps[a]?, z.1 ≠ h) ↔ ∀ z ∈ s.caps[a]?, z.1 ≠ h := by
    simp only [clean, List.getElem?_map]; cases s.caps[a]? <;> simp
  simp only [Log.note, q]; rfl
theorem at_ora {p : X β} {P : β → Prop} (h : At (fun o => g (.inl o)) P p) : At g P (onOra p) := by
  unfold At onOra; rwa [fixed_via _ (fun o => g (.inl o)) g fun _ => rfl]
theorem at_cell {p : Sh β} {P : β → Prop} (h : At (onCells g) P p) : At g P (onCell p) := by
  unfold At onCell; rwa [fixed_via _ (onCells g) g fun _ => rfl]
theorem low_bare (x : StepCall G) (σ : Low' G) : At g (fun r => r.2.2 = σ.2 ∧ Keep.Moves g x σ.1 r.1 r.2.1) (low k (.inl x) σ) :=
  at_map (at_ora g fun _ m => ⟨rfl, m⟩)
theorem low_sec (ok : k.Ok) (x : SecretCall G) (σ : Low' G) : At g (fun r => r.2.1 = σ.1 ∧ Acts k g (clean σ.2.1) x r.1 (clean r.2.2.1) ∧
    r.2.2.2 = σ.2.2.note k σ.2.1 x r.1) (low k (.inr x) σ) :=
  at_map (at_cell g (at_map ((acts k g ok _ x).mono fun _ h => ⟨rfl, h, rfl⟩)))
theorem low_sourced {p : Low G β} (σ : Low' G) (u : Sourced σ.2.1) : At g (fun r => Sourced r.2.2.1) (p.serve (low k) σ) := by
  induction p generalizing σ with
  | ret a => exact at_pure u
  | draw p f ih => exact at_draw fun b => ih b σ u
  | ask x f ih =>
    refine at_bind (P := fun r => Sourced r.2.2.1) ?_ fun r e => ih r.1 r.2 e
    rcases x with x | x
    exacts [at_map (at_any fun _ => u), at_map (at_cell g (at_map (sourced k g u x)))]
def isFall : SecretCall G → Bool | .fall .. => true | _ => false
def Inner : StepCall G ⊕ SecretCall G → Prop | .inl _ => False | .inr x => x.kept ∧ isFall x = false
theorem low_inner (ok : k.Ok) {p : Low G β} (u : Only Inner p) (σ : Low' G) : At g (fun r => cl r.2 = cl σ) (p.serve (low k) σ) := by
  refine at_only cl (fun x σ h => ?_) u σ
  rcases x with x | x
  · exact h.elim
  · refine (low_sec k g ok x σ).mono fun r e => ?_
    have : clean r.2.2.1 = clean σ.2.1 ∧ r.2.2.2 = σ.2.2 := by cases x <;> first | exact ⟨e.2.1, e.2.2⟩ | cases h.2 <;> cases h.1
    unfold cl; rw [e.1, this.1, this.2]
theorem only_safely {x : SecretCall G} (h : x.kept) (h' : isFall x = false := by rfl) : Only Inner (safely x) := ⟨⟨h, h'⟩, fun _ => trivial⟩
theorem only_arc (l : Link G) (o i j) : Only Inner (l.streamsFor o i j) := by
  have one (u : Use) (h : Bool) : Only Inner (if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h)
      else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u h)) else pure 0 : Low G Drawn) :=
    only_ite (only_safely rfl) (only_ite (only_safely rfl) trivial)
  exact only_bind (only_mapM fun u => only_seq (only_map _ (one u _)) (one u _)) fun _ => trivial
theorem only_pads (b) (l : Link G) : Only Inner (l.pads b) :=
  only_map _ (only_mapM fun _ => only_seq (only_map _ (only_safely rfl)) (only_safely rfl))
theorem only_signed (l : Link G) (y j) : Only Inner (l.signed y j) := only_seq (only_map _ (only_safely rfl)) (only_safely rfl)
theorem only_repad (b) (l : Link G) : Only Inner (l.repad b) :=
  only_map _ (only_mapM fun _ => only_bind (only_signed ..) fun _ => only_map _ (only_ite (only_signed ..) (only_pure _)))
theorem only_seeds (b) (l : Link G) (c d) : Only Inner (l.discloseSeeds b c d) := only_map _ (only_mapM fun _ => only_safely rfl)
theorem only_keys (b) (l : Link G) (keys) : Only Inner (l.discloseKeys b keys) := only_map _ (only_mapM fun _ => only_safely rfl)
end MoulinHelped.Adaptive.OnBytes.Linking.Mch
