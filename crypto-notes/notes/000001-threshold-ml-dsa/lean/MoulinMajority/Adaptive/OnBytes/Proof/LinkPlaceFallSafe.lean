import MoulinMajority.Adaptive.OnBytes.Proof.LinkPlaceInv
/-! # A fall at the safe of the reduction -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {s : HiddenStore G} {h : Party G}

/-- What a fall leaves of the store. -/
def FallOut (s : HiddenStore G) (h : Party G) (s₁ : HiddenStore G) : Prop := s₁.pairs = s.pairs ∧ s₁.names = s.names ∧ s₁.made = s.made ∧
  (∃ H, s₁.fixed = s.fixed ++ H ∧ ∀ p ∈ H, Head p.1) ∧ (∀ c ∈ s₁.disclosed.map (·.1), c ∈ s.disclosed.map (·.1) ∨ c ∈ s.naming h) ∧
  (∀ c ∈ s₁.shownPairs.map (·.1), c ∈ s.shownPairs.map (·.1) ∨ c ∈ s.falling h) ∧ s₁.shownKems = s.shownKems ++ s.falling h
theorem leaves_fold {ι σ : Type} {P : σ → Prop} {f : σ → ι → Sh σ} (l : List ι) (hf : ∀ s, ∀ x ∈ l, P s → Leaves P (f s x)) :
    ∀ s, P s → Leaves P (l.foldlM f s) := by
  induction l with
  | nil => exact fun s p => p
  | cons x l ih =>
    intro s p
    rw [List.foldlM_cons]
    exact leaves_bind (hf s x List.mem_cons_self p) (ih fun s y m => hf s y (List.mem_cons_of_mem _ m))
theorem FallOut.add {s₁ : HiddenStore G} (p : FallOut s h s₁) {H : List (Place × Stated × ℕ)} (hd : ∀ p ∈ H, Head p.1) :
    ∃ H', s₁.fixed ++ H = s.fixed ++ H' ∧ ∀ p ∈ H', Head p.1 := by
  obtain ⟨-, -, -, ⟨H₀, e, q⟩, -⟩ := p
  exact ⟨H₀ ++ H, by rw [e, List.append_assoc], fun x m => (List.mem_append.1 m).elim (q x) (hd x)⟩
theorem head_pair (c y) : Head (0, c, label "pair", y) := ⟨show (0 : Fin 4) ≠ 2 by decide, List.mem_cons_self⟩
theorem head_run (c y) : Head (1, c, label "run", y) := ⟨show (1 : Fin 4) ≠ 2 by decide, List.mem_cons_of_mem _ List.mem_cons_self⟩
theorem head_source (c y) : Head (3, c, label "source", y) :=
  ⟨show (3 : Fin 4) ≠ 2 by decide, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
theorem fall_out (s : HiddenStore G) (h : Party G) : Leaves (fun r => FallOut s h r.2) (s.fall h [] [] : Sh _) := by
  unfold HiddenStore.fall
  refine leaves_bind (leaves_fold (P := FallOut s h) _ (fun s₁ e m p => ?_) _
    ⟨rfl, rfl, rfl, ⟨[], rfl, nofun⟩, fun _ => .inl, fun _ => .inl, rfl⟩) fun s₁ p =>
    leaves_bind (leaves_fold (P := FallOut s h) _ (fun s₁ c m p => ?_) _ p) fun s₂ p =>
    leaves_bind (leaves_fold (P := FallOut s h) _ (fun s₁ x m p => ?_) _ ?_) fun s₃ p => p
  · split_ifs
    · exact p
    refine leaves_map _ fun b => ⟨p.1, p.2.1, p.2.2.1, p.add (by simpa using head_pair _ _), p.2.2.2.2.1, fun c q => ?_, p.2.2.2.2.2.2⟩
    simp only [HiddenStore.showPair, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at q
    exact q.elim (p.2.2.2.2.2.1 c) fun q => .inr (q ▸ by simpa using (List.mem_filter.1 m).2)
  · unfold HiddenStore.name
    split_ifs
    · exact p
    refine leaves_map _ fun b => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, fun c' q => ?_, p.2.2.2.2.2⟩
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at q
    exact q.elim (p.2.2.2.2.1 c') fun q => .inr (q ▸ m)
  · exact leaves_map _ fun b => ⟨p.1, p.2.1, p.2.2.1, p.add (by simpa using head_source _ _), p.2.2.2.2⟩
  · refine ⟨p.1, p.2.1, p.2.2.1, p.add fun x m => ?_, p.2.2.2.2⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
    exact head_run _ _
/-- The store with further fixed points in front. -/
def pre (A : List (Place × Stated × ℕ)) (s : HiddenStore G) : HiddenStore G := { s with fixed := A ++ s.fixed }
theorem fold_pre {ι : Type} {A} {f : HiddenStore G → ι → Sh (HiddenStore G)} (hf : ∀ s x, f (pre A s) x = pre A <$> f s x) (l : List ι) :
    ∀ s, l.foldlM f (pre A s) = pre A <$> l.foldlM f s := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih => intro s; simp only [List.foldlM_cons, hf, bind_map_left, _root_.map_bind, ih]
/-- The steps of a fall after the first. -/
def tail (h : Party G) (new names : List ℕ) (runs : List ((ℕ × Bytes) × ℕ)) (calls : List (Source G × ℕ)) (s : HiddenStore G) :
    Sh (Leak × HiddenStore G) := do
  let s ← (s.edges.filter (·.1.1 ∈ new)).foldlM (fun s e => if e.1.1 ∈ s.shownPairs.map (·.1) then pure s else s.showPair e <$> fresh 64) s
  let s ← names.foldlM HiddenStore.name s
  let s := { s with fixed := s.fixed ++ runs.map fun x => ((1, x.1.1, label "run", x.1.2), .head (s.nameBytes (.inl x.2)), 0) }
  let s ← calls.foldlM (fun s x => (s.showSource x.2 x.1 · (x.1.items.flatMap s.nameBytes)) <$> fresh 64) s
  pure (s.leak h ((ownedBy s.names s.namesOf h).map s.nameBytes), s)
theorem tail_pre (A new names runs calls) (s : HiddenStore G) :
    tail h new names runs calls (pre A s) = (fun r => (r.1, pre A r.2)) <$> tail h new names runs calls s := by
  have a := fold_pre (G := G) (A := A) (f := fun s (e : (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) =>
      if e.1.1 ∈ s.shownPairs.map (·.1) then pure s else s.showPair e <$> fresh 64) fun s e => by
    by_cases q : e.1.1 ∈ s.shownPairs.map (·.1)
    · rw [if_pos q, if_pos (show e.1.1 ∈ (pre A s).shownPairs.map (·.1) from q)]; rfl
    · rw [if_neg q, if_neg (show ¬ e.1.1 ∈ (pre A s).shownPairs.map (·.1) from q), Functor.map_map]
      exact congrArg (· <$> _) (funext fun b => by simp only [pre, HiddenStore.showPair, List.append_assoc])
  have b := fold_pre (G := G) (A := A) (f := HiddenStore.name) fun s c => by
    unfold HiddenStore.name
    by_cases q : c ∈ s.disclosed.map (·.1)
    · rw [if_pos q, if_pos (show c ∈ (pre A s).disclosed.map (·.1) from q)]; rfl
    · rw [if_neg q, if_neg (show ¬ c ∈ (pre A s).disclosed.map (·.1) from q), Functor.map_map]; rfl
  have c := fold_pre (G := G) (A := A) (f := fun s (x : Source G × ℕ) => (s.showSource x.2 x.1 · (x.1.items.flatMap s.nameBytes)) <$> fresh 64) fun s x => by
    rw [Functor.map_map]
    exact congrArg (· <$> _) (funext fun b => by simp only [pre, HiddenStore.showSource, List.append_assoc]; rfl)
  unfold tail
  rw [show (pre A s).edges = s.edges from rfl, a, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s₁ => ?_)
  rw [b, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s₂ => ?_)
  have e : ({ pre A s₂ with fixed := (pre A s₂).fixed ++ runs.map fun x => ((1, x.1.1, label "run", x.1.2), .head ((pre A s₂).nameBytes (.inl x.2)), 0) } : HiddenStore G) =
      pre A { s₂ with fixed := s₂.fixed ++ runs.map fun x => ((1, x.1.1, label "run", x.1.2), .head (s₂.nameBytes (.inl x.2)), 0) } := by
    simp only [pre, List.append_assoc]; rfl
  dsimp only
  erw [e, c, bind_map_left, _root_.map_bind]
  rfl
/-- A fall reads no fixed point. It adds what is stated, and then the heads. -/
theorem fall_fixed (s : HiddenStore G) (h : Party G) (Fx : List (Place × Stated × ℕ)) (set pads) :
    (HiddenStore.fall { s with fixed := Fx } h set pads : Sh _) =
      (fun r => (r.1, { r.2 with fixed := Fx ++ s.stated set pads ++ r.2.fixed.drop s.fixed.length })) <$> s.fall h [] [] := by
  let s₀ : HiddenStore G := { s with down := s.down ++ [h], shownKems := s.shownKems ++ s.falling h, fixed := [], pos := 2 ^ 25 }
  let T := tail h (s.falling h) (s.naming h) (s.made.filter (·.1.1 ∈ s.falling h)) (s.unopened h)
  have a : (HiddenStore.fall { s with fixed := Fx } h set pads : Sh _) = T (pre (Fx ++ s.stated set pads) s₀) := by
    simp only [pre, s₀, List.append_nil]; rfl
  have b : (s.fall h [] [] : Sh _) = T (pre s.fixed s₀) := rfl
  rw [a, b]; simp only [T]; rw [tail_pre, tail_pre, Functor.map_map]
  exact congrArg (· <$> _) (funext fun r => by simp only [pre, List.drop_left])
theorem Core.fall {Fl Fl' : Finset (Party G)} {K O O' U D D'} {s' s₁ : HiddenStore G} {μ} (c : Core Fl K O U D (s, s', μ)) (sub : Fl ⊆ Fl')
    {E H : List (Place × Stated × ℕ)} (agree : ∀ p ∈ E, s.fixed.lookup p.1 = some p.2) (fx : s₁.fixed = s.fixed ++ H) (hd : ∀ p ∈ H, Head p.1)
    (o : ∀ x e, O' x e → O x e) (d : ∀ x, D' x → D x) (back : ∀ x e, O x e → e.2.1 ∉ Fl' → e.2.2.1 ∉ Fl' → O' x e)
    (cover : ∀ x, (∃ e, O x e) ∨ D x → ¬ Shown s x → x ∈ E.map (·.1) ∨ ¬ Shown s₁ x ∧ ((∃ e, O' x e) ∨ D' x)) :
    Core Fl' K O' U D' (s₁, { s₁ with fixed := s'.fixed ++ E ++ H }, μ) := by
  have inner {x} (i : Inner x) : H.lookup x = none := lookup_off fun m => by
    obtain ⟨p, m', rfl⟩ := List.mem_map.1 m; exact i.head (hd p m')
  have keep {x} (i : Inner x) : s₁.fixed.lookup x = s.fixed.lookup x := by rw [fx, List.lookup_append, inner i, Option.or_none]
  have told {x} (m : x ∈ E.map (·.1)) : (E.lookup x).isSome ∧ E.lookup x = s.fixed.lookup x := by
    obtain ⟨y, m', w⟩ := lookup_mem m
    exact ⟨by rw [w]; rfl, w.trans (agree _ m').symm⟩
  refine ⟨rfl, fun x => ?_, fun x e y q l => c.held x e y (o x e q) (keep (c.lab x (.inl ⟨e, o x e q⟩)) ▸ l), c.keys,
    fun e q a b => c.free e (fun x w => keep (c.lab x (.inl ⟨e, w⟩)) ▸ q x (back x e w a b)) (fun m => a (sub m)) fun m => b (sub m),
    fun x q => ?_, fun x y q => ?_, fun x q => c.lab x (q.imp (fun ⟨e, q⟩ => ⟨e, o x e q⟩) (d x))⟩
  · have lk := c.look x
    simp only [fx, List.lookup_append] at lk ⊢
    by_cases m : x ∈ E.map (·.1)
    · obtain ⟨w, w'⟩ := told m
      obtain ⟨y, w⟩ := Option.isSome_iff_exists.1 w
      refine .inl ?_
      rcases lk with u | u
      · rw [u, ← w', w]; rfl
      · rw [u.1, ← w', w]; rfl
    · rw [lookup_off m, Option.or_none]
      rcases lk with u | u
      · exact .inl (by rw [u])
      · exact .inr ⟨by rw [u.1, inner (c.lab x u.2.2)]; rfl, (cover x u.2.2 u.2.1).resolve_left m⟩
  · simp only [fx, List.lookup_append] at q
    cases w : s.fixed.lookup x with
    | some y => exact c.used x (by simp only [w]; rfl)
    | none =>
      rw [w, Option.none_or] at q
      obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 q
      exact .inr (hd _ (mem_of_lookup q))
  · simp only [fx, List.lookup_append] at q
    cases w : s.fixed.lookup x with
    | some y' => rw [w, Option.some_or] at q; exact c.good x y (w.trans q)
    | none =>
      rw [w, Option.none_or] at q
      exact .inl (List.map_subset _ (by simp) (hd _ (mem_of_lookup q)).2)
end MoulinMajority.Adaptive.OnBytes.Linking.Place
