import Common.Hops.Proof.BoxFill
import Rime.Mldsa87.Proof.ToolRenewBase
import Rime.Mldsa87.Proof.ToolSpec
open Common.Hop Common.Hop.Rule Common.ReprogramMany
noncomputable section
namespace Rime.Kit.Renew.Planted
open Classical Function Common Rime.Kit.Plant
open scoped ENNReal
variable {T X C E K Y α : Type} (loc : X → C)

abbrev Kept (T X C E K : Type) := List ((T × (X → E → Option K)) × (C → E))
def spot (x : X) : Kept T X C E K → X ⊕ T × C × K
  | [] => .inl x
  | r :: l => (r.1.2 x (r.2 (loc x))).elim (spot x l) fun k => .inr (r.1.1, loc x, k)
def addr (new : Bool) (l : Kept T X C E K) (x : X) : X ⊕ T × C × K := if new then spot loc x l else .inl x
variable {loc}
theorem addr_cases (new : Bool) (l : Kept T X C E K) (x : X) : addr loc new l x = .inl x ∨
    ∃ r ∈ l, ∃ k, r.1.2 x (r.2 (loc x)) = some k ∧ addr loc new l x = .inr (r.1.1, loc x, k) := by
  cases new
  · exact .inl rfl
  · show spot loc x l = _ ∨ ∃ r ∈ l, ∃ k, _ ∧ spot loc x l = _
    induction l with
    | nil => exact .inl rfl
    | cons r l ih =>
      cases h : r.1.2 x (r.2 (loc x)) with
      | some k => exact .inr ⟨r, List.mem_cons_self, k, h, by rw [spot, h]; rfl⟩
      | none =>
        rw [spot, h]
        exact ih.imp_right fun ⟨q, m, e⟩ => ⟨q, List.mem_cons_of_mem _ m, e⟩
theorem lazy_look (ν) (x : X) (l : Kept T X C E K) {A' : Tab (Plant.Cells T X C E K Y)}
    (held : ∀ r ∈ l, ∀ c, A' (.inr (r.1.1, c)) = some (r.2 c)) (k : X ⊕ T × C × K → Prog _ (Plant.Cells T X C E K Y) α) :
    lazy ν ((Plant.look loc Y x (l.map (·.1))).bind k) A' = lazy ν (k (spot loc x l)) A' := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    replace ih := ih fun q m => held q (List.mem_cons_of_mem _ m)
    rw [List.map_cons, Plant.look, spot]
    split_ifs with h
    · rw [h]; exact ih
    · refine (lazy_ask_some (z := Sum.inr (r.1.1, loc x)) _ (held r List.mem_cons_self _)).trans ?_
      beta_reduce
      cases r.1.2 x (r.2 (loc x))
      exacts [ih, rfl]
variable (loc) in
structure Rel (new : Bool) (l : Kept T X C E K) (l' : List (T × (X → E → Option K))) (A : X → Option Y)
    (A' : Tab (Plant.Cells T X C E K Y)) : Prop where
  same : l' = l.map (·.1)
  tags : (l.map (·.1.1)).Nodup
  fair : ∀ r ∈ l, ∀ x x' e k, loc x = loc x' → r.1.2 x e = some k → r.1.2 x' e = some k → x = x'
  held : ∀ r ∈ l, ∀ c, A' (.inr (r.1.1, c)) = some (r.2 c)
  cells : ∀ x, A x = A' (.inl (addr loc new l x))
  fresh : ∀ t ∉ l.map (·.1.1), (∀ c, A' (.inr (t, c)) = none) ∧ ∀ c k, A' (.inl (.inr (t, c, k))) = none
variable {new : Bool} {l : Kept T X C E K} {l' : List (T × (X → E → Option K))} {A : X → Option Y} {A' : Tab (Plant.Cells T X C E K Y)}
theorem Rel.inj (r : Rel loc new l l' A A') {x x' : X} (e : addr loc new l x = addr loc new l x') : x = x' := by
  rcases addr_cases (loc := loc) new l x with a | ⟨q, m, k, c, a⟩ <;>
    rcases addr_cases (loc := loc) new l x' with a' | ⟨q', m', k', c', a'⟩ <;> rw [a, a'] at e
  · simpa using e
  · cases e
  · cases e
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at e
    obtain rfl := List.inj_on_of_nodup_map r.tags m m' e.1
    exact r.fair q m x x' _ k e.2.1 c (by rw [e.2.1, e.2.2, c'])
theorem Rel.put (r : Rel loc new l l' A A') (x : X) (y : Y) {i i'} :
    Rel loc new l l' (@update _ _ i A x (some y)) (@update _ _ i' A' (.inl (addr loc new l x)) (some y)) := by
  refine ⟨r.same, r.tags, r.fair, fun q m c => ?_, fun x' => ?_, fun t ht => ⟨fun c => ?_, fun c k => ?_⟩⟩
  · rw [update_of_ne (by simp), r.held q m]
  · by_cases e : x' = x
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne fun c => e (r.inj (Sum.inl.inj c)), r.cells]
  · rw [update_of_ne (by simp), (r.fresh t ht).1]
  · rw [update_of_ne fun e => ?_, (r.fresh t ht).2]
    rcases addr_cases (loc := loc) new l x with a | ⟨q, m, _, -, a⟩ <;> rw [a] at e
    · cases e
    · cases e; exact ht (List.mem_map_of_mem (f := (·.1.1)) m)
def laid (t : T) (A' : Tab (Plant.Cells T X C E K Y)) (g : C → E) : Tab (Plant.Cells T X C E K Y)
  | .inl z => A' (.inl z)
  | .inr z => if z.1 = t then some (g z.2) else A' (.inr z)
variable [Fintype X]
variable (loc) in
def claimed (claim : X → E → Option K) (g : C → E) : List X := (Finset.univ.filter fun x => claim x (g (loc x)) ≠ none).toList
theorem mem_claimed {claim : X → E → Option K} {g : C → E} {x : X} : x ∈ claimed loc claim g ↔ claim x (g (loc x)) ≠ none := by
  simp [claimed]
theorem Rel.open (r : Rel loc new l l' A A') {t : T} (ht : t ∉ l.map (·.1.1)) {claim : X → E → Option K}
    (fair : ∀ x x' e k, loc x = loc x' → claim x e = some k → claim x' e = some k → x = x') (g : C → E) :
    Rel loc new (((t, claim), g) :: l) ((t, claim) :: l') (if new then forget (claimed loc claim g) A else A) (laid t A' g) := by
  refine ⟨congrArg _ r.same, List.nodup_cons.2 ⟨ht, r.tags⟩, List.forall_mem_cons.2 ⟨fair, r.fair⟩,
    List.forall_mem_cons.2 ⟨fun c => if_pos rfl, fun q m c => ?_⟩, fun x => ?_, fun t' ht' => ?_⟩
  · exact (if_neg fun e : q.1.1 = t => ht (e ▸ List.mem_map_of_mem (f := (·.1.1)) m)).trans (r.held q m c)
  · cases new
    · exact r.cells x
    · show forget _ A x = A' (.inl (spot loc x _))
      rw [forget, spot]; dsimp only
      cases h : claim x (g (loc x)) with
      | none => rw [if_neg fun m => mem_claimed.1 m h]; exact r.cells x
      | some k => rw [if_pos (mem_claimed.2 (by simp [h]))]; exact ((r.fresh t ht).2 _ _).symm
  · have := r.fresh t' fun m => ht' (List.mem_cons_of_mem _ m)
    exact ⟨fun c => (if_neg fun e : t' = t => ht' (e ▸ List.mem_cons_self)).trans (this.1 c), this.2⟩
variable [Fintype C] [Fintype E] [Nonempty E] [Fintype Y] [Nonempty Y] (loc) (ε : ℝ)
def relay : (c : Plant.Call T X C E K) → Kept T X C E K → Player X (C → E) Y (c.Reply Y × Kept T X C E K)
  | .ask x, l => .ask (.ask x) fun y => .ret (y, l)
  | .read t c, l => .ret ((l.find? (·.1.1 = t)).map (·.2 c), l)
  | .open t claim, l => if t ∉ l.map (·.1.1) ∧ Fair loc ε claim then
      .ask (.set ((unif (C → E)).map fun g => (claimed loc claim g, g))) fun z => .ret (true, ((t, claim), z.2) :: l)
    else .ret (false, l)
def host (new : Bool) : (c : Plant.Call T X C E K) → List (T × (X → E → Option K)) →
    Prog _ (Plant.Cells T X C E K Y) (c.Reply Y × List (T × (X → E → Option K)))
  | .ask x, l => (if new then Plant.look loc Y x l else pure (.inl x)) >>= fun z => .ask (.inl z) fun y => .ret (y, l)
  | .read t c, l => if t ∈ l.map (·.1) then .ask (.inr (t, c)) fun e => .ret (some e, l) else .ret (none, l)
  | .open t claim, l => if t ∉ l.map (·.1) ∧ Fair loc ε claim then .ret (true, (t, claim) :: l) else .ret (false, l)
theorem step (new : Bool) : Step (V := Plant.Cells T X C E K Y) (laws (fun _ => unif Y) fun _ => unif E) new (relay loc ε)
    (host loc ε new) (Rel loc new) := by
  intro c l l' A A' k k' r ih
  obtain rfl := r.same
  have tags : (l.map (·.1)).map (·.1) = l.map (·.1.1) := List.map_map
  rcases c with x | ⟨t, c⟩ | ⟨t, claim⟩
  · have at' : lazy (laws (fun _ => unif Y) fun _ => unif E) ((host loc ε new (.ask x) (l.map (·.1))).bind k') A' =
        lazy (laws (fun _ => unif Y) fun _ => unif E) (.ask (.inl (addr loc new l x)) fun y => k' (y, l.map (·.1))) A' := by
      cases new
      · rfl
      · exact (congrArg (lazy _ · A') (Law.bind_assoc ..)).trans (lazy_look _ x l r.held _)
    rw [at']
    change ReprogramMany.law new (.ask (.ask x) fun y => k (y, l)) A = _
    have e := r.cells x
    cases h : A x with
    | some y => rw [h] at e; rw [law_some new _ h, lazy_ask_some _ e.symm]; exact ih _ _ _ _ _ r
    | none =>
      rw [h] at e
      rw [law_none new _ h, lazy_ask_none _ e.symm]
      exact congrArg _ (funext fun y => ih _ _ _ _ _ (r.put x y))
  · rw [relay, host, tags]
    cases h : l.find? (·.1.1 = t) with
    | none =>
      rw [if_neg fun m => ?_]
      · exact ih _ _ _ _ _ r
      · obtain ⟨q, m, e⟩ := List.mem_map.1 m
        simpa [e] using List.find?_eq_none.1 h q m
    | some q =>
      have m := List.mem_of_find?_eq_some h
      obtain rfl : q.1.1 = t := by simpa using List.find?_some h
      rw [if_pos (List.mem_map_of_mem (f := (·.1.1)) m)]
      exact (ih _ _ _ _ _ r).trans (lazy_ask_some (z := Sum.inr (q.1.1, c)) (fun e => k' (some e, _)) (r.held q m c)).symm
  · rw [relay, host, tags]
    split_ifs with h
    · refine (law_set new _ _ A).trans ((PMF.bind_map ..).trans ?_)
      refine (congrArg (PMF.bind _) (funext fun g => ih _ _ _ _ _ (r.open h.1 h.2.2 g))).trans ?_
      exact Moment.fill_all (V := Plant.Cells T X C E K Y) (e := fun c : C => .inr (t, c)) (fun a b e => by simpa using e)
        (fun _ => rfl) (r.fresh t h.1).1 (laid t A') (fun g c => if_pos rfl)
        (fun g => fun | .inl z, _ => rfl | .inr z, e => if_neg fun c => e z.2 (by rw [← c])) _
    · exact ih _ _ _ _ _ r
theorem mass {claim : X → E → Option K} (fair : Fair loc ε claim) (x : X) :
    (((unif (C → E)).map fun g => (claimed loc claim g, g)).map fun z => x ∈ z.1) True ≤ .ofReal ε := by
  have e : ((unif (C → E)).map fun g => (claimed loc claim g, g)).map (fun z => x ∈ z.1) =
      (unif E).map fun e => claim x e ≠ none := by
    rw [PMF.map_comp]
    refine Eq.trans ?_ (unif_eval (U := fun _ : C => E) (loc x) (PMF.pure ∘ fun e => claim x e ≠ none))
    exact congrArg (PMF.bind _) (funext fun g => congrArg PMF.pure (propext mem_claimed))
  rw [e, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact (congrArg _ (by ext e; simp)).trans_le (fair.1 x)
theorem _root_.Rime.Kit.plants : Plants := fun T X C E K Y _ _ _ _ _ _ loc B v m ε new pos bounds opens => by
  have e (b : Bool) : Plant.game loc Y T K b ε =
      Hop.box (V := Plant.Cells T X C E K Y) (laws (fun _ => unif Y) fun _ => unif E) [] (host loc ε b) fun _ => True := by
    unfold Plant.game; congr 1; funext c l; cases c
    · rfl
    all_goals simp only [host]
  rw [e, e]
  refine near_boxes _ (relay loc ε) (host loc ε) (Rel loc) [] [] (fun b => ⟨rfl, List.nodup_nil, nofun, nofun, fun _ => rfl,
    fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩) (step loc ε) ?_ ?_ ?_ B v m new pos bounds opens
  · rintro (x | ⟨t, c⟩ | _) l h
    · exact ⟨.ask (.ask x) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ret _, trivial, rfl⟩
    · cases h
  · rintro (_ | _ | ⟨t, claim⟩) l h
    · exact absurd rfl h
    · exact absurd rfl h
    · rw [relay]; split_ifs
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · rintro (_ | _ | ⟨t, claim⟩) l
    · exact fun _ => trivial
    · trivial
    · rw [relay]; split_ifs with h
      exacts [⟨Nat.one_pos, mass loc ε h.2, fun _ _ => trivial⟩, trivial]
end Rime.Kit.Renew.Planted
