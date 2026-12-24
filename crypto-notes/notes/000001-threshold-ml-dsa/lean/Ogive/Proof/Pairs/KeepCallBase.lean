import Ogive.Proof.Pairs.GoodFrameLists
import Ogive.Proof.Pairs.BaseGrows
import Ogive.Proof.Shared.EvalPairs
/-! # A move that reads, marks a few events and changes the lists of one keeper -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
open Ogive.Front (Shadow)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α : Type} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ₀ ℓ ℓ' : Trace slots Γ}
  {σ σ' : State slots Γ} {t₀ t t' : Shadow (.pairs slots) Γ}
/-- The calls whose witnesses read the trace and the pools alone. -/
inductive Light : Op slots Γ → Prop
  | pub z : Light (.pub z) | get h : Light (.get h) | look b : Light (.look b) | test e : Light (.test e) | check p : Light (.check p)
  | seat pid S : Light (.mark (.seat pid S)) | home d pid S : Light (.mark (.home d pid S)) | side d b : Light (.mark (.side d b))
  | bit d k b : Light (.mark (.bit d k b)) | took i pid δ : Light (.mark (.took i pid δ)) | frees pid j c : Light (.mark (.frees pid j c))
theorem Light.witness {x} (l : Light x) (w : Witness a s rest g v ℓ σ t x) (i : ℓ ⊆ ℓ')
    (e : ∀ j, (σ'.keepers j).seen = (σ.keepers j).seen ∧ (σ'.keepers j).pools = (σ.keepers j).pools) : Witness a s rest g v ℓ' σ' t' x := by
  cases l with
  | seat pid S => exact Pooled.mono w i
  | home d pid S => exact let ⟨d₁, r, l, h₁, h₂, h⟩ := w; ⟨d₁, r, l, h₁, h₂, h.imp (fun h => ⟨h.1, h.2.mono i⟩) fun ⟨c, h⟩ => ⟨c, h.mono i⟩⟩
  | side d b => exact let ⟨d₁, r, l, c, h, e⟩ := w; ⟨d₁, r, l, c, h.mono i, e⟩
  | bit d k b => exact let ⟨d₁, r, l, c, y, h, e⟩ := w; ⟨d₁, r, l, c, y, h.mono i, e⟩
  | took j pid δ => exact ⟨(e j).1 ▸ w.1, (e j).2 ▸ w.2⟩
  | _ => trivial
variable (a s rest g v ℓ₀ σ t₀) in
/-- The trace has grown by light calls with their witnesses, and the shadow by answers. -/
structure Track (ℓ : Trace slots Γ) (t : Shadow (.pairs slots) Γ) : Prop where
  (sub : ℓ₀ ⊆ ℓ) (clean : Clean ℓ g v) (table : Tabled g ℓ t) (sent : t.sent = t₀.sent) (opens : t.opens = t₀.opens) (ready : t.ready = t₀.ready)
  (tosses : t.tosses = t₀.tosses) (new : ∀ x ∈ ℓ, x ∈ ℓ₀ ∨ Light x ∧ Witness a s rest g v ℓ σ t₀ x)
abbrev Steady (a : Rho × Mat) (s : Pair) (g : Table slots Γ) (v : Vals slots Γ) : Below slots Γ α → Trace slots Γ → (α → Trace slots Γ → Prop) → Prop :=
  Tri (answers a.2 s g v) (Lawful · g) (Clean · g v)
namespace Track
theorem start (c : Clean ℓ g v) (h : Tabled g ℓ t) : Track a s rest g v ℓ σ t ℓ t := ⟨List.Subset.refl _, c, h, rfl, rfl, rfl, rfl, fun _ => .inl⟩
variable (h : Track a s rest g v ℓ₀ σ t₀ ℓ t)
include h
theorem run {p : Pairs.Code slots Γ α} {P} (n : NoDraw p) (o : Only Askable p) (k : ∀ t' ℓ', Track a s rest g v ℓ₀ σ t₀ ℓ' t' → ℓ ⊆ ℓ' →
    (∀ z ∈ asked g p, .pub z ∈ ℓ') → P (eval g p, t') ℓ') : Steady a s g v (Sym.run p t) ℓ P :=
  safe_run n h.clean (o.asked g) fun c => k _ _ ⟨List.Subset.trans h.sub (List.subset_append_right _ _), c,
    h.table.grow (l := asked g p) (fun _ => rfl) fun z => by simp, h.sent, h.opens, h.ready, h.tosses, fun x m => by
      rcases List.mem_append.1 m with m | m
      · obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact .inr ⟨.pub z, trivial⟩
      · exact (h.new x m).imp_right fun w => ⟨w.1, w.1.witness w.2 (List.subset_append_right _ _) fun _ => ⟨rfl, rfl⟩⟩⟩
    (List.subset_append_right _ _) fun z m => List.mem_append_left _ (List.mem_map_of_mem m)
theorem cons {x} (l : Light x) (w : Witness a s rest g v ℓ σ t₀ x) (n : ∀ z, x ≠ .pub z) (c : Clean (x :: ℓ) g v) : Track a s rest g v ℓ₀ σ t₀ (x :: ℓ) t :=
  ⟨List.Subset.trans h.sub (List.subset_cons_self _ _), c, fun z => (h.table z).trans (by simp only [List.mem_cons, (n _).symm, false_or]),
    h.sent, h.opens, h.ready, h.tosses, fun y m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact .inr ⟨l, l.witness w (List.subset_cons_self _ _) fun _ => ⟨rfl, rfl⟩⟩
      · exact (h.new y m).imp_right fun w => ⟨w.1, w.1.witness w.2 (List.subset_cons_self _ _) fun _ => ⟨rfl, rfl⟩⟩⟩
theorem op {x P} (l : Light x) (w : Witness a s rest g v ℓ σ t₀ x) (d : Lawful ℓ g x)
    (k : Track a s rest g v ℓ₀ σ t₀ (x :: ℓ) t → P (answers a.2 s g v x, t) (x :: ℓ)) (n : ∀ z, x ≠ .pub z := by nofun) : Steady a s g v (Sym.op x t) ℓ P :=
  tri_op.2 ⟨d, fun c => k (h.cons l w n c)⟩
variable (I : Inv a s rest g v ℓ₀ σ t₀)
include I
theorem seat {pid S} (w : Pooled g ℓ pid S) : Lawful ℓ g (.mark (.seat pid S)) := ⟨⟨w.1, fun _ m =>
  Pooled.unique h.clean ((h.new _ m).elim (fun m => (I.pools.seat _ _ m).mono h.sub) And.right) w⟩, trivial⟩
theorem home {d pid S} (m : Has ℓ (.seat pid S)) (w : Witness a s rest g v ℓ σ t₀ (.mark (.home d pid S))) : Lawful ℓ g (.mark (.home d pid S)) := by
  refine ⟨⟨m, fun pid' S' m' => ?_⟩, trivial⟩
  have w' : Witness a s rest g v ℓ σ t₀ (.mark (.home d pid' S')) :=
    (h.new _ m').elim (fun m => (Light.home ..).witness (t := t₀) (I.lists.home _ _ _ m) h.sub fun _ => ⟨rfl, rfl⟩) And.right
  obtain ⟨_, r, _, rfl, rfl, w⟩ := w; obtain ⟨_, r', _, rfl, rfl, w'⟩ := w'
  rw [home_unique h.clean w w']; exact ⟨rfl, rfl⟩
theorem side {d b} (w : Witness a s rest g v ℓ σ t₀ (.mark (.side d b))) : Lawful ℓ g (.mark (.side d b)) := by
  refine ⟨fun m' => ?_, trivial⟩
  have w' : Witness a s rest g v ℓ σ t₀ (.mark (.side d !b)) :=
    (h.new _ m').elim (fun m => (Light.side ..).witness (t := t₀) (I.chains.side _ _ m) h.sub fun _ => ⟨rfl, rfl⟩) And.right
  obtain ⟨_, r, _, _, w, e⟩ := w; obtain ⟨_, r', _, _, w', e'⟩ := w'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := w.unique h.clean w'
  exact (Bool.not_eq_self b).1 (e'.trans e.symm)
theorem bit {d k b} (w : Witness a s rest g v ℓ σ t₀ (.mark (.bit d k b))) : Lawful ℓ g (.mark (.bit d k b)) := by
  refine ⟨fun m' => ?_, trivial⟩
  have w' : Witness a s rest g v ℓ σ t₀ (.mark (.bit d k !b)) :=
    (h.new _ m').elim (fun m => (Light.bit ..).witness (t := t₀) (I.chains.bit _ _ _ m) h.sub fun _ => ⟨rfl, rfl⟩) And.right
  obtain ⟨_, r, _, _, y, w, p, e⟩ := w; obtain ⟨_, r', _, _, y', w', p', e'⟩ := w'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := w.unique h.clean w'
  cases p.symm.trans p'
  exact (Bool.not_eq_self b).1 (e'.trans e.symm)
theorem seated {i pid P Q} (e : (σ.keepers i).pools pid = some P)
    (k : ∀ ℓ', Track a s rest g v ℓ₀ σ t₀ ℓ' t → ℓ ⊆ ℓ' → Has ℓ' (.seat pid P.S) → Q ((), t) ℓ') : Steady a s g v (Sym.seated i pid P.S P.p t) ℓ Q := by
  obtain ⟨w, z, -⟩ := I.pools.pool i pid P e
  refine tri_codeBind.2 (h.op (.check _) trivial ⟨⟨z, z ▸ seated_inB w.1⟩, trivial⟩ fun h' => ?_)
  have w' := w.mono h'.sub
  exact h'.op (.seat ..) w' (h'.seat I w') fun h'' => k _ h'' (fun _ m => .tail _ (.tail _ m)) (.head _)
/-- A value under the link key of a party of A. -/
theorem via {i pid P x u Q} (e : (σ.keepers i).pools pid = some P) (n : ¬ InB i) (z : P.more.string = some x) (m : Has ℓ (.home u.digest pid P.S))
    (w : Shows ℓ (.under pid P.S P.p 0 u)) (k : ∀ r ℓ', Track a s rest g v ℓ₀ σ t₀ ℓ' t → ℓ ⊆ ℓ' → Q (r, t) ℓ') :
    Steady a s g v (Sym.via pid P.S P.p x u t) ℓ Q := by
  obtain ⟨p, c, -⟩ := I.pools.pool i pid P e
  have b : groupOf P.p ≠ hidden Γ := fun m => n (c ▸ (seated_inB p.1).2 m)
  have b' : groupOf (mateOf P.p) = hidden Γ := by rw [group_mate, ne_iff_succ.1 b, two_succ]
  have q := h.clean.sound.seat_of_home m
  rw [Sym.via, if_neg b]
  refine tri_codeBind.2 (h.op (.look _) trivial ⟨trivial, fun y j => ?_, b'⟩ fun h' => ?_)
  · simp only [Look.reads, List.mem_cons, List.not_mem_nil, or_false] at j
    rcases j with rfl | rfl
    exacts [q, ⟨(seated_inB p.1).2 b', by rw [mate_mate, c]; exact n⟩]
  refine tri_ite.2 ⟨fun d => tri_codeBind.2 ?_, fun d => ?_⟩
  · have j : Witness a s rest g v ℓ σ t₀ (.mark (.took (P.S P.p) pid (x + (Look.string pid P.S (mateOf P.p)).view a.2 s v))) := by
      rw [c]; exact ⟨(I.pools.sound i).seen _ _ e, fun P' e' => by cases e.symm.trans e'; exact ⟨x, z, rfl⟩⟩
    refine h'.op (.took ..) j ⟨fun δ o => ?_, trivial⟩ fun h'' => h''.op (.get _) trivial ⟨trivial, ⟨b, .tail _ (.tail _ m), .inr (.head _)⟩, .inl d⟩
      fun h₃ => k _ _ h₃ fun _ m => .tail _ (.tail _ (.tail _ m))
    have j' : Witness a s rest g v ℓ σ t₀ (.mark (.took (P.S P.p) pid δ)) := (h'.new _ o).elim (I.pools.took _ _ _) And.right
    obtain ⟨y, y₁, y₂⟩ := j'.2 P (c ▸ e)
    cases z.symm.trans y₁; exact y₂
  · have d := not_not.1 d
    refine h'.op (.get _) trivial ⟨trivial, ⟨b, .tail _ m, .inl d⟩, ?_⟩ fun h₃ => k _ _ h₃ fun _ m => .tail _ (.tail _ m)
    exact (d ▸ w.mono (List.subset_cons_self _ _) :)
omit I in
/-- The end of a move of the keeper of i that keeps its pools. -/
theorem good {σ₀ σ₀' i k'} (G : Good a s g v σ₀ (σ, t₀) ℓ₀) (c : Clean ℓ₀ g v) (key : σ.key = some rest) (e : k'.seen = (σ.keepers i).seen ∧ k'.pools = (σ.keepers i).pools)
    (acts : Acts (Deed a s rest g v ℓ { σ with keepers := update σ.keepers i k' } t i) (σ.keepers i) k')
    (read : σ₀' = { σ₀ with keepers := update σ₀.keepers i (k'.map (After.read v)) }) : Good a s g v σ₀' ({ σ with keepers := update σ.keepers i k' }, t) ℓ := by
  refine G.frame key c.sound h.clean (.keeper h.sub acts (fun x m => (h.new x m).imp_right fun w => w.1.witness w.2 (List.Subset.refl _) fun j => ?one)
    h.sent h.opens h.ready h.tosses) ?two h.table rfl rfl
  case one =>
    by_cases m : j = i
    · subst m; simpa only [update_self] using e
    · simp only [update_of_ne m, and_self]
  case two =>
    rw [read, G.read]; simp only [State.read]; congr 1; funext j
    by_cases m : j = i
    · subst m; simp only [update_self]
    · simp only [update_of_ne m]
end Track
/-- What a step of one keeper must give. -/
abbrev Ends (a : Rho × Mat) (s : Pair) (g : Table slots Γ) (v : Vals slots Γ) (σ₀ : Pairs.State slots Γ) (σ : State slots Γ) (i : Γ.Party) (y : α × Pairs.Keeper slots Γ)
    (r : (α × Keeper slots Γ) × Shadow (.pairs slots) Γ) (ℓ : Trace slots Γ) : Prop := (r.1.1, r.1.2.map (After.read v)) = y ∧
  Good a s g v { σ₀ with keepers := update σ₀.keepers i (r.1.2.map (After.read v)) } ({ σ with keepers := update σ.keepers i r.1.2 }, r.2) ℓ
theorem steady_at {σ₀ : Pairs.State slots Γ} {i} {step : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)}
    {step₀ : Pairs.Keeper slots Γ → Pairs.Code slots Γ (α × Pairs.Keeper slots Γ)}
    (h : Steady a s g v (step (σ.keepers i) t) ℓ (Ends a s g v σ₀ σ i (eval g (step₀ (σ₀.keepers i))))) :
    Steady a s g v (σ.at i step t) ℓ fun r ℓ' => r.1.1 = (eval g (σ₀.at i step₀)).1 ∧ Good a s g v (eval g (σ₀.at i step₀)).2 (r.1.2, r.2) ℓ' := by
  refine tri_codeMap.2 (h.mono fun r ℓ' e => ?_)
  simp only [Pairs.State.at, eval_map, ← e.1]
  exact ⟨trivial, e.2⟩
/-- A move that needs the key and runs at one keeper. -/
theorem stays_keyed {σ₀ : Pairs.State slots Γ} (G : Good a s g v σ₀ (σ, t) ℓ) {i} {step : Pair → Keeper slots Γ → Code slots Γ (Option α × Keeper slots Γ)}
    {step₀ : (Fin 2 → Pair) → Pairs.Keeper slots Γ → Pairs.Code slots Γ (Option α × Pairs.Keeper slots Γ)} {code : Pair → Code slots Γ (Option α × Keeper slots Γ)}
    (e : ∀ rest, step rest (σ.keepers i) = code rest)
    (h : ∀ rest, σ.key = some rest → Steady a s g v (code rest t) ℓ (Ends a s g v σ₀ σ i (eval g (step₀ (piecesOf Γ s rest) (σ₀.keepers i))))) :
    Safe a.2 s g v ((fun y => (y.1.1, y.1.2, y.2)) <$> (σ.key.elim (pure (none, σ)) fun rest => σ.at i (step rest)) t) ℓ fun r ℓ' =>
      r.1 = (eval g (σ₀.key.elim (pure (none, σ₀)) fun s => σ₀.at i (step₀ s))).1 ∧
        Good a s g v (eval g (σ₀.key.elim (pure (none, σ₀)) fun s => σ₀.at i (step₀ s))).2 r.2 ℓ' := by
  have k : σ₀.key = σ.key.map (piecesOf Γ s) := by rw [G.read]; rfl
  refine safe_iff.2 (tri_map.2 ?_)
  rcases key : σ.key with _ | rest <;> rw [k, key]
  · exact ⟨rfl, G⟩
  · exact steady_at (e rest ▸ h rest key)
/-- A step that closes the list. -/
theorem Track.shut (h : Track a s rest g v ℓ₀ σ t₀ ℓ t) {σ₀ i d y} (G : Good a s g v σ₀ (σ, t₀) ℓ₀) (c : Clean ℓ₀ g v) (key : σ.key = some rest)
    (e : y = ((none : Option α), (σ₀.keepers i).setList d none)) : Ends a s g v σ₀ σ i y ((none, (σ.keepers i).setList d none), t) ℓ :=
  ⟨by rw [e, G.read, map_shut]; rfl, h.good G c key ⟨by simp only [setList], by simp only [setList]⟩ (.one (m := .shut d) trivial trivial) rfl⟩
section
variable {A : Mat} {s' : Fin 2 → Pair} {k : Pairs.Keeper slots Γ} {d₁ : Hash} {n : ℕ} {value : Key}
theorem eval_call_none (h : ∀ l P y, k.lists d₁ = some l → k.pools l.pid = some P → l.more.chain.bind (·.kept n) = some y → ¬ (y.sent ∧ value = y.shown ∧ y.flag)) :
    eval g (Pairs.call A s' k d₁ n value) = (none, k.setList d₁ none) := by
  simp only [Pairs.call, eval_orElse, eval_optionBind, eval_need, eval_test]
  rcases e : k.lists d₁ with _ | l
  · rfl
  rcases e' : k.pools l.pid with _ | P <;> simp only [Option.bind_some, e']
  · rfl
  rcases e'' : l.more.chain.bind (·.kept n) with _ | y
  · rfl
  · simp only [Option.bind_some, if_neg (h l P y e e' e'')]; rfl
theorem eval_call_some {l P y} (e : k.lists d₁ = some l) (e' : k.pools l.pid = some P) (e'' : l.more.chain.bind (·.kept n) = some y)
    (h : y.sent ∧ value = y.shown ∧ y.flag) : eval g (Pairs.call A s' k d₁ n value) =
      (some (if slots then none else some (partOf P.p (eval g (tested P.S A s' (groupOf P.p) y.x y.pick.c)).2)),
        (k.setList d₁ none).release (l.places.drop (n + 1))) := by
  simp only [Pairs.call, eval_orElse, eval_optionBind, eval_need, eval_test, e, e', e'', Option.bind_some, if_pos h, eval_up, eval_optionPure, Option.elim_some]
end
end Ogive.Pairs.Sym
