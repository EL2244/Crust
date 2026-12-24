import Common.Threshold.Coordinated
import Common.Threshold.Proof.Simulate
import Common.Tools.Prog
/-! # The coordinator's last step adds no forgery -/
noncomputable section
namespace Common.Threshold.Coordinated
open Classical Function
variable {τ : Types} {O X α : Type} {RO : O → Type} {S : Scheme τ O RO} {F : S.Forming X} {M : Model S} {w : Log F.scheme}

theorem mem_strip {e : Event S} : e ∈ w.strip.events ↔ (∃ i, e = .corrupt i ∧ .corrupt i ∈ w.events) ∨
    ∃ i n x y o l, e = .step i n y o l ∧ sortInput x = .inl y ∧ .step i n x o l ∈ w.events := by
  simp only [Log.strip, List.mem_filterMap]
  constructor
  · rintro ⟨_ | i, m, u⟩
    · rename_i i n x o l
      rcases h : sortInput x with y | y <;> simp only [h, Sum.getLeft?, Option.map, Option.some.injEq, reduceCtorEq] at u
      exact .inr ⟨i, n, x, y, o, l, u.symm, h, m⟩
    · exact .inl ⟨i, (Option.some.inj u).symm, m⟩
  · rintro (⟨i, rfl, m⟩ | ⟨i, n, x, y, o, l, rfl, h, m⟩)
    exacts [⟨_, m, rfl⟩, ⟨_, m, by simp only [h]; rfl⟩]
theorem sort_command {In : Type} {x : Command τ ⊕ In ⊕ X} {t} : sortInput x = .inl (.inl t) ↔ x = .inl t := by
  rcases x with _ | _ | _ <;> simp [sortInput]
theorem corrupt_iff {i} : w.strip.Corrupt i ↔ w.Corrupt i :=
  mem_strip.trans ⟨fun h => h.elim (fun ⟨_, e, m⟩ => by cases e; exact m) (fun ⟨_, _, _, _, _, _, e, _⟩ => nomatch e), fun m => .inl ⟨i, rfl, m⟩⟩
theorem started_iff {i n t} : w.strip.Started i n t ↔ w.Started i n t :=
  ⟨fun ⟨o, l, m⟩ => (mem_strip.1 m).elim (fun ⟨_, e, _⟩ => nomatch e) fun ⟨_, _, _, _, _, _, e, h, m⟩ => by
    cases e; exact ⟨_, _, sort_command.1 h ▸ m⟩, fun ⟨o, l, m⟩ => ⟨o, l, mem_strip.2 (.inr ⟨_, _, _, _, _, _, rfl, rfl, m⟩)⟩⟩
/-- The last steps note signatures and aborts alone. -/
def Final : Note τ → Prop | .signature _ | .abort => True | _ => False
def Tidy (w : Log F.scheme) : Prop := ∀ i n x y o l, .step i n x o l ∈ w.events → sortInput x = .inr y → ∀ z ∈ l, Final z
theorem noted_iff (h : Tidy w) {i n z} (u : ¬ Final z) : w.strip.Noted i n z ↔ w.Noted i n z := by
  refine ⟨fun ⟨x, o, l, m, v⟩ => (mem_strip.1 m).elim (fun ⟨_, e, _⟩ => nomatch e) fun ⟨_, _, _, _, _, _, e, _, m⟩ => by
    cases e; exact ⟨_, _, _, m, v⟩, fun ⟨x, o, l, m, v⟩ => ?_⟩
  rcases e : sortInput x with y | y
  exacts [⟨y, o, l, mem_strip.2 (.inr ⟨_, _, _, _, _, _, rfl, e, m⟩), v⟩, (u (h _ _ _ _ _ _ m e z v)).elim]

section Goals
variable (h : Tidy w)
include h
theorem honest_eq : (M.coordinated F).Honest w = M.Honest w.strip := by
  funext k c; simp only [Model.Honest, Log.Party, corrupt_iff, noted_iff h (z := .erased k) id]; rfl
theorem enough_eq : (M.coordinated F).Enough w = M.Enough w.strip := by funext k P; simp only [Model.Enough, honest_eq h]
theorem fit_eq : (M.coordinated F).Fit w = M.Fit w.strip := by funext k; simp only [Model.Fit, honest_eq h]; rfl
theorem born_eq : w.Born = w.strip.Born := by
  funext k; simp only [Log.Born, Log.Party, started_iff, noted_iff h (z := .key k.key) id]; rfl
theorem agreed_eq : (M.coordinated F).Agreed w = M.Agreed w.strip := by
  funext b k c; simp only [Model.Agreed, Log.Party, started_iff, enough_eq h]; rfl
theorem reach_iff {b k k'} : (M.coordinated F).Reach w b k k' ↔ M.Reach w.strip b k k' := by
  constructor <;> intro u <;> induction u with
  | first => exact .first
  | next _ a ih => first | exact .next ih (agreed_eq h ▸ a) | exact .next ih ((agreed_eq h).symm ▸ a)
theorem line_iff {b k k'} : (M.coordinated F).Line w b k k' ↔ M.Line w.strip b k k' := by
  constructor <;> intro u <;> induction u with
  | first => exact .first
  | next _ a m p ih =>
    obtain ⟨i, e, n, x, s, t⟩ := p
    first
    | exact .next ih (agreed_eq h ▸ a) m ⟨i, e, n, x, started_iff.2 s, (noted_iff h (z := .key _) id).2 t⟩
    | exact .next ih ((agreed_eq h).symm ▸ a) m ⟨i, e, n, x, started_iff.1 s, (noted_iff h (z := .key _) id).1 t⟩
theorem protects_iff {b k} : (M.coordinated F).Protects w b k ↔ M.Protects w.strip b k := by
  simp only [Model.Protects, born_eq h, reach_iff h, fit_eq h]
omit h in
theorem approved_eq : w.Approved = w.strip.Approved := by funext c r; simp only [Log.Approved, Log.Party, started_iff]; rfl
theorem echoed_eq : w.Echoed = w.strip.Echoed := by
  funext c r; simp only [Log.Echoed, Log.Party, fun i n x => noted_iff h (i := i) (n := n) (z := .token x) id]; rfl
theorem answered_eq : w.Answered = w.strip.Answered := by
  funext c r; simp only [Log.Answered, Log.Released, Log.Party, started_iff, fun i n x => noted_iff h (i := i) (n := n) (z := .release x) id]; rfl
theorem new_iff {did b level f} : (M.coordinated F).New w did b level f ↔ M.New w.strip did b level f := by
  simp only [Model.New, line_iff h, Model.Trivial, honest_eq h, enough_eq h, echoed_eq h, answered_eq h]
end Goals

/-- The state of the translation and of the game on the scheme. -/
def split (c : Config F.scheme) : (Log F.scheme × (τ.Id → Requests τ)) × Config S :=
  ((c.log, fun i => (c.state i).2), ⟨c.log.strip, fun i => (c.state i).1, c.shared⟩)
theorem serve_oracles {β σ Ask : Type} {Ans : Ask → Type} (p : Prog O RO β) (k : (x : O ⊕ Ask) → σ → Prog O RO (Two RO Ans x × σ))
    (hk : ∀ x z, k (.inl x) z = (·, z) <$> call x) (z : σ) : (onOracles p).serve k z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x f ih => show (k (.inl x) z).bind _ = _; rw [hk]; exact congrArg (Prog.ask x) (funext ih)
theorem serve_moves {β : Type} (p : Prog O RO β) (c : Config S) :
    (p.via fun z => call (R := Move.Reply) (Move.oracle z)).serve M.answer c = (·, c) <$> p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem strip_add_left {i n x y o l} (e : sortInput x = .inl y) : (w.add (.step i n x o l)).strip = w.strip.add (.step i n y o l) := by
  simp only [Log.strip, Log.add, List.filterMap_cons, e]; rfl
theorem strip_add_right {i n x y o l} (e : sortInput x = .inr y) : (w.add (.step i n x o l)).strip = w.strip := by
  simp only [Log.strip, Log.add, List.filterMap_cons, e]; rfl
theorem link_eq (c : Config F.scheme) (i) : F.scheme.link c.log.Corrupt i = S.link c.log.strip.Corrupt i := by
  rw [show c.log.strip.Corrupt = c.log.Corrupt from funext fun _ => propext corrupt_iff]
  funext x z; cases x <;> rfl

theorem answer_split (x : Move F.scheme) (c : Config F.scheme) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (F.answer x (split c).1).serve M.answer (split c).2 =
      (fun r => (r.1, split r.2)) <$> (M.coordinated F).answer x c := by
  have bad : c.log.strip.Corrupt = c.log.Corrupt := funext fun _ => propext corrupt_iff
  cases x with
  | oracle z => rfl
  | ideal who z =>
    simp only [Scheme.Forming.answer, serve_map, serve_call, Model.answer, split, bad]
    split_ifs
    · simp only [Functor.map_map]
    · rfl
  | corrupt i =>
    simp only [Scheme.Forming.answer, serve_map, serve_call, Model.answer, split, bad, Model.coordinated]
    by_cases u : M.corruptible c.log.strip i ∧ ¬ c.log.Corrupt i
    · simp only [eq_true u, ↓reduceIte]; rfl
    · simp only [eq_false u, ↓reduceIte]; rfl
  | step i n x =>
    rcases e : sortInput x with y | y
    · have left : x.isLeft = y.isLeft := by rcases x with _ | _ | _ <;> cases e <;> rfl
      simp only [Scheme.Forming.answer, e, serve_map, serve_call, Model.answer, split, bad, Model.coordinated, started_iff, left,
        Sum.getLeft?, Option.mem_def, Option.some.injEq, forall_eq']
      split_ifs
      swap; · rfl
      simp only [map_bind, serve_map, bind_map_left, link_eq, bad]
      refine congrArg _ (funext fun k => congrArg _ (funext fun ⟨⟨r, s⟩, z⟩ => ?_))
      simp only [map_pure, Option.elim, strip_add_left e]
      congr 3
      · congr 1; funext j; by_cases u : j = i <;> simp [u]
      · congr 1; funext j; by_cases u : j = i <;> simp [u]
    · have left : x.isLeft = false := by rcases x with _ | _ | _ <;> cases e <;> rfl
      simp only [Scheme.Forming.answer, e, Model.answer, split, Model.coordinated, left, Sum.getLeft?, Option.mem_def, reduceCtorEq,
        false_imp_iff, implies_true, and_true, Bool.false_eq_true, ite_not]
      by_cases u : c.log.Corrupt i
      · simp only [eq_true u, ↓reduceIte]; rfl
      simp only [eq_false u, ↓reduceIte, serve_seq, serve_sample, bind_map_left, serve_moves, map_bind, serve_map,
        serve_oracles _ (F.scheme.link c.log.Corrupt i) fun _ _ => rfl, serve_pure, map_pure, strip_add_right e, update_eq_self]
theorem notes_final_one (pub r x) : Leaves Final (F.finish pub r x) := by
  refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun σ _ => ?_
  rcases σ with _ | σ
  · trivial
  · refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun v _ => ?_
    show Final _; split_ifs <;> trivial
theorem notes_final (l n x) : Leaves (fun v => ∀ z ∈ v, Final z) (F.notes l n x) := by
  unfold Scheme.Forming.notes
  rcases l.2.lookup n with _ | r
  · exact nofun
  exact Leaves.map _ ((notes_final_one _ _ _).mono fun _ f _ m => List.mem_singleton.1 m ▸ f)
theorem answer_tidy (x : Move F.scheme) (c : Config F.scheme) (h : Tidy c.log) : Leaves (fun r => Tidy r.2.log) ((M.coordinated F).answer x c) := by
  have any {β : Type} (p : Prog O RO β) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
  cases x with
  | oracle z => exact fun _ => h
  | ideal who z => rw [Model.answer]; split_ifs; exacts [Leaves.map _ ((any _).mono fun _ _ => h), h]
  | corrupt i =>
    rw [Model.answer]; split_ifs
    exacts [fun _ _ _ _ _ _ m => h _ _ _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun), h]
  | step i n x =>
    rw [Model.answer]; split_ifs
    swap; · exact h
    intro k
    show Leaves _ (((F.scheme.step i n x k (c.state i)).serve (F.scheme.link c.log.Corrupt i) c.shared).bind _)
    rcases e : sortInput x with y | y
    · refine Leaves.bind (any _) fun r _ i' n' x' y' o l m u => (List.mem_cons.1 m).elim (fun v => ?_) fun m => h _ _ _ _ _ _ m u
      cases v; cases e.symm.trans u
    · simp only [e, serve_map, serve_oracles _ (F.scheme.link c.log.Corrupt i) fun _ _ => rfl]
      refine Leaves.bind (P := fun r => ∀ z ∈ r.1.1.2, Final z) (Leaves.map _ (Leaves.map _ (notes_final (c.state i).2 n y))) fun r v i' n' x' y' o l m u => (List.mem_cons.1 m).elim (fun v' => ?_) fun m => h _ _ _ _ _ _ m u
      cases v'; exact v

theorem serve_split (p : Prog (Move F.scheme) Move.Reply α) (c : Config F.scheme) :
    (Prod.fst <$> p.serve F.answer (split c).1).serve M.answer (split c).2 =
      (fun r => (r.1, (split r.2).2)) <$> p.serve (M.coordinated F).answer c := by
  induction p generalizing c with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b c)
  | ask x f ih =>
    show (Prod.fst <$> (F.answer x _ >>= _)).serve _ _ = _ <$> ((M.coordinated F).answer x c >>= _)
    have := congrArg (· >>= fun r => (Prod.fst <$> (f r.1).serve F.answer r.2.1).serve M.answer r.2.2) (answer_split (M := M) x c)
    simp only [bind_map_left, ih] at this
    rw [map_bind, map_bind, serve_seq, this]
theorem addsNothing : CoordinatorAddsNothing := fun τ O X RO S F M E C level A => by
  refine Prog.Le.pr E ?_
  unfold Model.game Model.play
  simp only [bind_assoc, bind_map_left]
  refine Prog.Le.bind_leaves (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun ⟨pub, st, sh⟩ _ => ?_
  let c : Config F.scheme := ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, pub, []), sh⟩
  have e : split c = ((⟨pub, C.toList.map .corrupt⟩, fun _ => (pub, [])), ⟨⟨pub, C.toList.map .corrupt⟩, st, sh⟩) := by
    simp only [split, c, Log.strip, List.filterMap_map, comp_def, List.filterMap_eq_map']
  have := serve_split (M := M) (A (pub, fun i => if i ∈ C then some (st i, pub, []) else none)) c
  rw [e] at this
  have i : (fun i => (if i ∈ C then some (st i) else none).map (·, pub, ([] : List (ℕ × Request τ)))) =
      fun i => if i ∈ C then some (st i, pub, []) else none := funext fun i => by split_ifs <;> rfl
  simp only [Scheme.Forming.strip, i, this, bind_map_left]
  refine Prog.Le.bind_leaves (Leaves.serve (B := fun c => Tidy c.log) _ answer_tidy _ c fun _ _ _ _ _ _ m => by simp [c] at m) fun ⟨f, g⟩ h => ?_
  simp only [Model.unapproved, Model.forged, Model.valid, bind_assoc, pure_bind]
  refine Prog.Le.bind_leaves (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun v _ => Prog.Le.ret fun u => ?_
  exact ⟨⟨u.1.1, (protects_iff h).1 u.1.2⟩, approved_eq (w := g.log) ▸ (new_iff h).1 u.2⟩
end Common.Threshold.Coordinated
