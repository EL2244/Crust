import KeyMoves.Bytes.Proof.RunKit
import KeyMoves.Bytes.Proof.PlanKeeps

/-! # Bytes and symbols: the end of a round of a resharing -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool} {k : ℕ → T.V} {u v : Store F} {s s' : State (On T)} {tr : List (State (On T))}
  {p n : ℕ} {r r' : KeyMoves.Run (On T)} {b : Book F} {S : Term T → Prop} {y : Act (On T)}
open Case hiding str bits value run Key Word Run

theorem lives_fine (h : X.Lives b s s' p n r r') (base : X.Base C k u s s' tr) : r'.Fine X.G.D p n := base.trace.fine (.head h.run')
theorem rows_next (h : X.Run b p r r') (f : X.Fine b) (h2 : 2 ≤ r.step) {old new} (e : r.Rows old new)
    {step th th' seals seals' mask share row coin rows opening offset mask' share' row' coin' rows' opening' offset'} (hs : 2 ≤ step) (ht : X.Name b th th')
    (hl : X.Stays b (·.seals X.G seals) seals')
    (v : mask' = mask ∧ share' = share ∧ row' = row ∧ coin' = coin ∧ rows' = rows ∧ opening' = opening ∧ offset' = offset) :
    X.Run b p { r with step, th, seals, mask, share, row, coin, rows, opening, offset }
      { r' with step, th := th', seals := seals', mask := mask', share := share', row := row', coin := coin', rows := rows', opening := opening', offset := offset' } := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := v
  exact h.next f h2 hs (fun _ _ _ c => (e.not_setup c).elim) ht hl
theorem post_tags (hy : tagsOnly y = true) (base : X.Base C k u s s' tr) (nx : X.Next S u v) {o o' ro ro'} (vals : o = o') (run : Option.Rel (X.Run v.book p) ro ro')
    {ts : List (Key (On T) × Word (On T))} (ht : ∀ z ∈ ts, v.book.Has (.mac z.1 (X.G.H z.2))) : X.Post C i u s' tr y (fun _ _ => False) v
      (o, ts.map fun z => X.str (.mac z.1 (X.G.H z.2)), s.putRun p n ro) (o', (s'.putRun p n ro').tag X.G.D ts) :=
  Post.tags hy base nx.wf nx.fine nx.le vals (((base.rel.up nx.fine nx.le).putRun run).logs _) rfl (t := ts.map fun z => (z.1, X.G.H z.2)) rfl
    (List.forall_mem_map.2 ht) (l := []) (List.append_nil _).symm nofun nx.signed (by simp [Case.signs])
theorem post_run (hy : tagsOnly y = true) (base : X.Base C k u s s' tr) (nx : X.Next S u v) {o o' ro ro'} (vals : o = o') (run : Option.Rel (X.Run v.book p) ro ro') :
    X.Post C i u s' tr y (fun _ _ => False) v (o, [], s.putRun p n ro) (o', s'.putRun p n ro') :=
  Post.tags hy base nx.wf nx.fine nx.le vals ((base.rel.up nx.fine nx.le).putRun run) rfl (t := []) (List.append_nil _).symm nofun (l := [])
    (List.append_nil _).symm nofun nx.signed rfl
theorem tags_gives' [Easy S] {j x x'} (h : X.Run u.book p r r') (h2 : 2 ≤ r.step) (e : X.Entries u.book id r'.th x x') :
    X.Gives S u (tags r j x) ((r'.tags j x').map fun y => X.str (.mac y.1 (X.G.H y.2))) fun b => ∀ y ∈ r'.tags j x', b.Has (.mac y.1 (X.G.H y.2)) := by
  refine .intro fun _ f => ?_
  have F := h.fields f
  refine Gives.mapM₂ (P := fun y y' => X.Word u.book y.2 y'.2 ∧ X.Under u.book y.1 y'.2 y'.1 ∧ (Term.hash y'.2).plain = true)
    (List.rel_filterMap (fun y y' ⟨e₁, e₂⟩ => ?_) e) (fun _ => .has _) fun u' n y y' _ c => (mac_gives (c.1.up n.le) (c.2.1.up n.le) c.2.2).mono fun _ _ q => q.1
  rw [e₁, F.me]
  have o := F.out y.1; have g := F.got y.1
  revert o g
  generalize r.out y.1 = a, r'.out y.1 = a', r.got y.1 = c, r'.got y.1 = c'
  rintro (o | _) (g | _)
  · exact .some ⟨tag_word h h2 f (own_parts o).1 e₂, under_tag (came_parts g).2.2, rfl⟩
  all_goals exact .none
theorem entries_eq {end_ th} {x x' : List (Role × Entry (On T))} (e : x' = x) (a : ∀ y ∈ x, y.2 = .empty ∨ ∃ v, y.2 = .vec v) : X.Entries b end_ th x x' := by
  subst e; exact entries_plain a
/-- A round that ends with tags. -/
theorem done_tags (hy : tagsOnly y = true) (base : X.Base C k u s s' tr) (nx : X.Next (X.Calm s' tr) u v) {j x x' o o' ro ro'} (h : X.Run v.book p r r')
    (h2 : 2 ≤ r.step) (e : X.Entries v.book id r'.th x x') (vals : o = o') (run : Option.Rel (X.Run v.book p) ro ro') :
    X.Done (X.Calm s' tr) (fun _ _ => False) v (tags r j x >>= fun t => pure (o, t, s.putRun p n ro)) (some (o', (s'.putRun p n ro').tag X.G.D (r'.tags j x')))
      (X.Post C i u s' tr y fun _ _ => False) :=
  Done.given (tags_gives' h h2 e) fun _ n t => .of (.pure (post_tags hy base (nx.trans n) vals (rel_mono run fun _ _ a => a.up n.le) t))
theorem done_eq {α β : Type} {S₀ : Term T → Prop} {S : β → Term T → Prop} {c : Code F α} {o o' : Option β} {R} (e : o = o') (h : X.Done S₀ S u c o' R) :
    X.Done S₀ S u c o R := e ▸ h
theorem ite_bind {α β : Type} {A : Prop} {_ : Decidable A} {o : Option α} {g : α → Option β} :
    (if A then o.bind g else none) = o.bind fun x => if A then g x else none := by cases o <;> simp
theorem ite_guard {β : Type} {A P : Prop} {_ : Decidable A} {_ : Decidable P} (B H : Prop) {_ : Decidable B} (e : P ↔ B ∧ H) {g : Unit → Option β} :
    (if A then (if P then some () else none).bind g else none) = (if B then some () else none).bind fun _ => (if A ∧ H then some () else none).bind g := by
  by_cases A <;> by_cases B <;> by_cases H <;> simp [*]
theorem tied_on (base : X.Base C k u s s' tr) {g g' : KeyMoves.Run (On T) → List (Need T)} {m : ℕ} (h : ∀ r r', X.Run u.book p r r' → X.Fields u.book r r' →
    r'.Fine X.G.D p n → List.Forall₂ (X.Tied u.book) (g r) (g' r'.veil) ∧ (g' r'.veil).length ≤ m) :
    List.Forall₂ (X.Tied u.book) (((s.place p).runs n).elim [] g) (((s'.veil.place p).runs n).elim [] g') ∧ (((s'.veil.place p).runs n).elim [] g').length ≤ m := by
  have a := (base.rel.place p).runs n
  rw [veil_runs]
  rcases e' : (s'.place p).runs n with _ | r' <;> rcases e : (s.place p).runs n with _ | r <;> rw [e, e'] at a <;> cases a
  · exact ⟨.nil, Nat.zero_le _⟩
  · rename_i a; exact h r r' a (a.fields base.fine) (base.trace.fine (.head e'))
theorem heed_length {j x} : (heed r j x).length ≤ x.length := List.length_filterMap_le ..
theorem early_sets (fl : X.Fields b r r') (fine : r'.Fine X.G.D p n) (h : r.step < 2) : r.sets = (∅, ∅) := by
  rw [← fl.sets, KeyMoves.Run.sets, fine.early (fl.step ▸ h)]; rfl
theorem heed_any {j x x'} (h : X.Run u.book p r r') (fine : r'.Fine X.G.D p n) (f : X.Fine u.book) (e : X.Entries u.book (fun _ => r.me) r'.th x x')
    (z : r.sets = (∅, ∅) → x = []) : List.Forall₂ (X.Tied u.book) (heed r j x) (heed r' j x') := by
  by_cases h2 : 2 ≤ r.step
  · exact heed_tied h fine h2 f e
  · obtain rfl := z (early_sets (h.fields f) fine (by omega))
    cases e; exact .nil
theorem others_nil (h : r.sets = (∅, ∅)) : r.others = [] ∧ roles ∅ r.sets.2 = [] := by rw [KeyMoves.Run.others, h]; exact ⟨rfl, rfl⟩
@[simp] theorem veil_others : r.veil.others = r.others := rfl
@[simp] theorem veil_sets : r.veil.sets = r.sets := rfl
theorem all_empty {A : Type} {l : List A} {g : A → Role} : ∀ y ∈ l.map fun a => (g a, (.empty : Entry (On T))), y.2 = .empty ∨ ∃ v, y.2 = .vec v :=
  List.forall_mem_map.2 fun _ _ => .inl rfl
theorem all_vec {A : Type} {l : List A} {g : A → Role} {w : A → T.V} : ∀ y ∈ l.map fun a => (g a, (.vec (w a) : Entry (On T))), y.2 = .empty ∨ ∃ v, y.2 = .vec v :=
  List.forall_mem_map.2 fun _ _ => .inr ⟨_, rfl⟩
theorem rel_isNone {α β : Type} {R : α → β → Prop} {a c} (h : Option.Rel R a c) : a.isNone = true ↔ c.isNone = true := by cases h <;> simp
theorem rel_row (h : X.Rel b s s') {x x' z z'} (e : X.Name b x.1 x'.1 ∧ X.Stored b x.2 x'.2) :
    X.Rel b { s.put p { s.place p with rows := (s.place p).rows ++ [x] } with past.stored := z }
      { s'.put p { s'.place p with rows := (s'.place p).rows ++ [x'] } with past.stored := z' } :=
  { h.put (x := { s.place p with rows := (s.place p).rows ++ [x] }) (x' := { s'.place p with rows := (s'.place p).rows ++ [x'] })
    { h.place p with rows := List.rel_append (h.place p).rows (.cons e .nil) } with }

end KeyMoves.Bytes
