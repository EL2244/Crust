import RimeCapped.Levers.Earned.Proof.Tally
/-! # One signer set: the layer over the base gives the answers of the party, until a count passes its bound -/
noncomputable section
namespace RimeCapped.Levers.Earned
open Classical Finset Function Common Levers.Row RimeCapped.Counts RimeEarned
variable {ρ : Row} {U : Type} {pr : Price} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair}

namespace Fixed
def firstOf : Session ρ → Option ℕ
  | .opened s => some s.first | .refined s => some s.first | .revealed s => some s.first | .flagged f _ => some f | _ => none
def flagsOf : Session ρ → Fin ρ.K → Bool | .flagged _ ready => fun j => (ready j).isSome | _ => fun _ => false
def first (l : List (Session ρ)) (h : ℕ) : Option ℕ := firstOf (l.getD h .gone)
def flags (l : List (Session ρ)) (h : ℕ) : Fin ρ.K → Bool := flagsOf (l.getD h .gone)
def Inv (pr : Price) (s : State ρ) (p : Purse ρ.K U) : Prop :=
  Tally pr (fun _ => ()) (s.sessions.map fun _ => ()) (first s.sessions) (fun _ => s.books) p
theorem slots_eq (u : Session ρ) : u.slots = (firstOf u).elim ∅ fun f => Ico f (f + ρ.ns) := by cases u <;> rfl
theorem read_set {β : Type} (F : Session ρ → β) {l : List (Session ρ)} {h : ℕ} (hl : h < l.length) (v : Session ρ) :
    (fun k => F ((l.set h v).getD k .gone)) = update (fun k => F (l.getD k .gone)) h (F v) := funext fun k => by
  by_cases e : k = h
  · subst e; simp [hl]
  · simp [update_of_ne e, List.getElem?_set_ne (Ne.symm e)]
theorem read_append {β : Type} (F : Session ρ → β) (l : List (Session ρ)) {v : Session ρ} (e : F v = F .gone) :
    (fun k => F ((l ++ [v]).getD k .gone)) = fun k => F (l.getD k .gone) := funext fun k => by
  rcases lt_trichotomy k l.length with c | rfl | c
  · simp [List.getElem?_append_left c]
  · simp [e]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ c.le]
theorem unit_update {β : Type} {_ : DecidableEq Unit} (b b' : β) : update (fun _ : Unit => b) () b' = fun _ => b' := funext fun _ => update_self ..
variable {s : State ρ} {p : Purse ρ.K U} {h : ℕ} {u : U}
theorem Inv.lt (t : Inv pr s p) (o : p.Owns h u) : h < s.sessions.length := by
  have := t.party o
  by_contra c
  rw [List.getElem?_eq_none (by simpa using c)] at this
  exact nomatch this
/-- The state after a step on h. -/
theorem Inv.set {s' : State ρ} {p' : Purse ρ.K U} {v : Session ρ} (hl : h < s.sessions.length) (e : s'.sessions = s.sessions.set h v)
    (t : Tally pr (fun _ => ()) (s.sessions.map fun _ => ()) (update (first s.sessions) h (firstOf v)) (fun _ => s'.books) p') : Inv pr s' p' := by
  unfold Inv
  rw [e, show first (s.sessions.set h v) = _ from read_set firstOf hl v, show (s.sessions.set h v).map (fun _ => ()) = s.sessions.map fun _ => () by simp]
  exact t
/-- What a step of the base leaves. -/
def Good (pr : Price) (D : Draws ρ) (s : State ρ) (p : Purse ρ.K U) (u : U) (m : Move ρ) (r : m.Reply D × State ρ) : Prop :=
  Inv pr r.2 (after pr D p u m r.1) ∧ flags r.2.sessions = marks D (flags s.sessions) m r.1 ∧ Rise (Request.isOpen (.base u m)) ρ.K s.books.att r.2.books.att
def erased (s : State ρ) (h : ℕ) : State ρ := { s with sessions := s.sessions.set h .gone, books := s.books.closed (s.sessions.getD h .gone).slots }
theorem take_leaves {β : Type} {P : Option β × State ρ → Prop} {f : Session ρ → Step D (β × State ρ)} (no : P (none, erased s h))
    (yes : Yields (fun r => P (some r.1, r.2)) (f (s.sessions.getD h .gone))) : Leaves P (s.take D h f) :=
  leaves_map (leaves_mono yes fun | none, _ => no | some r, a => a r rfl)
theorem Inv.erased (t : Inv pr s p) (o : p.Owns h u) {z : Bool} : Inv pr (erased s h) p ∧
    flags (erased s h).sessions = update (flags s.sessions) h (fun _ => false) ∧ Rise z ρ.K s.books.att (erased s h).books.att := by
  refine ⟨Inv.set (t.lt o) rfl ?_, read_set flagsOf (t.lt o) _, .inl rfl⟩
  have := Tally.erase t (t.party o)
  rw [unit_update] at this
  rw [Fixed.erased, slots_eq]; exact this
/-- A step that keeps the books and the first slot. -/
theorem Inv.moved (t : Inv pr s p) (o : p.Owns h u) {z : Bool} {s' : State ρ} {v : Session ρ} (e : s'.sessions = s.sessions.set h v) (b : s'.books = s.books)
    (f : firstOf v = first s.sessions h) :
    Inv pr s' p ∧ flags s'.sessions = update (flags s.sessions) h (flagsOf v) ∧ Rise z ρ.K s.books.att s'.books.att :=
  ⟨Inv.set (t.lt o) e (by rw [f, update_eq_self, b]; exact t), e ▸ read_set flagsOf (t.lt o) _, b ▸ .inl rfl⟩
theorem owns_of {β : Type} {no : β} (e : (if p.Owns h u then none else some no) = none) : p.Owns h u := by
  by_contra c; simp [c] at e

theorem good_step (t : Inv pr s p) (m : Move ρ) (e : turned D p u m = none) : Leaves (Good pr D s p u m) (step D i a x m s) := by
  cases m with
  | hash y => exact leaves_map (leaves_all (fun _ => ⟨t, rfl, .inl rfl⟩) _)
  | ask c => exact leaves_map (leaves_all (fun _ => ⟨t, rfl, .inl rfl⟩) _)
  | deal rest => show Good pr D s p u (.deal rest) (ite _ _ _); split_ifs <;> exact ⟨t, rfl, .inl rfl⟩
  | name gid => show Good pr D s p u (.name gid) ((), ite _ _ _); split_ifs <;> exact ⟨t, rfl, .inl rfl⟩
  | commit =>
    show Leaves _ (s.gid.elim _ _)
    cases s.gid with
    | none => exact ⟨t, rfl, .inl rfl⟩
    | some gid =>
      refine leaves_map (leaves_all (fun r => ?_) _)
      cases r with
      | none => exact ⟨by simpa [Inv, after] using t, by simp [marks], .inl rfl⟩
      | some r =>
        refine ⟨?_, read_append flagsOf _ rfl, .inl rfl⟩
        have := Tally.born t u
        simpa [Inv, after, show first (s.sessions ++ [.committed r.2]) = first s.sessions from read_append firstOf _ rfl] using this
  | «open» h F list S =>
    have o := owns_of e
    rw [step]
    refine take_leaves (t.erased o) ?_
    cases c : s.sessions.getD h .gone with
    | committed v =>
      refine yields_any _ fun gid => yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun vw => yields_pure
        ⟨Inv.set (t.lt o) rfl ?_, read_set flagsOf (t.lt o) _, .inr ⟨rfl, rfl⟩⟩
      have := Tally.opened t o (by rw [first, c]; rfl)
      rwa [unit_update] at this
    | _ => exact yields_failure
  | refine h sds es =>
    have o := owns_of e
    show Leaves _ (answer D i a x (.refine h sds es) s)
    rw [answer]
    refine take_leaves (t.erased o) ?_
    cases c : s.sessions.getD h .gone with
    | opened v =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun r => r.2.first = v.first) ?_ fun r hr =>
        yields_pure (by refine t.moved (v := .refined r.2) o ?_ ?_ (by rw [first, c]; exact congrArg some hr) <;> rfl))
      exact yields_any _ fun _ => yields_any _ fun _ => yields_pure rfl
    | _ => exact yields_failure
  | reveal h msg live =>
    have o := owns_of e
    show Leaves _ (answer D i a x (.reveal h msg live) s)
    rw [answer]
    refine take_leaves (t.erased o) ?_
    cases c : s.sessions.getD h .gone with
    | refined v =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun r => r.first = v.first) ?_ fun r hr =>
        yields_pure (by refine t.moved (v := .revealed r) o ?_ ?_ (by rw [first, c]; exact congrArg some hr) <;> rfl))
      exact yields_any _ fun _ => yields_any _ fun _ => yields_pure rfl
    | _ => exact yields_failure
  | sign h sds =>
    have o := owns_of e
    show Leaves _ (answer D i a x (.sign h sds) s)
    rw [answer]
    refine take_leaves (t.erased o) ?_
    cases c : s.sessions.getD h .gone with
    | revealed v =>
      exact yields_any _ fun gid => yields_any _ fun r => yields_pure (by refine t.moved (v := .flagged v.first r) o ?_ ?_ (by rw [first, c]; rfl) <;> rfl)
    | _ => exact yields_failure
  | respond h j => exact nomatch e
  | expire h => exact leaves_map (take_leaves (t.erased (owns_of e)) yields_failure)

/-! ## Respond -/
variable (x) in
/-- One response, with no failure. -/
def given (f : ℕ) (ready : Fin ρ.K → Option (Ready ρ)) (j : Fin ρ.K) : StateT (State ρ) (Code D) (Vec 5 ℤ) := fun s =>
  pure ((ready j).elim (0, s) fun r => (r.y.1 + scale r.c (whole x).1, { s with books := s.books.answered (f + j) r.I r.c }))
/-- The state s' on the way through the list all, with js left. -/
structure Midway (s : State ρ) (f : ℕ) (ready : Fin ρ.K → Option (Ready ρ)) (all js : List (Fin ρ.K)) (s' : State ρ) : Prop where
  set : ∀ j ∈ js, (ready j).isSome
  rises : js.Pairwise (· < ·)
  part : ∀ j ∈ js, j ∈ all
  same : s'.sessions = s.sessions ∧ s'.books.att = s.books.att ∧ s'.books.next = s.books.next
  res : s'.books.res + js.length = s.books.res + all.length
  slots : ∀ ℓ ∈ s.books.slots, (∀ j ∈ all, j ∉ js → ℓ ≠ f + j) → ℓ ∈ s'.books.slots
variable {f : ℕ} {ready : Fin ρ.K → Option (Ready ρ)} {all : List (Fin ρ.K)}
theorem Midway.next (j js s') (m : Midway s f ready all (j :: js) s') :
    Leaves (fun r => Midway s f ready all js r.2) (given (D := D) x f ready j s') := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (m.set j List.mem_cons_self)
  simp only [given, e, Option.elim_some]
  refine ⟨fun k hk => m.set k (List.mem_cons_of_mem _ hk), m.rises.of_cons, fun k hk => m.part k (List.mem_cons_of_mem _ hk), m.same,
    by have := m.res; simp only [Books.answered, List.length_cons] at this ⊢; omega, fun ℓ hℓ c => mem_erase.2 ⟨?_, ?_⟩⟩
  · exact c j (m.part j List.mem_cons_self) fun q => (List.rel_of_pairwise_cons m.rises q).false
  · exact m.slots ℓ hℓ fun k hk q => c k hk fun q' => q (List.mem_cons_of_mem _ q')
theorem Midway.give (j js s') (m : Midway s f ready all (j :: js) s') : (give D x f ready j s').run = some <$> given x f ready j s' := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (m.set j List.mem_cons_self)
  simp only [given, Earned.give, e]; rfl
theorem Midway.serve (c : s.sessions.getD h .gone = .flagged f ready) (k : ρ.ns = ρ.K) (q : s.books.res + all.length ≤ ρ.Q)
    (o : ∀ j ∈ all, f + j ∈ s.books.slots) (j js s') (m : Midway s f ready all (j :: js) s') :
    (call (Move.respond h j) : Prog _ (Move.Reply D) _).serve (answer D i a x) s' = (fun r => (some r.1, r.2)) <$> given x f ready j s' := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (m.set j List.mem_cons_self)
  have may : s'.books.MayAnswer (f + j) := by
    refine ⟨by have := m.res; simp only [List.length_cons] at this; omega, m.slots _ (o j (m.part j List.mem_cons_self)) fun l _ n z => n ?_⟩
    rw [show l = j from Fin.ext (by omega)]; exact List.mem_cons_self
  rw [serve_call, answer, State.take, show s'.sessions.getD h .gone = _ from m.same.1 ▸ c]
  simp only [given, e, test, k, Nat.mod_eq_of_lt j.2, if_pos may]
  rfl
theorem midway_start (r : p.Room pr h all) (set : ∀ j ∈ all, (ready j).isSome) : Midway s f ready all all s :=
  ⟨set, r.2.1, fun _ h => h, ⟨rfl, rfl, rfl⟩, rfl, fun _ h _ => h⟩
theorem Inv.paid (t : Inv pr s p) (o : p.Owns h u) (c : s.sessions.getD h .gone = .flagged f ready) (r : p.Room pr h all) (n : ¬ p.Short pr u all)
    {s' : State ρ} (m : Midway s f ready all [] s') : Inv pr s' (p.pay pr h u all) := by
  have := Tally.pay t (b' := s'.books) o (show first s.sessions h = some f by rw [first, c]; rfl) r n m.same.2.1 m.same.2.2 m.res
    fun ℓ hℓ c => m.slots ℓ hℓ fun j hj _ => c j hj
  rw [unit_update] at this
  unfold Inv; rw [m.same.1]; exact this
/-- A Respond that passes (E0) and (E1) either passes its tests on a flagged state or erases the state. -/
theorem respond_cases {js : List (Fin ρ.K)} (o : p.Owns h u) (n : ¬ p.Short pr u js) :
    ((p.Room pr h js ∧ ∀ j ∈ js, flags s.sessions h j) ∧ ∃ f ready, s.sessions.getD h .gone = .flagged f ready ∧ Midway s f ready js js s ∧
      party pr D i a x (.respond u h js) (s, p) = (fun r => (.sent r.1, r.2, p.pay pr h u js)) <$> (js.mapM (given x f ready)).run s) ∨
    (¬ (p.Room pr h js ∧ ∀ j ∈ js, flags s.sessions h j) ∧ party pr D i a x (.respond u h js) (s, p) = pure (.refused, erased s h, p)) := by
  rw [party, if_neg (not_not.2 o), if_neg n, State.take]
  by_cases k : p.Room pr h js ∧ ∀ j ∈ js, flags s.sessions h j
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil js k.1.1
    have := k.2 j hj
    have k' := k
    unfold flags at this k'
    cases c : s.sessions.getD h .gone with
    | flagged f ready =>
      rw [c] at k'
      have m : Midway s f ready js js s := midway_start k.1 k'.2
      refine .inl ⟨k, f, ready, rfl, m, ?_⟩
      have k'' : p.Room pr h js ∧ ∀ j ∈ js, (ready j).isSome := k'
      simp only [test, if_pos k'']
      rw [show (need (some ()) >>= fun _ => (js.mapM (give D x f ready)).run s : Step D _).run = ((js.mapM (give D x f ready)).run s).run from rfl,
        mapM_option Midway.next Midway.give js s m, Functor.map_map, Functor.map_map]
      rfl
    | _ => rw [c] at this; exact nomatch this
  · refine .inr ⟨k, ?_⟩
    unfold flags at k
    rw [erased]
    cases c : s.sessions.getD h .gone with
    | flagged f ready =>
      rw [c] at k
      have k' : ¬ (p.Room pr h js ∧ ∀ j ∈ js, (ready j).isSome) := k
      simp only [test, if_neg k']; rfl
    | _ => rfl

/-! ## The run -/
theorem keep (m : Request ρ U) (v : State ρ × Purse ρ.K U) (t : Inv pr v.1 v.2) :
    Leaves (fun r => Inv pr r.2.1 r.2.2 ∧ Rise m.isOpen ρ.K v.1.books.att r.2.1.books.att ∧ Rise m.isCopy 1 v.2.copies r.2.2.copies)
      (party pr D i a x m v) := by
  obtain ⟨s, p⟩ := v
  cases m with
  | base u m =>
    rw [party]
    cases e : turned D p u m with
    | some no => exact ⟨t, .inl rfl, .inl rfl⟩
    | none =>
      refine leaves_map (leaves_mono (good_step t m e) fun r g => ⟨g.1, g.2.2, .inl ?_⟩)
      cases m <;> simp only [after] <;> first | rfl | (split_ifs <;> rfl)
  | respond u h js =>
    by_cases o : p.Owns h u
    swap; · rw [party, if_pos o]; exact ⟨t, .inl rfl, .inl rfl⟩
    by_cases n : p.Short pr u js
    · rw [party, if_neg (not_not.2 o), if_pos n]; exact ⟨t, .inl rfl, .inl rfl⟩
    rcases respond_cases (D := D) (i := i) (a := a) (x := x) (s := s) o n with ⟨k, f, ready, c, m, e⟩ | ⟨-, e⟩
    · rw [e]
      exact leaves_map (leaves_mono (mapM_leaves Midway.next js s m) fun r m => ⟨t.paid o c k.1 n m, .inl m.same.2.1, .inl rfl⟩)
    · rw [e]; exact ⟨(t.erased o (z := true)).1, .inl rfl, .inl rfl⟩
  | copy u v => exact ⟨Tally.copy t u v, .inl rfl, .inr ⟨rfl, rfl⟩⟩
theorem inv_start : Inv pr (start (ρ := ρ) (U := U)).1 (start (ρ := ρ) (U := U)).2 := Tally.start
def abs (v : State ρ × Purse ρ.K U) : Seen ρ.K U × State ρ := ((v.2, flags v.1.sessions), v.1)
def Bad (cp : ℕ) (v : State ρ × Purse ρ.K U) : Prop := ¬ (v.1.books.att ≤ ρ.Qa ∧ v.2.copies ≤ cp)
variable (pr D i a x) in
/-- The layer and the base as one host. -/
def both (m : Request ρ U) (v : Seen ρ.K U × State ρ) : Code D (m.Reply D × Seen ρ.K U × State ρ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer pr D m v.1).serve (answer D i a x) v.2
theorem step_eq (room : ∀ (b : Books ρ) n, b.Holds n) (m : Move ρ) :
    step D i a x m s = answer D i a x m s ∨ Leaves (fun r => ρ.Qa < r.2.books.att) (step D i a x m s) := by
  cases m with
  | «open» h F list S =>
    rw [step, answer, State.take, State.take]
    cases c : s.sessions.getD h .gone with
    | committed v =>
      cases g : s.gid with
      | none => exact .inl rfl
      | some gid =>
        rcases s.key with _ | t
        · exact .inl rfl
        by_cases l : list i = (v.cm, v.cm')
        · by_cases k : s.books.att + ρ.K ≤ ρ.Qa
          · left; simp only [Levers.«open», k, room, and_true, bind_assoc, pure_bind]
          · right
            refine leaves_map ?_
            simp only [test, l, if_true]
            exact fun _ _ => not_le.1 k
        · left; simp only [Levers.«open», test, l, false_and, if_false]; rfl
    | _ => exact .inl rfl
  | _ => exact .inl rfl
theorem same {cp : ℕ} (E : Priced ρ pr cp) (room : ∀ (b : Books ρ) n, b.Holds n) (m : Request ρ U) (v : State ρ × Purse ρ.K U) (t : Inv pr v.1 v.2)
    (b : ¬ Bad cp v) : (fun r => (r.1, abs r.2)) <$> party pr D i a x m v = both pr D i a x m (abs v) ∨
      Leaves (fun r => Bad cp r.2) (party pr D i a x m v) := by
  obtain ⟨s, p⟩ := v
  have b := not_not.1 b
  cases m with
  | base u m =>
    rw [party, both, abs, layer]
    cases e : turned D p u m with
    | some no => exact .inl rfl
    | none =>
      rcases step_eq (D := D) (i := i) (a := a) (x := x) (s := s) room m with q | q
      · left
        simp only [Option.elim_none, serve_map, serve_call, Functor.map_map, ← q]
        exact map_congr_leaves (leaves_mono (good_step t m e) fun r g => by simp only [abs, g.2.1])
      · exact .inr (leaves_map (leaves_mono q fun r g c => absurd c.1 (not_le.2 g)))
  | respond u h js =>
    left
    rw [both, abs, layer]
    by_cases o : p.Owns h u
    swap; · rw [party, if_pos o, if_pos o]; rfl
    by_cases n : p.Short pr u js
    · rw [party, if_neg (not_not.2 o), if_pos n, if_neg (not_not.2 o), if_pos n]; rfl
    rw [if_neg (not_not.2 o), if_neg n]
    rcases respond_cases (D := D) (i := i) (a := a) (x := x) (s := s) o n with ⟨k, f, ready, c, m, e⟩ | ⟨k, e⟩
    · have w := t.party o
      have fi : first s.sessions h = some f := by rw [first, c]; rfl
      have q : s.books.res + js.length ≤ ρ.Q := by
        have := (Tally.pay t (b' := { s.books with res := s.books.res + js.length }) o fi k.1 n rfl rfl rfl fun _ h _ => h).within
          E.2.2.2.2 () (by rw [unit_update]; exact b.1) b.2
        rwa [unit_update] at this
      rw [e, if_pos k, serve_map, mapM_serve Midway.next (Midway.serve c E.2.2.1 q fun j hj => (t.slots E.2.2.1 h () f w fi).2.1 j (k.1.2.2.2 j hj)) js s m]
      simp only [Functor.map_map]
      refine map_congr_leaves (leaves_mono (mapM_leaves Midway.next js s m) fun r m => ?_)
      simp only [abs, m.same.1, reduce_some]
    · rw [e, if_neg k, serve_map, serve_call, map_pure, abs, (t.erased o (z := true)).2.1]; rfl
  | copy u v => exact .inl rfl
theorem layer_calls (k : 1 ≤ pr.cap) (m : Request ρ U) (v : Seen ρ.K U) :
    (layer pr D m v).Calls Move.isOracle (1 * m.isOracle.toNat) ∧ (layer pr D m v).Calls (!·.isOracle) (pr.cap * (!m.isOracle).toNat) := by
  obtain ⟨p, f⟩ := v
  cases m with
  | base u m =>
    rw [layer]
    cases turned D p u m with
    | some no => exact ⟨trivial, trivial⟩
    | none => exact ⟨((Prog.Calls.call m).mono (Nat.one_mul _).ge).map, ((Prog.Calls.call m).mono (Nat.le_mul_of_pos_left _ k)).map⟩
  | respond u h js =>
    rw [layer]
    split_ifs with _ _ c
    · exact ⟨trivial, trivial⟩
    · refine ⟨((calls_mapM (k := 0) (fun j => Prog.Calls.call_zero (x := Move.respond h j) rfl 0) js).mono (by simp)).map,
        ((calls_mapM (k := 1) (fun j => Prog.Calls.call_one (Move.respond h j)) js).mono ?_).map⟩
      have := c.1.2.2.1
      simp only [Request.isOracle, Bool.not_false, Bool.toNat_true]; omega
    · exact ⟨(Prog.Calls.call_zero rfl _).map, ((Prog.Calls.call_one _).mono (by simpa [Request.isOracle] using k)).map⟩
    · exact ⟨trivial, trivial⟩
  | copy u v => exact ⟨trivial, trivial⟩
end Fixed
open Fixed

theorem counts : Counts := fun _ pr _ _ _ _ _ B =>
  leaves_mono (leaves_serve (I := fun v => Inv pr v.1 v.2) (fun m v t => leaves_mono (keep m v t) fun _ h => h.1) B inv_start) fun _ t => Tally.counts t ()

theorem rationed : Rationed := fun _ pr D _ i a x _ _ _ ho hc _ g t r hr =>
  ⟨rises (I := fun v => Inv pr v.1 v.2) (μ := fun v => v.1.books.att) (fun m v t => leaves_mono (keep m v t) fun _ h => ⟨h.1, h.2.1⟩) ho inv_start rfl g t r hr,
    (rises (I := fun v => Inv pr v.1 v.2) (μ := fun v => v.2.copies) (fun m v t => leaves_mono (keep (D := D) (i := i) (a := a) (x := x) m v t)
      fun _ h => ⟨h.1, h.2.2⟩) hc inv_start rfl g t r hr).trans_eq (Nat.one_mul _)⟩

theorem toCounts_holds : ToCounts := by
  intro ρ pr cp E p1 p2 D U 𝒜
  refine ⟨fun i w => pr_aside_le _ (.right _ fun a => .right _ fun o => ?_), fun q n c y =>
    ⟨Nat.one_mul q ▸ law_serve (fun m v => (layer_calls E.2.2.2.1 m v).1) (c y).1 _, law_serve (fun m v => (layer_calls E.2.2.2.1 m v).2) (c y).2 _⟩⟩
  rcases o with _ | ⟨x, checks⟩
  · rfl
  simp only [Option.elim_some, toCounts, serve_map, serve_serve_pair, bind_map_left]
  refine serve_until (h' := both pr D i a x) abs (Inv := fun v => Inv pr v.1 v.2) (Bad := Bad cp)
    (fun m v t => leaves_mono (keep m v t) fun _ h => h.1)
    (fun m v t b => leaves_mono (keep m v t) fun _ h c => b ⟨h.2.1.le.trans c.1, h.2.2.le.trans c.2⟩)
    (same E (holds E.1 E.2.1 p1 p2)) (fun o ⟨s, p⟩ b => ?_) (fun o ⟨s, p⟩ => ?_) (𝒜 (a, checks)) inv_start
  · dsimp only
    cases s.key with
    | none => exact not_false
    | some t => exact leaves_map (leaves_all (fun _ c => b c.1) _)
  · dsimp only [Fixed.abs]
    cases s.key with
    | none => rfl
    | some t => simpa using Prog.Below.map (forged (Code.hash D) (.of a t) o _) (B := id) fun _ c => c.2

theorem unforgeable_of (h : Levers.Unforgeable) (h' : UnforgeableContinuous) : Unforgeable := fun ρ κ F pr cp E D N U i w 𝒜 q n c => by
  obtain ⟨le, cnt⟩ := toCounts_holds ρ pr cp E F.shares.2.2.2.2.2.1 F.shares.2.2.2.2.2.2 D U 𝒜
  exact ⟨(le i w).trans (h ρ κ F D N i w _ q _ (cnt q n c)), fun g => (le i w).trans (h' ρ κ F g D N i w _ q _ (cnt q n c)).1⟩
theorem hosts_of (h : Levers.Hosts) : Hosts := fun ρ _ F pr cp E D U i w 𝒜 q n c a t =>
  let k := h ρ D fun c hc => (F.passes c hc).2
  let f := k.1 i _ q _ ((toCounts_holds ρ pr cp E F.shares.2.2.2.2.2.1 F.shares.2.2.2.2.2.2 D U 𝒜).2 q n c)
  ⟨(k.2.1 w _ _ f a t).1, (k.2.1 w _ _ f a t).2, fun S s => k.2.2 w _ _ (f (a, s)) S a t⟩
end RimeCapped.Levers.Earned
