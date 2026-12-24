import RimeEarned.Statement.Any
import RimeEarned.Proof.Tally
/-! # Any signer set: the layer over the base gives the answers of the holders, until a count passes its bound -/
noncomputable section
namespace RimeEarned.AnySet
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts
open RimeCapped.Any (Party Masked Input Key Checks Keyed Released respond)
variable {G : Sharing} {U : Type} {pr : Price} {D : Any.Draws G} {late : Bool} {a : Rho × Mat} {key : Key G} {checks : Checks G}

namespace Run
abbrev States (G : Sharing) := List (Party G × Any.Session G)
def firstOf : Any.Session G → Option ℕ
  | .opened s => some s.first | .refined s => some s.first | .revealed s => some s.first | .flagged s _ => some s.first | _ => none
def flagsOf : Any.Session G → Fin G.ρ.K → Bool | .flagged _ ready => fun j => (ready j).isSome | _ => fun _ => false
def look (l : States G) (h : ℕ) : Any.Session G := l[h]?.elim .gone (·.2)
def first (l : States G) (h : ℕ) : Option ℕ := firstOf (look l h)
def flags (l : States G) (h : ℕ) : Fin G.ρ.K → Bool := flagsOf (look l h)
def Inv (pr : Price) (s : Any.State G) (p : Purses G U) : Prop :=
  Tally pr Prod.fst (s.sessions.map Prod.fst) (first s.sessions) s.books p ∧ ∀ i ∈ s.sessions.map Prod.fst, i ∉ G.C.1
theorem slots_eq (u : Any.Session G) : u.slots = (firstOf u).elim ∅ fun f => Ico f (f + G.ρ.ns) := by cases u <;> rfl
theorem read_set {β : Type} (F : Any.Session G → β) {l : States G} {h : ℕ} {x} (hl : l[h]? = some x) (v : Party G × Any.Session G) :
    (fun k => F (look (l.set h v) k)) = update (fun k => F (look l k)) h (F v.2) := funext fun k => by
  by_cases e : k = h
  · subst e; simp [look, (List.getElem?_eq_some_iff.1 hl).1]
  · simp [look, update_of_ne e, List.getElem?_set_ne (Ne.symm e)]
theorem read_append {β : Type} (F : Any.Session G → β) (l : States G) {v : Party G × Any.Session G} (e : F v.2 = F .gone) :
    (fun k => F (look (l ++ [v]) k)) = fun k => F (look l k) := funext fun k => by
  rcases lt_trichotomy k l.length with c | rfl | c
  · simp [look, List.getElem?_append_left c]
  · simp [look, e]
  · rw [look, look, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]
theorem who_set {l : States G} {h : ℕ} {i v} (hl : l[h]? = some (i, v)) (v' : Any.Session G) : (l.set h (i, v')).map Prod.fst = l.map Prod.fst := by
  obtain ⟨c, e⟩ := List.getElem?_eq_some_iff.1 hl
  rw [List.map_set, show i = (l.map Prod.fst)[h]'(by simpa using c) by simp [e], List.set_getElem_self]
variable {s : Any.State G} {p : Purses G U} {h : ℕ} {u : Party G × U} {v : Any.Session G}
theorem Inv.at (t : Inv pr s p) (o : p.Owns h u) : ∃ v, s.sessions[h]? = some (u.1, v) := by
  have := t.1.party o
  rw [List.getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨⟨i, v⟩, e, rfl⟩ := this
  exact ⟨v, e⟩
theorem look_eq {i} (c : s.sessions[h]? = some (i, v)) : look s.sessions h = v := by rw [look, c]; rfl
/-- The state after a step on h. -/
theorem Inv.set (t : Inv pr s p) {s' : Any.State G} {p' : Purses G U} {i v'} (c : s.sessions[h]? = some (i, v)) (e : s'.sessions = s.sessions.set h (i, v'))
    (t' : Tally pr Prod.fst (s.sessions.map Prod.fst) (update (first s.sessions) h (firstOf v')) s'.books p') : Inv pr s' p' := by
  unfold Inv
  rw [e, show first (s.sessions.set h (i, v')) = _ from read_set firstOf c _, who_set c]
  exact ⟨t', t.2⟩
/-- What a step of the base leaves. -/
def Good (pr : Price) (D : Any.Draws G) (s : Any.State G) (p : Purses G U) (u : Party G × U) (m : Any.Move G) (r : m.Reply D × Any.State G) : Prop :=
  Inv pr r.2 (after pr D p u m r.1) ∧ flags r.2.sessions = marks D (flags s.sessions) m r.1 ∧
    ∀ i, Rise (Request.isOpen i (.base u m)) G.ρ.K (s.books i).att (r.2.books i).att
def erased (s : Any.State G) (h : ℕ) (i : Party G) (v : Any.Session G) : Any.State G := s.put h i .gone ((s.books i).closed v.slots)
theorem take_leaves {β : Type} {P : Option β × Any.State G → Prop} {f : Party G → Any.Session G → Any.Step D (β × Any.State G)} {i}
    (c : s.sessions[h]? = some (i, v)) (no : P (none, erased s h i v)) (yes : Yields (fun r => P (some r.1, r.2)) (f i v)) : Leaves P (s.take D h f) := by
  rw [Any.State.take, c]
  exact leaves_map (leaves_mono yes fun | none, _ => no | some r, a => a r rfl)
theorem att_update {b : Party G → Books G.ρ} {i} {b' : Books G.ρ} {z : Party G → Bool} (e : Rise (z i) G.ρ.K (b i).att b'.att) (l) :
    Rise (z l) G.ρ.K (b l).att (update b i b' l).att := by
  rw [update_apply]; split_ifs with y
  · exact y ▸ e
  · exact .inl rfl
theorem Inv.erased (t : Inv pr s p) (o : p.Owns h u) (c : s.sessions[h]? = some (u.1, v)) {z : Party G → Bool} : Inv pr (erased s h u.1 v) p ∧
    flags (erased s h u.1 v).sessions = update (flags s.sessions) h (fun _ => false) ∧
      ∀ i, Rise (z i) G.ρ.K (s.books i).att ((erased s h u.1 v).books i).att := by
  refine ⟨t.set c rfl ?_, read_set flagsOf c _, att_update (.inl rfl)⟩
  have := Tally.erase t.1 (t.1.party o)
  rw [first, look_eq c, ← slots_eq] at this
  exact this
/-- A step that keeps the books and the first slot. -/
theorem Inv.moved (t : Inv pr s p) {z : Party G → Bool} {i} (c : s.sessions[h]? = some (i, v)) {s' : Any.State G} {v'} (e : s'.sessions = s.sessions.set h (i, v'))
    (b : s'.books = update s.books i (s.books i)) (f : firstOf v' = firstOf v) :
    Inv pr s' p ∧ flags s'.sessions = update (flags s.sessions) h (flagsOf v') ∧ ∀ i, Rise (z i) G.ρ.K (s.books i).att (s'.books i).att := by
  rw [update_eq_self] at b
  exact ⟨t.set c e (by rw [f, ← look_eq c, ← first, update_eq_self, b]; exact t.1), e ▸ read_set flagsOf c _, fun _ => b ▸ .inl rfl⟩
theorem true_of {β : Type} {no : β} {P : Prop} [Decidable P] (e : (if P then none else some no) = none) : P := by
  by_contra c; simp [c] at e

theorem good_step (t : Inv pr s p) (m : Any.Move G) (e : turned D p u m = none) : Leaves (Good pr D s p u m) (step D late a key checks m s) := by
  cases m with
  | hash y => exact leaves_map (leaves_all (fun _ => ⟨t, rfl, fun _ => .inl rfl⟩) _)
  | ask c => exact leaves_map (leaves_all (fun _ => ⟨t, rfl, fun _ => .inl rfl⟩) _)
  | deal rest => show Good pr D s p u (.deal rest) (ite _ _ _); split_ifs <;> exact ⟨t, rfl, fun _ => .inl rfl⟩
  | name gid => show Good pr D s p u (.name gid) ((), ite _ _ _); split_ifs <;> exact ⟨t, rfl, fun _ => .inl rfl⟩
  | commit i =>
    obtain rfl : i = u.1 := true_of e
    show Leaves _ ((s.gid.filter _).elim _ _)
    cases g : s.gid.filter fun _ => u.1 ∉ G.C.1 with
    | none => exact ⟨t, rfl, fun _ => .inl rfl⟩
    | some gid =>
      have hC : u.1 ∉ G.C.1 := by simpa using (Option.filter_eq_some_iff.1 g).2
      refine leaves_map (leaves_all (fun r => ?_) _)
      cases r with
      | none => exact ⟨by simpa [Inv, after] using t, by simp [marks], fun _ => .inl rfl⟩
      | some r =>
        refine ⟨⟨?_, ?_⟩, read_append flagsOf _ rfl, fun _ => .inl rfl⟩
        · have := Tally.born t.1 u
          simpa [after, show first (s.sessions ++ [(u.1, .committed r.2)]) = first s.sessions from read_append firstOf _ rfl] using this
        · intro i hi
          simp only [Option.map_some, Option.toList_some, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hi
          exact hi.elim (t.2 i) fun e => e ▸ hC
  | «open» h S list sums =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := t.at o
    rw [step]
    refine take_leaves c (t.erased o c) ?_
    cases v with
    | committed v =>
      exact yields_any _ fun gid => yields_any _ fun _ => yields_any _ fun vw => yields_pure
        ⟨t.set c rfl (Tally.opened t.1 o (by rw [first, look_eq c]; rfl)), read_set flagsOf c _, att_update (.inr ⟨decide_eq_true rfl, rfl⟩)⟩
    | _ => exact yields_failure
  | refine h sds es =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := t.at o
    show Leaves _ (Any.answer D a key (.refine h sds es) s)
    rw [Any.answer]
    refine take_leaves c (t.erased o c) ?_
    cases v with
    | opened v =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun r => r.2.first = v.first) ?_ fun r hr =>
        yields_pure (by refine t.moved (v' := .refined r.2) c ?_ ?_ (congrArg some hr) <;> rfl))
      exact yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_pure rfl
    | _ => exact yields_failure
  | reveal h msg live =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := t.at o
    show Leaves _ (Any.answer D a key (.reveal h msg live) s)
    rw [Any.answer]
    refine take_leaves c (t.erased o c) ?_
    cases v with
    | refined v =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun r => r.2.first = v.first) ?_ fun r hr =>
        yields_pure (by refine t.moved (v' := .revealed r.2) c ?_ ?_ (congrArg some hr) <;> rfl))
      exact yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_pure rfl
    | _ => exact yields_failure
  | sign h sds tags =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := t.at o
    show Leaves _ (Any.answer D a key (.sign h sds tags) s)
    rw [Any.answer]
    refine take_leaves c (t.erased o c) ?_
    cases v with
    | revealed v =>
      exact yields_any _ fun gid => yields_any _ fun r => yields_pure (by refine t.moved (v' := .flagged v.toOpened r) c ?_ ?_ rfl <;> rfl)
    | _ => exact yields_failure
  | respond h j => exact nomatch e
  | expire h =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := t.at o
    exact leaves_map (take_leaves c (t.erased o c) yields_failure)

/-! ## Respond -/
variable (key h) in
/-- One response, with no failure. -/
def given (i : Party G) (w : Any.Opened G) (ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) (j : Fin G.ρ.K) :
    StateT (Any.State G) (Any.Code D) Masked := fun s => (ready j).elim (pure (0, s)) fun r =>
  (·, s.put h i (.flagged w ready) ((s.books i).answered (w.first + j) r.1.I r.1.c)) <$> respond D i key w j r
/-- The state s' on the way through the list all, with js left. -/
structure Midway (s : Any.State G) (i : Party G) (f : ℕ) (ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) (all js : List (Fin G.ρ.K))
    (s' : Any.State G) : Prop where
  set : ∀ j ∈ js, (ready j).isSome
  rises : js.Pairwise (· < ·)
  part : ∀ j ∈ js, j ∈ all
  same : s'.sessions = s.sessions ∧ (s'.books i).att = (s.books i).att ∧ (s'.books i).next = (s.books i).next ∧ s'.books = update s.books i (s'.books i)
  res : (s'.books i).res + js.length = (s.books i).res + all.length
  slots : ∀ ℓ ∈ (s.books i).slots, (∀ j ∈ all, j ∉ js → ℓ ≠ f + j) → ℓ ∈ (s'.books i).slots
variable {i : Party G} {w : Any.Opened G} {ready : Fin G.ρ.K → Option (Ready G.ρ × Bytes)} {all : List (Fin G.ρ.K)}
theorem Midway.next (c : s.sessions[h]? = some (i, .flagged w ready)) (j js s') (m : Midway s i w.first ready all (j :: js) s') :
    Leaves (fun r => Midway s i w.first ready all js r.2) (given (D := D) key h i w ready j s') := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (m.set j List.mem_cons_self)
  simp only [given, e, Option.elim_some]
  refine leaves_map (leaves_all (fun _ => ?_) _)
  obtain ⟨l, c'⟩ := List.getElem?_eq_some_iff.1 c
  refine ⟨fun k hk => m.set k (List.mem_cons_of_mem _ hk), m.rises.of_cons, fun k hk => m.part k (List.mem_cons_of_mem _ hk), ?_, ?_, fun ℓ hℓ c => ?_⟩ <;>
    simp only [Any.State.put, update_self]
  · refine ⟨by rw [m.same.1, ← c', List.set_getElem_self], m.same.2.1, m.same.2.2.1, ?_⟩
    rw [m.same.2.2.2, update_idem, update_self]
  · have := m.res; simp only [Books.answered, List.length_cons] at this ⊢; omega
  · exact mem_erase.2 ⟨c j (m.part j List.mem_cons_self) fun q => (List.rel_of_pairwise_cons m.rises q).false,
      m.slots ℓ hℓ fun k hk q => c k hk fun q' => q (List.mem_cons_of_mem _ q')⟩
theorem Midway.give (j js s') (m : Midway s i w.first ready all (j :: js) s') :
    (give D key h i w ready j s').run = some <$> given key h i w ready j s' := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (m.set j List.mem_cons_self)
  simp only [given, AnySet.give, e, Option.elim_some, Functor.map_map]
  exact lift_map _ _
theorem Midway.serve (c : s.sessions[h]? = some (i, .flagged w ready)) (k : G.ρ.ns = G.ρ.K) (q : (s.books i).res + all.length ≤ G.ρ.Q)
    (o : ∀ j ∈ all, w.first + j ∈ (s.books i).slots) (j js s') (m : Midway s i w.first ready all (j :: js) s') :
    (call (Any.Move.respond h j) : Prog _ (Any.Move.Reply D) _).serve (Any.answer D a key) s' =
      (fun r => (some r.1, r.2)) <$> given key h i w ready j s' := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (m.set j List.mem_cons_self)
  have may : (s'.books i).MayAnswer (w.first + j) := by
    refine ⟨by have := m.res; simp only [List.length_cons] at this; omega, m.slots _ (o j (m.part j List.mem_cons_self)) fun l _ n z => n ?_⟩
    rw [show l = j from Fin.ext (by omega)]; exact List.mem_cons_self
  rw [serve_call, Any.answer, Any.State.take, show s'.sessions[h]? = _ from m.same.1 ▸ c]
  simp only [given, e, test, k, Nat.mod_eq_of_lt j.2, if_pos may, Option.elim_some, Functor.map_map]
  exact (congrArg _ (lift_map _ _)).trans (Functor.map_map ..)
theorem Inv.paid (t : Inv pr s p) (o : p.Owns h u) (c : s.sessions[h]? = some (u.1, .flagged w ready)) (r : p.Room pr h all) (n : ¬ p.Short pr u all)
    {s' : Any.State G} (m : Midway s u.1 w.first ready all [] s') : Inv pr s' (p.pay pr h u all) := by
  have := Tally.pay t.1 (b' := s'.books u.1) o (show first s.sessions h = some w.first by rw [first, look_eq c]; rfl) r n m.same.2.1 m.same.2.2.1 m.res
    fun ℓ hℓ c => m.slots ℓ hℓ fun j hj _ => c j hj
  unfold Inv; rw [m.same.1, m.same.2.2.2]; exact ⟨this, t.2⟩
/-- A Respond that passes (E0) and (E1) either passes its tests on a flagged state or erases the state. -/
theorem respond_cases {js : List (Fin G.ρ.K)} (o : p.Owns h u) (n : ¬ p.Short pr u js) (c : s.sessions[h]? = some (u.1, v)) :
    ((p.Room pr h js ∧ ∀ j ∈ js, flags s.sessions h j) ∧ ∃ w ready, v = .flagged w ready ∧ Midway s u.1 w.first ready js js s ∧
      party pr D late a key checks (.respond u h js) (s, p) =
        (fun r => (.sent r.1, r.2, p.pay pr h u js)) <$> (js.mapM (given key h u.1 w ready)).run s) ∨
    (¬ (p.Room pr h js ∧ ∀ j ∈ js, flags s.sessions h j) ∧
      party pr D late a key checks (.respond u h js) (s, p) = pure (.refused, erased s h u.1 v, p)) := by
  rw [party, if_neg (not_not.2 o), if_neg n, Any.State.take, c, flags, look_eq c]
  by_cases k : p.Room pr h js ∧ ∀ j ∈ js, flagsOf v j
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil js k.1.1
    have := k.2 j hj
    cases v with
    | flagged w ready =>
      have k' : p.Room pr h js ∧ ∀ j ∈ js, (ready j).isSome := k
      have m : Midway s u.1 w.first ready js js s := ⟨k'.2, k.1.2.1, fun _ h => h, ⟨rfl, rfl, rfl, (update_eq_self ..).symm⟩, rfl, fun _ h _ => h⟩
      refine .inl ⟨k, w, ready, rfl, m, ?_⟩
      simp only [test, if_pos k', Option.elim_some]
      rw [show (need (some ()) >>= fun _ => (js.mapM (give D key h u.1 w ready)).run s : Any.Step D _).run =
        ((js.mapM (give D key h u.1 w ready)).run s).run from rfl, mapM_option (Midway.next c) Midway.give js s m, Functor.map_map, Functor.map_map]
      rfl
    | _ => exact nomatch this
  · refine .inr ⟨k, ?_⟩
    cases v with
    | flagged w ready =>
      have k' : ¬ (p.Room pr h js ∧ ∀ j ∈ js, (ready j).isSome) := k
      simp only [test, if_neg k', Option.elim_some]; rfl
    | _ => rfl

/-! ## The run -/
theorem keep (m : Request G U) (v : Any.State G × Purses G U) (t : Inv pr v.1 v.2) : Leaves (fun r => Inv pr r.2.1 r.2.2 ∧
    (∀ i, Rise (m.isOpen i) G.ρ.K (v.1.books i).att (r.2.1.books i).att) ∧ Rise m.isCopy 1 v.2.copies r.2.2.copies) (party pr D late a key checks m v) := by
  obtain ⟨s, p⟩ := v
  cases m with
  | base u m =>
    rw [party]
    cases e : turned D p u m with
    | some no => exact ⟨t, fun _ => .inl rfl, .inl rfl⟩
    | none =>
      refine leaves_map (leaves_mono (good_step t m e) fun r g => ⟨g.1, g.2.2, .inl ?_⟩)
      cases m <;> simp only [after] <;> first | rfl | (split_ifs <;> rfl)
  | respond u h js =>
    by_cases o : p.Owns h u
    swap; · rw [party, if_pos o]; exact ⟨t, fun _ => .inl rfl, .inl rfl⟩
    by_cases n : p.Short pr u js
    · rw [party, if_neg (not_not.2 o), if_pos n]; exact ⟨t, fun _ => .inl rfl, .inl rfl⟩
    obtain ⟨v, c⟩ := t.at o
    rcases respond_cases (D := D) (late := late) (a := a) (key := key) (checks := checks) o n c with ⟨k, w, ready, rfl, m, e⟩ | ⟨-, e⟩
    · rw [e]
      exact leaves_map (leaves_mono (mapM_leaves (Midway.next c) js s m) fun r m =>
        ⟨t.paid o c k.1 n m, fun l => m.same.2.2.2 ▸ att_update (z := fun _ => false) (.inl m.same.2.1) l, .inl rfl⟩)
    · rw [e]; exact ⟨(t.erased o c (z := fun _ => false)).1, (t.erased o c).2.2, .inl rfl⟩
  | copy u v => exact ⟨⟨Tally.copy t.1 u v, t.2⟩, fun _ => .inl rfl, .inr ⟨rfl, rfl⟩⟩
theorem inv_start : Inv pr (start (G := G) (U := U)).1 (start (G := G) (U := U)).2 := ⟨Tally.start, fun _ h => nomatch h⟩
def abs (v : Any.State G × Purses G U) : Seen G.ρ.K (Party G × U) × Any.State G := ((v.2, flags v.1.sessions), v.1)
def Bad (cp : ℕ) (v : Any.State G × Purses G U) : Prop := ¬ ((∀ i, (v.1.books i).att ≤ G.ρ.Qa) ∧ v.2.copies ≤ cp)
variable (pr D a key) in
/-- The layer and the base as one host. -/
def both (m : Request G U) (v : Seen G.ρ.K (Party G × U) × Any.State G) : Any.Code D (m.Reply D × Seen G.ρ.K (Party G × U) × Any.State G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer pr D m v.1).serve (Any.answer D a key) v.2
theorem step_eq (room : ∀ (b : Books G.ρ) n, b.Holds n) (ok : late → key.Passes checks) (hC : ∀ i ∈ s.sessions.map Prod.fst, i ∉ G.C.1) (m : Any.Move G) :
    step D late a key checks m s = Any.answer D a key m s ∨
      Leaves (fun r => ∃ i, G.ρ.Qa < (r.2.books i).att) (step D late a key checks m s) := by
  cases m with
  | «open» h S list sums =>
    rw [step, Any.answer, Any.State.take, Any.State.take]
    rcases c : s.sessions[h]? with _ | ⟨i, v⟩
    · exact .inl rfl
    cases v with
    | committed v =>
      cases g : s.gid with
      | none => exact .inl rfl
      | some gid =>
        by_cases l : ∃ n, S.at n = i ∧ list n = (v.cm, v.cm')
        · have e2 : late → G.check (key.rest i S) (checks i) := fun z => ok z i (hC i (List.mem_map.2 ⟨_, List.mem_of_getElem? c, rfl⟩)) S
            (l.choose_spec.1 ▸ S.1.orderEmbOfFin_mem S.2 _)
          by_cases k : (s.books i).att + G.ρ.K ≤ G.ρ.Qa
          · left; simp only [Any.«open», Option.elim_some, test, if_pos (And.intro l e2), if_pos (And.intro l (And.intro k (room _ _))), bind_assoc, pure_bind]
          · right
            refine leaves_map ?_
            simp only [test, if_pos (And.intro l e2)]
            exact fun _ => ⟨i, by simpa [Any.State.put, Books.drawn, Books.opened] using k⟩
        · left; simp only [Any.«open», Option.elim_some, test, l, false_and, if_false]; rfl
    | _ => exact .inl rfl
  | _ => exact .inl rfl
theorem same {cp : ℕ} (E : Earned G.ρ pr cp) (room : ∀ (b : Books G.ρ) n, b.Holds n) (ok : late → key.Passes checks) (m : Request G U)
    (v : Any.State G × Purses G U) (t : Inv pr v.1 v.2) (b : ¬ Bad cp v) :
    (fun r => (r.1, abs r.2)) <$> party pr D late a key checks m v = both pr D a key m (abs v) ∨
      Leaves (fun r => Bad cp r.2) (party pr D late a key checks m v) := by
  obtain ⟨s, p⟩ := v
  have b := not_not.1 b
  cases m with
  | base u m =>
    rw [party, both, abs, layer]
    cases e : turned D p u m with
    | some no => exact .inl rfl
    | none =>
      rcases step_eq (D := D) (a := a) (s := s) room ok t.2 m with q | q
      · left
        simp only [Option.elim_none, serve_map, serve_call, Functor.map_map, ← q]
        exact map_congr_leaves (leaves_mono (good_step t m e) fun r g => by simp only [abs, g.2.1])
      · exact .inr (leaves_map (leaves_mono q fun r ⟨i, g⟩ c => absurd (c.1 i) (not_le.2 g)))
  | respond u h js =>
    left
    rw [both, abs, layer]
    by_cases o : p.Owns h u
    swap; · rw [party, if_pos o, if_pos o]; rfl
    by_cases n : p.Short pr u js
    · rw [party, if_neg (not_not.2 o), if_pos n, if_neg (not_not.2 o), if_pos n]; rfl
    rw [if_neg (not_not.2 o), if_neg n]
    obtain ⟨v, c⟩ := t.at o
    rcases respond_cases (D := D) (late := late) (a := a) (key := key) (checks := checks) o n c with ⟨k, w, ready, rfl, m, e⟩ | ⟨k, e⟩
    · have fi : first s.sessions h = some w.first := by rw [first, look_eq c]; rfl
      have q : (s.books u.1).res + js.length ≤ G.ρ.Q := by
        have := (Tally.pay t.1 (b' := { s.books u.1 with res := (s.books u.1).res + js.length }) o fi k.1 n rfl rfl rfl fun _ h _ => h).within
          E.2.2.2.2 u.1 (by rw [update_self]; exact b.1 _) b.2
        rwa [update_self] at this
      rw [e, if_pos k, serve_map, mapM_serve (Midway.next c) (Midway.serve c E.2.2.1 q fun j hj =>
        (t.1.slots E.2.2.1 h u.1 _ (t.1.party o) fi).2.1 j (k.1.2.2.2 j hj)) js s m]
      simp only [Functor.map_map]
      refine map_congr_leaves (leaves_mono (mapM_leaves (Midway.next c) js s m) fun r m => ?_)
      simp only [abs, m.same.1, reduce_some]
    · rw [e, if_neg k, serve_map, serve_call, map_pure, abs, (t.erased o c (z := fun _ => false)).2.1, Any.answer, Any.State.take, c]; rfl
  | copy u v => exact .inl rfl
theorem layer_calls (k : 1 ≤ pr.cap) (m : Request G U) (v : Seen G.ρ.K (Party G × U)) :
    (layer pr D m v).Calls Any.Move.isOracle (1 * m.isOracle.toNat) ∧ (layer pr D m v).Calls (!·.isOracle) (pr.cap * (!m.isOracle).toNat) := by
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
    · refine ⟨((calls_mapM (k := 0) (fun j => Prog.Calls.call_zero (x := Any.Move.respond h j) rfl 0) js).mono (by simp)).map,
        ((calls_mapM (k := 1) (fun j => Prog.Calls.call_one (Any.Move.respond h j)) js).mono ?_).map⟩
      have := c.1.2.2.1
      simp only [Request.isOracle, Bool.not_false, Bool.toNat_true]; omega
    · exact ⟨(Prog.Calls.call_zero rfl _).map, ((Prog.Calls.call_one _).mono (by simpa [Request.isOracle] using k)).map⟩
    · exact ⟨trivial, trivial⟩
  | copy u v => exact ⟨trivial, trivial⟩
end Run
open Run

theorem counts : Counts := fun _ pr _ _ _ _ _ _ B =>
  leaves_mono (leaves_serve (I := fun v => Inv pr v.1 v.2) (fun m v t => leaves_mono (keep m v t) fun _ h => h.1) B inv_start) fun _ t => t.1.counts

theorem rationed : Rationed := fun _ pr D _ late a key checks _ i _ _ ho hc _ g t r hr =>
  ⟨rises (I := fun v => Inv pr v.1 v.2) (μ := fun v => (v.1.books i).att) (fun m v t => leaves_mono (keep m v t) fun _ h => ⟨h.1, h.2.1 i⟩) ho inv_start rfl
    g t r hr, (rises (I := fun v => Inv pr v.1 v.2) (μ := fun v => v.2.copies) (fun m v t => leaves_mono
      (keep (D := D) (late := late) (a := a) (key := key) (checks := checks) m v t) fun _ h => ⟨h.1, h.2.2⟩) hc inv_start rfl g t r hr).trans_eq (Nat.one_mul _)⟩

theorem toCounts_holds : ToCounts := by
  intro G pr cp E p1 p2 D U 𝒜
  refine ⟨fun late w => ?_, fun q n c y =>
    ⟨Nat.one_mul q ▸ law_serve (fun m v => (layer_calls E.2.2.2.1 m v).1) (c y).1 _, law_serve (fun m v => (layer_calls E.2.2.2.1 m v).2) (c y).2 _⟩⟩
  let e : ENNReal := mean D.key fun k => mean D.checks fun s => ind (late ∧ ¬ k.Passes s)
  have he : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)
  rw [show (if late then fails D else 0) = e.toReal by cases late <;> simp [e, fails]]
  refine pr_aside_le_add _ he fun σ g s => ?_
  simp only [play, Any.play, mean_lawWith_sample_seq]
  rw [← mean_const (unif (Rho × Mat)) e, ← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_add]
  refine mean_mono _ fun key _ => ?_
  rw [← mean_add]
  refine mean_mono _ fun checks _ => ?_
  by_cases ok : late ∧ ¬ key.Passes checks
  · rw [ind_pos ok]; exact (mean_ind_le_one ..).trans le_self_add
  rw [ind_neg ok, zero_add]
  have ok : late → key.Passes checks := fun z => not_not.1 fun c => ok ⟨z, c⟩
  simp only [toCounts, serve_map, serve_serve_pair, bind_map_left]
  refine serve_until (h' := both pr D a key) abs (Inv := fun v => Inv pr v.1 v.2) (Bad := Bad cp)
    (fun m v t => leaves_mono (keep m v t) fun _ h => h.1)
    (fun m v t b => leaves_mono (keep m v t) fun _ h c => b ⟨fun i => (h.2.1 i).le.trans (c.1 i), h.2.2.le.trans c.2⟩)
    (same E (holds E.1 E.2.1 p1 p2) ok) (fun o ⟨s, p⟩ b => ?_) (fun o ⟨s, p⟩ => ?_) (𝒜 (a, key.shown, checks)) inv_start σ g s
  · dsimp only
    cases s.key with
    | none => exact not_false
    | some t => exact leaves_map (leaves_all (fun _ c => b c.1.2) _)
  · dsimp only [Run.abs]
    cases s.key with
    | none => rfl
    | some t => exact Prog.Below.map _ fun _ c => ⟨Classical.byCases ok c.1.1, c.2⟩

theorem unforgeable_of (h : Any.Unforgeable) (h' : Any.UnforgeableContinuous) : Unforgeable := fun G κ ℓ F pr cp E D N U w 𝒜 q n c => by
  obtain ⟨le, cnt⟩ := toCounts_holds G pr cp E F.row.1.shares.2.2.2.2.2.1 F.row.1.shares.2.2.2.2.2.2 D U 𝒜
  have le := (le false w).trans_eq (zero_add _)
  exact ⟨le.trans (h G κ ℓ F D N w _ q _ (cnt q n c)), fun g => le.trans (h' G κ ℓ F g D N w _ q _ (cnt q n c))⟩
theorem hosts_of (h : Any.Hosts) : Hosts := fun G κ ℓ F pr cp E D U w 𝒜 q n c a t =>
  let k := h G κ ℓ F D
  k.2 w _ _ (k.1 _ q _ ((toCounts_holds G pr cp E F.row.1.shares.2.2.2.2.2.1 F.row.1.shares.2.2.2.2.2.2 D U 𝒜).2 q n c)) a t
theorem figures_of (hF : Any.RowsFit) (h : Any.Figures) : Figures := fun r hr t ht C pr cp E nonce finer hn D N U w 𝒜 q n c h1 h2 => by
  have F := (hF r hr t ht C nonce finer).row.1
  obtain ⟨le, cnt⟩ := toCounts_holds (r.sharing t C) pr cp E F.shares.2.2.2.2.2.1 F.shares.2.2.2.2.2.2 D U 𝒜
  exact ((le false w).trans_eq (zero_add _)).trans (h r hr t ht C nonce finer hn D N w _ q _ (cnt q n c) h1 h2)
end RimeEarned.AnySet
