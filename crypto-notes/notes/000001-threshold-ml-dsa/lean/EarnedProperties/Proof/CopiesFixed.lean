import EarnedProperties.Proof.Copies
import RimeEarned.Proof.Game
/-! # Lemma C1 for one signer set -/
noncomputable section
namespace EarnedProperties
namespace CopiesFixed
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts RimeEarned
open RimeEarned.Fixed (firstOf first erased take_leaves owns_of read_set read_append unit_update respond_cases Midway)
variable {ρ : Row} {U : Type} {pr : Price} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {s : State ρ} {p : Purse ρ.K U} {u : U}

/-- What a step of the base does to sessions, counts and purse. -/
def Shape (pr : Price) (s : State ρ) (p : Purse ρ.K U) (u : U) (s' : State ρ) (p' : Purse ρ.K U) : Prop := s'.books.res = s.books.res ∧
  ((s'.sessions = s.sessions ∧ s'.books.att = s.books.att ∧ p' = p) ∨
   (∃ v, s'.sessions = s.sessions ++ [.committed v] ∧ s'.books.att = s.books.att ∧ p' = p.born u) ∨
   ∃ h v, p.Owns h u ∧ s'.sessions = s.sessions.set h v ∧
    ((s'.books.att = s.books.att ∧ p' = p ∧ (firstOf v = none ∨ firstOf v = first s.sessions h)) ∨
      s'.books.att = s.books.att + ρ.K ∧ p' = p.earn pr u ∧ first s.sessions h = none ∧ (firstOf v).isSome))
theorem shape_erased {h} (o : p.Owns h u) : Shape pr s p u (erased s h) p := ⟨rfl, .inr (.inr ⟨h, .gone, o, rfl, .inl ⟨rfl, rfl, .inl rfl⟩⟩)⟩
theorem shape_step (m : RimeCapped.Move ρ) (e : turned D p u m = none) :
    Leaves (fun r => Shape pr s p u r.2 (after pr D p u m r.1)) (step D i a x m s) := by
  have same : Shape pr s p u s p := ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  cases m with
  | hash y => exact leaves_map (leaves_all (fun _ => same) _)
  | ask c => exact leaves_map (leaves_all (fun _ => same) _)
  | deal rest => show Shape pr s p u (Prod.snd (ite _ _ _)) p; split_ifs <;> exact same
  | name gid => show Shape pr s p u (ite _ _ _) p; split_ifs <;> exact same
  | commit =>
    show Leaves _ (s.gid.elim _ _)
    cases s.gid with
    | none => exact same
    | some gid =>
      refine leaves_map (leaves_all (fun r => ?_) _)
      cases r with
      | none => exact ⟨rfl, .inl ⟨List.append_nil _, rfl, rfl⟩⟩
      | some r => exact ⟨rfl, .inr (.inl ⟨r.2, rfl, rfl, rfl⟩)⟩
  | «open» h list S =>
    have o := owns_of e
    rw [step]
    refine take_leaves (shape_erased o) ?_
    cases c : s.sessions.getD h .gone with
    | committed v =>
      exact yields_any _ fun gid => yields_any _ fun _ => yields_any _ fun vw => yields_pure
        ⟨rfl, .inr (.inr ⟨h, _, o, rfl, .inr ⟨rfl, rfl, by rw [first, c]; rfl, rfl⟩⟩)⟩
    | _ => exact yields_failure
  | refine h sds es =>
    have o := owns_of e
    show Leaves _ (RimeCapped.answer D i a x (.refine h sds es) s)
    rw [RimeCapped.answer]
    refine take_leaves (shape_erased o) ?_
    cases c : s.sessions.getD h .gone with
    | opened v =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun r => r.2.first = v.first) ?_ fun r hr =>
        yields_pure ⟨rfl, .inr (.inr ⟨h, .refined r.2, o, rfl, .inl ⟨rfl, rfl, .inr (by rw [first, c]; exact congrArg some hr)⟩⟩)⟩)
      exact yields_any _ fun _ => yields_any _ fun _ => yields_pure rfl
    | _ => exact yields_failure
  | reveal h msg live =>
    have o := owns_of e
    show Leaves _ (RimeCapped.answer D i a x (.reveal h msg live) s)
    rw [RimeCapped.answer]
    refine take_leaves (shape_erased o) ?_
    cases c : s.sessions.getD h .gone with
    | refined v =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun r => r.first = v.first) ?_ fun r hr =>
        yields_pure ⟨rfl, .inr (.inr ⟨h, .revealed r, o, rfl, .inl ⟨rfl, rfl, .inr (by rw [first, c]; exact congrArg some hr)⟩⟩)⟩)
      exact yields_any _ fun _ => yields_any _ fun _ => yields_pure rfl
    | _ => exact yields_failure
  | sign h sds =>
    have o := owns_of e
    show Leaves _ (RimeCapped.answer D i a x (.sign h sds) s)
    rw [RimeCapped.answer]
    refine take_leaves (shape_erased o) ?_
    cases c : s.sessions.getD h .gone with
    | revealed v =>
      exact yields_any _ fun gid => yields_any _ fun r => yields_pure
        ⟨rfl, .inr (.inr ⟨h, .flagged v.first r, o, rfl, .inl ⟨rfl, rfl, .inr (by rw [first, c]; rfl)⟩⟩)⟩
    | _ => exact yields_failure
  | respond h j => exact nomatch e
  | expire h => exact leaves_map (take_leaves (shape_erased (owns_of e)) yields_failure)

def tk (l : List (Session ρ)) (tokens : List Dig) (h : ℕ) : Option Dig := (first l h).map fun _ => tokens.getD h 0
def Inv (pr : Price) (w : World ρ U) : Prop := w.tokens.length = w.state.sessions.length ∧
  Tied pr (fun _ => ()) (w.state.sessions.map fun _ => ()) (tk w.state.sessions w.tokens) (fun _ => w.state.books.att) (fun _ => w.state.books.res) w.purse
    fun _ => w.tale
theorem tk_set {l : List (Session ρ)} {h : ℕ} (hl : h < l.length) (v : Session ρ) (tokens : List Dig) :
    tk (l.set h v) tokens = update (tk l tokens) h ((firstOf v).map fun _ => tokens.getD h 0) := funext fun k => by
  rw [tk, show first (l.set h v) = _ from read_set firstOf hl v]
  by_cases e : k = h
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e]; rfl
theorem tk_append {l : List (Session ρ)} {tokens : List Dig} (e : tokens.length = l.length) (v : Session ρ) (y : Dig) :
    tk (l ++ [v]) (tokens ++ [y]) = update (tk l tokens) l.length ((firstOf v).map fun _ => y) := funext fun k => by
  rcases lt_trichotomy k l.length with c | rfl | c
  · simp [tk, first, update_of_ne c.ne, List.getElem?_append_left c, List.getElem?_append_left (e ▸ c)]
  · simp [tk, first, ← e]
  · rw [update_of_ne c.ne', tk, tk, first, first, List.getD_eq_default (l ++ [v]) _ (by simp; omega), List.getD_eq_default l _ c.le]; rfl
variable {w : World ρ U}
theorem Inv.lt (t : Inv pr w) {h} (o : w.purse.Owns h u) : h < w.state.sessions.length := by
  have := t.2.party o
  by_contra c
  rw [List.getElem?_eq_none (by simpa using c)] at this
  exact nomatch this
theorem Inv.shape (t : Inv pr w) {s' p'} (g : Shape pr w.state w.purse u s' p') :
    Inv pr ⟨s', p', w.tokens ++ (s'.sessions.drop w.tokens.length).map token, w.tale⟩ := by
  obtain ⟨r, g⟩ := g
  have c := t.2
  unfold Inv
  rcases g with ⟨e, b, rfl⟩ | ⟨v, e, b, rfl⟩ | ⟨h, v, o, e, g⟩
  · simp only [e, b, r, t.1, List.drop_length, List.map_nil, List.append_nil, true_and]; exact c
  · have := c.born u
    simp only [e, b, r, t.1, List.drop_left, List.map_cons, List.map_nil, List.length_append, List.map_append, List.length_singleton, true_and,
      tk_append t.1]
    rwa [show (firstOf (Session.committed v)).map (fun _ => token (Session.committed v)) = tk w.state.sessions w.tokens w.state.sessions.length from
      (c.fresh _ (by simp)).symm, update_eq_self]
  · have hl := t.lt o
    simp only [e, r, t.1, List.length_set, List.drop_eq_nil_of_le (List.length_set ..).le, List.map_nil, List.append_nil, true_and, tk_set hl,
      show (w.state.sessions.set h v).map (fun _ => ()) = w.state.sessions.map fun _ => () by simp]
    rcases g with ⟨b, rfl, z | z⟩ | ⟨b, rfl, z, z'⟩
    · rw [b, z]; exact c.erase h
    · rw [b, z, ← tk, update_eq_self]; exact c
    · obtain ⟨f, z'⟩ := Option.isSome_iff_exists.1 z'
      have := c.opened o (by rw [tk, z]; rfl) (w.tokens.getD h 0)
      rw [unit_update] at this
      rw [b, z']; exact this

theorem keep {Proc Acct : Type} (m : Move ρ Proc Acct) (w : World ρ (Proc × Acct)) (t : Inv pr w) : Leaves (fun r => Inv pr r.2) (answer pr D i a x m w) := by
  have same (u) := t.shape (u := u) ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  cases m with
  | ask m =>
    refine leaves_map ?_
    cases m with
    | base u m =>
      rw [party]
      cases e : turned D w.purse u m with
      | some no => exact same u
      | none => exact leaves_map (leaves_mono (shape_step m e) fun r g => t.shape g)
    | respond u h js =>
      by_cases o : w.purse.Owns h u
      swap; · rw [party, if_pos o]; exact same u
      by_cases n : w.purse.Short pr u js
      · rw [party, if_neg (not_not.2 o), if_pos n]; exact same u
      rcases respond_cases (D := D) (i := i) (a := a) (x := x) (s := w.state) o n with ⟨k, f, ready, c, m, e⟩ | ⟨-, e⟩
      · rw [e]
        refine leaves_map (leaves_mono (mapM_leaves Midway.next js _ m) fun r m => ?_)
        have := t.2.pay o (show tk _ _ h = some (w.tokens.getD h 0) by rw [tk, first, c]; rfl) k.1 n
        rw [unit_update, unit_update] at this
        have res : r.2.books.res = w.state.books.res + js.length := m.res
        unfold Inv
        simp only [m.same.1, m.same.2.1, res, t.1, List.drop_length, List.map_nil, List.append_nil, true_and]
        exact this
      · rw [e]; exact t.shape (shape_erased o)
    | copy u v =>
      have := t.2.copy u v
      rw [unit_update] at this
      show Inv pr _
      unfold Inv
      simp only [t.1, List.drop_length, List.map_nil, List.append_nil, true_and]
      exact this
  | fork q q' =>
    have fin : {c | 0 < w.purse.credit (q, c)}.Finite := t.2.few.preimage (f := fun c => (q, c)) (Prod.mk_right_injective q).injOn
    have sub : {u : Proc × Acct | u.1 = q' ∧ 0 < if u.1 = q' then w.purse.credit (q, u.2) else w.purse.credit u} ⊆
        (fun c => (q', c)) '' {c | 0 < w.purse.credit (q, c)} := fun u hu => ⟨u.2, by simpa [hu.1] using hu.2, Prod.ext hu.1.symm rfl⟩
    have := t.2.forked () (·.1 = q') (fun u => if u.1 = q' then w.purse.credit (q, u.2) else w.purse.credit u) _ (fun _ n => if_neg n) (fun _ _ => rfl)
      (fun u => by split_ifs <;> exact t.2.top _) ((fin.image _).subset sub) ((Set.ncard_le_ncard sub (fin.image _)).trans (Set.ncard_image_le fin))
      (k := w.purse.copies)
    rw [unit_update] at this
    exact ⟨t.1, this⟩
  | plant h q' =>
    show Inv pr (Option.elim _ _ _)
    rcases o : w.purse.owner[h]? with _ | u
    · exact t
    have len : w.purse.owner.length = w.state.sessions.length := by simpa using congrArg List.length t.2.own
    have := t.2.added (q', u.2) (tk w.state.sessions w.tokens h) (w.purse.sent h) (t' := fun _ => { w.tale with states := w.tale.states + 1 })
      (fun y hy => ⟨h, t.2.party (u := u) o, hy⟩) (fun _ => ⟨rfl, rfl, Nat.le_succ _⟩) fun _ => Nat.lt_succ_self _
    refine ⟨by simp [t.1], ?_⟩
    simp only [Option.elim_some, tk_append t.1, List.map_append, List.map_cons, List.map_nil, planted, len]
    rw [List.length_map] at this
    exact this
end CopiesFixed
theorem countFixed : CountFixed := fun _ _ _ _ _ _ _ _ _ B =>
  RimeCapped.Counts.leaves_mono (RimeCapped.Counts.leaves_serve CopiesFixed.keep B ⟨rfl, Tied.start⟩) fun _ t => t.2.within ()
end EarnedProperties
