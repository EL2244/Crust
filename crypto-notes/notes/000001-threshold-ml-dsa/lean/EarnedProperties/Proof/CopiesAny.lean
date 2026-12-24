import EarnedProperties.Proof.Copies
import RimeEarned.Proof.Any
/-! # Lemma C1 for any signer set -/
noncomputable section
namespace EarnedProperties
namespace CopiesAny
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts RimeEarned
open RimeCapped.Any (Party Key Checks)
open RimeEarned.AnySet (Request Purses party step turned after)
open RimeEarned.AnySet.Run (States look look_eq erased take_leaves true_of read_set read_append who_set respond_cases Midway)
variable {G : Sharing} {U : Type} {pr : Price} {D : Any.Draws G} {late : Bool} {a : Rho × Mat} {key : Key G} {checks : Checks G}

def tkOf : Any.Session G → Option Dig
  | .opened s => some s.tk | .refined s => some s.tk | .revealed s => some s.tk | .flagged s _ => some s.tk | _ => none
def tk (l : States G) (h : ℕ) : Option Dig := tkOf (look l h)
def Inv (pr : Price) (s : Any.State G) (p : Purses G U) (t : Party G → Tale G.ρ.K) : Prop :=
  Tied pr Prod.fst (s.sessions.map Prod.fst) (tk s.sessions) (fun i => (s.books i).att) (fun i => (s.books i).res) p t
variable {s : Any.State G} {p : Purses G U} {t : Party G → Tale G.ρ.K} {h : ℕ} {u : Party G × U} {v : Any.Session G}
theorem Inv.at (c : Inv pr s p t) (o : p.Owns h u) : ∃ v, s.sessions[h]? = some (u.1, v) := by
  have := c.party o
  rw [List.getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨⟨i, v⟩, e, rfl⟩ := this
  exact ⟨v, e⟩
theorem read_update {β : Type} (f : Books G.ρ → β) (b : Party G → Books G.ρ) (i b') : (fun l => f (update b i b' l)) = update (fun l => f (b l)) i (f b') :=
  funext fun l => apply_update (fun _ => f) b i b' l
/-- The state after a step on h. -/
theorem Inv.set {s' : Any.State G} {p' : Purses G U} {t' i v' b} (c : s.sessions[h]? = some (i, v)) (e : s'.sessions = s.sessions.set h (i, v'))
    (e' : s'.books = update s.books i b) (k : Tied pr Prod.fst (s.sessions.map Prod.fst) (update (tk s.sessions) h (tkOf v'))
      (update (fun l => (s.books l).att) i b.att) (update (fun l => (s.books l).res) i b.res) p' t') : Inv pr s' p' t' := by
  unfold Inv
  rw [e, e', show tk (s.sessions.set h (i, v')) = _ from read_set tkOf c _, who_set c, read_update (·.att), read_update (·.res)]
  exact k
theorem Inv.erased (k : Inv pr s p t) {i} (c : s.sessions[h]? = some (i, v)) : Inv pr (erased s h i v) p t :=
  Inv.set c rfl rfl (by simp only [Books.closed, update_eq_self]; exact k.erase h)
theorem Inv.moved (k : Inv pr s p t) {i} (c : s.sessions[h]? = some (i, v)) {s' : Any.State G} {v'} (e : s'.sessions = s.sessions.set h (i, v'))
    (b : s'.books = update s.books i (s.books i)) (f : tkOf v' = tkOf v) : Inv pr s' p t :=
  Inv.set c e b (by rw [f, ← look_eq c, ← tk, update_eq_self, update_eq_self, update_eq_self]; exact k)

theorem keep_step (k : Inv pr s p t) (m : Any.Move G) (e : turned D p u m = none) :
    Leaves (fun r => Inv pr r.2 (after pr D p u m r.1) t) (step D late a key checks m s) := by
  cases m with
  | hash y => exact leaves_map (leaves_all (fun _ => k) _)
  | ask c => exact leaves_map (leaves_all (fun _ => k) _)
  | deal rest => show Inv pr (Prod.snd (ite _ _ _)) p t; split_ifs <;> exact k
  | name gid => show Inv pr (ite _ _ _) p t; split_ifs <;> exact k
  | commit i =>
    obtain rfl : i = u.1 := true_of e
    show Leaves _ ((s.gid.filter _).elim _ _)
    cases s.gid.filter fun _ => u.1 ∉ G.C.1 with
    | none => exact k
    | some gid =>
      refine leaves_map (leaves_all (fun r => ?_) _)
      cases r with
      | none => simpa [Inv, AnySet.after] using k
      | some r =>
        have := Tied.born k u
        simpa [Inv, AnySet.after, show tk (s.sessions ++ [(u.1, .committed r.2)]) = tk s.sessions from read_append tkOf _ rfl] using this
  | «open» h S list sums =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := k.at o
    rw [AnySet.step]
    refine take_leaves c (k.erased c) ?_
    cases v with
    | committed v =>
      refine yields_any _ fun gid => yields_any _ fun _ => yields_any _ fun vw => yields_pure (Inv.set c rfl rfl ?_)
      simp only [Books.drawn, Books.opened, update_eq_self]
      exact Tied.opened k o (by rw [tk, look_eq c]; rfl) _
    | _ => exact yields_failure
  | refine h sds es =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := k.at o
    show Leaves _ (Any.answer D a key (.refine h sds es) s)
    rw [Any.answer]
    refine take_leaves c (k.erased c) ?_
    cases v with
    | opened v =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun r => r.2.tk = v.tk) ?_ fun r hr =>
        yields_pure (by refine k.moved (v' := .refined r.2) c ?_ ?_ (congrArg some hr) <;> rfl))
      exact yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_pure rfl
    | _ => exact yields_failure
  | reveal h msg live =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := k.at o
    show Leaves _ (Any.answer D a key (.reveal h msg live) s)
    rw [Any.answer]
    refine take_leaves c (k.erased c) ?_
    cases v with
    | refined v =>
      refine yields_any _ fun gid => yields_bind (yields_mono (P := fun r => r.2.tk = v.tk) ?_ fun r hr =>
        yields_pure (by refine k.moved (v' := .revealed r.2) c ?_ ?_ (congrArg some hr) <;> rfl))
      exact yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_pure rfl
    | _ => exact yields_failure
  | sign h sds tags =>
    have o : p.Owns h u := true_of e
    obtain ⟨v, c⟩ := k.at o
    show Leaves _ (Any.answer D a key (.sign h sds tags) s)
    rw [Any.answer]
    refine take_leaves c (k.erased c) ?_
    cases v with
    | revealed v =>
      exact yields_any _ fun gid => yields_any _ fun r => yields_pure (by refine k.moved (v' := .flagged v.toOpened r) c ?_ ?_ rfl <;> rfl)
    | _ => exact yields_failure
  | respond h j => exact nomatch e
  | expire h =>
    obtain ⟨v, c⟩ := k.at (true_of e : p.Owns h u)
    exact leaves_map (take_leaves c (k.erased c) yields_failure)

theorem tk_append (l : States G) (v : Party G × Any.Session G) : tk (l ++ [v]) = update (tk l) l.length (tkOf v.2) := funext fun k => by
  rcases lt_trichotomy k l.length with c | rfl | c
  · simp [tk, look, update_of_ne c.ne, List.getElem?_append_left c]
  · simp [tk, look]
  · rw [update_of_ne c.ne', tk, tk, look, look, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]
theorem keep {Proc Acct : Type} (m : Move G Proc Acct) (w : World G (Proc × Acct)) (k : Inv pr w.state w.purse w.tale) :
    Leaves (fun r => Inv pr r.2.state r.2.purse r.2.tale) (answer pr D late a key checks m w) := by
  cases m with
  | ask m =>
    refine leaves_map ?_
    cases m with
    | base u m =>
      rw [AnySet.party]
      cases e : turned D w.purse u m with
      | some no => exact k
      | none => exact leaves_map (keep_step k m e)
    | respond u h js =>
      by_cases o : w.purse.Owns h u
      swap; · rw [AnySet.party, if_pos o]; exact k
      by_cases n : w.purse.Short pr u js
      · rw [AnySet.party, if_neg (not_not.2 o), if_pos n]; exact k
      obtain ⟨v, c⟩ := k.at o
      rcases respond_cases (D := D) (late := late) (a := a) (key := key) (checks := checks) o n c with ⟨r, y, ready, rfl, m, e⟩ | ⟨-, e⟩
      · rw [e]
        refine leaves_map (leaves_mono (mapM_leaves (Midway.next c) js _ m) fun z m => ?_)
        have := Tied.pay k o (show tk _ h = some y.tk by rw [tk, look_eq c]; rfl) r.1 n
        have res : (z.2.books u.1).res = (w.state.books u.1).res + js.length := m.res
        unfold Inv
        simp only [told, c, Option.elim_some, token]
        rw [m.same.1, m.same.2.2.2, read_update (·.att), read_update (·.res), m.same.2.1, update_eq_self, res]
        exact this
      · rw [e]; exact k.erased c
    | copy u v => exact Tied.copy k u v
  | fork i q q' =>
    have fin : {c | 0 < w.purse.credit (i, q, c)}.Finite :=
      k.few.preimage (f := fun c => (i, q, c)) ((Prod.mk_right_injective i).comp (Prod.mk_right_injective q)).injOn
    have sub : {u : Party G × Proc × Acct | (u.1 = i ∧ u.2.1 = q') ∧ 0 < if u.1 = i ∧ u.2.1 = q' then w.purse.credit (i, q, u.2.2) else w.purse.credit u} ⊆
        (fun c => (i, q', c)) '' {c | 0 < w.purse.credit (i, q, c)} := fun u hu =>
      ⟨u.2.2, by simpa [hu.1] using hu.2, Prod.ext hu.1.1.symm (Prod.ext hu.1.2.symm rfl)⟩
    exact Tied.forked k i (fun u => u.1 = i ∧ u.2.1 = q') (fun u => if u.1 = i ∧ u.2.1 = q' then w.purse.credit (i, q, u.2.2) else w.purse.credit u) _
      (fun _ n => if_neg n) (fun _ e => e.1) (fun u => by split_ifs <;> exact k.top _) ((fin.image _).subset sub)
      ((Set.ncard_le_ncard sub (fin.image _)).trans (Set.ncard_image_le fin))
  | plant h q' =>
    show Inv pr (World.state (Option.elim _ _ _)) (World.purse (Option.elim _ _ _)) (World.tale (Option.elim _ _ _))
    rcases o : w.purse.owner[h]? with _ | u
    · exact k
    obtain ⟨v, c⟩ := k.at (u := u) o
    have len : w.purse.owner.length = w.state.sessions.length := by simpa using congrArg List.length k.own
    have := Tied.added k (u.1, q', u.2.2) (tk w.state.sessions h) (w.purse.sent h)
      (t' := update w.tale u.1 { w.tale u.1 with states := (w.tale u.1).states + 1 }) (fun y hy => ⟨h, k.party (u := u) o, hy⟩) (fun l => by
        rw [update_apply]; split_ifs with e
        · subst e; exact ⟨rfl, rfl, Nat.le_succ _⟩
        · exact ⟨rfl, rfl, le_rfl⟩) fun _ => by rw [update_self]; exact Nat.lt_succ_self _
    rw [List.length_map, tk, look_eq c] at this
    simp only [c, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, Inv, tk_append, List.map_append, List.map_cons, List.map_nil,
      planted, len]
    exact this
end CopiesAny
theorem countAny : CountAny := fun G pr _ Proc Acct _ _ _ _ _ B =>
  RimeCapped.Counts.leaves_mono (RimeCapped.Counts.leaves_serve (I := fun w : CopiesAny.World G (Proc × Acct) => CopiesAny.Inv pr w.state w.purse w.tale)
    CopiesAny.keep B Tied.start) fun _ t => Tied.within t
end EarnedProperties
