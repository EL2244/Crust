import KeyMoves.Proof.LeadPaths
import KeyMoves.Statement.Lead

/-! # What a place keeps while others act -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {s s' s'' : State T} {tr : List (State T)} {x : Act T} {p m : ℕ} {n : Option ℕ}

/-- The act touches run `m` of the place `q`. -/
def Act.Touches (q : Place) (m : ℕ) : Act T → Prop
  | .hear p n .. | .openCoins p n _ | .takeTask p n _ | .disclose p n | .complain p n _ | .send p n | .roots p n _ | .accept p n _ | .deal p n
  | .bind p n .. | .openCoin p n _ | .combine p n _ | .commit p n .. | .openShare p n | .echoShare p n _ | .passOffset p n _ | .confirm p n
  | .store p n .. => q = p ∧ m = n
  | .restart p => q = p
  | _ => False
/-- The place at which the act removes a set-up or a sharing. -/
def Act.stops : Act T → Option Place
  | .erase p .. | .dropSetup p _ | .lose p _ => some p
  | _ => none
/-- The act removes nothing at the place `p`, and does not touch its run `n`. -/
def Spares (p : Place) (n : Option ℕ) (x : Act T) : Prop := x.stops ≠ some p ∧ ∀ m, n = some m → ¬ x.Touches p m
def Act.fault : Act T → Bool
  | .restart _ | .erase .. | .dropSetup .. | .lose .. => true
  | _ => false
theorem Free.spares {X : Type} {A : Cheats T X} {v : Invite T} {good num} (h : Free A v good num x = true) (f : A.faults = false ∨ x.fault = false) {j}
    (hj : j ∈ v.invited) (g : good j = true) : Spares (v.owner j) (num j) x := by
  cases x <;> simp only [Act.fault, reduceCtorEq, or_false] at f <;> simp only [Free, decide_eq_true_eq, f, Bool.false_eq_true, false_or] at h <;>
    simp only [Spares, Act.stops, Act.Touches, ne_eq, reduceCtorEq, not_false_eq_true, implies_true, and_self, Option.some.injEq, true_and, and_true] <;>
    first | exact h j hj g | exact fun m e ⟨a, b⟩ => h j hj g a.symm (b ▸ e) | exact fun m e a => h j hj g a.symm
/-- Run `m` of the place has ended. -/
def Dead (p m : ℕ) (s : State T) : Prop := (s.place p).runs m = none ∧ m < (s.place p).count

/-- What the place `p` keeps, with its run `n`. -/
structure Kept (p : Place) (n : Option ℕ) (s s' : State T) : Prop extends Before s s' where
  stays : (s'.place p).gone = (s.place p).gone
  run : ∀ m r, n = some m → (s.place p).runs m = some r → (s'.place p).runs m = some r
  setups : ∀ su y, (s.place p).setups su = some y → ∃ b, (s'.place p).setups su = some { y with admitted := y.admitted || b }
  rows : ∀ R y, (s.place p).rows.lookup R = some y → (s'.place p).rows.lookup R = some y
  dead : ∀ m, Dead p m s → Dead p m s'
theorem Kept.refl : Kept p n s s := ⟨.refl _, rfl, fun _ _ _ h => h, fun _ _ h => ⟨false, by simpa using h⟩, fun _ _ h => h, fun _ h => h⟩
theorem Kept.trans (a : Kept p n s s') (b : Kept p n s' s'') : Kept p n s s'' :=
  ⟨a.toBefore.trans b.toBefore, b.stays.trans a.stays, fun _ _ e h => b.run _ _ e (a.run _ _ e h),
    fun su y h => by obtain ⟨u, h⟩ := a.setups su y h; obtain ⟨w, h⟩ := b.setups su _ h; exact ⟨u || w, by simpa only [Bool.or_assoc] using h⟩,
    fun _ _ h => b.rows _ _ (a.rows _ _ h), fun _ h => b.dead _ (a.dead _ h)⟩
theorem Kept.none (a : Kept p n s s') : Kept p none s s' := { a with run := nofun }
theorem Kept.sits (a : Kept p n s s') {K j} (h : s.Sits D p K j) : s'.Sits D p K j := ⟨h.named, a.stays.trans h.gone, a.seat _ _ h.seat⟩
theorem Kept.member (a : Kept p n s s') {K j G} (h : s.Member D p K j G) : s'.Member D p K j G := ⟨a.sits h.toSits, a.gen _ _ h.gen⟩
theorem Kept.live (a : Kept p (some m) s s') {r} (h : s.Live D p m r) : s'.Live D p m r :=
  let ⟨K, j, b⟩ := h.sits; ⟨⟨K, j, a.sits b⟩, a.run _ _ rfl h.run⟩

theorem put_run {q y} (e : q = p → y.runs m = (s.place q).runs m) : ((s.put q y).place p).runs m = (s.place p).runs m := by
  rw [State.put_place]; split
  · subst p; exact e rfl
  · rfl
theorem Did.spares_run (d : Did D C k s x s') (a : x.stops ≠ some p) (b : ¬ x.Touches p m) (lt : m < (s.place p).count) :
    (s'.place p).runs m = (s.place p).runs m := by
  cases d <;> first
    | rfl
    | exact put_run fun _ => rfl
    | exact put_run fun e => update_of_ne (fun f => b ⟨e.symm, f⟩) ..
    | exact put_run fun e => (b e.symm).elim
    | exact put_run fun e => (a (e ▸ rfl)).elim
    | exact put_run fun e => update_of_ne (by subst e; omega) ..
theorem Did.spares_setup (hH : Injective D.H) (h : Trace D C k (s :: tr)) (d : Did D C k s x s') (a : x.stops ≠ some p) {su y}
    (e : (s.place p).setups su = some y) : ∃ b, (s'.place p).setups su = some { y with admitted := y.admitted || b } := by
  refine Or.elim (a := (s'.place p).setups = (s.place p).setups) ?_ (fun h => ⟨false, by simpa [h] using e⟩) id
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.setups) rfl) | exact put_or (·.setups) fun e => (a (e ▸ rfl)).elim | skip
  case accept q n list r K kind I su' live step invite _ _ name =>
    refine put_or (·.setups) fun e' => ⟨false, ?_⟩
    subst e'
    have seat := h.seat_of_run (.head live.run)
    have : su ≠ su' := by
      rintro rfl
      cases (h.setup_ok hH e seat).2.symm.trans (name ▸ h.accept_fresh hH live.run (by omega) list)
    simpa [this] using e
  case admit q kind L heard list K j y' su' _ _ setup _ =>
    refine put_or (·.setups) fun e' => ?_
    subst e'
    by_cases c : su = su'
    · subst c; cases e.symm.trans setup; exact ⟨true, by simp⟩
    · exact ⟨false, by simpa [c] using e⟩
theorem Did.spares_row (h : Trace D C k (s :: tr)) (d : Did D C k s x s') (a : x.stops ≠ some p) {R y} (hH : Injective D.H)
    (e : (s.place p).rows.lookup R = some y) : (s'.place p).rows.lookup R = some y := by
  refine Or.elim (a := (s'.place p).rows = (s.place p).rows) ?_ (fun h => h ▸ e) id
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.rows) rfl) | exact put_or (·.rows) fun e => (a (e ▸ rfl)).elim | skip
  case genesisFirst gen _ _ _ =>
    refine put_or (·.rows) fun e' => ?_
    subst e'
    obtain ⟨_, _, _, -, b, -⟩ := h.rows_stored hH (.head _) (mem_of_lookup e)
    cases gen.symm.trans b
  all_goals exact put_or (·.rows) fun e' => by subst e'; simp [State.withRow, List.lookup_append, e]
theorem Did.touched (d : Did D C k s x s') (a : x.Touches p m) (f : x.fault = false) : ∃ r, s.Live D p m r := by
  cases d <;> first | exact a.elim | (cases f; done) | (obtain ⟨rfl, rfl⟩ := a; first | exact ⟨_, ‹State.Live ..›⟩ | exact ⟨_, ⟨_, _, ‹State.Sits ..›⟩, ‹_›⟩)
theorem Did.dead (d : Did D C k s x s') (h : Dead p m s) : Dead p m s' := ⟨d.run_none h.1 h.2, h.2.trans_le (d.count p)⟩
theorem Did.kept (hH : Injective D.H) (h : Trace D C k (s :: tr)) (d : Did D C k s x s') (a : Spares p n x) : Kept p n s s' where
  toBefore := d.before
  stays := (d.gone p).resolve_right fun ⟨⟨_, _, _, e⟩, _⟩ => a.1 (e ▸ rfl)
  run m _ e b := (d.spares_run a.1 (a.2 m e) (h.run_lt (.head b))).trans b
  setups _ _ := d.spares_setup hH h a.1
  rows _ _ := d.spares_row h a.1 hH
  dead _ := d.dead

/-- The run has this form, or it has ended and `S` fails. -/
def Alive (D : Design T) (S : Prop) (p m : ℕ) (r : Run T) (s : State T) : Prop := s.Live D p m r ∨ ¬ S ∧ Dead p m s
/-- The run `n` of the place stays as it is, or it ends and `S` fails. -/
structure Lasts (D : Design T) (S : Prop) (p : Place) (n : Option ℕ) (s s' : State T) : Prop extends Before s s' where
  alive : ∀ m r, n = some m → Alive D S p m r s → Alive D S p m r s'
variable {S : Prop}
theorem Kept.lasts (a : Kept p n s s') : Lasts D S p n s s' := ⟨a.toBefore, fun m _ e => .imp (by subst e; exact a.live) (.imp_right (a.dead m))⟩
theorem Lasts.trans (a : Lasts D S p n s s') (b : Lasts D S p n s' s'') : Lasts D S p n s s'' :=
  ⟨a.toBefore.trans b.toBefore, fun _ _ e h => b.alive _ _ e (a.alive _ _ e h)⟩
theorem Alive.lasts {r} (h : Alive D S p m r s) (a : Lasts D S p (some m) s s') : Alive D S p m r s' := a.alive _ _ rfl h
theorem Alive.live {r} (h : Alive D S p m r s) (e : S) : s.Live D p m r := h.resolve_right (·.1 e)
theorem Dead.not_live {r} (h : Dead p m s) : ¬ s.Live D p m r := fun l => nomatch h.1.symm.trans l.run
theorem Did.lasts (h : Trace D C k (s :: tr)) (d : Did D C k s x s') (f : x.fault = true) (no : ¬ S) : Lasts D S p n s s' := by
  refine ⟨d.before, fun m r _ a => a.elim (fun ⟨⟨K, j, sits⟩, run⟩ => ?_) fun a => .inr ⟨no, d.dead a.2⟩⟩
  have lt := (h.run_lt (.head run)).trans_le (d.count p)
  have same {s₁ : State T} {y q} (e : s₁.place = (s.put q y).place) (a : y.runs = (s.place q).runs) (b : y.gone = (s.place q).gone)
      (c : y.seat = (s.place q).seat) : s₁.Live D p m r := ⟨⟨K, j, sits.named, e ▸ (put_keep (·.gone) b).trans sits.gone,
    e ▸ (put_keep (·.seat) c).trans sits.seat⟩, e ▸ (congrFun (put_keep (·.runs) a) m).trans run⟩
  have ends {s₁ : State T} {y q} (e : s₁.place = (s.put q y).place) (a : y.runs m = none) (lt : m < (s₁.place p).count) : Alive D S p m r s₁ := by
    by_cases c : p = q
    · subst c; exact .inr ⟨no, by rw [e, State.put_self, a], lt⟩
    · exact .inl ⟨⟨K, j, sits.named, by rw [e, State.put_ne _ c, sits.gone], by rw [e, State.put_ne _ c, sits.seat]⟩, by rw [e, State.put_ne _ c, run]⟩
  cases d <;> try cases f
  case dropSetup | lose => exact .inl (same rfl rfl rfl rfl)
  case restart | erase => exact ends rfl rfl lt

end KeyMoves
