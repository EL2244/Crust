import NistP.Small.Across.Room
import NistP.Small.Across.StandsTwo
/-! # The crossing where the text calls two symbols, each at its own entry -/
namespace NistP.Small.Across
open Isa NistP.Edge NistP.Edge.Sym Text

section
variable {P : Program} {Y Y' : Outside} {s s' : String} {F F' : Func}

theorem ran_swap (ne : s ≠ s') {g a m v m'} (h : Edge.Ran ((P.with s F).with s' F') Y g a m v m') : Edge.Ran ((P.with s' F').with s F) Y g a m v m' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨n, h⟩ := runs_iff.1 h
  have same (f) : ((P.with s F).with s' F').funcs.lookup f = ((P.with s' F').with s F).funcs.lookup f := by
    simp only [lookup_with]; cases P.funcs.lookup f <;> by_cases a : f = s <;> by_cases b : f = s' <;> simp_all
  have like := Like.run' (bad := fun _ => false) (P := (P.with s F).with s' F') (P' := (P.with s' F').with s F) (Y := Y) (Y' := Y) (fun f _ => by
    cases e : ((P.with s F).with s' F').funcs.lookup f
    exacts [.inr fun _ _ _ => like_outside e (same f ▸ e) fun _ _ _ _ z => ⟨z, plain_none _, clean_none _⟩, .inl ⟨_, rfl, same f ▸ e, avoids_none _⟩]) n g a rfl fun _ _ => plain_none _
  obtain ⟨t, e⟩ := (like _ _ _ _ _ _ _ (fun _ _ => plain_none _) (clean_none _) h).2.2.2 []
  exact ⟨t, runs_iff.2 ⟨n, e⟩⟩

theorem replace_both (code : P.funcs.all (avoids own ·.2.body)) (named : ∀ f a m r, Y f a m = some r → own f)
    (same : ∀ f, P.funcs.lookup f = none → f = s ∨ f = s' → ∀ a m v m', Clean own m → Edge.Ran ((P.with s F).with s' F') Y f a m v m' → Y' f a m = some (v, m') ∧ Plain own v ∧ Clean own m')
    {g a m v m'} (hg : own g = false) (ha : ∀ x ∈ a, Plain own x) (hm : Clean own m) (h : Edge.Ran ((P.with s F).with s' F') Y g a m v m') : Edge.Ran P Y' g a m v m' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨n, h⟩ := runs_iff.1 h
  have like := Like.run' (bad := own) (P := (P.with s F).with s' F') (P' := P) (Y := Y) (Y' := Y') (fun f hf => ?_) n g a hg ha
  · obtain ⟨t, e⟩ := (like _ _ _ _ _ _ _ (fun _ z => by simp at z) hm h).2.2.2 []
    exact ⟨t, runs_iff.2 ⟨n, e⟩⟩
  cases e : P.funcs.lookup f with
  | some G =>
    obtain ⟨l, _, z, -⟩ := List.lookup_eq_some_iff.1 e
    exact .inl ⟨G, by rw [lookup_with, lookup_with, e]; rfl, rfl, List.all_eq_true.1 code (f, G) (z ▸ List.mem_append_right _ (.head _))⟩
  | none =>
    refine .inr fun n a _ => ?_
    by_cases c : f = s ∨ f = s'
    · intro v m s r v' m' s' p q k
      obtain ⟨rfl, w, rfl, ran⟩ := ran_of_run k
      obtain ⟨x, y, z⟩ := same f e c _ _ _ _ q ran
      exact ⟨y, p, z, fun t => ⟨_, by rw [run_none e, x]; rfl⟩⟩
    · exact like_outside (by rw [lookup_with, lookup_with, e, if_neg (not_or.1 c).1, if_neg (not_or.1 c).2]; rfl) e fun m _ _ _ z => by rw [named f a m _ z] at hf; cases hf
end

variable {env : Isa.Core.Env} {p : Isa.Core.Program} {As} {S : ℕ} {control place Y more}

/-- Programs that call the routines for public numbers -/
def opens (l : List ℕ) : Bool := Run.opens { prog := l, consts := [] }

theorem ForeignOn.both {pick : Handed → Prop} {e e' s s'} {stack : List ℕ → ℕ → ℕ} (h : ForeignOn (fun x => pick x ∧ opens x.prog = false) env p e S As s more control place Y)
    (h' : ForeignOn (fun x => pick x ∧ opens x.prog = true) env p e' S As s' more control place Y) (r : ∀ x, pick x → 0 < stack x.prog x.n ∧ stack x.prog x.n ≤ S ∧ (S - stack x.prog x.n) % 16 = 0) :
    ForeignAt pick env p (if opens · then e' else e) stack As (if opens · then s' else s) more control (fun x => ((place x).1, raised p (S - stack x.prog x.n) (place x).2)) Y := fun x m pr w t a b o ho i => by
  cases z : opens x.prog
  · simpa only [z, Bool.false_eq_true, if_false] using h.less (fun x q => r x q.1) x m pr w t a b o ⟨ho, z⟩ i
  · simpa only [z, if_true] using h'.less (fun x q => r x q.1) x m pr w t a b o ⟨ho, z⟩ i

variable [Routines] [Paces] {call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free : List ℕ} {rest : Option ℕ} {P : Program} {a n e e' : ℕ} {s s' : String} {stack : List ℕ → ℕ → ℕ}

/-- The calls of s with the programs of D that do not open begin at e, those of s' with the others at e'. -/
def Twofold (D : Dump) (free : List ℕ) (env : Isa.Core.Env) (p : Isa.Core.Program) (e e' S : ℕ) (As : List Abi) (s s' : String) (more : List Edge.Val) (control : W) (place : Handed → Abi × (ℕ → W)) (Y : Outside) : Prop :=
  ForeignOn (fun x => Asked D free x ∧ opens x.prog = false) env p e S As s more control place Y ∧ ForeignOn (fun x => Asked D free x ∧ opens x.prog = true) env p e' S As s' more control place Y

def shut (D : Dump) (a n : ℕ) : Bool := (runsFor D a (min n D.form.size)).all (!·.2.opens)

omit [Routines] [Paces] in
theorem went {runs : List (ℕ × Run)} {l} {Q : Prop} (k : runs.all (!·.2.opens)) (h : l = [256] ∧ Q ∨ ∃ x ∈ runs, l = x.2.prog) : (if opens l then s' else s) = s :=
  if_neg (h.elim (fun h => h.1 ▸ by decide) fun ⟨x, hx, z⟩ => by simpa [z, opens, Run.opens] using List.all_eq_true.1 k x hx)

variable (M : AssemblyAt env p As (if opens · then e' else e) stack call C D R X free) (r : roomy D stack S)
include M r

theorem across_shut (h : Twofold D free env p e e' S As s s' (rest.toList.map .int) control place Y) (k : shut D a n) (q : ready D s P a n) :
    ∃ Z f J, Obeys Z C D R X f ∧ Leaves Z D J control ∧ P.funcs.lookup s = none ∧ P.funcs.all (avoids own ·.2.body) ∧ own (Text.entry D a n).name = false ∧ (∀ g x m r, Z g x m = some r → own g) ∧
      ∀ x m v m', Clean own m → Edge.Ran (P.with s (stand (runsFor D a (min n D.form.size)) free rest)) Z s x m v m' → Y s x m = some (v, m') ∧ Plain own v ∧ Clean own m' := by
  obtain ⟨f, J, c, l, d⟩ := foreign_does_at M (fun _ a => a) (h.1.both h.2 (roomy_elim r))
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true'] at q
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, -⟩ := q
  have rs := runs_of (D := D) (a := a) (Nat.min_le_right n _)
  have new : P.funcs.lookup s = none := by
    simp only [unnamed, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at r2; exact r2.1.1
  refine ⟨strict D f J control, f, J, (strict_obeys c l).1, (strict_obeys c l).2, new, r3, r4, fun _ _ _ _ e => (strict_named e).own, fun x m v m' cl e => ?_⟩
  obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := stand_does r1 r2 rs (fun i hi y => (c i hi y).2) l e
  obtain ⟨_, z, y⟩ := d _ (by rintro e; simp [e, fine] at r1) rs _ _ _ _ _ _ _ _ _ q
  exact ⟨went (s := s) (s' := s') k z ▸ y, q.clean cl⟩

theorem Stands.crossed_shut (h : Twofold D free env p e e' S As s s' (rest.toList.map .int) control place Y) (k : shut D a n) (z : Stands C D R X s free rest P a n) : AnswersFrom Y C D X P a n :=
  let ⟨Z, f, J, o, l, new, code, nm, named, same⟩ := across_shut M r h k z.1
  answers_from new code same named nm (z.2 Z f J control o l)

theorem Drops.crossed_shut {but} (h : Twofold D free env p e e' S As s s' (rest.toList.map .int) control place Y) (k : shut D a n) (z : Drops C D s free rest P a n but) :
    ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) but :=
  let ⟨Z, f, J, o, l, new, code, nm, named, same⟩ := across_shut M r h k z.1
  forgets_from new code same named nm (z.2 R X Z f J control o l)

theorem Clears.crossed_shut (Z : Silent env p As call D) (bl : Blind D place) (h : Twofold D free env p e e' S As s s' (rest.toList.map .int) control place Y) (k : shut D a n) (z : Clears C D s free rest P a n) :
    ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) fun _ => false := by
  obtain ⟨f, J, c, l, d⟩ := foreign_quiet_at M Z (place := fun x => ((place x).1, raised p (S - stack x.prog x.n) (place x).2)) (fun i hi q x x' e e' z k => by
    simp only [Prod.mk.injEq] at z
    simp only [bl i hi q x x' e e' (by simp only [z]) k, e, e', z]) (fun _ a => a) (h.1.both h.2 (roomy_elim r))
  obtain ⟨q, z⟩ := z
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true'] at q
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, -⟩ := q
  have rs := runs_of (D := D) (a := a) (Nat.min_le_right n _)
  have new : P.funcs.lookup s = none := by
    simp only [unnamed, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at r2; exact r2.1.1
  refine forgets_from new r3 (fun x m v m' cl e => ?_) (fun _ _ _ _ e => (strict_named e).own) r4 (z R X _ f J control (strict_obeys c l).1 (strict_obeys c l).2)
  obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := quiet_does r1 r2 rs (fun i hi y => (c i hi y).2) l e
  obtain ⟨_, z, y⟩ := d _ (by rintro e; simp [e, fine] at r1) rs _ _ _ _ _ _ _ _ _ q
  exact ⟨went (s := s) (s' := s') k z ▸ y, q.clean cl⟩

/-- STATUS: a text that answers with the two stand-ins answers without them, if the calls of each symbol are runs of a machine that is proved, from its entry. -/
theorem StandsTwo.crossed (h : Twofold D free env p e e' S As s s' (rest.toList.map .int) control place Y) (no : ∀ x : Handed, ¬ x.Fits (wipeRun D) free) (z : StandsTwo C D R X s s' free rest P a n) :
    AnswersFrom Y C D X P a n := fun ι d k h' x y r' t valid st m args w cl ld I pw g => by
  obtain ⟨f, J, c, l, does⟩ := foreign_does_at M (fun _ a => a) (h.1.both h.2 (roomy_elim r))
  obtain ⟨q, z⟩ := z
  simp only [readyTwo, Bool.and_eq_true, Bool.not_eq_true'] at q
  obtain ⟨⟨⟨⟨⟨⟨f1, f2⟩, u1⟩, u2⟩, code⟩, nm⟩, -⟩ := q
  have rs (o : Bool) : ∀ e ∈ (runsFor D a (min n D.form.size)).filter (·.2.opens == o), e.1 ∈ reach D ∧ e.2 = D.runOf e.1 := fun e he => runs_of (Nat.min_le_right n _) e (List.mem_filter.1 he).1
  have ne : s ≠ s' := by
    rintro rfl
    simp only [unnamed, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none, lookup_with] at u1
    simpa using u1.1.1
  have go (o : Bool) {j} (z : j = [256] ∧ (∃ x : Handed, x.Fits (wipeRun D) free) ∨ ∃ e ∈ (runsFor D a (min n D.form.size)).filter (·.2.opens == o), j = e.2.prog) : opens j = o :=
    z.elim (fun ⟨_, x, F⟩ => (no x F).elim) fun ⟨_, he, e⟩ => e ▸ beq_iff_eq.1 (List.mem_filter.1 he).2
  obtain ⟨o, out, ⟨v, m', ran, gv⟩, rest⟩ := z _ f J control (strict_obeys c l).1 (strict_obeys c l).2 ι d k h' x y r' t valid st m args w ld I pw g
  refine ⟨o, out, ⟨v, m', replace_both code (fun _ _ _ _ e => (strict_named e).own) (fun g _ hg x m v m' cl e => ?_) nm (plain_ins I) cl ran, gv⟩, rest⟩
  rcases hg with rfl | rfl
  · obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := stand_does f1 u1 (rs false) (fun i hi y => (c i hi y).2) l (ran_swap ne e)
    obtain ⟨_, z, y⟩ := does _ (fine_elim f1).1 (rs false) _ _ _ _ _ _ _ _ _ q
    exact ⟨by simpa only [go false z, Bool.false_eq_true, if_false] using y, q.clean cl⟩
  · obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := stand_does f2 u2 (rs true) (fun i hi y => (c i hi y).2) l e
    obtain ⟨_, z, y⟩ := does _ (fine_elim f2).1 (rs true) _ _ _ _ _ _ _ _ _ q
    exact ⟨by simpa only [go true z, if_true] using y, q.clean cl⟩

end NistP.Small.Across
