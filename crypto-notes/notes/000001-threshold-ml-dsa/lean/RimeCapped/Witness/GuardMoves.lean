import RimeCapped.Witness.GuardBase
import RimeCapped.Witness.ControlBase
import RimeCapped.Witness.Apart
/-! # What each move keeps, and how many calls a session makes -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row Apart
variable {ρ : Row} {α β : Type} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {s : State ρ} {gid : Dig} {h : ℕ}

/-- A session holds the digests d at the place i, and the attempt j has the first part Y. -/
def Pinned (i : Fin ρ.T) (d : Dig × Dig) (j : Fin ρ.K) (Y : Vec 5 ℤ) : Session ρ → Prop
  | .committed v => (v.cm, v.cm') = d ∧ (v.y j).1 = Y | .opened v => v.list i = d ∧ (v.y j).1 = Y
  | .refined v => v.list i = d ∧ ∀ k ∈ v.kept j, k.y.1 = Y | .revealed v => v.list i = d ∧ ∀ k ∈ v.kept j, k.y.1 = Y
  | .flagged _ ready => ∀ r ∈ ready j, r.y.1 = Y | .gone => True
variable {d : Dig × Dig} {j : Fin ρ.K} {Y : Vec 5 ℤ}
/-- The state s' follows s: gid stays, the charged list only grows, and each session stays with what is pinned at the place i. -/
def Follows (i : Fin ρ.T) (s s' : State ρ) : Prop := s'.gid = s.gid ∧ s.books.charged <:+ s'.books.charged ∧
  ∀ h d j Y, h < s.sessions.length → Pinned i d j Y (s.sessions.getD h .gone) → h < s'.sessions.length ∧ Pinned i d j Y (s'.sessions.getD h .gone)
theorem Follows.refl (s : State ρ) : Follows i s s := ⟨rfl, List.suffix_rfl, fun _ _ _ _ a b => ⟨a, b⟩⟩
theorem follows_set {s' : State ρ} {g} (e : s'.gid = s.gid) (e' : s'.books.charged = s.books.charged) (e'' : s'.sessions = s.sessions.set h g)
    (k : ∀ d j Y, Pinned i d j Y (s.sessions.getD h .gone) → Pinned i d j Y g) : Follows i s s' := by
  refine ⟨e, e' ▸ List.suffix_rfl, fun h' d j Y lt p => ⟨by simpa [e''] using lt, ?_⟩⟩
  by_cases c : h = h'
  · subst c; simpa [e'', lt] using k d j Y p
  · simpa [e'', c] using p
theorem follows_none : Follows i s (s.took (β := β) h none).2 ∧ (s.took (β := β) h none).2.flagged = s.flagged :=
  ⟨follows_set rfl rfl rfl fun _ _ _ _ => trivial, rfl⟩
theorem took_ind {P : Option β × State ρ → Prop} {o} (n : P (s.took h none)) (k : ∀ r, o = some r → P (some r.1, r.2)) : P (s.took h o) := by
  cases o; exacts [n, k _ rfl]
theorem took_none {step : Session ρ → Step D (β × State ρ)} {u r} (e : s.sessions.getD h .gone = u) (f : step u = failure)
    (c : Can O.rel (s.take D h step) r) : r = s.took h none := (is_take O e (o := none) (f ▸ .pure _)).eq _ c
theorem effect {m r} (g : s.gid = some gid) (c : Can O.rel (answer D i a x m s) r) :
    Follows i s r.2 ∧ ((∀ h sds, m ≠ .sign h sds) → r.2.flagged = s.flagged) := by
  have fail {β : Type} {h} {step : Session ρ → Step D (β × State ρ)} {u r} {p : Prop} (e : s.sessions.getD h .gone = u) (f : step u = failure)
      (c : Can O.rel (s.take D h step) r) : Follows i s r.2 ∧ (p → r.2.flagged = s.flagged) :=
    took_none e f c ▸ ⟨follows_none.1, fun _ => rfl⟩
  cases m
  case hash => obtain ⟨_, -, rfl⟩ := can_map.1 c; exact ⟨.refl _, fun _ => rfl⟩
  case ask => obtain ⟨_, -, rfl⟩ := can_map.1 c; exact ⟨.refl _, fun _ => rfl⟩
  case deal => obtain rfl := can_pure.1 c; split_ifs <;> exact ⟨.refl _, fun _ => rfl⟩
  case name => obtain rfl := can_pure.1 c; rw [if_neg (by simp [g])]; exact ⟨.refl _, fun _ => rfl⟩
  case commit =>
    obtain ⟨_, _, -, rfl⟩ := can_answer_commit g c
    exact ⟨⟨rfl, List.suffix_rfl, fun h d j Y lt p => ⟨by simp; omega, by rwa [List.getD_append _ _ _ _ lt]⟩⟩, fun _ => rfl⟩
  case expire h => obtain ⟨_, k, rfl⟩ := can_map.1 c; exact fail rfl rfl k
  case «open» h list S =>
    have c' := c
    rw [answer] at c'
    rcases e : s.sessions.getD h .gone with u | _ | _ | _ | _ | _ <;> try exact fail e (by rfl) c'
    rw [(is_open O i a x g e list S).eq _ c]
    refine took_ind (P := fun r => Follows i s r.2 ∧ (_ → r.2.flagged = s.flagged)) ⟨follows_none.1, fun _ => rfl⟩ fun r k => ?_
    obtain ⟨t, rfl⟩ := Option.ite_none_right_eq_some.1 k |>.imp_right Option.some.inj
    exact ⟨follows_set rfl rfl rfl fun _ _ _ p => by rw [e] at p; exact ⟨t.1.trans p.1, p.2⟩, fun _ => rfl⟩
  case refine h sds es =>
    have c' := c
    rw [answer] at c'
    rcases e : s.sessions.getD h .gone with _ | u | _ | _ | _ | _ <;> try exact fail e (by rfl) c'
    rw [(is_answer_refine O i a x g e sds es).eq _ c]
    refine took_ind (P := fun r => Follows i s r.2 ∧ (_ → r.2.flagged = s.flagged)) ⟨follows_none.1, fun _ => rfl⟩ fun r k => ?_
    simp only [Ora.refine, Option.map_bind, Option.bind_eq_some_iff, Function.comp_def, Option.map_some, Option.some.injEq] at k
    obtain ⟨lows, -, rfl⟩ := k
    refine ⟨follows_set rfl rfl rfl fun _ j _ p => ?_, fun _ => rfl⟩
    rw [e] at p
    refine ⟨p.1, fun k hk => ?_⟩
    simp only [Ora.kept, Option.mem_def, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at hk
    obtain ⟨_, ⟨_, -, _, -, _, -, rfl⟩, rfl⟩ := hk
    exact p.2
  case reveal h msg live =>
    have c' := c
    rw [answer] at c'
    rcases e : s.sessions.getD h .gone with _ | _ | u | _ | _ | _ <;> try exact fail e (by rfl) c'
    rcases key : s.key with _ | t
    · exact fail e (by simp only [key]; rfl) c'
    rw [(is_reveal O i a x key e msg live).eq _ c]
    refine took_ind (P := fun r => Follows i s r.2 ∧ (_ → r.2.flagged = s.flagged)) ⟨follows_none.1, fun _ => rfl⟩ fun r k => ?_
    obtain ⟨-, rfl⟩ := Option.ite_none_right_eq_some.1 k |>.imp_right Option.some.inj
    exact ⟨follows_set rfl rfl rfl fun _ _ _ p => by rw [e] at p; exact p, fun _ => rfl⟩
  case sign h sds =>
    have c' := c
    rw [answer] at c'
    rcases e : s.sessions.getD h .gone with _ | _ | _ | u | _ | _ <;> try exact fail e (by rfl) c'
    rw [(is_answer_sign O i a x g e sds).eq _ c]
    refine ⟨took_ind (P := fun r => Follows i s r.2) follows_none.1 fun r k => ?_, fun n => absurd rfl (n h sds)⟩
    simp only [Ora.sign, Option.map_bind, Option.bind_eq_some_iff, Function.comp_def, Option.map_some, Option.some.injEq] at k
    obtain ⟨pads, -, rfl⟩ := k
    refine follows_set rfl rfl rfl fun _ j _ p v hv => ?_
    rw [e] at p
    simp only [Ora.ready, Option.mem_def, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨_, -, k, hk, _, -, rfl⟩ := hv
    exact p.2 k hk
  case respond h j =>
    have c' := c
    rw [answer] at c'
    rcases e : s.sessions.getD h .gone with _ | _ | _ | _ | ⟨f, ready⟩ | _ <;> try exact fail e (by rfl) c'
    rw [(is_respond O i a x e j).eq _ c]
    refine took_ind (P := fun r => Follows i s r.2 ∧ (_ → r.2.flagged = s.flagged)) ⟨follows_none.1, fun _ => rfl⟩ fun r k => ?_
    obtain ⟨v, -, k⟩ := Option.bind_eq_some_iff.1 k
    obtain ⟨-, rfl⟩ := Option.ite_none_right_eq_some.1 k |>.imp_right Option.some.inj
    exact ⟨⟨rfl, List.suffix_cons _ _, fun _ _ _ _ a b => ⟨a, b⟩⟩, fun _ => rfl⟩
theorem follows_run {p : Lead D α} {r} (g : s.gid = some gid) (c : Can O.rel (p.serve (answer D i a x) s) r) : Follows i s r.2 := by
  induction p generalizing s with
  | ret b => cases c; exact .refl _
  | draw μ k ih => obtain ⟨b, -, c⟩ := c; exact ih b g c
  | ask m k ih =>
    obtain ⟨u, c₁, c₂⟩ := can_bind.1 c
    have f := (effect g c₁).1
    have f' := ih _ (f.1.trans g) c₂
    exact ⟨f'.1.trans f.1, f.2.1.trans f'.2.1, fun h d j Y a b => f'.2.2 h d j Y (f.2.2 h d j Y a b).1 (f.2.2 h d j Y a b).2⟩
/-- Refine, Sign and Respond pass only on a state of the step before. -/
theorem refine_passes {sds es r u} (g : s.gid = some gid) (c : Can O.rel (answer D i a x (.refine 0 sds es) s) r) (k : r.2.sessions = [.refined u]) :
    ∃ v, s.sessions.getD 0 .gone = .opened v ∧ (O.C (.low gid i (sds i))).1 = (v.list i).1 := by
  have no : (s.took (β := Fin ρ.K → Option ρ.Fine) 0 none).2.sessions ≠ [.refined u] := by
    rcases hs : s.sessions with _ | _ <;> simp [State.took, hs]
  have c' := c
  rw [answer] at c'
  rcases e : s.sessions.getD 0 .gone with _ | v | _ | _ | _ | _ <;> try (cases took_none e (by rfl) c'; exact absurd k no)
  rw [(is_answer_refine O i a x g e sds es).eq _ c, Ora.refine] at k
  rcases lo : O.lows gid v.list sds with _ | w <;> rw [lo] at k
  · exact absurd k no
  exact ⟨v, rfl, by_contra fun n => by simpa [if_neg n] using congrFun (every_eq_some.1 lo) i⟩
theorem sign_passes {sds r} (g : s.gid = some gid) (c : Can O.rel (answer D i a x (.sign h sds) s) r) (k : r.2.flagged ≠ s.flagged) :
    ∃ v, s.sessions.getD h .gone = .revealed v ∧ (O.C (.high gid i (sds i))).1 = (v.list i).2 := by
  have c' := c
  rw [answer] at c'
  rcases e : s.sessions.getD h .gone with _ | _ | _ | v | _ | _ <;> try (cases took_none e (by rfl) c'; exact absurd rfl k)
  rw [(is_answer_sign O i a x g e sds).eq _ c, Ora.sign] at k
  rcases hi : O.highs gid v.list sds with _ | w <;> rw [hi] at k
  · exact absurd rfl k
  exact ⟨v, rfl, by_contra fun n => by simpa [if_neg n] using congrFun (every_eq_some.1 hi) i⟩
theorem respond_passes {z s'} (c : Can O.rel (answer D i a x (.respond h j) s) (some z, s')) : ∃ f ready, ∃ v ∈ ready j,
    s.sessions.getD h .gone = .flagged f ready ∧ z = v.y.1 + scale v.c (whole x).1 ∧ s'.books.charged = (v.I, v.c) :: s.books.charged := by
  have c' := c
  rw [answer] at c'
  rcases e : s.sessions.getD h .gone with _ | _ | _ | _ | ⟨f, ready⟩ | _ <;> try cases took_none e (by rfl) c'
  have := (is_respond O i a x e j).eq _ c
  rcases hv : ready j with _ | v <;> rw [hv] at this
  · cases this
  rw [Option.bind_some] at this
  split_ifs at this <;> cases this
  exact ⟨f, ready, v, hv, rfl, rfl, rfl⟩

/-! ## All calls -/
section
variable {Z : Type} {V : Z → Type} {o : Z → Bool} {n k : ℕ}
theorem calls_oeach' {f : Fin n → OptionT (Prog Z V) α} (c : ∀ i, (f i).run.Calls o k) : (each n f).run.Calls o (n * k) := by
  induction n with
  | zero => trivial
  | succ n ih => exact .mono (calls_obind (p := f 0) (c 0) fun _ =>
      calls_obind (b := 0) (p := each n fun i => f i.succ) (ih fun i => c i.succ) fun _ => trivial) (by ring_nf; omega)
end
theorem all_answer (hT : ρ.T ≤ 256) (hK : ρ.K ≤ 256) (m s) : (answer D i a x m s).Calls (fun _ => true) (1024 * true.toNat) := by
  have one (z) : (call z : Code D _).Calls (fun _ => true) 1 := .call_one _
  have ask (c) : (Code.ask D c).Calls (fun _ => true) 1 := one _
  have tk {β : Type} {h} {step : Session ρ → Step D (β × State ρ)} (k : ∀ u, (step u).run.Calls (fun _ => true) 1024) :
    (s.take D h step).Calls (fun _ => true) 1024 := (k _).map
  cases m <;> rw [answer]
  case hash => exact .mono (one _).map (by decide)
  case ask => exact .mono (one _).map (by decide)
  case deal => trivial
  case name => trivial
  case commit =>
    cases s.gid
    · trivial
    exact .mono (Prog.Calls.map (calls_lzero (.sample _ _) fun _ => calls_lbind (ask _) fun _ => calls_lbind (one _) fun _ =>
      calls_lbind (.each fun _ => (ask _).map) fun _ => calls_ozero (calls_need _) fun _ => calls_lbind (ask _) fun _ => calls_lbind (ask _) fun _ =>
      calls_lbind (b := 0) (ask _) fun _ => calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ => trivial)) (by simp; omega)
  case expire => exact Prog.Calls.map (tk fun _ => trivial)
  all_goals refine tk fun u => ?_; cases u <;> try trivial
  · exact .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0)
      (calls_ozero (calls_need _) fun _ => calls_lbind (b := 0) (ask _) fun _ => trivial) fun _ => trivial) (by decide)
  · refine .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0) (calls_obind
      (calls_oeach' fun _ => calls_lbind (b := 0) (ask _) fun _ => calls_ozero (calls_need _) fun _ => calls_need _) fun _ =>
      calls_lbind (b := 0) (.each (a := 2) fun _ => calls_ozero (calls_need _) fun e => calls_lbind (b := 1) (ask _) fun v => ?_) fun _ => calls_opure _)
      fun _ => trivial) (by omega)
    generalize places _ _ v e = z
    exact calls_ozero (calls_need _) fun _ => calls_lbind (b := 0) (ask _) fun _ => calls_ozero (calls_need _) fun _ => trivial
  · exact .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0) (calls_ozero (calls_need _) fun _ =>
      calls_lbind (b := 0) (.digest (fun _ => one _) _ _) fun _ => trivial) fun _ => trivial) (by decide)
  · exact .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0) (calls_obind
      (calls_oeach' fun _ => calls_lbind (b := 0) (ask _) fun _ => calls_ozero (calls_need _) fun _ => calls_need _) fun _ =>
      calls_lift (.each fun _ => calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ =>
        calls_lbind (.challengeOf (fun _ => one _) _ _) fun _ => calls_lbind (b := 0) (ask _) fun _ =>
          calls_ozero (calls_need _) fun _ => trivial)) fun _ => trivial) (by omega)
  · exact .mono (calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ => calls_opure (a := 0) _) (by decide)
theorem all_lone (hT : ρ.T ≤ 256) (hK : ρ.K ≤ 256) (r t msg e) : (lone D i r a t gid h msg e j).run.Calls (fun _ => true) (2 ^ 18) := by
  have z (m : Move ρ) : (call m : Lead D _).Calls (fun _ => true) 1 := .call_one _
  have q (c) : (ask D c).Calls (fun _ => true) 1 := z _
  have hh (y) : (hash D y).Calls (fun _ => true) 1 := z _
  have pl (A r j) : (placed D A r j).run.Calls (fun _ => true) 258 := .mono (calls_obind
    (calls_oeach' fun _ => calls_lbind (q _) fun _ => calls_need _) fun _ =>
      calls_lbind (q _) fun _ => calls_lbind (b := 0) (q _) fun _ => trivial) (by omega)
  have am (A r j) : (aimed D A r j).run.Calls (fun _ => true) 770 := .mono (calls_ozero (calls_need _) fun _ => calls_obind (pl _ _ _) fun _ =>
    calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ =>
    calls_obind (calls_oeach' fun _ => calls_lbind (q _) fun _ => calls_need _) fun _ =>
    calls_obind (b := 0) (calls_oeach' fun _ => calls_lbind (q _) fun _ => calls_need _) fun _ => trivial) (by omega)
  have bg (S) : (begin D i gid h S).run.Calls (fun _ => true) 514 := .mono (calls_obind (z .commit) fun _ =>
    calls_lbind (.each fun _ => (q _).bind fun _ => (q _).bind (b := 0) fun _ => trivial) fun _ =>
      calls_obind (b := 0) (z (.open ..)) fun _ => trivial) (by omega)
  exact .mono (calls_obind (bg _) fun _ => calls_obind (z (.refine ..)) fun _ => calls_lbind (b := ρ.K * (770 + 1) + (1 + (1 + 1))) (.digest hh _ _) fun _ =>
    calls_obind (calls_discard (calls_lift (.each fun _ => calls_obind (am _ _ _) fun _ => calls_discard (calls_lift (hh _))))) fun _ =>
    calls_obind (z (.reveal ..)) fun _ => calls_obind (z (.sign ..)) fun _ => z (.respond ..)) (by omega)
end RimeCapped.Wit
