import Refine.MoulinMajority.Join.TakeOrder
open Common MoulinMajority
/-! # Parts of a step that send no message and store no share -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Refine.Moulin.Filing
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} {X : Tables}

def Still : Query → Prop | .trade _ | .store _ => False | _ => True
/-- The program neither trades nor stores. -/
inductive Quiet {α : Type} : Prog Query Query.Ans α → Prop
  | ret (a : α) : Quiet (.ret a)
  | draw {β : Type} {p : PMF β} {k : β → Prog Query Query.Ans α} : (∀ b, Quiet (k b)) → Quiet (.draw p k)
  | ask {q : Query} {k : q.Ans → Prog Query Query.Ans α} : Still q → (∀ a, Quiet (k a)) → Quiet (.ask q k)
theorem Quiet.bind {p : Prog Query Query.Ans α} (h : Quiet p) {f : α → Prog Query Query.Ans β} (hf : ∀ a, Quiet (f a)) :
    Quiet (p >>= f) := by
  induction h with
  | ret a => exact hf a
  | draw _ ih => exact .draw ih
  | ask s _ ih => exact .ask s ih
theorem Quiet.ends {p : Prog Query Query.Ans α} (h : Quiet p) : ∀ L, ∃ a L', next X p L = .done a L' ∧ L'.stored = L.stored := by
  induction h with
  | ret a => exact fun L => ⟨a, L, rfl, rfl⟩
  | draw _ ih => exact fun L => ih _ L
  | @ask q k s _ ih => intro L; cases q <;> first | exact s.elim | exact ih _ _

structure UP (p : Prg α) : Prop where out : Quiet p.run
theorem UP.pure (a : α) : UP (Pure.pure a : Prg α) := ⟨.ret _⟩
theorem UP.halt (h : Halt) : UP (Moulin.halt h : Prg α) := ⟨.ret _⟩
theorem UP.need (p : Prop) [Decidable p] (h : Halt) : UP (Moulin.need p h) := by unfold Moulin.need; split <;> exact ⟨.ret _⟩
theorem UP.query (q : Query) (h : Still q) : UP (Moulin.query q) := ⟨.ask h fun _ => .ret _⟩
theorem UP.bind {p : Prg α} {f : α → Prg β} (hp : UP p) (hf : ∀ a, UP (f a)) : UP (p >>= f) :=
  ⟨by rw [ExceptT.run_bind]; exact hp.1.bind fun a => by cases a; exacts [.ret _, (hf _).1]⟩
theorem UP.map {p : Prg α} {f : α → β} (hp : UP p) : UP (f <$> p) := by rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem UP.seq {p : Prg (α → β)} {q : Prg α} (hp : UP p) (hq : UP q) : UP (p <*> q) := by
  rw [seq_eq_bind_map]; exact hp.bind fun _ => hq.map
theorem UP.mapM {f : α → Prg β} {l : List α} (h : ∀ a, UP (f a)) : UP (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _
theorem UP.filterM {f : α → Prg Bool} {l : List α} (h : ∀ a, UP (f a)) : UP (l.filterM f) := by
  have aux : ∀ (l accept : List α), UP (List.filterAuxM f l accept) := by
    intro l
    induction l with
    | nil => exact fun _ => .pure _
    | cons a l ih => exact fun _ => (h a).bind fun _ => ih _
  exact (aux _ _).bind fun _ => .pure _
theorem UP.each {n : ℕ} {f : Fin n → Prg β} (h : ∀ i, UP (f i)) : UP (Common.each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _

theorem hashAt (w p) : UP (Moulin.hashAt w p) := .map (.query _ trivial)
theorem gAt (w p) : UP (Moulin.gAt w p) := .query _ trivial
theorem prfAt (k w p) : UP (Moulin.prfAt k w p) := .query _ trivial
variable (K : Kem) (H : Here G)
theorem tag (o w i j x) : UP (H.tag o w i j x) := .map (prfAt ..)
theorem arc (o i j) : UP (H.arc o i j) := by
  unfold Here.arc
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact gAt .. | exact prfAt ..
      | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each | apply UP.filterM
    | exact trivial | intro _ | split | dsimp only
theorem entry (b f) : UP (H.entry b f) := by
  unfold Here.entry
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact gAt ..
      | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each | apply UP.filterM
    | exact trivial | intro _ | split | dsimp only
theorem message (b) : UP (H.message b) := by
  unfold Here.message
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact entry .. | exact tag ..
      | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each | apply UP.filterM
    | exact trivial | intro _ | split | dsimp only
theorem spoiled (x) : UP (H.spoiled x) := by
  unfold Here.spoiled
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact tag ..
      | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each | apply UP.filterM
    | exact trivial | intro _ | split | dsimp only
theorem keyed (x) : UP (H.keyed K x) := by
  unfold Here.keyed
  repeat' first
    | with_reducible_and_instances first
      | exact UP.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact hashAt .. | exact prfAt ..
      | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each | apply UP.filterM
    | exact trivial | intro _ | split | dsimp only

/-! ## Parts of a step with a state -/
variable (X) in
/-- From the state H the part x neither trades nor stores, and a value comes with a state that meets Q. -/
def Leads (H : Here G) (x : Run G α) (Q : α → Here G → Prop) : Prop :=
  ∀ L, ∃ e L', next X (Run.prog x H) L = .done e L' ∧ L'.stored = L.stored ∧ ∀ a H', e = .ok (a, H') → Q a H'
variable {H}
theorem Leads.pure {a : α} {Q} (h : Q a H) : Leads X H (Pure.pure a : Run G α) Q :=
  fun L => ⟨_, L, rfl, rfl, fun _ _ e => by cases e; exact h⟩
theorem Leads.bind {x : Run G α} {f : α → Run G β} {P Q} (hx : Leads X H x P) (hf : ∀ a H', P a H' → Leads X H' (f a) Q) :
    Leads X H (x >>= f) Q := fun L => by
  obtain ⟨e, L', h1, h2, h3⟩ := hx L
  rw [next_run_bind, h1]
  rcases e with e | ⟨a, H'⟩
  · exact ⟨_, L', rfl, h2, nofun⟩
  · obtain ⟨e', L'', u1, u2, u3⟩ := hf a H' (h3 a H' rfl) L'
    exact ⟨e', L'', u1, u2.trans h2, u3⟩
theorem Leads.get_bind {f : Here G → Run G β} {Q} (hf : Leads X H (f H) Q) : Leads X H (get >>= f) Q := hf
theorem Leads.set_bind {H' : Here G} {f : PUnit → Run G β} {Q} (hf : Leads X H' (f ⟨⟩) Q) : Leads X H (set H' >>= f) Q := hf
theorem Leads.lift {p : Prg α} (h : UP p) : Leads X H (Moulin.lift p : Run G α) fun _ H' => H' = H := fun L => by
  obtain ⟨a, L', h1, h2⟩ := (h.map (f := (·, H))).1.ends (X := X) L
  refine ⟨a, L', by rw [run_lift]; exact h1, h2, fun b H' e => ?_⟩
  subst e
  obtain ⟨c, L₁, u1, -⟩ := h.1.ends (X := X) L
  rw [ExceptT.run_map, next_map, u1] at h1
  rcases c with c | c <;> cases h1
  rfl
theorem Leads.lift_bind {p : Prg α} (h : UP p) {f : α → Run G β} {Q} (hf : ∀ a, Leads X H (f a) Q) :
    Leads X H (Moulin.lift p >>= f) Q := (Leads.lift h).bind fun a _ e => e ▸ hf a
theorem Leads.halt (h : Halt) {Q : α → Here G → Prop} : Leads X H (Moulin.lift (Moulin.halt h)) Q := fun L => ⟨_, L, rfl, rfl, nofun⟩
theorem Leads.mono {x : Run G α} {P Q} (h : Leads X H x P) (e : ∀ a H', P a H' → Q a H') : Leads X H x Q := fun L =>
  let ⟨a, L', h1, h2, h3⟩ := h L; ⟨a, L', h1, h2, fun b H' u => e b H' (h3 b H' u)⟩
/-- After such a part the step has halted, or goes on from a state that meets P and a line with the same store. -/
theorem Leads.then {x : Run G α} {P} (h : Leads X H x P) (f : α → Run G β) (L : Line) :
    (∃ e L', next X (Run.prog (x >>= f) H) L = .done (.error e) L' ∧ L'.stored = L.stored) ∨
      ∃ a H' L', P a H' ∧ L'.stored = L.stored ∧ next X (Run.prog (x >>= f) H) L = next X (Run.prog (f a) H') L' := by
  obtain ⟨e, L', h1, h2, h3⟩ := h L
  rw [next_run_bind, h1]
  rcases e with e | ⟨a, H'⟩
  exacts [.inl ⟨e, L', rfl, h2⟩, .inr ⟨a, H', L', h3 a H' rfl, h2, rfl⟩]

/-- What a reply keeps of the state, and what it counts. -/
structure Took (H H' : Here G) : Prop where
  (t : H'.l.task = H.l.task) (party : H'.l.party = H.l.party) (attempts : H'.l.attempts = H.l.attempts) (n : H'.l.n = H.l.n + 1)
  (start : H'.l.start = H.l.start) (side : H'.l.runBelow = H.l.runBelow)
theorem keyed_link (H : Here G) (x) : ∀ L e L', next X (H.keyed K x).run L = .done (.ok e) L' → e.l = H.l := by
  intro L e L' h
  by_cases hc : ∀ z ∈ x.ps, K.ct z.2
  · have := ((keyed_ends X K H x L.host L ⟨rfl, rfl, rfl⟩).1 hc).2
    rw [h] at this; cases this; rfl
  · obtain ⟨L₁, u⟩ := (keyed_ends X K H x L.host L ⟨rfl, rfl, rfl⟩).2 hc
    have := u.2; rw [h] at this; cases this
theorem tail_leads (y : Landing G) : Leads X H (Here.takeTail K y) fun _ H' => ∃ tk, H'.l = { H.l with taken := tk } := by
  unfold Here.takeTail
  refine Leads.get_bind ?_
  dsimp only
  have h1 : Leads X H (lift (if y.n = 0 then H.keyed K y.x else pure H) : Run G _) fun a H' => a.l = H.l ∧ H' = H := fun L => by
    obtain ⟨e, L', u1, u2, u3⟩ := (Leads.lift (X := X) (H := H) (p := if y.n = 0 then H.keyed K y.x else pure H)
      (by split; exacts [keyed .., .pure _])) L
    refine ⟨e, L', u1, u2, fun a H' v => ⟨?_, u3 a H' v⟩⟩
    subst v
    rw [run_lift, ExceptT.run_map, next_map] at u1
    by_cases h0 : y.n = 0 <;> simp only [h0, if_true, if_false] at u1
    · rcases w : next X (H.keyed K y.x).run L with ⟨c | c, L₁⟩ | _ <;> rw [w] at u1 <;> cases u1
      exact keyed_link K H y.x L _ _ w
    · cases u1; rfl
  refine h1.bind fun a H' ⟨ea, eH⟩ => ?_
  refine Leads.lift_bind ?_ fun _ => Leads.lift_bind ?_ fun _ => Leads.lift_bind ?_ fun _ => Leads.set_bind (.pure ⟨_, by rw [ea]⟩)
  all_goals
    repeat' first
      | with_reducible_and_instances first
        | exact UP.pure _ | exact UP.halt _ | exact UP.need .. | apply UP.query | exact gAt .. | exact arc ..
        | apply UP.bind | apply UP.map | apply UP.seq | apply UP.mapM | apply UP.each | apply UP.filterM
      | exact trivial | intro _ | split | dsimp only
theorem tests_leads (c p : Bytes) {κ : Here G → Cut G → Finset (Party G) → Run G α} {Q}
    (h : ∀ x bad, H.l.cut c p = some x → Leads X H (κ H x bad) Q) : Leads X H (lTests c p κ) Q := by
  unfold lTests
  refine Leads.get_bind ?_
  dsimp only
  split
  · next x hx =>
    split
    · exact Leads.lift_bind (entry ..) fun _ => Leads.lift_bind (.need ..) fun _ => Leads.lift_bind (spoiled ..) fun _ => h _ _ hx
    · exact Leads.lift_bind (spoiled ..) fun _ => h _ _ hx
  · exact .halt _
theorem headRest_leads (c : Bytes) (x : Cut G) (bad) : Leads X H (headRest c H x bad) fun _ H' => H' = { H with l := headLink X c H x } := by
  intro L
  refine ⟨_, _, (headRest_ends X c H x bad L).2, ?_, ?_⟩ <;> unfold headOut <;> repeat' split
  all_goals first | rfl | (intro _ _ e; cases e <;> rfl)
theorem head0_leads (c p : Bytes) : Leads X H (Here.takeHead0 c p) fun _ H' => Took H H' :=
  tests_leads c p fun x bad _ => (headRest_leads c x bad).mono (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
theorem head0_count (c p : Bytes) : Leads X H (Here.takeHead0 c p) fun y _ => y.n = H.l.n :=
  tests_leads c p fun x bad _ L => by
    refine ⟨_, _, (headRest_ends X c H x bad L).2, ?_, ?_⟩ <;> unfold headOut <;> repeat' split
    all_goals first | rfl | (intro _ _ e; cases e <;> rfl)
/-- The tail of the third reply calls nothing. -/
theorem tail_third (y : Landing G) (H : Here G) (hn : y.n = 2) (L : Line) : ∃ z H',
    next X (Run.prog (Here.takeTail K y) H) L = .done (.ok (z, H')) L ∧ ∃ tk, H'.l = { H.l with taken := tk } := by
  unfold Here.takeTail
  simp only [hn, Nat.reduceEqDiff, false_and, if_false]
  exact ⟨_, _, rfl, _, rfl⟩
/-- The take of a reply sends nothing and stores nothing, and counts the reply. -/
theorem take0_leads (c p : Bytes) : Leads X H (Here.take0 K c p) fun _ H' => Took H H' := by
  rw [take_eq]
  refine (tests_leads c p (Q := fun _ H' => Took H H') fun x bad _ => (headRest_leads c x bad).mono ?_).bind
    fun y H' h => (tail_leads K y).mono ?_
  · rintro _ _ rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro _ H'' ⟨tk, e⟩
    exact ⟨by rw [e]; exact h.t, by rw [e]; exact h.party, by rw [e]; exact h.attempts, by rw [e]; exact h.n, by rw [e]; exact h.start,
      by rw [e]; exact h.side⟩
end Refine.Moulin.Filing
