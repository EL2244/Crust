import Common.Threshold.Proof.Rounds.Cases
/-! # The computation with abort: a name gives blame -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {N : ℕ} {named : Bool} {s : ℕ}

theorem mail_self {τ O RO} {S : Scheme τ O RO} (u : Mail S) (d v) : update u d v d = v := update_self ..
theorem mail_ne {τ O RO} {S : Scheme τ O RO} (u : Mail S) {d e} (h : d ≠ e) (v) : update u e v d = u d := update_of_ne h _ _
abbrev nothing : (x : Empty) → (fun _ => Unit) x := fun x => x.elim
abbrev jointModel (N : ℕ) (named : Bool) : Model (joint N named) := .adaptive fun c => c.T - 1
/-- Inputs stay, and so does the end of a session. -/
def Grows (z z' : (joint N named).Shared) : Prop :=
  (∀ sid i, (z.1 sid i).isSome → (z'.1 sid i).isSome) ∧ ∀ sid v, z.2 sid = some v → z'.2 sid = some v
theorem Grows.refl (z : (joint N named).Shared) : Grows z z := ⟨fun _ _ h => h, fun _ _ h => h⟩
/-- An abort names a corrupt machine. -/
def Named (c : Config (joint N named)) : Prop := ∀ sid j, c.shared.2 sid = some (some j) → c.log.Corrupt j
/-- What a party reads once a session has ended. -/
def outOf (named : Bool) : Option (Fin N) → Option (Fin N) ⊕ Unit | none => .inr () | some j => .inl (if named then some j else none)
theorem ite_ind {α : Type} (P : α → Prop) {c : Prop} {_ : Decidable c} {a b : α} (h : c → P a) (h' : ¬ c → P b) : P (if c then a else b) := by
  split_ifs with q; exacts [h q, h' q]
theorem grows_input {_ : DecidableEq (Fin N)} (z : (joint N named).Shared) (sid i) {_ : Decidable (i ∈ (univ : Finset (Fin N)) ∧ z.1 sid i = none)} :
    let z' := (if i ∈ (univ : Finset (Fin N)) ∧ z.1 sid i = none then (update z.1 sid (update (z.1 sid) i (some ())), z.2) else z)
    Grows z z' ∧ z'.2 = z.2 ∧ (z'.1 sid i).isSome := by
  refine ite_ind (fun z' : (joint N named).Shared => Grows z z' ∧ z'.2 = z.2 ∧ (z'.1 sid i).isSome)
    (fun h => ⟨⟨fun a j q => ?_, fun _ _ q => q⟩, rfl, by simp⟩)
    fun h => ⟨.refl _, rfl, Option.isSome_iff_ne_none.2 fun q => h ⟨mem_univ _, q⟩⟩
  by_cases e : a = sid
  · subst e; by_cases e' : j = i <;> simp [e', q]
  · simpa [e] using q
theorem grows_end (z : (joint N named).Shared) {sid} (v) (h : z.2 sid = none) : Grows z (z.1, update z.2 sid (some v)) :=
  ⟨fun _ _ q => q, fun a w q => by rwa [show (_, update z.2 sid (some v)).2 a = z.2 a from
    update_of_ne (fun e => by rw [e, h] at q; cases q) _ _]⟩
theorem ideal_eff {bad who x z r} (h : r ∈ (fixed nothing ((joint N named).ideal bad who x z)).support) :
    Grows z r.2 ∧ ∀ sid j, r.2.2 sid = some (some j) → z.2 sid = some (some j) ∨ bad j := by
  have same : Grows z z ∧ ∀ sid j, z.2 sid = some (some j) → z.2 sid = some (some j) ∨ bad j := ⟨.refl _, fun _ _ => .inl⟩
  rcases x with (⟨sid, v⟩ | sid | ⟨sid, i⟩ | sid | ⟨sid, i⟩) | sid <;> cases who <;>
    obtain rfl := (Set.mem_singleton_iff.1 ((PMF.support_pure _).subset h)) <;> try exact same
  · next i => exact ⟨(grows_input z sid i).1, fun a j q => .inl ((congrFun (grows_input z sid i).2.1 a).symm.trans q)⟩
  · refine ite_ind (fun z' : (joint N named).Shared => Grows z z' ∧ ∀ sid j, z'.2 sid = some (some j) → z.2 sid = some (some j) ∨ bad j)
      (fun q => ⟨grows_end z _ q.2, fun a j e => .inl ?_⟩) fun _ => same
    by_cases e' : a = sid
    · subst e'; simp at e
    · simpa [e'] using e
  · refine ite_ind (fun z' : (joint N named).Shared => Grows z z' ∧ ∀ sid j, z'.2 sid = some (some j) → z.2 sid = some (some j) ∨ bad j)
      (fun q => ⟨grows_end z _ q.1, fun a j e => ?_⟩) fun _ => same
    by_cases e' : a = sid
    · subst e'; simp at e; exact .inr (e ▸ q.2.2)
    · exact .inl (by simpa [e'] using e)
theorem steps_eff {c c' : Config (joint N named)} {i run x y} (h : Steps nothing c i run x y c') :
    Grows c.shared c'.shared ∧ c'.shared.2 = c.shared.2 ∧ (∀ r, x = .inl (.sign r) → (c'.shared.1 run i).isSome) ∧
      (x = .inr () → y.1 = (c.shared.2 run).map (outOf named)) := by
  obtain ⟨-, -, k, -, st, z, h, rfl⟩ := h
  rcases x with (_ | _ | r | _ | _) | x <;> cases Set.mem_singleton_iff.1 ((PMF.support_pure _).subset h)
  rotate_left 2
  · exact ⟨(grows_input _ run i).1, (grows_input _ run i).2.1, fun _ _ => (grows_input _ run i).2.2, nofun⟩
  rotate_left 2
  · refine ⟨.refl _, rfl, nofun, fun _ => (if_neg (by simp)).trans ?_⟩
    congr 1; funext v; cases v <;> rfl
  all_goals exact ⟨.refl _, rfl, nofun, nofun⟩
variable {a b : Mail (joint N named) × Config (joint N named)}
theorem moves_eff (m : Moves nothing (releasing N named) s (jointModel N named) a b) :
    Grows a.2.shared b.2.shared ∧ (Named a.2 → Named b.2) := by
  have sf := m.suffix
  cases m with
  | foreign _ _ st | carry _ _ _ st | replay _ _ _ st =>
    exact ⟨(steps_eff st).1, fun n sid j q => sf.subset (n sid j ((steps_eff st).2.1 ▸ q))⟩
  | corrupt | refused => exact ⟨.refl _, fun n sid j q => sf.subset (n sid j q)⟩
  | ideal _ h => exact ⟨(ideal_eff h).1, fun n sid j q => ((ideal_eff h).2 sid j q).elim (n sid j) id⟩
theorem plays_eff (p : Plays nothing (releasing N named) s (jointModel N named) a b) :
    Grows a.2.shared b.2.shared ∧ (Named a.2 → Named b.2) := by
  induction p with
  | refl => exact ⟨.refl _, id⟩
  | tail _ m ih => exact ⟨⟨fun _ _ q => (moves_eff m).1.1 _ _ (ih.1.1 _ _ q), fun _ _ q => (moves_eff m).1.2 _ _ (ih.1.2 _ _ q)⟩,
      fun n => (moves_eff m).2 (ih.2 n)⟩
/-- The request `x` to party `d` is open and could run, was refused at a corrupt machine, or ran with a result that meets `P`. -/
def Stands' (x : Input (joint N named)) (P : (joint N named).Out × List (Note (JointTypes N)) → Config (joint N named) → Prop)
    (d : Fin N)
    (a : Mail (joint N named) × Config (joint N named)) : Prop :=
  a.1 d = some (x, none) ∧ (x.2.isLeft → ∀ t, ¬ a.2.log.Started d x.1 t) ∨ a.1 d = some (x, some none) ∧ a.2.log.Corrupt d ∨
    ∃ y, a.1 d = some (x, some (some y)) ∧ P y a.2
theorem Stands'.plays {x P d} {I : Config (joint N named) → Prop} (hl : x.1.unpair.1 = s)
    (hI : ∀ c c', I c → Grows c.shared c'.shared → I c') (keep : ∀ y c c', P y c → Grows c.shared c'.shared → P y c')
    (run : ∀ c y c', I c → Steps nothing c d x.1 x.2 y c' → P y c') (i : I a.2) (h : Stands' x P d a)
    (p : Plays nothing (releasing N named) s (jointModel N named) a b) : Stands' x P d b := by
  refine (Plays.keeps (I := fun a => I a.2 ∧ Stands' x P d a) (fun a b ⟨i, h⟩ m => ⟨hI _ _ i (moves_eff m).1, ?_⟩) p ⟨i, h⟩).2
  have rest : b.1 d = a.1 d → (∀ t, b.2.log.Started d x.1 t → a.2.log.Started d x.1 t ∨ a.1 d ≠ some (x, none)) → Stands' x P d b :=
    fun e st => h.imp (fun q => ⟨e ▸ q.1, fun l t z => (st t z).elim (q.2 l t) (· q.1)⟩) fun q => q.imp
      (fun q => ⟨e ▸ q.1, m.suffix.subset q.2⟩) fun ⟨y, q⟩ => ⟨y, e ▸ q.1, keep _ _ _ q.2 (moves_eff m).1⟩
  cases m with
  | foreign nl _ st =>
    refine rest rfl fun t ⟨o, n, z⟩ => .inl ?_
    rw [show _ = _ from st.events] at z
    rcases List.mem_cons.1 z with z | z
    · cases z; exact absurd hl nl
    · exact ⟨o, n, z⟩
  | replay na => exact absurd trivial na
  | corrupt => exact rest rfl fun t z => .inl ((started_corrupt _ _ _ _ _ _).1 z)
  | ideal => exact rest rfl fun t z => .inl z
  | @refused u c j r x' _ hu no =>
    by_cases e : d = j
    · subst e
      rcases h with ⟨q, q'⟩ | ⟨q, -⟩ | ⟨y, q, -⟩ <;> cases (show u d = _ from hu).symm.trans q
      exact .inr (.inl ⟨mail_self u _ _, not_not.1 fun z => no ⟨z, trivial, q'⟩⟩)
    · exact rest (mail_ne u e _) fun t z => .inl z
  | @carry u c j r x' y c' _ hu _ st =>
    by_cases e : d = j
    · subst e
      rcases h with ⟨q, -⟩ | ⟨q, -⟩ | ⟨y, q, -⟩ <;> cases (show u d = _ from hu).symm.trans q
      exact .inr (.inr ⟨y, mail_self u _ _, run _ _ _ i st⟩)
    · refine rest (mail_ne u e _) fun t ⟨o, n, z⟩ => .inl ?_
      rw [show _ = _ from st.events] at z
      rcases List.mem_cons.1 z with z | z
      · cases z; exact absurd rfl e
      · exact ⟨o, n, z⟩

/-- What holds between sessions. -/
def JointInv (s k : ℕ) (u : Mail (joint N named)) (l : List (Record (joint N named))) (c : Config (joint N named)) : Prop :=
  (∀ q ∈ l, q.verdict.key = none) ∧ Settled (releasing N named) s (l.flatMap (·.frames)) u c ∧ Named c ∧
    ∀ f ∈ l.flatMap (·.frames), f.input.1.unpair.2 < k
/-- What a session of all parties shows at its end. -/
def Shows (r : Record (joint N named)) (w : Log (joint N named)) : Prop :=
  r.verdict.key = none ∧ (∀ f ∈ r.verdict.found, ∃ c, f = ⟨{c}, true⟩ ∧ (w.Corrupt c ∨ r.Missed c)) ∧
    (r.verdict.sig = none → (∀ f ∈ r.frames, w.Clean f.card → f.Kept ∨ f.heard = none) → (∃ c, w.Clean c) →
      r.verdict.found ≠ [] ∨ ¬ named ∧ ∃ c, w.Corrupt c ∨ r.Missed c)
theorem joint_session {k u l c m} (I : JointInv s k u l c) : let t : Task (JointTypes N) := .sign ⟨(), N, univ, ()⟩ univ m
    Leads nothing (releasing N named) s (jointModel N named) t l ((releasing N named).lead () s t k) (u, [], c) fun x z =>
      (x.2 = k + 1 ∧ Named z.2.2 ∧ ∀ f ∈ z.2.1.flatten, f.input.1.unpair.2 = k) ∧ Shows ⟨t, z.2.1, x.1⟩ z.2.2.log := by
  intro t
  have mem : ∀ d, d ∈ t.parties := fun d => by simp [t, sign_parties]
  let x₁ : Input (joint N named) := (Nat.pair s k, .inl (.sign ⟨⟨(), N, univ, ()⟩, univ, m, ()⟩))
  let x₂ : Input (joint N named) := (Nat.pair s k, .inr ())
  have f₁ : ∀ d, (releasing N named).Fits s t (l.flatMap (·.frames)) d x₁ := fun d => ⟨mem d, by simp [x₁], fun y e => by
    cases e; exact ⟨⟨rfl, rfl, subset_rfl⟩, fun f hf _ q => absurd (I.2.2.2 f hf) (by simp [q, x₁])⟩⟩
  have s₁ : ∀ d, sent (releasing N named) s t l (fun _ => some x₁) [] d = some x₁ := fun d => sent_some.2 ⟨rfl, f₁ d⟩
  have s₂ : ∀ rs d, sent (releasing N named) s t l (fun _ => some x₂) rs d = some x₂ := fun rs d =>
    sent_some.2 ⟨rfl, mem d, by simp [x₂], nofun⟩
  simp only [t, ne_eq, not_true_eq_false, if_false]
  intro u₁ c₁ said₁ p₁
  have A : ∀ d, Stands' x₁ (fun _ c => (c.shared.1 x₁.1 d).isSome) d (u₁, c₁) := fun d => Stands'.plays (I := fun _ => True)
    (by simp [x₁]) (fun _ _ _ _ => trivial) (fun _ _ _ q g => g.1 _ _ q) (fun _ _ _ _ st => (steps_eff st).2.2.1 _ rfl) trivial
    (.inl ⟨opened_sent (s₁ d), fun _ => I.2.1.fresh (f₁ d)⟩) p₁
  set F₁ := framesOf (releasing N named) s t l (fun _ => some x₁) [] u₁ said₁ with hF₁
  have in₁ : ∀ f ∈ F₁, f.input = x₁ := fun f hf => by
    have := due_sub (mem_framesOf.1 hf).2.1
    rcases A f.card with ⟨q, -⟩ | ⟨q, -⟩ | ⟨_, q, -⟩ <;>
      exact (Prod.ext_iff.1 (Option.some.inj (this.symm.trans q))).1
  have gave : ∀ d, c₁.shared.1 x₁.1 d = none → c₁.log.Corrupt d ∨ ∃ f ∈ F₁, f.card = d ∧ ¬ f.Kept := fun d no => by
    obtain ⟨y, e, -, fr⟩ := frame_of_sent (said := said₁) (s₁ d) p₁
    rcases A d with ⟨q, -⟩ | ⟨-, q⟩ | ⟨_, -, q⟩
    · rw [show u₁ d = _ from q] at e; cases e; exact .inr ⟨_, fr, rfl, nofun⟩
    · exact .inl q
    · rw [no] at q; cases q
  have n₁ : Named c₁ := (plays_eff p₁).2 I.2.2.1
  show Leads _ _ _ _ _ _ (.ask (.net _) _) _ _
  rw [Leads, if_pos (show Blind _ from fun _ _ _ => rfl)]
  intro r hr
  have n₂ : Named { c₁ with shared := r.2 } := fun sid j q => ((ideal_eff hr).2 sid j q).elim (n₁ sid j) id
  have rel : r.2.1 = c₁.shared.1 ∧ (r.2.2 x₁.1 = none → ∃ d, r.2.1 x₁.1 d = none) := by
    obtain rfl := Set.mem_singleton_iff.1 ((PMF.support_pure _).subset hr)
    exact ite_ind (fun z : (joint N named).Shared => z.1 = c₁.shared.1 ∧ (z.2 x₁.1 = none → ∃ d, z.1 x₁.1 d = none))
      (fun _ => ⟨rfl, by simp [x₁]⟩)
      fun q => ⟨rfl, fun z => by_contra fun n => q ⟨fun i _ => Option.isSome_iff_ne_none.2 fun e => n ⟨i, e⟩, z⟩⟩
  show Leads _ _ _ _ _ _ (.ask (.net _) _) _ _
  rw [Leads, if_pos (show Blind _ from fun _ _ _ => rfl)]
  intro r' hr'
  obtain rfl := Set.mem_singleton_iff.1 ((PMF.support_pure _).subset hr')
  have fr₁ : ∀ {rs v f}, f ∈ F₁ → f ∈ Record.frames ⟨t, rs ++ [F₁], v⟩ := fun h => by simp [Record.frames, h]
  have why : ∀ j, r.2.2 x₁.1 = some (some j) ∨ r.2.1 x₁.1 j = none → c₁.log.Corrupt j ∨ ∃ f ∈ F₁, f.card = j ∧ ¬ f.Kept :=
    fun j q => q.elim (fun q => .inl (n₂ _ _ q)) fun q => gave j (rel.1 ▸ q)
  generalize hj : (if named ∧ (none : Option (Fin N)) = none then (r.2.2 (Nat.pair s k)).getD
    (if h : ∃ i, r.2.1 (Nat.pair s k) i = none then some h.choose else none) else none) = j
  cases j with
  | some j =>
    have : r.2.2 x₁.1 = some (some j) ∨ r.2.1 x₁.1 j = none := by
      split_ifs at hj with _ q
      all_goals cases e : r.2.2 (Nat.pair s k) <;> rw [e] at hj <;> try cases hj
      exacts [.inr q.choose_spec, .inl rfl, .inl rfl]
    refine ⟨⟨rfl, n₂, fun f hf => by rw [in₁ f (by simpa [after] using hf)]; simp [x₁]⟩, rfl, fun f hf => ⟨j, by simpa [quiet] using hf,
      (why j this).imp_right fun ⟨f, a, b⟩ => ⟨f, fr₁ (rs := [[], []]) a, b⟩⟩, fun _ _ _ => .inl (by simp [quiet])⟩
  | none =>
    have fine : r.2.2 x₁.1 = some none ∨ ¬ named ∧ ∃ j, c₁.log.Corrupt j ∨ ∃ f ∈ F₁, f.card = j ∧ ¬ f.Kept := by
      rcases e : r.2.2 x₁.1 with _ | _ | j
      · obtain ⟨d, q⟩ := rel.2 e
        refine .inr ⟨fun nm => ?_, d, why d (.inr q)⟩
        rw [if_pos ⟨nm, rfl⟩, show r.2.2 (Nat.pair s k) = none from e, dif_pos ⟨d, q⟩] at hj; cases hj
      · exact .inl rfl
      · refine .inr ⟨fun nm => ?_, j, why j (.inl e)⟩
        rw [if_pos ⟨nm, rfl⟩, show r.2.2 (Nat.pair s k) = _ from e] at hj; cases hj
    intro u₂ c₂ said₂ p₂
    have B : ∀ d, Stands' x₂ (fun y _ => r.2.2 x₁.1 = some none → y.1 = some (.inr ())) d (u₂, c₂) := fun d =>
      Stands'.plays (I := fun c => r.2.2 x₁.1 = some none → c.shared.2 x₁.1 = some none) (by simp [x₂])
        (fun _ _ i g q => g.2 _ _ (i q)) (fun _ _ _ q _ => q)
        (fun c _ _ i st q => by rw [(steps_eff st).2.2.2 rfl, show c.shared.2 x₂.1 = _ from i q]; rfl) id
        (.inl ⟨opened_sent (s₂ _ d), nofun⟩) p₂
    have fr := fun d => frame_of_sent (said := said₂) (s₂ _ d) p₂
    refine ⟨⟨rfl, (plays_eff p₂).2 n₂, fun f hf => ?_⟩, rfl, fun f hf => ?_, fun ns au ⟨d, cl⟩ => ?_⟩
    · simp only [after, List.flatten_cons, List.nil_append, List.flatten_nil, List.append_nil, List.mem_append] at hf
      rcases hf with hf | hf
      · have := due_sub (mem_framesOf.1 hf).2.1
        obtain ⟨y, e, -⟩ := fr f.card
        rw [e] at this; rw [show f.input = x₂ from (Prod.ext_iff.1 (Option.some.inj this)).1.symm]; simp [x₂]
      · rw [in₁ f hf]; simp [x₁]
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
      obtain ⟨y, e, h, fm⟩ := fr d
      have no : said₂ d = none := h ▸ (mem_filter.1 (mem_toList.1 hd)).2
      refine ⟨d, rfl, ?_⟩
      rcases B d with ⟨q, -⟩ | ⟨-, q⟩ | ⟨_, q, -⟩
      · rw [show u₂ d = _ from q] at e; cases e; exact .inr ⟨_, List.mem_append_left _ fm, rfl, nofun⟩
      · exact .inl q
      · rw [show u₂ d = _ from q] at e; cases e; exact .inr ⟨_, List.mem_append_left _ fm, rfl, by simp [Frame.Kept, no]⟩
    · rcases fine with rl | ⟨nn, j, q⟩
      · obtain ⟨y, e, h, fm⟩ := fr d
        refine .inl (List.ne_nil_of_mem (a := ⟨{d}, true⟩) (List.mem_map.2 ⟨d, mem_toList.2 (mem_filter.2 ⟨mem_univ _, h.trans ?_⟩), rfl⟩))
        refine (au _ (List.mem_append_left _ fm) cl).elim (fun kp => ?_) id
        rcases B d with ⟨q, -⟩ | ⟨-, q⟩ | ⟨y', q, o⟩
        · rw [show u₂ d = _ from q] at e; cases e; cases kp
        · exact absurd ⟨d, rfl, q⟩ cl.2
        · rw [show u₂ d = _ from q] at e; cases e
          have : said₂ d = some (some (.inr ())) := by rw [← o rl]; exact (Option.some.inj kp).symm
          rw [if_pos ⟨d, h.trans this⟩] at ns; cases ns
      · exact .inr ⟨nn, j, q.imp (p₂.suffix.subset ·) fun ⟨f, a, b⟩ => ⟨f, fr₁ (rs := [_, [], []]) a, b⟩⟩
theorem joint_zero (B : Cheaters (joint N named)) (C n)
    (P : ℕ → Log (joint N named) → Record (joint N named) → List (Record (joint N named)) → Prop → Prop)
    (h : ∀ (w : Log (joint N named)) r l d, (∀ q ∈ l, q.verdict.key = none) → r.task.Safe (jointModel N named) w → Authentic w (r :: l) →
      (r.verdict.found = [] ∧ (d ∨ ¬ (releasing N named).Due w.pub r.task ∨ ¬ r.task.Has {} fun _ => True) ∨
        (∃ h Q m, r.task = .sign h Q m ∧ h ≠ ⟨(), N, univ, ()⟩ ∧ r.verdict.found = quiet Q) ∨
        r.task.parties = univ ∧ Shows r w ∧ (∃ c, w.Clean c) ∧ (¬ d → r.verdict.sig = none)) → ¬ P B.name w r l d) :
    (releasing N named).adv B (jointModel N named) (.fixed nothing) C n
      (fun s => (releasing N named).goal s (jointModel N named) fun w r l d => pure (P s w r l d)) = 0 := by
  refine adv_zero B C n _ (JointInv B.name) (fun r hr => ?_)
    (fun _ _ _ _ i m => ⟨i.1, i.2.1.moves m, (moves_eff m).2 i.2.2.1, i.2.2.2⟩) fun k u l c t i => ?_
  · obtain rfl := Set.mem_singleton_iff.1 ((PMF.support_pure _).subset hr)
    exact ⟨nofun, Settled.start C _, nofun, nofun⟩
  have still : ∀ v : Verdict (JointTypes N), v.key = none → JointInv B.name k u (closing t l v (u, [], c)) c := fun v e =>
    ⟨fun q hq => (List.mem_cons.1 hq).elim (· ▸ e) (i.1 q), i.2⟩
  cases t with
  | sign h' Q m =>
    by_cases e : h' = ⟨(), N, univ, ()⟩
    · subst e
      by_cases e : Q = univ
      · subst e
        refine ((joint_session (m := m) i).and (Settled.leads (z := (u, [], c)) _ i.2.1)).mono fun x z ⟨⟨⟨a₁, a₂, a₃⟩, sh⟩, se⟩ =>
          ⟨⟨fun q hq => (List.mem_cons.1 hq).elim (· ▸ sh.1) (i.1 q), se, a₂, fun f hf => ?_⟩, fun safe au d hd =>
            h _ _ _ _ i.1 safe (au trivial) (.inr (.inr ⟨sign_parties .., sh, ?_, fun nd => ?_⟩))⟩
        · rw [a₁]; exact (List.mem_append.1 hf).elim (fun q => (a₃ f q).trans_lt k.lt_succ_self) fun q => (i.2.2.2 f q).trans k.lt_succ_self
        · by_contra no
          have := (safe.2.2 _ rfl).1.1
          rw [filter_true_of_mem (p := fun c => ¬ z.2.2.log.Clean c) fun c _ q => no ⟨c, q⟩] at this
          simp at this
        · cases q : x.1.sig with
          | none => rfl
          | some y => simp [Coordinator.done, q] at hd; exact absurd hd nd
      · simp only [ne_eq, not_true_eq_false, if_false, e, not_false_eq_true, if_true]
        refine ⟨still _ rfl, fun safe au d _ => h _ _ _ _ i.1 safe (au trivial) (.inl ⟨rfl, .inr (.inr fun q => e ?_)⟩)⟩
        exact eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using q.1 _ rfl))
    · simp only [ne_eq, e, not_false_eq_true, if_true]
      exact ⟨still _ rfl, fun safe au d _ => h _ _ _ _ i.1 safe (au trivial) (.inr (.inl ⟨_, _, _, rfl, e, rfl⟩))⟩
  | prepare h' Q => exact ⟨still _ rfl, fun safe au d hd => h _ _ _ _ i.1 safe (au trivial)
      (.inl ⟨rfl, .inl (by simpa [Coordinator.done] using hd)⟩)⟩
  | _ => exact ⟨still _ rfl, fun safe au d _ => h _ _ _ _ i.1 safe (au trivial) (.inl ⟨rfl, .inr (.inl fun q => q.2.2)⟩)⟩
theorem Shows.stands {r : Record (joint N named)} {w l} (h : Shows r w) (p : r.task.parties = univ) {f} (hf : f ∈ r.verdict.found) :
    (releasing N named).Stands s w r l 1 f := by
  obtain ⟨c, rfl, q⟩ := h.2.1 f hf
  exact stands_silent (p ▸ mem_univ _) (q.imp (fun q z => z.2 ⟨c, rfl, q⟩) .inr)
theorem quiet_stands {r : Record (joint N named)} {w l h Q m} (n : ∀ q ∈ l, q.verdict.key = none) (e : r.task = .sign h Q m)
    (ne : h ≠ ⟨(), N, univ, ()⟩) {c} (hc : c ∈ Q) : ¬ (releasing N named).Able s w r l c ∧ (releasing N named).Stands s w r l 1 ⟨{c}, true⟩ := by
  obtain ⟨t, rs, v⟩ := r
  cases e
  exact ⟨unable n ne hc, stands_silent (by rwa [sign_parties]) (.inr (.inl (unable n ne hc)))⟩
theorem pool_nonempty {w : Log (joint N named)} {t : Task (JointTypes N)} {h Q m} (e : t = .sign h Q m)
    (safe : t.Safe (jointModel N named) w) (has : t.Has {} fun _ => True) : Q.Nonempty := by
  subst e
  exact card_pos.1 (((Nat.zero_le _).trans_lt (safe.2.2 _ rfl).1.1).trans_le (by simpa using has.1 _ rfl))

theorem abort_unexplained (k : ℕ) : (releasing 2 false).adv aborting (jointModel 2 false) (.fixed nothing) {1} 1
    ((releasing 2 false).unexplained (jointModel 2 false) {} k) = 1 := by
  let t (_ : Unit) : Task (JointTypes 2) := .sign ⟨(), 2, univ, ()⟩ univ 0
  let lie (c : Fin 2) : Option (Option (joint 2 false).Out) := if c = 1 then some (some (some (.inl none))) else none
  have D : Driven (releasing 2 false) (jointModel 2 false) {1} t lie :=
    ⟨fun _ _ e => e, fun c o e => ⟨c, by by_contra n; simp [lie, mem_singleton.not.1 n] at e, rfl⟩, ⟨2, univ, ()⟩, univ,
      .inr ⟨_, 0, rfl, rfl, trivial⟩, subset_rfl, fun c _ => ⟨c, rfl⟩, by
        have : ({c ∈ (univ : Finset (Fin 2)) | Bad (joint 2 false) {1} () c} : Finset (Fin 2)) = {1} := by ext c; simp [Bad, eq_comm]
        simp only [Model.adaptive, Model.static]; rw [this]; simp⟩
  have mem : ∀ d, d ∈ (t ()).parties := fun d => by simp [t, sign_parties]
  have pre : ∀ {past ask b u} {c : Config (joint 2 false)} {y}, c.log.Corrupt 1 → y ∈ (guarded nothing (releasing 2 false) 0
      (jointModel 2 false) past (aborting.answer ask b) u c).support → ∃ z, (c.shared.2 (Nat.pair 0 0) = none ∨
        c.shared.2 (Nat.pair 0 0) = some (some 1) → z.2 (Nat.pair 0 0) = some (some 1)) ∧ y ∈ (guarded nothing (releasing 2 false) 0
          (jointModel 2 false) past ((stubborn 0 t lie).answer ask b) u { c with shared := z }).support := by
    intro past ask b u c y bad hy
    obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((guarded_ask (Move.ideal (S := joint 2 false) none
      (.inl (.abort (Nat.pair 0 0) 1))) (fun _ => (stubborn 0 t lie).answer ask b) u c) ▸ hy)
    simp only [Coordinator.guard] at ha
    rw [Pg.serve_map, Pg.serve_call, Model.answer, if_pos (by simp)] at ha
    obtain rfl := Set.mem_singleton_iff.1 ((PMF.support_pure _).subset ((PMF.pure_map _ _) ▸ (fixed_map _ _ _) ▸ ha))
    refine ⟨_, fun q => ?_, hy⟩
    exact ite_ind (fun z : (joint 2 false).Shared => z.2 (Nat.pair 0 0) = some (some 1)) (fun _ => by simp)
      fun n => q.resolve_left fun e => n ⟨e, mem_univ _, bad⟩
  refine stubborn_wins' aborting.answer D (fun _ v _ => v.sig = none ∧ v.found = []) (fun _ => True) (fun _ => trivial)
    (fun _ _ _ _ => trivial) (fun pub inj car b u c ⟨r, hr, ec⟩ eu B => ?_) _ fun r u c e v _ => goal_sure e.safe (fun _ => e.links)
      fun d hd => sure_pure ⟨e.due, e.has (P := fun _ _ => True) fun _ => ⟨fun x hx => by cases hx; simp, nofun⟩,
        by simp [Coordinator.done, e.task, t, v.1] at hd; simp [hd], by simp [v.2]⟩
  obtain rfl := Set.mem_singleton_iff.1 ((PMF.support_pure _).subset hr)
  simp only [t, ne_eq, not_true_eq_false, if_false]
  intro y₁ h₁
  obtain ⟨z₁, a₁, h₁⟩ := pre ((B.bad 1).2 (by simp)) h₁
  have B₁ := (Between.round inj car (z := (u, [], { c with shared := z₁ })) ⟨B.state, B.pub_eq, B.bad, B.steps, B.mail, B.within, B.frames⟩ h₁).1
  have g₁ := (plays_eff (plays_of_guarded _ _ _ _ h₁)).1.2 _ _ (a₁ (.inl (by rw [ec]; rfl)))
  show Runs _ _ _ _ _ _ (.ask (.net _) _) _ _ _
  rw [Runs, if_pos (show Blind _ from fun _ _ _ => rfl)]
  intro r hr
  have g₂ := (ideal_eff hr).1.2 _ _ g₁
  show Runs _ _ _ _ _ _ (.ask (.net _) _) _ _ _
  rw [Runs, if_pos (show Blind _ from fun _ _ _ => rfl)]
  intro r' hr'
  obtain rfl := Set.mem_singleton_iff.1 ((PMF.support_pure _).subset hr')
  have B₂ := (B₁.net r.2).net r.2
  dsimp only
  rw [if_neg (by simp)]
  intro y₂ h₂
  obtain ⟨z₂, a₂, h₂⟩ := pre ((B₂.bad 1).2 (by simp)) h₂
  have p₂ := plays_of_guarded _ _ _ _ h₂
  obtain ⟨B₃, H⟩ := Between.round inj car (z := (_, _, ⟨_, _, z₂⟩)) ⟨B₂.state, B₂.pub_eq, B₂.bad, B₂.steps, B₂.mail, B₂.within, B₂.frames⟩ h₂
  have s₂ : ∀ rs d, sent (releasing 2 false) 0 (t ()) [] (fun _ => some (Nat.pair 0 0, .inr ())) rs d = some (Nat.pair 0 0, .inr ()) :=
    fun rs d => sent_some.2 ⟨rfl, mem d, by simp, nofun⟩
  have o₁ := ((H 1).1 _ (if_pos rfl)).2 (by rw [s₂]; rfl)
  have o₀ := Stands'.plays (x := (Nat.pair 0 0, .inr ())) (P := fun y _ => y.1 = some (.inl none)) (d := 0)
    (I := fun c => c.shared.2 (Nat.pair 0 0) = some (some 1)) (by simp) (fun _ _ i g => g.2 _ _ i) (fun _ _ _ q _ => q)
    (fun c _ _ i st => by rw [(steps_eff st).2.2.2 rfl, i]; rfl) (a₂ (.inr g₂)) (.inl ⟨opened_sent (s₂ _ 0), nofun⟩) p₂
  obtain ⟨y, e, hh, fm⟩ := frame_of_sent (said := y₂.1.1.1) (s₂ _ 0) p₂
  have kp := ((B₃.frames _ (List.mem_append_left _ fm)).2 (if_neg (show (0 : Fin 2) ≠ 1 by decide))).2 (by simp [Bad])
  have o₀ : y₂.1.1.1 0 = some (some (.inl none)) := by
    rcases o₀ with ⟨q, -⟩ | ⟨-, q⟩ | ⟨y', q, o⟩
    · cases e.symm.trans q; cases kp
    · exact absurd ((B₃.bad 0).1 q) (by simp)
    · cases e.symm.trans q; rw [← o]; exact (Option.some.inj kp).symm
  have all : ∀ c, heard (releasing 2 false) 0 (t ()) [] (fun _ => some (Nat.pair 0 0, .inr ())) _ y₂.1.2 y₂.1.1.1 c =
      some (some (.inl none)) := fun c => by fin_cases c; exacts [hh.trans o₀, o₁]
  refine ⟨⟨if_neg fun ⟨c, q⟩ => (by cases (all c).symm.trans q), ?_⟩, B₃⟩
  show quiet _ = []
  rw [filter_false_of_mem fun c _ q => by cases (all c).symm.trans q]; simp [quiet]

theorem shownAbortGivesBlame : ShownAbortGivesBlame := by
  refine ⟨fun N named B C n => ⟨joint_zero B C n _ ?_, joint_zero B C n _ ?_, fun nm => joint_zero B C n _ ?_⟩, abort_unexplained⟩ <;>
    intro w r l d no safe au H
  · rintro ⟨f, hf, ns⟩
    rcases H with ⟨e, -⟩ | ⟨h, Q, m, e, ne, q⟩ | ⟨p, sh, -⟩
    · rw [e] at hf; cases hf
    · rw [q] at hf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      exact ns (quiet_stands no e ne (mem_toList.1 hc)).2
    · exact ns (sh.stands p hf)
  · rintro ⟨du, has, all, nd⟩
    rcases H with ⟨-, e | e | e⟩ | ⟨h, Q, m, e, ne, q⟩ | ⟨p, sh, cl, sg⟩
    exacts [nd e, e du, e has, let ⟨c, hc⟩ := pool_nonempty e safe has
      (quiet_stands no e ne hc).1 (all c (by rwa [e, sign_parties])).1,
      (sh.2.2 (sg nd) (fun f hf => au f (List.mem_append_left _ hf)) cl).elim
        (fun q => let ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ q; not_stands (fun c _ => all c) (sh.stands p hf))
        fun ⟨_, c, q⟩ => q.elim (fun q => (all c (p ▸ mem_univ _)).1.1.2 ⟨c, rfl, q⟩) fun q => (all c (p ▸ mem_univ _)).2 (.inl q)]
  · rintro ⟨du, has, nd, ns⟩
    rcases H with ⟨-, e | e | e⟩ | ⟨h, Q, m, e, ne, q⟩ | ⟨p, sh, cl, sg⟩
    exacts [nd e, e du, e has, let ⟨c, hc⟩ := pool_nonempty e safe has
      ns _ (q ▸ List.mem_map.2 ⟨c, mem_toList.2 hc, rfl⟩) (quiet_stands no e ne hc).2,
      (sh.2.2 (sg nd) (fun f hf => au f (List.mem_append_left _ hf)) cl).elim
        (fun q => let ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ q; ns f hf (sh.stands p hf)) fun q => q.1 nm]
end Common.Threshold.Rounds
