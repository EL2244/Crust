import Graupel.Outside.Proof.Depart
import Graupel.Outside.Proof.Logs
/-! One move at one party, in both games -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Common.Hop (eval eval_pure eval_bind eval_map eval_call eval_each eval_via fixed_eval noDraw_pure noDraw_bind noDraw_map noDraw_via noDraw_call)
variable {Λ : Form} {g : (z : Oracle) → z.Ans} {x : Λ.W.Entries} {p : Secrets} {u : Λ.State} {v : Seen} {r : ℕ}
  {keys keys' : Party → Key} {test : Λ.Test → Prop}

theorem quiet_step {s : Graupel.State Λ.E} {y : Input} (h : ∀ t, y ≠ .start t) : NoDraw (Graupel.step s r y) := by
  by_cases fit : Fits (s.run r) y
  swap
  · rw [at_other fit]; exact noDraw_pure _
  rcases e : s.run r with _ | _ | _ | ⟨rid⟩ | _ | _ <;> rw [e] at fit <;> cases y <;> try exact fit.elim
  · exact absurd rfl (h _)
  · rename_i S rid I msg
    by_cases e' : ∃ t view b kept, s.batch rid = some (.ready t view b kept)
    · obtain ⟨t, view, b, kept, e'⟩ := e'
      rw [at_sign e e']
      exact quiet_ite (noDraw_bind (quiet_digest _ _) fun _ => noDraw_bind (quiet_hash _) fun _ => noDraw_bind (quiet_gated _ _ _ _)
        fun _ => noDraw_pure _) (noDraw_pure _)
    · rw [at_sign' e (by simpa using e')]; exact noDraw_pure _
  · rw [at_list e]; exact noDraw_pure _
  · rw [at_coin e]
    refine quiet_ite (noDraw_pure _) (noDraw_bind (quiet_toss _ _ _ _) fun | none => noDraw_pure _ | some _ => ?_)
    exact noDraw_bind (noDraw_via (quiet_blocks _ _) fun _ => quiet_oracle _) fun _ => noDraw_bind (quiet_hash _) fun _ =>
      noDraw_bind (quiet_mapM (fun _ => quiet_hash _) _) fun _ => noDraw_bind (quiet_hash _) fun _ =>
      quiet_ite (noDraw_bind (quiet_forEach fun _ _ => quiet_commitW _ _ _ _ _ _) fun _ => noDraw_pure _) (noDraw_pure _)
  · by_cases e' : ∃ t kept, s.batch rid = some (.committed t kept)
    · obtain ⟨t, kept, e'⟩ := e'
      rw [at_bodies e e']; exact quiet_ite (noDraw_map _ (quiet_hash _)) (noDraw_pure _)
    · rw [at_bodies' e (by simpa using e')]; exact noDraw_pure _
  · rw [at_open e]
    exact quiet_ite (noDraw_pure _) (quiet_ite (noDraw_pure _) (noDraw_bind (quiet_picks _ _ _ _ _ _ _) fun _ => quiet_ite (noDraw_pure _)
      (noDraw_bind (quiet_hash _) fun _ => noDraw_map _ (quiet_forEach fun _ _ => by rw [value_eq]; exact quiet_value _ _ _ _ _ _))))
  · rw [at_tell e]
    exact quiet_ite (noDraw_pure _) (quiet_ite (noDraw_pure _) (noDraw_bind (quiet_hash _) fun _ => noDraw_map _
      (quiet_forEach fun _ _ => by rw [response_eq]; exact quiet_response _ _ _ _ _ _ _ _)))
/-- The three cases in which a light signer departs. -/
theorem departs_cases {y : Input} (d : Departs Λ (u.base.run r) y) :
    (∃ t s tid own L o, u.base.run r = .coinOpened t s tid own L ∧ y = .coinOpeners o) ∨
    (¬ Λ.lists.ahead ∧ ∃ t rid view μ b kept o, u.base.run r = .opened t rid view μ b kept ∧ y = .openers o) ∨
    (¬ Λ.lists.ahead ∧ ∃ t rid view live v', u.base.run r = .told t rid view live ∧ y = .values v') := by
  rcases e : u.base.run r with _ | _ | _ | _ | _ | _ <;> rw [e] at d <;> cases y <;> try exact d.elim
  exacts [.inl ⟨_, _, _, _, _, _, rfl, rfl⟩, .inr (.inl ⟨d, _, _, _, _, _, _, _, rfl, rfl⟩), .inr (.inr ⟨d, _, _, _, _, _, rfl, rfl⟩)]
theorem quiet_light {y : Input} (d : Departs Λ (u.base.run r) y) (z) : NoDraw (Form.step u r y z) := by
  rcases departs_cases d with ⟨_, _, _, _, _, _, e, rfl⟩ | ⟨ah, _, _, _, _, _, _, _, e, rfl⟩ | ⟨ah, _, _, _, _, _, e, rfl⟩
  · rw [light_coin e]
    refine quiet_ite (noDraw_pure _) (noDraw_bind (quiet_up (quiet_toss _ _ _ _)) fun | none => noDraw_pure _ | some _ => ?_)
    exact noDraw_bind (quiet_up (quiet_hash _)) fun _ => noDraw_bind (quiet_blocksPass _ _ _ _) fun _ => quiet_ite (noDraw_pure _)
      (noDraw_bind (quiet_up (quiet_hash _)) fun _ => quiet_ite (noDraw_pure _)
        (noDraw_bind (quiet_up (quiet_forEach fun _ _ => quiet_commitW _ _ _ _ _ _)) fun _ => noDraw_pure _))
  · rw [light_open e ah]
    exact quiet_ite (noDraw_pure _) (quiet_ite (noDraw_pure _) (noDraw_bind (quiet_up (quiet_picks _ _ _ _ _ _ _)) fun _ =>
      quiet_ite (noDraw_pure _) (noDraw_bind (quiet_ctsPass _ _) fun _ => quiet_ite (noDraw_pure _)
        (noDraw_bind (quiet_up (quiet_hash _)) fun _ => noDraw_bind (quiet_up (quiet_forEach fun _ _ => quiet_value _ _ _ _ _ _))
          fun _ => noDraw_pure _))))
  · rw [light_tell e ah]
    exact quiet_ite (noDraw_pure _) (quiet_ite (noDraw_pure _) (noDraw_bind (quiet_ctsPass _ _) fun _ => quiet_ite (noDraw_pure _)
      (noDraw_bind (quiet_up (quiet_hash _)) fun _ => noDraw_bind (quiet_up (quiet_forEach fun _ _ => quiet_response _ _ _ _ _ _ _ _))
        fun _ => noDraw_pure _)))
/-- B hands on the message, or an empty list of its kind. -/
theorem check_cases (table i) (y : Input) (z : Λ.Added) : let c := (eval (ψ g x keys test) (check table i v r y z)).1
    c = y ∨ (∃ o, y = .coinOpeners o ∧ c = .coinOpeners fun _ => none) ∨
      ¬ Λ.lists.ahead ∧ ((∃ o, y = .openers o ∧ c = .openers fun _ _ => none) ∨ ∃ o, y = .values o ∧ c = .values fun _ => none) := by
  cases y <;> try exact .inl rfl
  · simp only [check, eval_bind]
    generalize eval (ψ g x keys test) (up (toss ..)) = o
    cases o
    · exact .inl rfl
    · simp only [eval_bind, eval_pure]; split_ifs
      exacts [.inl rfl, .inr (.inl ⟨_, rfl, rfl⟩)]
  · by_cases ah : Λ.lists.ahead
    · simp only [check, if_pos ah]; exact .inl rfl
    · simp only [check, if_neg ah, eval_bind, eval_pure]; split_ifs
      exacts [.inl rfl, .inr (.inr ⟨ah, .inl ⟨_, rfl, rfl⟩⟩)]
  · by_cases ah : Λ.lists.ahead
    · simp only [check, if_pos ah]; exact .inl rfl
    · simp only [check, if_neg ah, eval_bind, eval_pure]; split_ifs
      exacts [.inl rfl, .inr (.inr ⟨ah, .inr ⟨_, rfl, rfl⟩⟩)]
theorem read_of_plain {y : Input} (d : ¬ Departs Λ (u.base.run r) y) (z o) : Λ.lists.ahead ∨ ReadTrue g p u r y z o := by
  by_cases ah : Λ.lists.ahead
  · exact .inl ah
  refine .inr ?_
  cases y <;> cases o <;> try trivial
  intro t rid view live e; rw [e] at d; exact (d ah).elim
theorem message_follows (hp : p.handle = (Λ.named x).hash (.sharing p.table.toPublished Λ.T Λ.N)) (h : Good g x p u v)
    (y : Input) (z : Λ.Added) : let c := eval (ψ g x keys' test) (check p.table p.id v r y z)
    Coupled (fun a b => Took g p a.2 ∨ Tied g x p v r c.2 c.1 a b ∧ (c.1 = y ∨ a.1 = .dropped ∨ a.1 = .refused) ∧
        (Λ.lists.ahead ∨ ReadTrue g p u r y z a.1)) 1 0
      (fixed (ψ g x keys test) (Form.step u r y z)) (fixed (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r c.1)) := by
  intro c
  have cases := check_cases (g := g) (x := x) (keys := keys') (test := test) (v := v) (r := r) p.table p.id y z
  by_cases d : Departs Λ (u.base.run r) y
  · have q : ∀ t, c.1 ≠ .start t := fun t e => by
      rcases cases with e' | ⟨_, -, e'⟩ | ⟨-, ⟨_, -, e'⟩ | ⟨_, -, e'⟩⟩ <;> rw [show c.1 = _ from e'] at e <;> try cases e
      revert d; cases u.base.run r <;> exact id
    rw [fixed_eval _ (quiet_light d z), fixed_eval _ (quiet_step q)]
    refine .pure ?_
    have weak {a b} (f : Follows g x p u v r y z c a b) : Took g p a.2 ∨ Tied g x p v r c.2 c.1 a b ∧
      (c.1 = y ∨ a.1 = .dropped ∨ a.1 = .refused) ∧ (Λ.lists.ahead ∨ ReadTrue g p u r y z a.1) :=
      f.imp id fun f => ⟨f.1, f.2.1, .inr f.2.2⟩
    rcases departs_cases d with ⟨_, _, _, _, _, _, e, rfl⟩ | ⟨ah, _, _, _, _, _, _, _, e, rfl⟩ | ⟨ah, _, _, _, _, _, e, rfl⟩
    exacts [weak (coin_follows hp h e z), weak (open_follows h ah e z), weak (tell_follows h ah e z)]
  rw [light_other d]
  by_cases e : c.1 = y
  · rw [e]
    exact (plain_tied h d c.2).mono (fun a b t => .inr ⟨t, .inl rfl, read_of_plain d z _⟩) le_rfl le_rfl
  have no : ¬ Fits (u.base.run r) y ∧ ¬ Fits (mendRun (trueAt g p u) (u.base.run r)) c.1 := by
    rcases cases with e' | ⟨_, rfl, e'⟩ | ⟨ah, ⟨_, rfl, e'⟩ | ⟨_, rfl, e'⟩⟩
    · exact absurd e' e
    all_goals
      rw [show c.1 = _ from e']; revert d
      cases u.base.run r <;> first | exact fun _ => ⟨id, id⟩ | exact fun d => (d trivial).elim | exact fun d => (d ah).elim
  rw [asBase, at_other no.1, at_other (s := mend _ _) no.2]
  exact .pure (.inr ⟨tied_refuse h, .inr (.inr rfl), read_of_plain d z _⟩)

/-! ## What each step keeps -/
theorem step_secrets (f : (c : Call Λ.E) → c.Ans) (s : Graupel.State Λ.E) (y : Input) :
    Sure f (Graupel.step s r y) fun z => z.2.secrets = s.secrets := by
  by_cases fit : Fits (s.run r) y
  swap
  · rw [at_other fit]; exact sure_pure rfl
  rcases e : s.run r with _ | _ | _ | ⟨rid⟩ | _ | _ <;> rw [e] at fit <;> cases y <;> try exact fit.elim
  · rw [at_start e]
    exact sure_ite (fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_pure rfl)
      fun _ => sure_pure rfl
  · rename_i S rid I msg
    by_cases e' : ∃ t view b kept, s.batch rid = some (.ready t view b kept)
    · obtain ⟨t, view, b, kept, e'⟩ := e'
      rw [at_sign e e']
      exact sure_ite (fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_pure rfl) fun _ => sure_pure rfl
    · rw [at_sign' e (by simpa using e')]; exact sure_pure rfl
  · rw [at_list e]; exact sure_pure (by split_ifs <;> rfl)
  · rw [at_coin e]
    refine sure_ite (fun _ => sure_pure rfl) fun _ => sure_skip fun | none => sure_pure rfl | some _ => ?_
    exact sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ =>
      sure_ite (fun _ => sure_skip fun _ => sure_pure rfl) fun _ => sure_pure rfl
  · by_cases e' : ∃ t kept, s.batch rid = some (.committed t kept)
    · obtain ⟨t, kept, e'⟩ := e'
      rw [at_bodies e e']; exact sure_ite (fun _ => sure_map fun _ => rfl) fun _ => sure_pure rfl
    · rw [at_bodies' e (by simpa using e')]; exact sure_pure rfl
  · rw [at_open e]
    exact sure_ite (fun _ => sure_pure rfl) fun _ => sure_ite (fun _ => sure_pure rfl) fun _ => sure_skip fun _ =>
      sure_ite (fun _ => sure_pure rfl) fun _ => sure_skip fun _ => sure_map fun _ => rfl
  · rw [at_tell e]
    exact sure_ite (fun _ => sure_pure rfl) fun _ => sure_ite (fun _ => sure_pure rfl) fun _ => sure_skip fun _ =>
      sure_map fun _ => rfl
/-- A step keeps the secrets and the entries, and adds to the list of bytes. -/
def Keeps (u u' : Λ.State) : Prop := u'.base.secrets = u.base.secrets ∧ u'.entries = u.entries ∧ ∀ l ∈ u.took, l ∈ u'.took
theorem Keeps.refl (u : Λ.State) : Keeps u u := ⟨rfl, rfl, fun _ => id⟩
theorem base_keeps (y : Input) : Sure (ψ g x keys test) (asBase u r y) fun z => Keeps u z.2 := fun z hz => by
  rw [asBase, fixed_image, fixed_up] at hz
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact ⟨step_secrets _ _ _ a ha, rfl, fun _ => id⟩
theorem light_keeps (y : Input) (z) : Sure (ψ g x keys test) (Form.step u r y z) fun a => Keeps u a.2 := by
  by_cases d : Departs Λ (u.base.run r) y
  swap
  · rw [light_other d]; exact base_keeps y
  have same {b : Graupel.State Λ.E} (e : b.secrets = u.base.secrets) : Keeps u { u with base := b } := ⟨e, rfl, fun _ => id⟩
  rcases departs_cases d with ⟨_, _, _, _, _, _, e, rfl⟩ | ⟨ah, _, _, _, _, _, _, _, e, rfl⟩ | ⟨ah, _, _, _, _, _, e, rfl⟩
  · rw [light_coin e]
    refine sure_ite (fun _ => sure_pure (same rfl)) fun _ => sure_skip fun | none => sure_pure (same rfl) | some _ => ?_
    exact sure_skip fun _ => sure_skip fun _ => sure_ite (fun _ => sure_pure (same rfl)) fun _ => sure_skip fun _ =>
      sure_ite (fun _ => sure_pure ⟨rfl, rfl, fun _ => List.mem_append_left _⟩) fun _ => sure_skip fun _ =>
        sure_pure ⟨rfl, rfl, fun _ => List.mem_append_left _⟩
  · rw [light_open e ah]
    exact sure_ite (fun _ => sure_pure (.refl u)) fun _ => sure_ite (fun _ => sure_pure (same rfl)) fun _ => sure_skip fun _ =>
      sure_ite (fun _ => sure_pure (same rfl)) fun _ => sure_skip fun _ => sure_ite (fun _ => sure_pure (same rfl)) fun _ =>
        sure_skip fun _ => sure_skip fun _ => sure_pure ⟨rfl, rfl, fun _ => List.mem_append_left _⟩
  · rw [light_tell e ah]
    exact sure_ite (fun _ => sure_pure (.refl u)) fun _ => sure_ite (fun _ => sure_pure (same rfl)) fun _ => sure_skip fun _ =>
      sure_ite (fun _ => sure_pure (same rfl)) fun _ => sure_skip fun _ => sure_skip fun _ =>
        sure_pure ⟨rfl, rfl, fun _ => List.mem_append_left _⟩
theorem move_keeps (i c) : Sure (ψ g x keys test) (Λ.move i r c u) fun a => Keeps u a.2 := by
  unfold Form.move
  cases input u.base.secrets (c.map id Prod.fst)
  · exact sure_pure (.refl u)
  · rcases c with _ | ⟨_, _⟩
    · exact base_keeps _
    · exact sure_ite (fun _ => light_keeps _ _) fun _ => base_keeps _

/-! ## The relation between the states of one party -/
variable (g x p) in
def Near (u : Λ.State) (s : Graupel.State Λ.E) (v : Seen) : Prop :=
  if p.id ∈ Λ.light then s = mend (trueAt g p u) u.base ∧ Good g x p u v else s = u.base ∧ u.base.secrets = p ∧ u.entries = x
theorem Near.secrets {s} (h : Near g x p u s v) : u.base.secrets = p ∧ s.secrets = p ∧ u.entries = x := by
  unfold Near at h; split_ifs at h
  exacts [⟨h.2.secrets, h.1 ▸ h.2.secrets, h.2.entries⟩, ⟨h.2.1, h.1 ▸ h.2.1, h.2.2⟩]
variable (g x p test v r) in
/-- What B hands on, with its picks. -/
def handed : Command types ⊕ Input × Λ.Added → (Command types ⊕ Input) × ByAttempt Pick
  | .inl c => (.inl c, fun _ => none)
  | .inr (y, z) => if p.id ∈ Λ.light then Prod.map .inr id (eval (ψ g x 0 test) (check p.table p.id v r y z)) else (.inr y, fun _ => none)
/-- The step of Graupel's party on a command or a message. -/
def baseMove (s : Graupel.State Λ.E) (r : ℕ) (c : Command types ⊕ Input) : Graupel.Code Λ.E (Output × Graupel.State Λ.E) :=
  (input s.secrets c).elim (pure (.refused, s)) (Graupel.step s r)
variable (g p u r) in
def ReadOn : Command types ⊕ Input × Λ.Added → Output → Prop
  | .inl _, _ => True
  | .inr (y, z), o => p.id ∈ Λ.light → Λ.lists.ahead ∨ ReadTrue g p u r y z o
theorem input_inr {y y' : Input} (h : input p (.inr y) = some y') : y' = y := by cases y <;> cases h <;> rfl
theorem input_inl {c y} (h : input p (.inl c) = some y) : ¬ Departs Λ (u.base.run r) y := by
  rcases c with _ | _ | ⟨h', S, msg, _ | ⟨rid, I⟩⟩ | _ | _ | _
  any_goals cases h
  · simp only [input] at h; split_ifs at h; cases h; cases u.base.run r <;> exact id
  · cases u.base.run r <;> exact id
theorem move_follows (hp : p.handle = (Λ.named x).hash (.sharing p.table.toPublished Λ.T Λ.N)) {s} (h : Near g x p u s v) (c) :
    let c' := handed g x p v r test c
    Coupled (fun a b => Took g p a.2 ∨ a.1 = b.1 ∧ Near g x p a.2 b.2 (v.after r c'.2 c'.1 (some (b.1, notes b.1))) ∧
        Handed c c'.1 a.1 ∧ ReadOn g p u r c a.1) 1 0
      (fixed (ψ g x keys test) (Λ.move p.id r c u)) (fixed (φ g x keys) (baseMove s r c'.1)) := by
  obtain ⟨e1, e2, e3⟩ := h.secrets
  have plain (y : Input) (l : p.id ∉ Λ.light) (v' : Output → Seen) : Coupled (fun a b => a.1 = b.1 ∧ Near g x p a.2 b.2 (v' b.1)) 1 0
      (fixed (ψ g x keys test) (asBase u r y)) (fixed (φ g x keys) (Graupel.step s r y)) := by
    unfold Near at h ⊢; simp only [if_neg l] at h ⊢
    rw [asBase, fixed_image, fixed_up, h.1]
    refine .of_joint ((fixed (φ g x keys) (Graupel.step u.base r y)).map fun z => (_, z)) (PMF.map_comp ..)
      ((PMF.map_comp ..).trans (PMF.map_id _)) ?_
    rintro _ hc
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact ⟨rfl, rfl, (step_secrets _ _ _ z hz).trans e1, e3⟩
  unfold Form.move baseMove
  rw [e1, e2]
  rcases c with c | ⟨y, z⟩
  · simp only [handed, Sum.map_inl, id]
    rcases e : input p (.inl c) with _ | y
    · exact .pure (.inr ⟨rfl, by rw [after_refused]; exact h, .inl rfl, trivial⟩)
    simp only [Option.elim, after_eq e]
    by_cases l : p.id ∈ Λ.light
    · unfold Near at h ⊢; simp only [if_pos l] at h ⊢
      rw [h.1]
      exact (plain_tied h.2 (input_inl e) _).mono (fun a b t => .inr ⟨t.1, t.2, .inl rfl, trivial⟩) le_rfl le_rfl
    · exact (plain y l _).mono (fun a b t => .inr ⟨t.1, t.2, .inl rfl, trivial⟩) le_rfl le_rfl
  simp only [handed, Sum.map_inr]
  by_cases l : p.id ∈ Λ.light
  swap
  · simp only [if_neg l]
    rcases e : input p (.inr y) with _ | y'
    · exact .pure (.inr ⟨rfl, by rw [after_refused]; exact h, .inl rfl, fun l' => absurd l' l⟩)
    · obtain rfl := input_inr e
      exact (plain y' l fun o => v.after r _ (.inr y') (some (o, notes o))).mono
        (fun a b t => .inr ⟨t.1, t.2, .inl rfl, fun l' => absurd l' l⟩) le_rfl le_rfl
  simp only [if_pos l, Prod.map, id]
  have cases := check_cases (g := g) (x := x) (keys := 0) (test := test) (v := v) (r := r) p.table p.id y z
  rcases e : input p (.inr y) with _ | y'
  · have : (eval (ψ g x 0 test) (check p.table p.id v r y z)).1 = y := by cases y <;> cases e <;> rfl
    rw [this, e]
    exact .pure (.inr ⟨rfl, by rw [after_refused]; exact h, .inl rfl, fun _ => .inr (by cases y <;> trivial)⟩)
  obtain rfl := input_inr e
  have e' : input p (.inr (eval (ψ g x 0 test) (check p.table p.id v r y' z)).1) =
      some (eval (ψ g x 0 test) (check p.table p.id v r y' z)).1 := by
    rcases cases with e' | ⟨_, -, e'⟩ | ⟨-, ⟨_, -, e'⟩ | ⟨_, -, e'⟩⟩ <;> rw [e'] <;> first | exact e | rfl
  unfold Near at h ⊢
  simp only [if_pos l, e', Option.elim, after_eq e'] at h ⊢
  rw [h.1]
  exact (message_follows hp h.2 y' z).mono (fun a b t => t.imp id fun t => ⟨t.1.1, t.1.2,
    t.2.1.imp (fun e => congrArg Sum.inr e.symm) fun e => ⟨rfl, rfl, e⟩, fun _ => t.2.2⟩) le_rfl le_rfl
end Graupel.Outside
