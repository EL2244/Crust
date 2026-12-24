import Glaze.Finer.Game.Proof.Generated.WireSealsBase
-- A copy of `Glaze.Game.Proof.Generated.WireSealsSaneSteps` for cells of 11 bits and more signers.
/-! # What a step of the inner game does to run states and signatures -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Keeping
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr k : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ)

/-- Calls other than signing keep the signatures. -/
theorem ideal_signed (c) (x : Ask₅ Γ) (h : ∀ a, x ≠ .sign a) (d : Desk π test) : Leaves (fun r => r.2.board.signed = d.board.signed) (d.ideal C c x) := by
  refine lv_map ?_
  cases x with
  | sign a => exact absurd rfl (h a)
  | check l x => exact rfl
  | send v U l s => refine lv_pure ?_; dsimp only [Desk.setBoard, Desk.board]; split_ifs <;> rfl
  | read v U => exact rfl
  | mask v l => cases c; exacts [rfl, lv_map (lv_all _ fun _ => rfl)]
  | coins x y => exact lv_ite (fun _ => lv_map (lv_all _ fun _ => rfl)) fun _ => lv_map (lv_all _ fun _ => rfl)
def Unsigning (y : Hash₅ Γ ⊕ Ask₅ Γ) : Prop := ∀ a, y ≠ .inr (.sign a)
theorem hosting_signed (y) (h : Unsigning y) (d : Desk π test) : Leaves (fun r => r.2.board.signed = d.board.signed) (hosting C k z i y d) := by
  rcases y with y | x
  · exact lv_map (lv_all _ fun _ => rfl)
  · cases x with
    | send v U l s => exact ideal_signed C (some i) (.send v U l s) nofun (d.flag (d.dealt (v, U, l) ≠ none))
    | mask v l =>
      have id := ideal_signed C (some i) (.mask v l) nofun d
      simp only [hosting]
      split_ifs
      · exact lv_seq _ fun _ => id
      · refine lv_seq _ fun κ => ?_
        cases κ; exacts [rfl, lv_map (lv_all _ fun _ => rfl)]
      · exact id
      · exact lv_map (lv_all _ fun _ => rfl)
    | sign x => exact absurd rfl (h x)
    | check l x => exact ideal_signed C (some i) (.check l x) nofun d
    | read v U => exact ideal_signed C (some i) (.read v U) nofun d
    | coins x y => exact ideal_signed C (some i) (.coins x y) nofun d
theorem only_mono {Q α : Type} {R : Q → Type} {P P' : Q → Prop} (h : ∀ x, P x → P' x) {p : Prog Q R α} (hp : Only P p) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨h x hp.1, fun r => ih r (hp.2 r)⟩
theorem serve_signed {α : Type} {p : Calls₅ Γ α} (hp : Only Unsigning p) (d : Desk π test) :
    Leaves (fun r => r.2.board.signed = d.board.signed) (p.serve (hosting C k z i) d) :=
  (Only.serve_eq (I := fun d' : Desk π test => d'.board.signed = d.board.signed)
    (fun y d' h e => ⟨rfl, lv_mono (hosting_signed C k z i y h d') fun _ a => a.trans e⟩) hp rfl).2
theorem sends_unsigning (v : Entries Γ.ρ) (x) : Only Unsigning (sends i v x) := only_across fun _ => Only.ite (Only.call nofun) trivial
theorem middle_unsigning (own t es c) : Only Unsigning (middle test i run own t es c) :=
  only_mono (fun _ h _ e => by subst e; exact h) (middle_only test i run own t es c)
theorem inSession_unsigning (x y s) : Only Unsigning (inSession test i run x y s) :=
  only_mono (fun _ h _ e => by subst e; exact h) (inSession_only test i run x y s)

/-- The signatures after the output `y` of party `i`. -/
def signedAfter (S : Party Γ.ρ → Set (Item Γ.ρ)) : Said₅ Γ → Party Γ.ρ → Set (Item Γ.ρ) | .signed a => update S i (insert a (S i)) | _ => S
/-- The output and the new public state of the run, from the input, the old public state and the signatures. -/
def Turn (S : Party Γ.ρ → Set (Item Γ.ρ)) (old : Option (Run Γ.ρ)) (y : Said₅ Γ) (new : Option (Run Γ.ρ)) : Command (types₅ Γ) ⊕ In₅ Γ → Prop
  | .inl (.keygen _ a) => ∃ b : Body Γ.ρ, b.tag = a.2 ∧ y = .signed (.inl ([], b)) ∧ new = some { trail := [], own := b }
  | .inr (.seal tag) => y = .quiet ∧ new = none ∨
      ∃ r ∈ old, r.dealt = true ∧ y = .signed (.inl (r.trail, { tag })) ∧ new = some { trail := r.trail, own := { tag } }
  | .inr .last => new = none ∧ (y = .quiet ∨ ∃ x ∈ old.bind (·.ident), y = .loaded x ∧ ∀ l, .inr x ∈ S l)
  | .inr (.next es) => y = .quiet ∧ new = none ∨ ∃ r ∈ old, (∀ l, .inl (r.trail, es l) ∈ S l) ∧ es i = r.own ∧ r.dealt = false ∧
      (r.trail = [] ∧ y = .quiet ∧ new = some { r with trail := [es], dealt := true } ∨
        r.trail ≠ [] ∧ ∃ a, Posted (r.trail ++ [es]) a ∧ y = .signed a.1 ∧ new = some a.2)
  | _ => new = old ∧ (y = .quiet ∨ ∃ o, y = .inner o)
/-- What a step does. -/
structure Did (x : Command (types₅ Γ) ⊕ In₅ Γ) (s : (scheme₅ Γ test).State) (S : Party Γ.ρ → Set (Item Γ.ρ)) (r : Stepped Γ test)
    (S' : Party Γ.ρ → Set (Item Γ.ρ)) : Prop where
  notes : r.1.2 = notes r.1.1
  others : ∀ run' ≠ run, r.2.1 run' = s.1 run'
  signed : S' = signedAfter i S r.1.1
  loaded : ∀ x, r.2.2 x ≠ none → s.2 x ≠ none ∨ r.1.1 = .loaded x
  turn : Turn i S (s.1 run).1 r.1.1 (r.2.1 run).1 x
variable {i run} in
theorem did_ended {x s S y r} {c : Secrets Γ.ρ × Loaded Γ} {S'} (e : S' = signedAfter i S y) (l : ∀ x, c.2 x ≠ none → s.2 x ≠ none ∨ y = .loaded x)
    (t : Turn i S (s.1 run).1 y r x) : Did i run x s S (ended test run s y r c) S' :=
  ⟨rfl, fun _ h => update_of_ne h .., e, l, by simpa only [ended, update_self] using t⟩
theorem closing_did (x s S o) (d : Desk π test) (e : d.board.signed = S) (l : o.2.2 = s.2)
    (t : Turn i S (s.1 run).1 (o.1.elim .quiet fun a => .signed a.1) (o.1.map (·.2)) x) :
    Leaves (fun r => Did i run x s S r.1 r.2.board.signed) ((closing test run s o).serve (hosting C k z i) d) := by
  rcases o with ⟨_ | a, c⟩
  · exact did_ended e (fun _ h => .inl (l ▸ h)) t
  · simp only [closing, Option.elim_some, serve_map, ask₅, serve_call, hosting_sign]
    exact did_ended (by subst e; rfl) (fun _ h => .inl (l ▸ h)) t
theorem session_did (x' y x s) (d : Desk π test) (t : ∀ S old y new, new = old ∧ (y = .quiet ∨ ∃ o, y = .inner o) → Turn i S old y new x) :
    Leaves (fun r => Did i run x s d.board.signed r.1 r.2.board.signed) ((inSession test i run x' y s).serve (hosting C k z i) d) := by
  refine lv_mono (lv_and (serve_signed C k z i (inSession_unsigning i run x' y s) d) (lv_serve (inSession_leaves test i run x' y s) _ d))
    fun r ⟨a, b, c, e, f⟩ => ⟨?_, fun _ _ => by rw [b], ?_, fun x h => .inl (mt (c x).2 h), t _ _ _ _ ⟨by rw [b], f⟩⟩
  · rw [e]; rcases f with f | ⟨_, f⟩ <;> rw [f] <;> rfl
  · rw [a]; rcases f with f | ⟨_, f⟩ <;> rw [f] <;> rfl
theorem step_did (x s) (d : Desk π test) :
    Leaves (fun r => Did i run x s d.board.signed r.1 r.2.board.signed) ((step₅ test i run x s).serve (hosting C k z i) d) := by
  have halt (x) (t : Turn i d.board.signed (s.1 run).1 .quiet none x) : Did i run x s d.board.signed (halted test run s) d.board.signed :=
    did_ended rfl (fun _ h => .inl h) t
  have other (t) (h : ¬ t matches .keygen .. | .sign _) (u : Turn i d.board.signed (s.1 run).1 .quiet (s.1 run).1 (.inl t)) :
      Leaves (fun r => Did i run (.inl t) s d.board.signed r.1 r.2.board.signed) ((step₅ test i run (.inl t) s).serve (hosting C k z i) d) := by
    rw [step_other _ _ _ _ _ h]; exact did_ended rfl (fun _ h => .inl h) u
  rcases x with t | x
  · cases t with
    | keygen c a =>
      simp only [step_keygen, serve_seq, serve_sample, bind_map_left, ora₅, serve_call, hosting]
      exact lv_seq _ fun _ => lv_seq _ fun _ => closing_did C k z i run _ s _ _ d rfl rfl ⟨_, rfl, rfl, rfl⟩
    | sign q => rw [step_sign]; exact session_did C k z i run _ _ _ s d fun _ _ _ _ h => h
    | reshare => exact other _ (by simp) ⟨rfl, .inl rfl⟩
    | coordinate => exact other _ (by simp) ⟨rfl, .inl rfl⟩
    | other => exact other _ (by simp) ⟨rfl, .inl rfl⟩
  · cases x with
    | session x y => rw [step_session]; exact session_did C k z i run _ _ _ s d fun _ _ _ _ h => h
    | «seal» tag =>
      rw [step_seal]
      generalize e : Option.filter _ (s.1 run).1 = o
      rcases o with _ | r
      · refine halt _ ?_; exact Or.inl ⟨rfl, rfl⟩
      · rw [Option.filter_eq_some_iff] at e
        refine closing_did C k z i run (.inr (.seal tag)) s _ (some (_, _), _, _) d rfl rfl ?_
        exact Or.inr ⟨r, e.1, e.2, rfl, rfl⟩
    | last =>
      rw [step_last]
      rcases e : (s.1 run).1.bind (·.ident) with _ | x
      · exact halt _ ⟨rfl, .inl rfl⟩
      · simp only [Option.elim_some, serve_map, serve_checks_hosting, map_pure]
        refine lv_pure ?_
        dsimp only; split_ifs with h
        · refine did_ended rfl (fun x' a => ?_) ⟨rfl, .inr ⟨x, e, rfl, h⟩⟩
          by_cases q : x' = x
          · exact .inr (q ▸ rfl)
          · exact .inl (by simpa only [update_of_ne q] using a)
        · exact halt _ ⟨rfl, .inl rfl⟩
    | next es =>
      rw [step_next]
      rcases e : (s.1 run).1 with _ | r
      · refine halt _ ?_; exact Or.inl ⟨rfl, rfl⟩
      · simp only [Option.elim_some, serve_seq, serve_checks_hosting, pure_bind]
        split_ifs with h t
        · simp only [serve_seq, serve_sample, bind_map_left, serve_pure]
          exact lv_seq _ fun x => lv_bind (serve_signed C k z i (sends_unsigning i es x) d) fun _ a =>
            did_ended a (fun _ h => .inl h) (.inr ⟨r, e, h.1, h.2.1, by simpa using h.2.2, .inl ⟨t, rfl, rfl⟩⟩)
        · rw [serve_seq]
          refine lv_bind (lv_and (serve_signed C k z i (middle_unsigning i run _ _ _ _) d) (lv_serve (middle_leaves test i run _ _ _ _) _ d))
            fun o ⟨a, b, c⟩ => closing_did C k z i run _ s _ _ _ a c ?_
          rcases q : o.1.1 with _ | y
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr ⟨r, e, h.1, h.2.1, by simpa using h.2.2, .inr ⟨t, y, b y q, rfl, rfl⟩⟩
        · refine halt _ ?_; exact Or.inl ⟨rfl, rfl⟩

/-- What `play` does when the step runs. -/
def Ran (x : Command (types₅ Γ) ⊕ In₅ Γ) (d : Desk π test) (o : Option (Said₅ Γ × List (Note (types₅ Γ)))) (d' : Desk π test) : Prop :=
  Played d d' ∧ ∃ r : Stepped Γ test, o = some r.1 ∧ Did i run x (d.game.state i) d.board.signed r d'.board.signed ∧
    d'.game.state = update d.game.state i r.2 ∧ d'.game.log = d.game.log.add (.step i run x r.1.1 r.1.2)
theorem play_ran (x) (d : Desk π test)
    (h : 1 ≤ k → (model₅ Γ test True R₀ n.Qa n.Qs Qr).allows d.game.log i run x ∧ (x.isLeft → ∀ t, ¬ d.game.log.Started i run t)) :
    Leaves (fun r => Ran i run x d r.1 r.2) (play C n Qr k z i run x d) := by
  refine lv_and (play_played C n Qr k z i run x d) ?_
  rw [play, if_pos h]
  exact lv_map (lv_mono (step_did C k z i run x _ d) fun r a => ⟨r.1, rfl, a, rfl, rfl⟩)
theorem play_zero (x) (d : Desk π test) : Leaves (fun r => Ran i run x d r.1 r.2) (play C n Qr 0 z i run x d) := play_ran C n Qr 0 z i run x d nofun
/-- The noted view after the output `y`. -/
def viewAfter (x : Command (types₅ Γ) ⊕ In₅ Γ) (t : Trail Γ.ρ) (old : Option (Trail Γ.ρ × Option (Ident Γ.ρ))) : Said₅ Γ → Option (Trail Γ.ρ × Option (Ident Γ.ρ))
  | .signed a => some (a.elim (·.1) fun _ => t, a.getRight?)
  | .inner _ => old
  | .loaded _ => none
  | .quiet => if x matches .inl (.keygen ..) | .inr (.next _) | .inr (.seal _) | .inr .last then none else old
/-- What `acting` does when the step runs. -/
structure Acted (x : Command (types₅ Γ) ⊕ In₅ Γ) (t : Trail Γ.ρ) (d : Desk π test) (o : Reply₆ π) (d' : Desk π test) (r : Stepped Γ test) : Prop where
  calm : Calm d d'
  reply : (o.1.1, o.2) = r.1
  did : Did i run x (d.game.state i) d.board.signed r d'.board.signed
  state : d'.game.state = update d.game.state i r.2
  log : d'.game.log = d.game.log.add (.step i run x r.1.1 r.1.2)
  dealt : d'.dealt = d.dealt
  view : d'.view = update d.view (i, run) (viewAfter x t (d.view (i, run)) r.1.1)
  live : ∀ a, a ∈ d'.register.live ↔ a ∈ d.register.live ∨ r.1.1 = .loaded a
theorem acting_ran (x t) (d : Desk π test)
    (h : 1 ≤ k → (model₅ Γ test True R₀ n.Qa n.Qs Qr).allows d.game.log i run x ∧ (x.isLeft → ∀ t, ¬ d.game.log.Started i run t)) :
    Leaves (fun o => ∃ r, Acted i run x t d o.1 o.2 r) (acting C n Qr k z i run x t d) := by
  refine lv_bind (play_ran C n Qr k z i run x d h) fun ⟨_, _⟩ ⟨p, ⟨⟨y, nt⟩, s⟩, e, a, b, c⟩ => ?_
  have m := p.calm
  obtain ⟨g, o, rfl, -⟩ := p
  cases e
  cases y with
  | signed a' => exact lv_seq _ fun _ => ⟨_, m.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, rfl, a, b, c, rfl, rfl, by simp⟩
  | inner => exact ⟨_, m, rfl, a, b, c, rfl, (update_eq_self ..).symm, by simp⟩
  | loaded a' => exact ⟨_, m.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, rfl, a, b, c, rfl, rfl, by simp [or_comm, eq_comm]⟩
  | quiet =>
    refine lv_pure ⟨((.quiet, nt), s), ?_⟩
    rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _) <;> first
      | exact ⟨m.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, rfl, a, b, c, rfl, rfl, by simp⟩
      | exact ⟨m, rfl, a, b, c, rfl, (update_eq_self ..).symm, by simp⟩
theorem acting_zero (x t) (d : Desk π test) : Leaves (fun o => ∃ r, Acted i run x t d o.1 o.2 r) (acting C n Qr 0 z i run x t d) :=
  acting_ran C n Qr 0 z i run x t d nofun

end Glaze.Game.Generated.Seal.Keeping
