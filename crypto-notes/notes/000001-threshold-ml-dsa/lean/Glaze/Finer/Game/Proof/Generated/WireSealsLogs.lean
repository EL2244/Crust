import Glaze.Finer.Game.Proof.Generated.WireSealsBase
-- A copy of `Glaze.Game.Proof.Generated.WireSealsLogs` for cells of 11 bits and more signers.
/-! # The rules of the inner log refuse no step -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
namespace Logging
variable {Γ : Setting} {test : Pair → Prop}

/-- The views on which a party opened its coin. -/
def opening : Event (scheme₅ Γ test) → Option (Party Γ.ρ × Entries Γ.ρ)
  | .step i _ _ (.signed (.inl (t, _))) _ => if t.length = 3 then some (i, t.step 1) else none | _ => none
def session (x : Ident Γ.ρ) : Event (scheme₅ Γ test) → Option (Event (scheme₃ Γ))
  | .step i run (.inr (.session x' y)) (.inner o) _ => if x' = x then some (.step i run (.inr y) o []) else none | _ => none
def starts (i : Party Γ.ρ) : Event (scheme₅ Γ test) → Bool | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false
/-- The inner log `w'` shows the rules and the goal no more than the outer log `w`. -/
structure Tracks (w w' : Log (scheme₅ Γ test)) : Prop where
  corrupt : ∀ i, w'.Corrupt i ↔ w.Corrupt i
  sessions : ∀ x, w'.events.filterMap (session x) = w.events.filterMap (session x)
  opened : w'.events.filterMap opening = w.events.filterMap opening
  started : ∀ i run t, w'.Started i run t → ∃ t', w.Started i run t'
  signs : ∀ i run r, w'.Started i run (.sign r) → w.Started i run (.sign r)
  count : ∀ i, w'.events.countP (starts i) ≤ w.events.countP (starts i)
variable {w w' : Log (scheme₅ Γ test)} {i : Party Γ.ρ} {run : ℕ}
theorem started_add {e l r t} : (w.add e).Started l r t ↔ (∃ o n, e = .step l r (.inl t) o n) ∨ w.Started l r t := by
  refine ⟨fun ⟨o, m, h⟩ => (List.mem_cons.1 h).imp (fun q => ⟨o, m, q.symm⟩) fun q => ⟨o, m, q⟩, ?_⟩
  rintro (⟨o, m, rfl⟩ | ⟨o, m, h⟩); exacts [⟨o, m, List.mem_cons_self⟩, ⟨o, m, List.mem_cons_of_mem _ h⟩]
theorem corrupt_add {x y m l} : (w.add (.step i run x y m)).Corrupt l ↔ w.Corrupt l := by simp [Log.Corrupt, Log.add]
theorem Tracks.left (h : Tracks w w') (x m) : Tracks (w.add (.step i run x .quiet m)) w' where
  corrupt l := (h.corrupt l).trans corrupt_add.symm
  sessions a := (h.sessions a).trans (List.filterMap_cons_none (by rcases x with x | x <;> cases x <;> rfl)).symm
  opened := h.opened
  started l r t s := (h.started l r t s).imp fun _ s => started_add.2 (.inr s)
  signs l r t s := started_add.2 (.inr (h.signs l r t s))
  count l := (h.count l).trans (List.countP_cons ▸ Nat.le_add_right ..)
theorem Tracks.right (h : Tracks w w') (x m) : Tracks w (w'.add (.step i run (.inr x) .quiet m)) where
  corrupt l := corrupt_add.trans (h.corrupt l)
  sessions a := (List.filterMap_cons_none (by cases x <;> rfl)).trans (h.sessions a)
  opened := h.opened
  started l r t s := h.started l r t ((started_add.1 s).resolve_left fun ⟨_, _, e⟩ => by cases e)
  signs l r t s := h.signs l r t ((started_add.1 s).resolve_left fun ⟨_, _, e⟩ => by cases e)
  count l := h.count l
/-- Two inputs that the rules and the goal read alike. -/
inductive Alike : Command (types₅ Γ) ⊕ In₅ Γ → Command (types₅ Γ) ⊕ In₅ Γ → Prop
  | same (x) : Alike x x
  | keygen (c a a') : Alike (.inl (.keygen c a)) (.inl (.keygen c a'))
  | next (es tag) : Alike (.inr (.next es)) (.inr (.seal tag))
  | last (tag) : Alike (.inr .last) (.inr (.seal tag))
theorem Tracks.both (h : Tracks w w') {x x'} (a : Alike x x') (y m m') : Tracks (w.add (.step i run x y m)) (w'.add (.step i run x' y m')) where
  corrupt l := corrupt_add.trans ((h.corrupt l).trans corrupt_add.symm)
  sessions b := by
    have : session b (.step i run x' y m' : Event (scheme₅ Γ test)) = session b (.step i run x y m : Event (scheme₅ Γ test)) := by
      cases a
      · rcases x with x | x <;> cases x <;> cases y <;> rfl
      all_goals rfl
    simp only [Log.add, List.filterMap_cons, this, h.sessions b]
  opened := by
    have : opening (.step i run x' y m' : Event (scheme₅ Γ test)) = opening (.step i run x y m : Event (scheme₅ Γ test)) := by
      rcases y with _ | (_ | _) | _ | _ <;> rfl
    simp only [Log.add, List.filterMap_cons, this, h.opened]
  started l r t s := by
    rcases started_add.1 s with ⟨_, _, e⟩ | s
    · cases e; cases a <;> exact ⟨_, started_add.2 (.inl ⟨_, _, rfl⟩)⟩
    · exact (h.started l r t s).imp fun _ s => started_add.2 (.inr s)
  signs l r t s := by
    rcases started_add.1 s with ⟨_, _, e⟩ | s
    · cases e; cases a; exact started_add.2 (.inl ⟨_, _, rfl⟩)
    · exact started_add.2 (.inr (h.signs l r t s))
  count l := by
    have : starts l (.step i run x' y m' : Event (scheme₅ Γ test)) = starts l (.step i run x y m : Event (scheme₅ Γ test)) := by
      cases a
      · rcases x with x | x <;> cases x <;> rfl
      all_goals rfl
    simp only [Log.add, List.countP_cons, this]; exact Nat.add_le_add_right (h.count l) _
theorem Tracks.fresh (h : Tracks w w') {R x M} (f : Fresh test R w x M) : Fresh test R w' x M := by
  have e (w : Log (scheme₅ Γ test)) : numbered w =
    {v ∈ ((w.events.filterMap opening).map (·.2)).toFinset | ∀ i, ¬ w.Corrupt i → (i, v) ∈ w.events.filterMap opening} := by
    unfold numbered; dsimp only
    rw [List.filterMap_congr (g := opening) fun e _ => by rcases e with ⟨_, _, _, _ | (_ | _) | _ | _, _⟩ | _ <;> rfl]
  refine ⟨?_, fun l r q s => f.2 l r q (h.signs l r q s)⟩
  have := f.1
  rw [e] at this ⊢
  simpa only [h.opened, h.corrupt] using this
theorem Tracks.allows (h : Tracks w w') {R₀ Qa Qs Qr x x'} (a : Alike x x') (ok : (model₅ Γ test True R₀ Qa Qs Qr).allows w i run x) :
    (model₅ Γ test True R₀ Qa Qs Qr).allows w' i run x' := by
  have s (y) (w : Log (scheme₅ Γ test)) : under y w = ⟨(y.k, centredPair y.u), w.events.filterMap (session y)⟩ :=
    congrArg (Log.mk _) (List.filterMap_congr fun e _ => by rcases e with ⟨_, _, x | x, o, _⟩ | _ <;> [rfl; (cases x <;> cases o <;> rfl); rfl])
  have k (w : Log (scheme₅ Γ test)) (c a) : (model₅ Γ test True R₀ Qa Qs Qr).allows w i run (.inl (.keygen c a)) ↔ w.events.countP (starts i) < R₀ := by
    refine Eq.to_iff (congrArg (· < R₀) (List.countP_congr fun e _ => ?_))
    rcases e with ⟨_, _, x | x, o, _⟩ | _ <;> [(cases x <;> rfl); rfl; rfl]
  cases a
  · rcases x with x | x <;> cases x
    case inl.keygen c a => exact (k ..).2 ((h.count i).trans_lt ((k ..).1 ok))
    case inr.session a y =>
      show (model₃ Γ Qa Qs Qr).allows (under a w') i run (.inr y)
      rw [s, h.sessions, ← s]; exact ok
    all_goals trivial
  · exact (k ..).2 ((h.count i).trans_lt ((k ..).1 ok))
  all_goals trivial

variable {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (z : Stock π R₀) (i run)
/-! ## Mode 1 is mode 0 -/
theorem hosting_one : hosting (test := test) C 1 z i = hosting C 0 z i := by
  funext y d
  rcases y with y | x
  · rfl
  · cases x <;> simp [hosting]
def Passes (R₀ : ℕ) (w : Log (scheme₅ Γ test)) (x : Command (types₅ Γ) ⊕ In₅ Γ) : Prop :=
  (model₅ Γ test True R₀ n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
theorem play_one {x} {d : Desk π test} (h : Passes i run n Qr R₀ d.game.log x) : play C n Qr 1 z i run x d = play C n Qr 0 z i run x d := by
  unfold play; rw [hosting_one]; exact (if_pos fun _ => h).trans (if_pos (by simp)).symm
theorem acting_one {x} (t) {d : Desk π test} (h : Passes i run n Qr R₀ d.game.log x) : acting C n Qr 1 z i run x t d = acting C n Qr 0 z i run x t d := by
  unfold acting; rw [play_one i run C n Qr z h]
theorem acting_next (es t) : acting (test := test) C n Qr 1 z i run (.inr (.next es)) t = acting C n Qr 0 z i run (.inr (.next es)) t :=
  funext fun _ => acting_one i run C n Qr z t ⟨trivial, by simp⟩
theorem acting_seal (tag t) : acting (test := test) C n Qr 1 z i run (.inr (.seal tag)) t = acting C n Qr 0 z i run (.inr (.seal tag)) t :=
  funext fun _ => acting_one i run C n Qr z t ⟨trivial, by simp⟩
theorem acting_last (t) : acting (test := test) C n Qr 1 z i run (.inr .last) t = acting C n Qr 0 z i run (.inr .last) t :=
  funext fun _ => acting_one i run C n Qr z t ⟨trivial, by simp⟩
theorem dealing_one (v) : dealing (test := test) C n Qr 1 z i run v = dealing C n Qr 0 z i run v := by
  funext d
  unfold dealing
  rw [play_one i run C n Qr z (x := .inr (.next v)) ⟨trivial, by simp⟩]
  simp only [acting_seal, Nat.one_lt_ofNat, Nat.ofNat_pos]
theorem reading_one (t es) : reading (test := test) C n Qr 1 z i run t es = reading C n Qr 0 z i run t es := by
  funext d
  simp only [reading, acting_next, Nat.one_lt_ofNat, Nat.ofNat_pos]
/-- The input of the outer game without its signatures. -/
def bare (x : Command (types₅ Γ) ⊕ In₆ π) : Command (types₅ Γ) ⊕ In₅ Γ :=
  x.map id fun | .next es _ => .next es | .last _ => .last | .session a b => .session a b
theorem unsigned_add (w : Log (scheme₆ π test)) (x y m) : unsigned (w.add (.step i run x y m)) = (unsigned w).add (.step i run (bare x) y.1 m) := by
  rcases x with x | x <;> cases x <;> rfl
theorem started_unsigned {w : Log (scheme₆ π test)} {t} (h : (unsigned w).Started i run t) : w.Started i run t := by
  obtain ⟨o, m, h⟩ := h
  obtain ⟨e, h, q⟩ := List.mem_map.1 h
  rcases e with ⟨_, _, x | x, y, _⟩ | _ <;> cases q
  exact ⟨y, _, h⟩
theorem passes {x x'} {d : Desk π test} (h : Tracks (unsigned d.log) d.game.log) (ok : Admits C test n Qr R₀ d.log i run x) (a : Alike (bare x) x') :
    Passes i run n Qr R₀ d.game.log x' := by
  refine ⟨h.allows a (by have := ok.2.1; rcases x with x | x <;> cases x <;> exact this), fun l t s => ?_⟩
  obtain ⟨t', s⟩ := h.started i run t s
  refine ok.2.2 ?_ t' (started_unsigned i run s)
  rcases x with x | x
  · rfl
  · cases x <;> cases a <;> cases l
theorem desk_one (x) {d : Desk π test} (h : Tracks (unsigned d.log) d.game.log) : desk C n Qr 1 z x d = desk C n Qr 0 z x d := by
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · cases y <;> simp [desk]
  · simp only [desk]
    split_ifs with ok
    · congr 1
      rcases x with x | x
      · cases x <;> simp only [working]
        case keygen c a =>
          refine if_congr .rfl (bind_congr fun e => ?_) rfl
          exact congrArg (· >>= _) (acting_one i run C n Qr z _ (passes (d := d) i run C n Qr h ok (.keygen ..)))
        all_goals exact acting_one i run C n Qr z _ (passes i run C n Qr h ok (.same _))
      · cases x <;> simp only [working, acting_next, acting_seal, acting_last, dealing_one, reading_one]
        exact acting_one i run C n Qr z _ (passes i run C n Qr h ok (.same _))
    · rfl
  · rfl
  · rfl

/-! ## The two logs grow alike -/
theorem play_log {x} {d : Desk π test} {P : Said₅ Γ → Prop} (h : Leaves (fun r => P r.1.1) (step₅ test i run x (d.game.state i))) :
    Leaves (fun r => ∃ y, r.1 = some y ∧ P y.1 ∧ r.2.game.log = d.game.log.add (.step i run x y.1 y.2)) (play C n Qr 0 z i run x d) := by
  rw [play, if_pos (by simp)]
  exact lv_map (lv_mono (lv_serve h _ _) fun _ p => ⟨_, rfl, p, rfl⟩)
theorem acting_log (x t) (d : Desk π test) :
    Leaves (fun r => r.2.game.log = d.game.log.add (.step i run x r.1.1.1 r.1.2)) (acting C n Qr 0 z i run x t d) := by
  refine lv_bind (play_log i run C n Qr z (P := fun _ => True) (lv_all _ fun _ => trivial)) fun r ⟨⟨y, m⟩, e, _, h⟩ => ?_
  rcases r with ⟨o, d'⟩
  cases e
  cases y
  · refine lv_pure ?_; dsimp only; split_ifs <;> exact h
  · exact lv_seq _ fun _ => h
  · exact h
  · exact h
theorem next_quiet (es) {s : (scheme₅ Γ test).State} (h : ∀ r ∈ (s.1 run).1, r.trail = []) :
    Leaves (fun r => r.1.1 = .quiet) (step₅ test i run (.inr (.next es)) s) := by
  rw [step_next]
  rcases e : (s.1 run).1 with _ | r
  · exact rfl
  · refine lv_seq _ fun _ => lv_ite (fun _ => ?_) fun _ => rfl
    rw [if_pos (h r e)]
    exact lv_seq _ fun _ => lv_seq _ fun _ => rfl
theorem working_tracks (x) {d : Desk π test} (s : Sane C z d) (hi : i ∉ C) (h : Tracks (unsigned d.log) d.game.log) :
    Leaves (fun r => Tracks ((unsigned d.log).add (.step i run (bare x) r.1.1.1 r.1.2)) r.2.game.log) (working C n Qr 0 z i run x d) := by
  have act {x x'} (a : Alike x x') (t) (d' : Desk π test) (e : Tracks (unsigned d.log) d'.game.log) :
      Leaves (fun r => Tracks ((unsigned d.log).add (.step i run x r.1.1.1 r.1.2)) r.2.game.log) (acting C n Qr 0 z i run x' t d') :=
    lv_mono (acting_log i run C n Qr z x' t d') fun _ q => q ▸ e.both a _ _ _
  rcases x with x | x
  · cases x <;> simp only [working]
    case keygen c a =>
      refine lv_ite (fun _ => lv_seq _ fun e => lv_bind (act (.keygen c a _) _ _ h) fun r q => lv_pure ?_) fun _ => h.left _ _
      dsimp only; split <;> exact q
    all_goals exact act (.same _) _ _ h
  · cases x <;> simp only [working]
    case next es sigs =>
      rcases e : d.view (i, run) with _ | ⟨t, id⟩
      · exact h.left _ _
      · refine lv_ite (fun _ => ?_) fun _ => act (.next ..) _ _ h
        split_ifs with l
        · refine lv_bind (play_log i run C n Qr z (P := (· = .quiet)) (next_quiet i run es fun r m => ?_)) fun r ⟨y, _, q, g⟩ => lv_seq _ fun _ => lv_seq _ fun _ =>
            act (.next ..) _ _ ?_
          · have := (s.view i hi run).symm.trans e
            rw [show d.runOf i run = some r from m] at this
            cases this; exact List.eq_nil_of_length_eq_zero l
          · exact (show r.2.game.log = _ from g) ▸ q ▸ h.right _ _
        · exact lv_seq _ fun _ => lv_seq _ fun _ => act (.same _) _ _ h
        · exact act (.same _) _ _ h
    case last sigs =>
      cases (d.view (i, run)).bind (·.2) with
      | none => exact act (.same _) _ _ h
      | some a => exact lv_ite (fun _ => act (.same _) _ _ h) fun _ => act (.last _) _ _ h
    case session a y => exact act (.same _) _ _ h
theorem desk_tracks (x) {d : Desk π test} (s : Sane C z d) (h : Tracks (unsigned d.log) d.game.log) :
    Leaves (fun r => Tracks (unsigned r.2.log) r.2.game.log) (desk C n Qr 0 z x d) := by
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact lv_map (lv_all _ fun _ => h)
  · cases y <;> simp only [desk]
    · exact lv_map (lv_all _ fun _ => h)
    · exact lv_map (lv_all _ fun _ => h)
    · generalize (if _ ∈ C then _ else _ : Party Γ.ρ × Party Γ.ρ) = p
      split <;> refine lv_seq _ fun _ => ?_ <;> split <;> exact lv_map (lv_all _ fun _ => h)
  · exact lv_ite (fun ok => lv_map (lv_mono (working_tracks i run C n Qr z x s ok.1 h) fun r q => (unsigned_add i run d.log x r.1.1 r.1.2).symm ▸ q)) fun _ => h
  · exact h
  · simp only [desk]
    refine lv_ite (fun _ => ?_) fun _ => h
    cases x <;> first | exact lv_map (lv_all _ fun _ => h) | skip
    exact lv_ite (fun _ => lv_map (lv_map (lv_all _ fun _ => h))) fun _ => lv_map (lv_all _ fun _ => h)
theorem start_tracks : Tracks (unsigned (start C z : Desk π test).log) (start C z : Desk π test).game.log := by
  have e : unsigned (start C z : Desk π test).log = (start C z : Desk π test).game.log := by
    simp [start, unsigned, List.map_map, Function.comp_def]
  rw [e]; exact ⟨fun _ => .rfl, fun _ => rfl, rfl, fun _ _ t s => ⟨t, s⟩, fun _ _ _ => id, fun _ => le_rfl⟩
theorem only_true {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
end Logging
open Logging

theorem logs_of (h : Keeps) : Logs := fun Γ π test C n Qr R R₀ A _ _ => by
  refine mean_mono _ fun z _ => mean_mono _ fun u _ => ?_
  obtain ⟨s, keep⟩ := h Γ π test R₀ C n Qr z
  obtain ⟨e, l⟩ := Only.serve_eq (P := fun _ => True) (h := desk C n Qr 1 z) (h' := desk C n Qr 0 z)
    (I := fun d => Sane C z d ∧ Tracks (unsigned d.log) d.game.log)
    (fun x d _ a => ⟨desk_one C n Qr z x a.2, lv_and (keep x d a.1) (desk_tracks C n Qr z x a.1 a.2)⟩) (only_true (A (given₆ C test z))) ⟨s, start_tracks C z⟩
  simp only [run, e, mean_lawWith_seq, mean_lawWith_pure]
  refine mean_mono _ fun r m => mean_mono _ fun _ _ => ind_mono fun w => ⟨⟨w.1.1, w.1.2.1, ?_⟩, w.2⟩
  exact (lawWith_leaves l _ r m).2.fresh w.1.2.2

end Glaze.Game.Generated.Seal
