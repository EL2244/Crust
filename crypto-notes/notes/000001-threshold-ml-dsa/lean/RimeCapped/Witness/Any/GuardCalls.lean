import RimeCapped.Witness.Any.Base
import RimeCapped.Witness.GuardMoves
/-! # The callers of the controls make few calls of the oracles -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {α β : Type} {D : Draws G} {a b : ℕ}

/-! ## The code of a signer -/
theorem signers_le (S : Signers G) : G.ρ.T ≤ G.N := S.2 ▸ (card_le_univ _).trans_eq (Fintype.card_fin _)
theorem one_call (z) : (call z : Code D _).Calls (fun _ => true) 1 := .call_one _
theorem one_ask (c) : (Code.ask D c).Calls (fun _ => true) 1 := one_call _
theorem one_keyed (c) : (Code.keyed D c).Calls (fun _ => true) 1 := one_call _
theorem two_tag (vw i l) : (Code.tag D vw i l).Calls (fun _ => true) 2 := (one_ask _).bind (b := 1) fun x => one_keyed (.tag _ _ x)
theorem all_commit (hK : G.ρ.K ≤ 256) (i A gid) : (commit D i A gid).run.Calls (fun _ => true) 2048 :=
  .mono (calls_lzero (.sample _ _) fun _ => calls_lbind (one_ask _) fun _ => calls_lbind (one_keyed _) fun _ =>
    calls_lbind (.each fun _ => (one_ask _).map) fun _ => calls_ozero (calls_need _) fun _ => calls_lbind (one_ask _) fun _ =>
    calls_lbind (one_ask _) fun _ => calls_lbind (b := 0) (one_ask _) fun _ => calls_ozero (calls_need _) fun _ =>
    calls_ozero (calls_need _) fun _ => trivial) (by omega)
theorem all_answer (hT : G.ρ.T ≤ 256) (hN : G.N ≤ 256) (hK : G.ρ.K ≤ 256) (x key m s) : (answer D x key m s).Calls (fun _ => true) 2048 := by
  have tk {β : Type} {h} {step : Party G → Session G → Step D (β × State G)} (k : ∀ i u, (step i u).run.Calls (fun _ => true) 2048) :
      (s.take D h step).Calls (fun _ => true) 2048 := by
    rw [State.take]
    cases s.sessions[h]?
    exacts [trivial, (k _ _).map]
  cases m <;> rw [answer]
  case hash => exact .mono (one_call _).map (by decide)
  case ask => exact .mono (one_call _).map (by decide)
  case deal => trivial
  case name => trivial
  case commit =>
    cases Option.filter _ s.gid
    exacts [trivial, (all_commit hK _ _ _).map]
  case expire => exact Prog.Calls.map (tk fun _ _ => trivial)
  all_goals refine tk fun i u => ?_; cases u <;> try trivial
  · exact .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0)
      (calls_ozero (calls_need _) fun _ => calls_lbind (b := 0) (one_ask _) fun _ => trivial) fun _ => trivial) (by decide)
  · refine .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0) (calls_obind
      (calls_oeach' fun _ => calls_lbind (b := 0) (one_ask _) fun _ => calls_ozero (calls_need _) fun _ => calls_need _) fun _ =>
      calls_lbind (.each (a := 2) fun _ => calls_ozero (calls_need _) fun e => calls_lbind (b := 1) (one_ask _) fun v => ?_) fun _ =>
        calls_lbind (b := 0) (one_ask _) fun _ => calls_opure _) fun _ => trivial) (by omega)
    generalize places _ _ v e = z
    exact calls_ozero (calls_need _) fun _ => calls_lbind (b := 0) (one_ask _) fun _ => calls_ozero (calls_need _) fun _ => trivial
  · exact .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0) (calls_ozero (calls_need _) fun _ =>
      calls_lbind (.digest (fun _ => one_call _) _ _) fun _ => calls_lbind (one_ask _) fun _ =>
        calls_lbind (b := 0) (.each fun _ => .ite (two_tag ..) trivial) fun _ => trivial) fun _ => trivial) (by omega)
  · exact .mono (calls_ozero (calls_need _) fun _ => calls_obind (b := 0) (calls_obind
      (calls_oeach' fun _ => calls_lbind (b := 0) (one_ask _) fun _ => calls_ozero (calls_need _) fun _ => calls_need _) fun _ =>
      calls_obind (calls_discard (calls_oeach' (k := 2) fun _ => by
        split_ifs
        exacts [calls_lbind (b := 0) (two_tag ..) fun _ => calls_need _, trivial])) fun _ =>
      calls_lift (.each fun _ => calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ =>
        calls_lbind (.challengeOf (fun _ => one_call _) _ _) fun _ => calls_lbind (b := 0) (one_ask _) fun _ =>
          calls_ozero (calls_need _) fun _ => trivial)) fun _ => trivial) (by omega)
  · exact .mono (calls_ozero (calls_need _) fun _ => calls_ozero (calls_need _) fun _ => calls_lbind (b := 0)
      ((one_ask _).bind fun _ => .bind (b := 0) (.each fun _ => .ite (one_keyed _) trivial) fun _ => trivial) fun _ => trivial) (by omega)
theorem all_inside (hT : G.ρ.T ≤ 256) (hN : G.N ≤ 256) (hK : G.ρ.K ≤ 256) (x key m s) : (inside D x key m s).Calls (fun _ => true) 2048 := by
  have k := all_answer (D := D) hT hN hK x key m s
  cases m <;> try exact k
  rw [inside]
  cases s.gid
  exacts [trivial, (all_commit hK _ _ _).map]

/-! ## The caller -/
theorem one_move (m : Move G) : (call m : Lead D _).Calls (fun _ => true) 1 := .call_one _
theorem calls_byCode {p : Code D α} (h : p.Calls (fun _ => true) a) : (byCode D p).Calls (fun _ => true) a := by
  refine .mono (.via (k := 1) (fun z => ?_) h) (by omega)
  rcases z with y | c | _ | _ | _
  exacts [one_move _, one_move _, .sample _ _, trivial, trivial]
/-- The code makes at most n moves, from each state of the corrupt signers. -/
def Moves (p : Crew D α) (n : ℕ) : Prop := ∀ s, (p s).Calls (fun _ => true) n
namespace Moves
theorem mono {p : Crew D α} (h : Moves p a) (l : a ≤ b) : Moves p b := fun s => (h s).mono l
theorem pure (x : α) : Moves (pure x : Crew D α) a := fun _ => trivial
theorem bind {p : Crew D α} {f : α → Crew D β} (h : Moves p a) (h' : ∀ x, Moves (f x) b) : Moves (p >>= f) (a + b) :=
  fun s => (h s).bind fun r => h' r.1 r.2
theorem lift {p : Lead D α} (h : p.Calls (fun _ => true) a) : Moves (liftM p : Crew D α) a := fun _ => h.bind (b := 0) fun _ => trivial
theorem each {n} {f : Fin n → Crew D α} (h : ∀ i, Moves (f i) a) : Moves (each n f) (n * a) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact ((h 0).bind fun _ => (ih fun i => h i.succ).bind (b := 0) fun _ => pure _).mono (by ring_nf; omega)
theorem obind {p : OptionT (Crew D) α} {f : α → OptionT (Crew D) β} (h : Moves p.run a) (h' : ∀ x, Moves (f x).run b) :
    Moves (p >>= f).run (a + b) := by
  rw [OptionT.run_bind]
  exact bind (p := p.run) h fun | none => pure _ | some x => h' x
theorem olift {p : Crew D α} (h : Moves p a) : Moves (liftM p : OptionT (Crew D) α).run a := h.bind (b := 0) fun _ => pure _
theorem need (o : Option α) : Moves (need o : OptionT (Crew D) α).run 0 := pure _
theorem opure (x : α) : Moves (Pure.pure x : OptionT (Crew D) α).run 0 := pure _
theorem all [Inhabited α] {f : Fin G.ρ.T → Crew D (Option α)} (h : ∀ n, Moves (f n) a) : Moves (all D f).run (G.ρ.T * a) :=
  (each h).olift.obind (b := 0) fun _ => need _
end Moves
section
variable (hN : G.N ≤ 256) (hK : G.ρ.K ≤ 256) (P : Plan G)
include hN hK
theorem moves_send (n m) : Moves (send D P n m) 2048 := fun s => by
  unfold send
  split_ifs
  exacts [calls_byCode (all_inside ((signers_le P.S).trans hN) hN hK ..), (one_move m).map.mono (by decide)]
omit hK in
include P in
theorem moves_all [Inhabited α] {f : Fin G.ρ.T → Crew D (Option α)} (h : ∀ n, Moves (f n) 2048) : Moves (all D f).run (2 ^ 19) :=
  (Moves.all h).mono (by have := (signers_le P.S).trans hN; omega)
theorem moves_reveals (msg mute) : Moves (reveals D P msg mute).run (5 * 2 ^ 19) := by
  have hT := (signers_le P.S).trans hN
  have pl (r j) : (placed D P r j).run.Calls (fun _ => true) 258 := .mono (calls_obind
    (calls_oeach' fun _ => calls_lbind (one_move (.ask _)) fun _ => calls_need _) fun _ =>
      calls_lbind (one_move (.ask _)) fun _ => calls_lbind (b := 0) (one_move (.ask _)) fun _ => trivial) (by omega)
  exact ((moves_all hN P fun _ => moves_send hN hK P _ (.commit _)).obind fun _ =>
    (moves_all hN P fun _ => moves_send hN hK P _ (.open ..)).obind fun _ => (Moves.lift (.each fun _ => pl _ _)).olift.obind fun _ =>
    (moves_all hN P fun _ => moves_send hN hK P _ (.refine ..)).obind fun _ =>
    (moves_all hN P fun _ => moves_send hN hK P _ (.reveal ..)).obind fun _ => .opure _).mono (by omega)
theorem moves_signs (skip r) : Moves (signs D P skip r) (2 ^ 19) := by
  refine (Moves.each (a := 2048) fun n => ?_).mono (by have := (signers_le P.S).trans hN; omega)
  split_ifs
  exacts [.pure _, moves_send hN hK P _ (.sign ..)]
theorem moves_gather (msg pick) : Moves (gather D P msg pick).run (7 * 2 ^ 19) :=
  ((moves_reveals hN hK P _ _).obind fun _ => (moves_signs hN hK P _ _).olift.obind fun _ => (Moves.need _).obind fun _ => (Moves.need _).obind fun _ =>
    (moves_all hN P fun _ => moves_send hN hK P _ (.respond ..)).obind fun _ => .opure _).mono (by omega)
omit P in
theorem calls_turns (x t gid j) (l : List (Signers G × Bytes)) (first) : (turns D x t gid j l first).Calls (fun _ => true) (l.length * 2 ^ 22) := by
  induction l generalizing first with
  | nil => trivial
  | cons y l ih =>
    exact .bind_le (moves_gather hN hK _ _ _ _) (fun _ => (ih _).bind (b := 0) fun _ => trivial) (by rw [List.length_cons]; omega)
end
theorem calls_dealt (rest gid) : (dealt D rest gid).Calls (fun _ => true) 2 :=
  (one_move (.deal rest)).bind (b := 1) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem calls_watch {𝒜 : Input G → Lead D α} (hT : G.ρ.T ≤ 256) (hN : G.N ≤ 256) (hK : G.ρ.K ≤ 256)
    (h : ∀ x, (𝒜 x).Calls (fun _ => true) (2 ^ 24)) (E : View G α → Prop) :
    (watch (answer D) 𝒜 fun v => pure (E v)).Calls (fun _ => true) (2 ^ 36) :=
  .sample_bind fun a => .sample_bind fun key => .sample_bind fun _ => .bind_le (b := 0)
    (Prog.Calls.serve (o := fun _ => true) (k := 2048) (h := answer D a key) (fun m s => all_answer hT hN hK a key m s) (h _) _)
    (fun _ => trivial) (by norm_num)

theorem calls_sessions (hN : G.N ≤ 256) (hK : G.ρ.K ≤ 256) {gid j} {l : List (Signers G × Bytes)} (hl : l.length ≤ 2)
    (E : View G (List (Option (Fin G.ρ.T → Masked))) → Prop) :
    (watch (answer D) (sessions D gid j l) fun v => pure (E v)).Calls (fun _ => true) (2 ^ 36) := by
  rcases l with _ | ⟨y, l⟩
  · exact .sample_bind fun _ => .sample_bind fun _ => .sample_bind fun _ => trivial
  exact calls_watch ((signers_le y.1).trans hN) hN hK
    (fun _ => .bind_le (calls_dealt ..) (fun _ => calls_turns hN hK ..) (by omega)) E
theorem calls_split (hN : G.N ≤ 256) (hK : G.ρ.K ≤ 256) {gid} {S : Signers G} {msg l}
    (E : View G (Option (Fin G.ρ.T → Option (Fin G.ρ.K → Bool)) × State G) → Prop) :
    (watch (answer D) (split D gid S msg l) fun v => pure (E v)).Calls (fun _ => true) (2 ^ 36) :=
  calls_watch ((signers_le S).trans hN) hN hK (fun _ => .bind_le (calls_dealt ..)
    (fun _ => ((moves_reveals hN hK _ _ _).obind fun _ => (moves_signs hN hK _ _ _).olift) _) (by omega)) E
end RimeCapped.Any.Wit
