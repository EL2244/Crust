import Block.Requests.Proof.Round
import Block.Proof.Many.Looks
/-! # The reduction answers each step as the game with lists does -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {w : Config (lists Q)} {u : Seen Q} {r : Config (scheme Q)} {X : Command τ' ⊕ In ⊕ Reply}

theorem lists_step (c : w.log.Corrupt = bad) (h : Guard w.log i n X) : (model' Q).answer (.step i n X) w = .draw (.pure ()) fun _ =>
    (fun ρ => (some ρ.1.1, ⟨w.log.add (.step i n X ρ.1.1.1 ρ.1.1.2), update w.state i ρ.1.2, ρ.2⟩)) <$> (step i n (w.state i) X).serve (host' Q bad i) w.shared := by
  rw [Model.answer, if_pos h, ← lists_link (c ▸ h.1), c]
  refine congrArg (Prog.draw _) (funext fun _ => (Prog.bind_ret_left ..).trans (congrArg (Prog.bind _) (funext fun ρ => congrArg Prog.ret ?_)))
  congr!
theorem serve_oracles' {α : Type} (q : Ora α) (z) : (q.via fun z => (.ask (.inl (.inl z)) .ret : Party' _)).serve (host' Q bad i) z = (·, z) <$> q := by
  induction q with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem sends_head (l : List (Slot × Act rounds Val F)) :
    sends (l.map (Prod.map id (Act.head rounds))) = (sends l).map fun e => (e.1, e.2.1, ()) := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨a, _ | _ | _ | _ | _⟩ := e <;> first | exact ih | exact congrArg _ ih
theorem follows_head (l : List (Slot × Act rounds Val F)) : follows (l.map (Prod.map id (Act.head rounds))) = follows l := by
  induction l with
  | nil => rfl
  | cons e l ih => obtain ⟨a, _ | _ | _ | _ | _⟩ := e <;> first | exact ih | rfl
theorem placeOf_map (o) (l : List (Slot × Place × Val)) : placeOf o (l.map fun e => (e.1, e.2.1, ())) = placeOf o l := by
  cases l <;> simp [placeOf, Function.comp_def]
abbrev After (bad : ℕ → Prop) (w : Config (lists Q)) (u : Seen Q) (i n : ℕ) (X : Command τ' ⊕ In ⊕ Reply)
    (ρ : (((lists Q).Out × List (Note τ')) × State) × World') (ρ' : (((lists Q).Out × List (Note τ')) × Seen Q) × Config (scheme Q)) : Prop :=
  ρ.1.1 = ρ'.1.1 ∧ Tie bad ⟨w.log.add (.step i n X ρ.1.1.1 ρ.1.1.2), update w.state i ρ.1.2, ρ.2⟩
    { ρ'.1.2 with log := u.log.add (.step i n X ρ.1.1.1 ρ.1.1.2) } ρ'.2
variable (H : Tie bad w u r) (g : Guard w.log i n X)
include H g
theorem round_sim {o x Go notes} (O : Opens u (r.state i) i n X o x Go notes) :
    Sim (After bad w u i n X) ((round i n (w.state i) o x notes).serve (host' Q bad i) w.shared) ((u.round i n o x notes).serve (model Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.log ▸ H.corrupt
  have P := pace (Q := Q) (o := o) (x := x) (Go := Go) (n := n) o.list (.start H.rcorrupt H.rheads) o.once (H.corrupt ▸ g.1)
    (le_trans (Set.encard_le_encard (H.attempts (P' := (X = .inl ·)) ?_)) g.2.1) (fun a m e c st => ?_) (fun a m b _ => fresh_place H O m b) fun a m z e₁ e₂ e₃ => ?_
  · rw [round, Seen.round, serve_seq, serve_seq, serve_oracles', bind_map_left, H.state]
    refine P.bind fun ⟨l, m⟩ ⟨⟨l', _⟩, r'⟩ ⟨a, b, P⟩ => ?_
    dsimp only at a b P; subst a b
    simp only [sends_head, placeOf_map, follows_head, cu, H.orders, List.nil_append] at P ⊢
    cases e : placeOf o (sends l) with
    | none =>
      have z : sends l = [] := List.head?_eq_none_iff.1 (Option.map_eq_none_iff.1 e)
      refine .ret ⟨rfl, ?_⟩
      simpa [z] using H.round g O P (.inl ⟨z, rfl, rfl, rfl, rfl⟩)
    | some p =>
      have := H.round g O P (.inr ⟨p, e, rfl, rfl, rfl, rfl⟩)
      cases f : follows l <;> rw [f] at this <;> exact .ret ⟨rfl, by simpa using this⟩
  · rintro h S msg sid a ⟨a', m, e⟩
    rcases O with ⟨hd, S', rfl, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ <;> cases e
    exact ⟨hd, _, _, _, m, rfl⟩
  · obtain ⟨k, ⟨b, -⟩ | ⟨_, _, _, _, _, _, b, -, -, d⟩⟩ := H.started _ _ _ st
    · cases (run_inj b).2
    · rcases O with ⟨_, _, rfl, -⟩ | ⟨_, _, -, rfl, -⟩
      exacts [g.2.2 rfl _ ((run_inj b).1 ▸ d), nomatch e]
  · rcases O with ⟨hd, S, -, rfl, -, v, G, f⟩ | ⟨y, V, -, rfl, -, v, e, G⟩
    · exact turn_start (e₁ ▸ G) v (e₃.not.2 (f a m))
    · rw [← e₁] at G
      by_cases c : (r.state i).runs (run n a) = none
      · exact turn_next G v (.inl (e₂.trans c)) fun d => (d (e₂.trans c)).elim
      · obtain ⟨_, b, -, d, s⟩ := H.live i n a c; cases b.symm.trans e
        exact turn_next G v (e₂ ▸ d) fun _ => e₃.2 s
theorem aside_sim {x} (hx : (∃ c' c, X = .inl c' ∧ plain c' = some c ∧ x = .inl c) ∨ ∃ y, X = .inr (.inl y) ∧ x = .inr y) :
    Sim (After bad w u i n X) ((aside i n (w.state i) x).serve (host' Q bad i) w.shared) ((u.aside i n x).serve (model Q).answer r) := by
  have ns (q) : x ≠ .inl (.sign q) := by
    obtain ⟨_, _, -, d, rfl⟩ | ⟨_, -, rfl⟩ := hx; exacts [fun e => plain_sign d q (Sum.inl.inj e), nofun]
  have gr : ¬ r.log.Corrupt i ∧ (model Q).allows r.log i (run n none) x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i (run n none) c) := by
    refine ⟨H.rcorrupt ▸ H.corrupt ▸ g.1, le_trans (Set.encard_le_encard ((H.attempts (P' := fun _ => False) fun _ _ _ _ _ e => (ns _ e).elim).trans
      (by rintro _ ⟨h, S, m, l, a, b⟩; exact ⟨h, S, m, l, a, b.resolve_left id⟩))) H.cap, fun e c st => ?_⟩
    obtain ⟨k, ⟨b, _, d, -⟩ | ⟨_, _, _, _, _, _, b, -⟩⟩ := H.started _ _ _ st
    · obtain ⟨_, _, rfl, -⟩ | ⟨_, -, rfl⟩ := hx; exacts [g.2.2 rfl _ ((run_inj b).1 ▸ d), nomatch e]
    · cases (run_inj b).2
  rw [aside, Seen.aside, pushed, Common.serve_map, serve_via, serve_seq, serve_seq, serve_pass, one_step H.rcorrupt gr, H.state]
  refine .sure () ?_
  show Sim _ (_ <$> _) (((_ <$> _) >>= _) >>= _)
  rw [bind_map_left, LawfulMonad.bind_assoc]
  have hq : Leaves (fun ρ : Res × World' => x.isRight → (r.state i).runs (run n none) = none → ρ.1 = ((none, []), r.state i))
      (((r.state i).step i (run n none) x).serve (fun c z => (wide c).serve (host' Q bad i) z) w.shared) := by
    cases x with
    | inl => exact .of_forall (fun _ => nofun) _
    | inr y =>
      by_cases h : (r.state i).runs (run n none) = none
      exacts [by simp only [Machine.step, h]; exact fun _ _ => rfl, .of_forall (fun _ _ a => (h a).elim) _]
  refine (((solo_step (i := i) ⟨H.known i, rfl, fun _ _ => rfl, H.off i n⟩ x ns).serve (wide_call (H.corrupt ▸ g.1)) (s := w.shared) (s' := r.shared)
    ⟨H.prep, rfl, H.wide, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, by rw [H.rheads]; exact (List.append_nil _).symm⟩).leaves hq).bind
    fun ⟨ρ, z'⟩ ⟨_, z⟩ ⟨⟨⟨e, K, _⟩, B⟩, hq⟩ => ?_
  cases (e : ρ = _)
  rw [serve_seq, serve_pass, one_heads]
  exact .ret ⟨rfl, H.aside g hx K B hq⟩
theorem step_sim' : Sim (After bad w u i n X) ((step i n (w.state i) X).serve (host' Q bad i) w.shared) ((u.step i n X).serve (model Q).answer r) := by
  have idle (h : ∀ c, X = .inl c → plain c = none) : Sim (After bad w u i n X) (pure (((none, []), w.state i), w.shared) : Ora _) (pure (((none, []), u), r)) :=
    .ret ⟨rfl, H.idle g h⟩
  rcases X with c | x | y
  · by_cases s : ∃ h S msg sid l, c = .sign ⟨h, S, msg, .inr (sid, l)⟩
    · obtain ⟨h, S, msg, sid, l, rfl⟩ := s
      simp only [step, Seen.step, H.spent, H.state]
      split_ifs with ok
      · exact round_sim H g (.inl ⟨h, S, rfl, rfl, rfl, rfl, .rfl, ok.2⟩)
      · exact idle fun _ e => by cases e; rfl
    · rw [step, Seen.step]
      any_goals exact fun _ _ _ _ _ e => s ⟨_, _, _, _, _, e⟩
      cases e : plain c
      exacts [idle fun _ a => by cases a; exact e, aside_sim H g (.inl ⟨_, _, rfl, e, rfl⟩)]
  · exact aside_sim H g (.inr ⟨_, rfl, rfl⟩)
  · simp only [step, Seen.step, H.orders]
    cases e : u.orders i n
    exacts [idle nofun, round_sim H g (.inr ⟨_, _, rfl, rfl, rfl, rfl, e, .rfl⟩)]
end Block.Requests
