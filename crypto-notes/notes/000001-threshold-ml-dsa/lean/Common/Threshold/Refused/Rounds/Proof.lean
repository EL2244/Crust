import Common.Threshold.Refused.Rounds.Statement
import Common.Threshold.Refused.Proof.Swap
import Common.Threshold.Witness.Rounds.Signed
/-! # The swap in the runs of other coordinators -/
noncomputable section
namespace Common.Threshold.Refused.Rounds.Proof
open Classical Finset Function Common Common.Threshold.Rounds Common.Threshold.Refused.Proof
variable {τ : Types} {O α σ : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {own : ℕ → Prop} {w : Log S}

/-! ## Logs -/
theorem voided_twice (x : Command τ ⊕ S.In) : voided (voided x) = voided x := by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem voided_away (run) (x : Command τ ⊕ S.In) : voided (voidedAway own run x) = voided x := by
  unfold voidedAway; split_ifs; exacts [rfl, voided_twice x]
theorem away_voided : (w.voidedAway own).voided = w.voided := by
  simp only [Log.voided, Log.voidedAway, List.map_map]
  exact congrArg _ (List.map_congr_left fun e _ => by cases e <;> simp only [comp_apply, voided_away])
theorem mem_away {i run x o n} : .step i run x o n ∈ (w.voidedAway own).events ↔
    ∃ y, voidedAway own run y = x ∧ .step i run y o n ∈ w.events := by
  refine List.mem_map.trans ⟨fun ⟨e, m, h⟩ => ?_, fun ⟨y, e, m⟩ => ⟨_, m, e ▸ rfl⟩⟩
  cases e <;> cases h
  exact ⟨_, rfl, m⟩
theorem corrupt_away : (w.voidedAway own).Corrupt = w.Corrupt := by rw [← corrupt_voided, away_voided, corrupt_voided]
theorem noted_away : (w.voidedAway own).Noted = w.Noted := by rw [← noted_voided, away_voided, noted_voided]
theorem born_away : (w.voidedAway own).Born = w.Born := by rw [← born_voided, away_voided, born_voided]
theorem honest_away : M.Honest (w.voidedAway own) = M.Honest w := by rw [← honest_voided, away_voided, honest_voided]
theorem fit_away : M.Fit (w.voidedAway own) = M.Fit w := by rw [← fit_voided, away_voided, fit_voided]
theorem unstarted_away {i run} : (∀ t, ¬ (w.voidedAway own).Started i run t) ↔ ∀ t, ¬ w.Started i run t := by
  rw [← unstarted_voided, away_voided, unstarted_voided]
theorem fitting_of {w' : Log S} (c : w'.Clean = w.Clean) : M.Fitting w' = M.Fitting w := by funext x; unfold Model.Fitting; rw [c]
theorem fitting_away : M.Fitting (w.voidedAway own) = M.Fitting w :=
  fitting_of (by funext c; simp only [Log.Clean, corrupt_away]; rfl)
theorem started_away {i run h c a} (s : (w.voidedAway own).Started i run (.reshare h c a)) :
    w.Started i run (.reshare h c a) ∨ h.com.T = 1 ∧ h.com.parties = ∅ := by
  obtain ⟨o, n, m⟩ := s
  obtain ⟨y, e, m⟩ := mem_away.1 m
  unfold voidedAway at e
  split_ifs at e
  · exact .inl ⟨o, n, e ▸ m⟩
  · rcases y with (_ | _ | _ | _ | _) | _ <;> cases e
    exact .inr ⟨rfl, rfl⟩
theorem fit_void (void : ∀ l, M.tolerates ⟨1, ∅, l⟩ ∅) {h : Holding τ} (e : h.com.T = 1 ∧ h.com.parties = ∅) : M.Fit w h := by
  obtain ⟨k, T, P, l⟩ := h
  obtain ⟨rfl, rfl⟩ : T = 1 ∧ P = ∅ := e
  exact void l
/-- Safety passes to a log with the same parties, births and fit holdings, whose commands to reshare are those of the first
or void. -/
theorem safe_of (void : ∀ l, M.tolerates ⟨1, ∅, l⟩ ∅) {w' : Log S} {t : Task τ} (pub : w'.pub = w.pub) (fitting : M.Fitting w' = M.Fitting w)
    (fit : M.Fit w' = M.Fit w) (born : ∀ h, w.Born h → w'.Born h)
    (st : ∀ i run h c a, w'.Started i run (.reshare h c a) → w.Started i run (.reshare h c a) ∨ h.com.T = 1 ∧ h.com.parties = ∅)
    (s : t.Safe M w) : t.Safe M w' := by
  refine ⟨pub ▸ s.1, fitting ▸ s.2.1, fun x m => ⟨fitting ▸ (s.2.2 x m).1, ?_, fun i run h c a u e => ?_⟩⟩
  · obtain ⟨h, e, p⟩ := (s.2.2 x m).2.1
    refine ⟨h, e, born h p.1, fun h' r => fit ▸ p.2 h' ?_⟩
    induction r with
    | first => exact .first
    | next _ a ih =>
      obtain ⟨aux, c, m, i, e, run, u⟩ := a
      refine .next ih ⟨aux, c, m, i, pub ▸ e, run, (st _ _ _ _ _ u).resolve_right fun v => ?_⟩
      rw [v.2] at m; cases m
  · exact (st _ _ _ _ _ u).elim (fun u => fit ▸ (s.2.2 x m).2.2 i run h c a u e) (fit_void void)
theorem safe : Safe := fun τ O RO S M own w t void => by
  refine ⟨safe_of void rfl fitting_away fit_away (fun h b => by rw [born_away]; exact b) fun _ _ _ _ _ => started_away, fun i run h new aux o =>
    ⟨fun n => ?_, fun x m e u s => u ((s.2.2 x m).2.2 i run h new aux ⟨o, [], List.mem_cons_self⟩ e)⟩⟩
  set w' := w.add (.step i run (.inl (.reshare h new aux)) o [])
  have cor : w'.Corrupt = w.Corrupt := by funext j; simp [w', Log.Corrupt, Log.add]
  have note : w'.Noted = w.Noted := by
    funext j k y
    refine propext ⟨fun ⟨x, o', n, m, u⟩ => ?_, fun ⟨x, o', n, m, u⟩ => ⟨x, o', n, List.mem_cons_of_mem _ m, u⟩⟩
    rcases List.mem_cons.1 m with e | m
    · cases e; cases u
    · exact ⟨x, o', n, m, u⟩
  have party : w'.Party = w.Party := rfl
  have hon : M.Honest w' = M.Honest w := by funext x c; simp only [Model.Honest, party, cor, note]
  refine safe_of void rfl ?_ ?_ (fun x b => ?_) fun j k x c a ⟨o', l, m⟩ => ?_
  · rw [fitting_away, fitting_away]; exact fitting_of (by funext c; simp only [Log.Clean, party, cor])
  · rw [fit_away, fit_away]; funext x; unfold Model.Fit; rw [hon]
  · rw [born_away] at b ⊢
    exact b.imp_right fun ⟨c, m, j, e, k, y, ⟨o', l, s⟩, u⟩ => ⟨c, m, j, e, k, y, ⟨o', l, List.mem_cons_of_mem _ s⟩, note ▸ u⟩
  · rcases List.mem_cons.1 m with e | m
    · simp only [voidedAway, if_neg n, voided, Event.step.injEq, Sum.inl.injEq, Command.reshare.injEq] at e
      exact .inr (by rw [e.2.2.1.1]; exact ⟨rfl, rfl⟩)
    · exact .inl ⟨o', l, m⟩

/-! ## The play -/
theorem away_answer (ok : M.Deaf) (x) (g : Config S) : (swapAway own x).serve M.answer { g with log := g.log.voidedAway own } =
    (fun r => (r.1, { r.2 with log := r.2.log.voidedAway own })) <$> M.answer x g := by
  have step (i run x) : S.step i run (voidedAway own run x) = S.step i run x := by rw [← ok.step, voided_away, ok.step]
  have allows (i run x) : M.allows (g.log.voidedAway own) i run (voidedAway own run x) ↔ M.allows g.log i run x := by
    rw [← ok.allows, away_voided, voided_away, ok.allows]
  have left (run) (x : Command τ ⊕ S.In) : (voidedAway own run x).isLeft = x.isLeft := by
    rw [← voided_isLeft, voided_away, voided_isLeft]
  have cor (i) : M.corruptible (g.log.voidedAway own) i ↔ M.corruptible g.log i := by rw [← ok.corruptible, away_voided, ok.corruptible]
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [swapAway, serve_call]
  · rfl
  · simp only [Refused.Proof.answer_step, Config.step, corrupt_away, allows, step, left, unstarted_away]
    split_ifs
    · simp only [_root_.map_bind]; rfl
    · rfl
  · simp only [Model.answer, corrupt_away, cor]
    split_ifs <;> rfl
  · simp only [Model.answer, corrupt_away]
    split_ifs
    · simp only [Functor.map_map]
    · rfl
theorem away_serve (ok : M.Deaf) (p : Prog (Move S) Move.Reply α) (g : Config S) :
    (p.via (swapAway own)).serve M.answer { g with log := g.log.voidedAway own } =
      (fun r => (r.1, { r.2 with log := r.2.log.voidedAway own })) <$> p.serve M.answer g := by
  induction p generalizing g with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b g)
  | ask x k ih =>
    show ((swapAway own x >>= fun r => (k r).via (swapAway own)).serve _ _) = _ <$> (M.answer x g >>= fun r => (k r.1).serve _ r.2)
    simp only [serve_seq, away_answer ok, bind_map_left, ih, _root_.map_bind]

/-! ## The coordinator beside the cheaters -/
section
variable {Q Q' Q'' β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem via_seq (f : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (k : α → Prog Q R β) :
    (p >>= k).via f = p.via f >>= fun a => (k a).via f := by
  induction p with
  | ret a => rfl
  | draw q k' ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k' ih => exact (congrArg (f x >>= ·) (funext ih)).trans (LawfulMonad.bind_assoc ..).symm
theorem via_map' (f : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (g : α → β) : (g <$> p).via f = g <$> p.via f := via_seq f p _
theorem via_call' (f : (x : Q) → Prog Q' R' (R x)) (x) : (call x).via f = f x := bind_pure (f x)
theorem serve_hosts {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} {f : (x : Q') → Prog Q' R' (R' x)} (e : ∀ x s, h' x s = (h x s).via f)
    (p : Prog Q R α) (s) : p.serve h' s = (p.serve h s).via f := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (congrArg₂ (· >>= ·) (e x s) (funext fun r => ih r.1 r.2)).trans (via_seq ..).symm
theorem serve_after {h : (x : Q) → σ → Prog Q R (R x × σ)} {f : (x : Q) → Prog Q R (R x)} (e : ∀ x s, (f x).serve h s = (h x s).via f)
    (p : Prog Q R α) (s) : (p.via f).serve h s = (p.serve h s).via f := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (serve_seq ..).trans ((congrArg₂ (· >>= ·) (e x s) (funext fun r => ih r.1 r.2)).trans (via_seq ..).symm)
end
variable (K : Coordinator S) (B : Cheaters S)
theorem guard_away (s pub past) (x : Move S) (u) : (swapAway (K.link · = s) x).serve (K.guard s pub past) u =
    (K.guard s pub past x u).via (swapAway (K.link · = s)) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [swapAway, serve_call, Coordinator.guard, via_map', via_call']
  by_cases e : K.link run = s
  · simp only [voidedAway, if_pos e]
    split_ifs
    iterate 2 simp only [via_map', via_call', swapAway, voidedAway, if_pos e]
    rfl
  · rw [if_neg fun c => e c.1, if_pos (.inl e), if_neg fun c => e c.1, if_pos (.inl e), via_map', via_call']; rfl
theorem host_away (pub t l) (x : Act S) (z) : K.host (B.swapped K) pub t l x z =
    (K.host B pub t l x z).via (swapAway (K.link · = B.name)) := by
  obtain ⟨b, u, rs⟩ := z
  cases x with
  | oracle x => exact ((via_map' ..).trans (congrArg _ (via_call' ..))).symm
  | net x =>
    simp only [Coordinator.host]
    split_ifs
    · exact ((via_map' ..).trans (congrArg _ (via_call' ..))).symm
    · rfl
  | round ask =>
    simp only [Coordinator.host, via_seq]
    exact congrArg₂ (· >>= ·) (serve_after (guard_away K _ _ _) _ _) rfl
theorem life_away (pub n m b u l) : K.life (B.swapped K) pub n m b u l = (K.life B pub n m b u l).via (swapAway (K.link · = B.name)) := by
  induction n generalizing m b u l with
  | zero => rfl
  | succ n ih =>
    simp only [Coordinator.life, via_seq]
    refine congrArg₂ (· >>= ·) (serve_after (guard_away K _ _ _) _ _) (funext fun r => ?_)
    exact congrArg₂ (· >>= ·) (serve_hosts (host_away K B pub _ l) _ _) (funext fun r => ih ..)
theorem calls_away {o : Move S → Bool} (h : ∀ i run y, o (.step i run (voided y)) = o (.step i run y)) {p : Prog (Move S) Move.Reply α} {m}
    (u : p.Calls o m) : (p.via (swapAway own)).Calls o m := by
  induction p generalizing m with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih =>
    rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
    case step =>
      have e : o (.step i run (voidedAway own run x)) = o (.step i run x) := by unfold voidedAway; split_ifs; exacts [rfl, h ..]
      exact ⟨(congrArg Bool.toNat e).le.trans u.1, fun r => e.symm ▸ ih r (u.2 r)⟩
    all_goals exact ⟨u.1, fun r => ih r (u.2 r)⟩
theorem exact : Exact := fun τ O RO S M K B n => by
  refine ⟨fun ok E C win => congrArg E.Pr ?_, fun kind m x h u => ?_⟩
  · unfold Model.game Model.play
    simp only [LawfulMonad.bind_assoc]
    refine congrArg (S.setup >>= ·) (funext fun d => ?_)
    have := away_serve (own := (K.link · = B.name)) ok (K.beside B n (d.1, fun i => if i ∈ C then some (d.2.1 i) else none))
      ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
    rw [show (⟨d.1, C.toList.map .corrupt⟩ : Log S).voidedAway _ = ⟨d.1, C.toList.map .corrupt⟩ from
      congrArg (Log.mk _) (by rw [List.map_map]; rfl)] at this
    have e (x) : K.beside (B.swapped K) n x = (K.beside B n x).via (swapAway (K.link · = B.name)) := life_away ..
    rw [e, this, bind_map_left]
    rfl
  · rw [Coordinator.beside, life_away]; exact calls_away h u
theorem spends {s h n} (u : Votes.Spends (K.beside B n) s h) : Votes.Spends (K.beside (B.swapped K) n) s h := fun x =>
  ⟨(exact _ _ _ _ (.static fun _ => 0) K B n).2 _ _ x (fun _ _ _ => rfl) (u x).1,
    (exact _ _ _ _ (.static fun _ => 0) K B n).2 _ _ x (fun _ _ _ => rfl) (u x).2⟩
theorem met : Met := fun _ _ _ _ _ _ _ =>
  ⟨⟨fun _ _ _ _ _ => trivial, fun _ _ u => (Nat.zero_le _).trans_lt u.1⟩,
    ⟨fun i run x => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    fun _ => ⟨Nat.one_pos, Nat.zero_le _⟩⟩
theorem votesMldsa : VotesMldsa := fun full p N code π a L B M C n s h c o d u => by
  have e := (exact _ _ _ _ M (Votes.coordinator code π a L) B n).1 d World.rom.env C
  simp only [e]
  exact Threshold.Rounds.Witness.votes_over_mldsa.1 full p N code π a L _ M C n s h c o (spends _ _ u)
theorem chargesMldsa : ChargesMldsa := fun full p N code auth C n s h B c i u => by
  have d : (Model.adaptive (S := Evidence.scheme (Γ := World.rom.mldsa full Stock.key p 55) code id) fun c => c.T - 1).Deaf :=
    ⟨fun i run x => by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl, fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have e := (exact _ _ _ _ _ (Evidence.coordinator code id auth) B n).1 d World.rom.env C
  simp only [e]
  exact (Threshold.Rounds.Witness.charges_over_mldsa.1 full p N code auth C n s h c).1 _ i (spends _ _ u)
end Common.Threshold.Refused.Rounds.Proof
