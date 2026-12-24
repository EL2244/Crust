import Common.Threshold.Refused.Aborts.Statement
import Common.Threshold.Refused.Lists.Proof
/-! # The goals on aborts on logs with voided commands -/
noncomputable section
namespace Common.Threshold.Refused.Aborts.Proof
open Classical Finset Function Common Common.Threshold.Witness Common.Threshold.Refused.Proof Common.Threshold.Refused.Lists.Proof
section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} (W : Wire S) {w : Log S}

theorem over_deaf (h : M.Deaf) : (M.over W).Deaf where
  step := h.step
  allows w i run x := and_congr (h.allows w i run x) (by rcases x with (_ | _ | _ | _ | _) | _ <;> simp [voided, relays_voided])
  corruptible := h.corruptible
theorem onRelay : OnRelay := fun _ _ _ _ _ W h => ⟨over_deaf W h, fun _ _ _ _ =>
  ⟨fun r _ => (swap_exact _ _ _ _ _ _ (over_deaf W h) ..).trans_le (r.2.2 _),
    fun r _ => (swap_exact _ _ _ _ _ _ (over_deaf W h) ..).trans_le (r.2.2.2 _)⟩⟩

theorem notes_voided : w.voided.notes = w.notes := by
  funext i r; simp only [Log.notes, Log.voided, List.flatMap_map]; congr 1; funext e; cases e <;> rfl
theorem clean_voided : w.voided.Clean = w.Clean := by funext c; simp only [Log.Clean, party_voided, corrupt_voided]
theorem moved_voided {j r c aux} : (∃ h', w.voided.Started j r (.reshare h' c aux)) ↔ ∃ h', w.Started j r (.reshare h' c aux) := by
  refine ⟨fun ⟨h', o, n, m⟩ => ?_, fun ⟨h', o, n, m⟩ => ⟨_, o, n, mem_voided.2 ⟨_, rfl, m⟩⟩⟩
  obtain ⟨y, e, m⟩ := mem_voided.1 m
  rcases y with (_ | _ | _ | _ | _) | _ <;> cases e
  exact ⟨_, o, n, m⟩
theorem holds_voided : w.voided.Holds = w.Holds := by
  funext h c
  simp only [Log.Holds, party_voided, noted_voided, keygen_voided, moved_voided]
  rfl
theorem ready_voided : w.voided.Ready = w.Ready := by
  funext b r
  simp only [Log.Ready, Log.Serves, clean_voided, holds_voided, party_voided, noted_voided, approved_voided, echoed_voided]
theorem fitting_voided : M.Fitting w.voided = M.Fitting w := by funext c; simp only [Model.Fitting, clean_voided]
theorem live_voided {blame p r} : M.Live w.voided blame p r ↔ ¬ w.Corrupt p.i ∧ w.Started p.i p.run (.coordinate r) ∧
    w.Ready blame r ∧ M.Fitting w r.share.com ∧ M.Protects w.voided false p.origin ∧ r.share = p.origin := by
  simp only [Model.Live, corrupt_voided, started_voided (t := .coordinate r) fun _ _ _ => nofun, ready_voided, fitting_voided,
    line_voided]
theorem signed_voided (p r) : w.voided.signed p r = w.signed p r := by simp only [Log.signed, notes_voided]; rfl
theorem first_voided {P : Log S → Prop} (h : ∀ v : Log S, P v.voided ↔ P v) : w.voided.first P = (w.first P).map Log.voided := by
  have m : w.voided.moments = w.moments.map Log.voided := by
    have tails {A B : Type} (f : A → B) (l : List A) : (l.map f).tails = l.tails.map (List.map f) := by
      induction l <;> simp_all
    simp only [Log.moments, Log.voided, tails, List.map_map, ← List.map_reverse]; rfl
  rw [Log.first, m, List.find?_map, Log.first]
  exact congrArg _ (congrArg (List.find? · _) (funext fun v => decide_eq_decide.2 (h v)))
theorem over_voided (B i run) (v : Log S) : W.Over v.voided B i run ↔ W.Over v B i run := by
  simp only [Wire.Over, notes_voided, Wire.ticks, got_voided]
theorem live_of_no_move (u : ∀ i run h new aux k, w.Started i run (.reshare h new aux) → ¬ w.Noted i run (.key k))
    {blame p r} (l : M.Live w blame p r) : M.Live w.voided blame p r := by
  refine live_voided.2 ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1, protects_voided l.2.2.2.2.1, ?_⟩
  have := l.2.2.2.2.2
  generalize r.share = h at this
  cases this with
  | first => rfl
  | next _ _ _ z => obtain ⟨_, -, _, _, s, n⟩ := z; exact (u _ _ _ _ _ _ s n).elim
/-- No key was noted. -/
def Unkeyed (w : Log S) : Prop := ∀ i run x o n, .step i run x o n ∈ w.events → ∀ k, .key k ∉ n
theorem Unkeyed.first (u : Unkeyed w) {P v} (h : w.first P = some v) : Unkeyed v := by
  obtain ⟨l, m, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  exact fun i run x o n e => u i run x o n (((List.mem_tails _ _).1 (List.mem_reverse.1 m)).subset e)
theorem Unkeyed.live (u : Unkeyed w) {blame p r} (l : M.Live w blame p r) : M.Live w.voided blame p r :=
  live_of_no_move (fun _ _ _ _ _ _ _ ⟨_, _, _, m, k⟩ => u _ _ _ _ _ m _ k) l
theorem serve_leaves {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : Leaves (fun r => P r.1) (p.serve host s) := leaves_serve h host s
theorem unkeyed_play (k : Keyless S) (C) {α} (A : Adversary S α) : Leaves (fun r => Unkeyed r.2.log) (M.play C A) := by
  refine leaves_play (I := fun g => Unkeyed g.log) (Leaves.of_forall (fun d i run x o n m => by simp at m) _) (fun x g u => ?_) A
  cases x with
  | oracle z => exact fun _ => u
  | step i run x =>
    rw [Refused.Proof.answer_step]; split_ifs
    · refine Hop.leaves_bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun v _ =>
        Hop.leaves_bind (serve_leaves (k i run x v (g.state i)) _ _) fun r a j n y o l m => ?_
      rcases List.mem_cons.1 m with e | m
      · cases e; exact a
      · exact u _ _ _ _ _ m
    · exact u
  | corrupt i =>
    rw [Model.answer]; split_ifs
    · exact fun j n y o l m => u _ _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun)
    · exact u
  | ideal c x =>
    rw [Model.answer]; split_ifs
    · exact Hop.leaves_bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => u
    · exact u
theorem le_leaves {Q α : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {f f' : α → Prog Q R Prop}
    (e : ∀ a, P a → (f a).Le (f' a)) : (p >>= f).Le (p >>= f') := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact Prog.Le.bind (p := sample q) fun b => ih b (h b)
  | ask x k ih => exact Prog.Le.bind (p := call x) fun b => ih b (h b)
end
theorem stricter : Stricter := fun τ O RO S M W => by
  refine ⟨fun tol w blame p r => by rw [live_voided, protects_voided_iff tol], fun w blame p r u l => live_of_no_move u l,
    fun k E C B A => ⟨?_, ?_⟩⟩ <;>
    refine Prog.Le.pr E (le_leaves (unkeyed_play k C A) fun ⟨⟨p, r⟩, g⟩ u => ?_) <;>
    simp only [Goal.voided, Model.stalled, Model.unexplained, first_voided (P := fun v => W.Over v B p.i p.run) (over_voided W B p.i p.run)] <;>
    rcases e : g.log.first fun v => W.Over v B p.i p.run with _ | v
  · exact .refl _
  · simp only [Option.map_some, signed_voided]
    exact Prog.Le.bind fun _ => Prog.Le.ret fun y => ⟨(u.first e).live y.1, y.2⟩
  · exact .refl _
  · simp only [Option.map_some, signed_voided, notes_voided]
    exact Prog.Le.bind fun _ => Prog.Le.ret fun y => ⟨(u.first e).live y.1, y.2⟩

theorem gains : Gains := fun τ O RO S M w blame p r i run h new aux o => by
  intro w'
  refine ⟨fun e m n l => n (l.2.2.2.2.1.2 _ (.next (e ▸ .first) ⟨aux, _, m, i, rfl, run, o, [], List.mem_cons_self⟩)), fun tol l => ?_⟩
  have cor : w'.Corrupt = w.Corrupt := by funext j; simp [w', Log.Corrupt, Log.add]
  have note : w'.Noted = w.Noted := by
    funext j k y
    refine propext ⟨fun ⟨x, o', n, m, u⟩ => ?_, fun ⟨x, o', n, m, u⟩ => ⟨x, o', n, List.mem_cons_of_mem _ m, u⟩⟩
    rcases List.mem_cons.1 m with e | m
    · cases e; cases u
    · exact ⟨x, o', n, m, u⟩
  have party : w'.Party = w.Party := rfl
  have st {j k t} (s : w.Started j k t) : w'.Started j k t := let ⟨o', n, m⟩ := s; ⟨o', n, List.mem_cons_of_mem _ m⟩
  have clean : w'.Clean = w.Clean := by funext c; simp only [Log.Clean, party, cor]
  have hon : M.Honest w' = M.Honest w := by funext x c; simp only [Model.Honest, party, cor, note]
  rw [live_voided, protects_voided_iff tol] at l ⊢
  obtain ⟨a, b, ⟨c₁, c₂, c₃, c₄⟩, d, ⟨e, f⟩, g⟩ := l
  refine ⟨cor ▸ a, st b, ⟨c₁, c₂, fun c m u => ?_, clean ▸ c₄⟩, by simpa only [Model.Fitting, clean] using d,
    ⟨e.imp_right fun ⟨c, m, j, x, k, y, s, n⟩ => ⟨c, m, j, x, k, y, st s, note ▸ n⟩,
      by unfold Model.Fit at f ⊢; rw [hon]; exact f⟩, g⟩
  obtain ⟨s₁, s₂, ⟨j, x, k, s₃⟩, s₄⟩ := c₃ c m (clean ▸ u)
  exact ⟨s₁.imp_right fun ⟨j, x, k, y, s, n⟩ => ⟨j, x, k, y, s.imp st fun ⟨z, s⟩ => ⟨z, st s⟩, note ▸ n⟩, note ▸ s₂,
    ⟨j, x, k, st s₃⟩, by simpa only [Log.Echoed, party, note] using s₄⟩
theorem sign_swap {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {A : Adversary S α} {q}
    (h : ∀ x, (A x).Calls Move.isSign q) (x) : (S.swap.run A x).Calls Move.isSign q :=
  ((swapCounts τ O α RO S |>.1 A x).1 _ q fun _ _ y => by rcases y with (_ | _ | _ | _ | _) | _ <;> rfl).2 (h x)
theorem counted_swap {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {A : Adversary S α} {q s n}
    (h : Witness.Counted A q s n) : Witness.Counted (S.swap.run A) q s n := fun x =>
  ⟨sign_swap (fun x => (h x).1) x, ((swapCounts τ O α RO S |>.1 A x).1 _ s fun _ _ _ => rfl).2 (h x).2.1,
    ((swapCounts τ O α RO S |>.1 A x).1 _ n fun _ _ _ => rfl).2 (h x).2.2⟩
theorem keyless {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Ballot N → Bytes) {π : Policy N Γ}
    (quiet : ∀ t r got k, .key k ∉ π t r got) : Keyless (votes code π) := fun i run x c d => by
  have notes (d : Desk N Γ) (t k) : .key k ∉ d.notes π run t := by
    unfold Desk.notes
    split
    · split_ifs
      exacts [quiet _ _ _ _, nofun]
    · nofun
  rcases x with (_ | _ | r | r | _) | _ | v
  · exact fun _ => nofun
  · exact fun _ => nofun
  · show Leaves _ (if _ then _ else _)
    split_ifs
    · exact Hop.leaves_bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ _ => by simp
    · exact fun _ => nofun
  · exact notes _ _
  · exact fun _ => nofun
  · exact notes _ _
  · exact Hop.leaves_bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => notes _ _
theorem votes : Votes := fun Q R N Γ code C d => by
  have sw {α} (E win) (A : Adversary _ α) := swap_exact _ _ α _ _ _ (vote_deaf (Γ := Γ) code fair) E C win A
  have ex := votes_explain_aborts Q R N Γ code C d
  refine ⟨keyless code fun _ _ _ _ => by unfold fair; split_ifs <;> simp, ⟨fun g A => (sw ..).trans (ex.1 g _), fun c ν A => (sw ..).trans (ex.2 c ν _)⟩, fun g s A => ?_,
    fun G ε δ q z => ⟨fun g a b A c => ?_, fun ν s h c k a b A u => ?_⟩⟩
  · exact (sw ..).trans (le_antisymm ((votes_meet_session_goals Q R N Γ code g C s d).1.2.2 _) ENNReal.toReal_nonneg)
  · exact (sw ..).trans_le ((votes_meet_session_goals_except Q R N Γ code g C G ε δ q d z a b).1 _ (sign_swap c))
  · exact (sw ..).trans_le ((votes_meet_session_goals_random Q R N Γ code ν C G ε δ q s h c d k z a b).1 _ (counted_swap u))
theorem met : Met := fun Q R N Γ code => by
  refine ⟨fun π => ⟨⟨(vote_deaf code π).step, fun w i run x => ?_, fun _ _ => Iff.rfl⟩, fun _ _ h => h.1⟩, fun g r d v => ?_⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> simp [voteRules, voided]
  have h := hanging_coordinator_loses Q R N Γ code g r d v
  have s := (stricter _ _ _ _ (voteModel (Γ := Γ) code hanging) (voteWire code hanging)).2.2 (keyless code fun _ _ _ _ => nofun)
    (.fixed g) ∅ 1 (network code hanging ∅ r)
  exact ⟨h.1.symm.le.trans s.1, h.2.1.symm.le.trans s.2⟩
theorem mldsaVotes : MldsaVotes := fun full L N code C => by
  have sw {α} (E win) (A : Adversary _ α) :=
    swap_exact _ _ α _ _ _ (vote_deaf (Γ := World.rom.mldsa full Stock.key L 55) code fair) E C win A
  obtain ⟨a, b, c⟩ := (mldsa_votes_meet_goals full L).1 N code C
  exact ⟨fun q s h u A k => (sw ..).trans_le ((a q s h u).1 _ (counted_swap k)), fun A => (sw ..).trans (b _),
    fun i A => (sw ..).trans_le (c i _)⟩
end Common.Threshold.Refused.Aborts.Proof
