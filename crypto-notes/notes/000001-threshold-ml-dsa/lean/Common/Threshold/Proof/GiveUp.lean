import Common.Threshold.Statement.GiveUp
import Common.Threshold.Proof.VotesFail
import Common.Threshold.Proof.AverageFrom
import Common.Threshold.Proof.List
import Common.Tools.OracleTable
/-! # The votes with a signer that may give up: the bound by good keys

A session is stalled, or a party framed, only if a signing step gave no valid vote. A program reads the log and checks
each such step. The chance that it finds a bad step rises only at a command to sign, and then by the chance that one
signature fails from the present state of the oracles. -/
noncomputable section
namespace Common.Threshold.Witness.GiveUp
open Classical Finset Function Common
open scoped ENNReal

variable {Q σ α : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {g : (x : Q) → R x} {code : Ballot N → Bytes}
  {π : Policy N Γ} {pub : Fin N → Γ.PK} {sk : Fin N → Γ.SK} {C : Finset (Fin N)}

/-! ## The check of the log -/
variable (g code π pub) in
/-- The event is a signing step that gave no valid vote. -/
def Bad (e : Event (votes code π)) : Prop := ∃ i run r o n, e = .step i run (.inl (.sign r)) o n ∧ i ∈ r.signers ∧ Sound r ∧
  ¬ ∃ s, o = some (r.aux, i, ballotOf r, s) ∧ Valid g code pub (i, ballotOf r, s)
theorem votedWell_cons (e : Event (votes code π)) (l : List (Event (votes code π))) :
    ¬ VotedWell g code π pub (e :: l) ↔ Bad g code π pub e ∨ ¬ VotedWell g code π pub l := by
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_not] at hn
    refine h fun i run r o n he hi hr => ?_
    rcases List.mem_cons.1 he with he | he
    · by_contra hx; exact hn.1 ⟨i, run, r, o, n, he.symm, hi, hr, hx⟩
    · exact hn.2 i run r o n he hi hr
  · rintro (⟨i, run, r, o, n, rfl, hi, hr, hx⟩ | h) hw
    · exact hx (hw i run r o n List.mem_cons_self hi hr)
    · exact h (hw.suffix (List.suffix_cons _ _))

variable (code π pub) in
/-- Tells whether the event is bad. -/
def checkEvent : Event (votes code π) → Prog Q R Prop
  | .step i _ (.inl (.sign r)) o _ => if i ∈ r.signers ∧ Sound r then o.elim (pure True) fun v =>
      (fun ok => ¬ (v = (r.aux, i, ballotOf r, v.2.2.2) ∧ ok)) <$> Γ.verify (pub i) (code (ballotOf r)) v.2.2.2
    else pure False
  | _ => pure False
variable (code π pub) in
/-- Tells whether some event of the log is bad. -/
def checkLog : List (Event (votes code π)) → Prog Q R Prop
  | [] => pure False
  | e :: l => checkEvent code π pub e >>= fun a => (a ∨ ·) <$> checkLog l

theorem verify_pure (hD : DetVerifier Γ) (pk : Γ.PK) (m : Bytes) (s : Γ.Sig) :
    fixed g (Γ.verify pk m s) = PMF.pure (Sure g (Γ.verify pk m s)) := by
  obtain ⟨b, hb⟩ := fixed_noDraw g _ (hD pk m s)
  rw [← propext (sure_iff g (hD pk m s) (b := b) (by rw [hb]; simp)), hb]
theorem checkEvent_fixed (hD : DetVerifier Γ) (e : Event (votes code π)) :
    fixed g (checkEvent code π pub e) = PMF.pure (Bad g code π pub e) := by
  have quiet : (∀ i run r o n, e = .step i run (.inl (.sign r)) o n → ¬ (i ∈ r.signers ∧ Sound r)) →
      PMF.pure False = PMF.pure (Bad g code π pub e) := fun h =>
    congrArg _ (propext ⟨False.elim, fun ⟨i, run, r, o, n, he, hi, hr, _⟩ => h i run r o n he ⟨hi, hr⟩⟩)
  cases e with
  | corrupt j => exact quiet nofun
  | step i run x o n =>
    rcases x with t | y
    · cases t with
      | sign r =>
        by_cases h : i ∈ r.signers ∧ Sound r
        · simp only [checkEvent, if_pos h]
          cases o with
          | none => exact congrArg PMF.pure (propext ⟨fun _ => ⟨i, run, r, none, n, rfl, h.1, h.2, nofun⟩, fun _ => trivial⟩)
          | some v =>
            rw [Option.elim_some, fixed_map, verify_pure hD, PMF.pure_map]
            refine congrArg PMF.pure (propext ⟨fun hn => ⟨i, run, r, some v, n, rfl, h.1, h.2, ?_⟩, ?_⟩)
            · rintro ⟨s, e, hv⟩; cases e; exact hn ⟨rfl, hv⟩
            · rintro ⟨i', run', r', o', n', e, -, -, hx⟩ ⟨e', hv⟩
              cases e; exact hx ⟨v.2.2.2, congrArg some e', hv⟩
        · simp only [checkEvent, if_neg h]
          exact quiet fun _ _ _ _ _ e => by cases e; exact h
      | _ => exact quiet nofun
    · exact quiet nofun
theorem checkLog_fixed (hD : DetVerifier Γ) (l : List (Event (votes code π))) :
    fixed g (checkLog code π pub l) = PMF.pure (¬ VotedWell g code π pub l) := by
  induction l with
  | nil => exact congrArg PMF.pure (propext ⟨False.elim, fun h => h nofun⟩)
  | cons e l ih =>
    rw [checkLog, fixed_bind, checkEvent_fixed hD, PMF.pure_bind, fixed_map, ih, PMF.pure_map, propext (votedWell_cons e l)]
theorem checkLog_start (l : List (Fin N)) :
    Leaves Not (checkLog code π pub (l.map (Event.corrupt (S := votes code π)))) := by
  induction l with
  | nil => exact id
  | cons a l ih => exact leaves_map _ _ (leaves_mono _ ih fun b hb h => h.elim id hb)

/-! ## One move -/
theorem leaves_served {Q' τ β : Type} {R' : Q' → Type} {P : β → Prop} (H : (x : Q') → τ → Prog Q R (R' x × τ))
    (p : Prog Q' R' β) (hp : Leaves P p) (t : τ) : Leaves (fun r => P r.1) (p.serve H t) := by
  induction p generalizing t with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) t
  | ask x k ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r.1 (hp r.1) r.2)
/-- A step keeps the machine's secret key. -/
theorem step_sk (i : Fin N) (run : ℕ) (x : Input N Γ) (d : Desk N Γ) :
    Leaves (fun y => y.2.sk = d.sk) ((votes code π).step i run x () d) := by
  rcases x with t | v
  · cases t with
    | sign r =>
      show Leaves _ (if _ then _ else _)
      split_ifs
      · exact leaves_map _ _ (leaves_all _ fun _ => rfl)
      · exact rfl
    | _ => exact rfl
  · cases v with
    | none => exact rfl
    | some v => exact leaves_map _ _ (leaves_all _ fun ok => by dsimp only; split_ifs <;> rfl)
/-- A move keeps the secret keys, and adds at most the event of the step that it names. -/
theorem answer_shape {c : Config (votes code π)} (hk : ∀ i, (c.state i).sk = sk i) (x : Move (votes code π)) :
    Leaves (fun y => (∀ i, (y.2.state i).sk = sk i) ∧ (y.2.log.events = c.log.events ∨
      ∃ i run z o n, x = .step i run z ∧ y.2.log.events = .step i run z o n :: c.log.events))
      ((voteModel code π).answer x c) := by
  cases x with
  | oracle o => exact leaves_map _ _ (leaves_all _ fun _ => ⟨hk, .inl rfl⟩)
  | corrupt i =>
    have : ¬ ((voteModel code π).corruptible c.log i ∧ ¬ c.log.Corrupt i) := fun h => h.1
    simp only [Model.answer, if_neg this]; exact ⟨hk, .inl rfl⟩
  | ideal _ x => exact x.elim
  | step i run z =>
    by_cases h : ¬ c.log.Corrupt i ∧ (voteModel code π).allows c.log i run z ∧ (z.isLeft → ∀ t, ¬ c.log.Started i run t)
    · rw [Model.answer_step _ _ _ _ _ h]
      refine leaves_bind _ _ fun _ => leaves_bind _ _ (leaves_mono _ (leaves_served _ _ (step_sk i run z _) _) fun r hr => ?_)
      refine ⟨fun j => ?_, .inr ⟨i, run, z, _, _, rfl, rfl⟩⟩
      dsimp only
      by_cases e : j = i
      · subst e; rw [@update_self _ _ (_)]; exact hr.trans (hk j)
      · rw [@update_of_ne _ _ (_) _ _ e]; exact hk j
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact ⟨hk, .inl rfl⟩

variable (code π pub sk) in
/-- The signature that the move asks for fails. -/
def failing : Move (votes code π) → Prog Q R Prop
  | .step i _ (.inl (.sign r)) => Not <$> (Γ.sign (sk i) (code (ballotOf r)) >>= verifyOpt Γ (pub i, sk i) (code (ballotOf r)))
  | _ => pure False

theorem pure_true (P : Prop) : (PMF.pure P) True = ind P := by rw [← mean_ind_true, mean_pure]
/-- At fixed oracles, a move makes the log bad only where the signature that it asks for fails. -/
theorem move_le (hD : DetVerifier Γ) {c : Config (votes code π)} (hk : ∀ i, (c.state i).sk = sk i) (x : Move (votes code π)) :
    fixed g ((voteModel code π).answer x c >>= fun y => checkLog code π pub y.2.log.events) True ≤
      fixed g (checkLog code π pub c.log.events) True + fixed g (failing code π pub sk x) True := by
  rw [← mean_ind_true, fixed_bind, mean_bind]
  simp only [checkLog_fixed hD, mean_pure, pure_true]
  have quiet : (∀ i run r, x = .step i run (.inl (.sign r)) → ¬ (i ∈ r.signers ∧ Sound r)) →
      mean (fixed g ((voteModel code π).answer x c)) (fun y => ind (¬ VotedWell g code π pub y.2.log.events)) ≤
        ind (¬ VotedWell g code π pub c.log.events) := fun hq => mean_le _ fun y hy => ind_mono fun hn => by
    rcases (leaves_support g _ (answer_shape hk x) y hy).2 with e | ⟨i, run, z, o, n, ex, e⟩
    · rwa [e] at hn
    · rw [e, votedWell_cons] at hn
      refine hn.resolve_left fun ⟨i', run', r, o', n', e', hi, hr, _⟩ => ?_
      cases e'; exact hq _ _ _ ex ⟨hi, hr⟩
  by_cases hs : ∃ i run r, x = .step i run (.inl (.sign r)) ∧ i ∈ r.signers ∧ Sound r
  swap
  · exact (quiet fun i run r e h => hs ⟨i, run, r, e, h⟩).trans le_self_add
  obtain ⟨i, run, r, rfl, hi, hr⟩ := hs
  by_cases h : ¬ c.log.Corrupt i ∧ (voteModel code π).allows c.log i run (.inl (.sign r)) ∧
      ((Sum.inl (.sign r) : Input N Γ).isLeft → ∀ t, ¬ c.log.Started i run t)
  swap
  · rw [Model.answer_step_no _ _ _ _ _ h, Pg.pure_eq, fixed_ret, mean_pure]; exact le_self_add
  rw [Model.answer_step _ _ _ _ _ h, sample_bind, fixed_draw, PMF.pure_bind, fixed_bind, mean_bind]
  simp only [if_pos (And.intro hi hr)]
  rw [serve_onOracles, fixed_map, mean_map, hk i, failing, ← mean_ind_true, fixed_map, mean_map, fixed_bind, mean_bind,
    add_comm, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  simp only [Pg.pure_eq, fixed_ret, mean_pure, Log.add, votedWell_cons]
  refine (ind_or_le _ _).trans (add_le_add ?_ le_rfl)
  cases s with
  | none => simp [verifyOpt, ind_le_one]
  | some s =>
    rw [verifyOpt, verify_pure hD, mean_pure]
    refine ind_mono fun ⟨i', run', r', o', n', e, _, _, hx⟩ hv => ?_
    cases e; exact hx ⟨s, rfl, hv⟩

/-! ## A whole run, under any host that mixes fixed functions -/
/-- The chance of a true result from the state `s` of the host. -/
def odds (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R Prop) (s : σ) : ℝ≥0∞ := mean (lawWith h p s) fun r => ind r.1
/-- A bound by two games at each fixed function holds under the host, from each state. -/
def Mixes (h : (x : Q) → σ → PMF (R x × σ)) : Prop := ∀ s (p p₁ p₂ : Prog Q R Prop),
  (∀ g, fixed g p True ≤ fixed g p₁ True + fixed g p₂ True) → odds h p s ≤ odds h p₁ s + odds h p₂ s
theorem odds_bind (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (k : α → Prog Q R Prop) (s : σ) :
    odds h (p >>= k) s = mean (lawWith h p s) fun r => odds h (k r.1) r.2 := mean_lawWith_seq ..
theorem odds_never (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R Prop} (hp : Leaves Not p) (s : σ) : odds h p s = 0 :=
  (mean_ind_eq_zero _ _).2 (lawWith_leaves hp s)
theorem odds_fixed (p : Prog Q R Prop) (u : (Env.fixed g).σ) : odds (Env.fixed g).answer p u = fixed g p True := by
  rw [fixed_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem odds_lazy (ν : (x : Q) → PMF (R x)) (p : Prog Q R Prop) (T) : odds (ro ν) p T = lazy ν p T True := by
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem lazy_map {β : Type} (ν : (x : Q) → PMF (R x)) (f : α → β) (p : Prog Q R α) (T : Tab R) :
    lazy ν (f <$> p) T = (lazy ν p T).map f := by
  rw [lazy_eq_lawWith, lazy_eq_lawWith, PMF.map_comp]
  exact (congrArg _ (lawWith_map (h := ro ν) f p T)).trans (PMF.map_comp ..)
theorem mixes_fixed : Mixes (Env.fixed g).answer := fun _ p p₁ p₂ h => by simpa only [odds_fixed] using h g
theorem mixes_lazy [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)) : Mixes (ro ν) := fun T p p₁ p₂ h => by
  simpa [odds_lazy] using lazy_le_sum ν univ p (fun b : Bool => if b then p₁ else p₂) 0 T fun g => by simpa using h g

/-- `Room p s` says that the rest `p` of the adversary meets only states at which one signature fails with chance at most
`δ`. -/
structure Roomy (h : (x : Q) → σ → PMF (R x × σ)) (pub : Fin N → Γ.PK) (sk : Fin N → Γ.SK) (δ : ℝ≥0∞)
    (Room : Prog (Move (votes code π)) Move.Reply α → σ → Prop) : Prop where
  draw : ∀ {β} (p : PMF β) k s, Room (.draw p k) s → ∀ b, Room (k b) s
  ask : ∀ x k s c, Room (.ask x k) s → ∀ r ∈ (lawWith h ((voteModel code π).answer x c) s).support, Room (k r.1.1) r.2
  signs : ∀ p s, Room p s → ∀ i m, odds h (Not <$> (Γ.sign (sk i) m >>= verifyOpt Γ (pub i, sk i) m)) s ≤ δ

theorem serve_odds (hD : DetVerifier Γ) {h : (x : Q) → σ → PMF (R x × σ)} (mix : Mixes h) {δ : ℝ≥0∞}
    {Room : Prog (Move (votes code π)) Move.Reply α → σ → Prop} (H : Roomy h pub sk δ Room)
    (p : Prog (Move (votes code π)) Move.Reply α) : ∀ q : ℕ, p.Calls Move.isSign q → ∀ c s, (∀ i, (c.state i).sk = sk i) →
      Room p s → odds h (p.serve (voteModel code π).answer c >>= fun y => checkLog code π pub y.2.log.events) s ≤
        odds h (checkLog code π pub c.log.events) s + q * δ := by
  induction p with
  | ret a => exact fun q _ c s _ _ => le_self_add
  | draw p k ih =>
    intro q hq c s hk hr
    exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b q (hq b) c s hk (H.draw p k s hr b))
  | ask x k ih =>
    intro q hq c s hk hr
    have one : odds h (failing code π pub sk x) s ≤ (Move.isSign x).toNat * δ := by
      unfold failing; split
      · simpa [Move.isSign] using H.signs _ s hr _ _
      · exact (odds_never h (p := pure False) id s).le.trans zero_le
    rw [Prog.serve, Pg.bind_eq, Pg.bind_assoc, odds_bind]
    calc _ ≤ mean (lawWith h ((voteModel code π).answer x c) s) fun r =>
          odds h (checkLog code π pub r.1.2.log.events) r.2 + (q - (Move.isSign x).toNat : ℕ) * δ :=
          mean_mono _ fun r hr' => ih r.1.1 _ (hq.2 _) r.1.2 r.2 (lawWith_leaves (answer_shape hk x) s r hr').1
            (H.ask x k s c hr r hr')
      _ = odds h ((voteModel code π).answer x c >>= fun y => checkLog code π pub y.2.log.events) s +
          (q - (Move.isSign x).toNat : ℕ) * δ := by rw [mean_add_const, odds_bind]
      _ ≤ odds h (checkLog code π pub c.log.events) s + (Move.isSign x).toNat * δ +
          (q - (Move.isSign x).toNat : ℕ) * δ :=
          add_le_add ((mix s _ _ _ fun g => move_le hD hk x).trans (add_le_add le_rfl one)) le_rfl
      _ = _ := by rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hq.1]

/-- The machines' first states. -/
def desks (ks : Fin N → Γ.PK × Γ.SK) (i : Fin N) : Desk N Γ := ⟨fun j => (ks j).1, (ks i).2, fun _ => none, fun _ _ _ => none⟩
/-- What the adversary gets at the start. -/
def input (C : Finset (Fin N)) (ks : Fin N → Γ.PK × Γ.SK) : (Fin N → Γ.PK) × (Fin N → Option (Desk N Γ)) :=
  (fun i => (ks i).1, fun i => if i ∈ C then some (desks ks i) else none)
variable (code π) in
def start (C : Finset (Fin N)) (ks : Fin N → Γ.PK × Γ.SK) : Config (votes code π) :=
  ⟨⟨fun i => (ks i).1, C.toList.map .corrupt⟩, desks ks, ()⟩
/-- The game in which all keys are good and some signing step gives no valid vote. -/
def watch (G : Γ.PK × Γ.SK → Prop) (C : Finset (Fin N)) (A : Adversary (votes code π) α) : Prog Q R Prop :=
  each N (fun _ => Γ.keygen) >>= fun ks => if ∀ i, G (ks i) then
    (A (input C ks)).serve (voteModel code π).answer (start code π C ks) >>= fun y =>
      checkLog code π (fun i => (ks i).1) y.2.log.events
  else pure False

/-- At fixed oracles, a goal that good votes rule out is won only with a bad key or a bad vote. -/
theorem split (hD : DetVerifier Γ) (G : Γ.PK × Γ.SK → Prop) (win : Goal (votes code π) α) (A : Adversary (votes code π) α)
    (leaf : ∀ pub sk a c, VoteInv g code π pub sk C c → VotedWell g code π pub c.log.events →
      ∀ b ∈ (fixed g (win a c)).support, ¬ b) :
    fixed g ((voteModel code π).game C win A) True ≤
      fixed g (watch G C A) True + ∑ _i : Fin N, fixed g ((¬ G ·) <$> Γ.keygen) True := by
  have keys : mean (fixed g (each N fun _ => Γ.keygen)) (fun ks => ind (∃ i ∈ univ, ¬ G (ks i))) ≤
      ∑ _i : Fin N, fixed g ((¬ G ·) <$> Γ.keygen) True := by
    refine (mean_ind_exists_le _ _ _).trans (sum_le_sum fun i _ => le_of_eq ?_)
    rw [← mean_ind_true, fixed_map, mean_map]
    exact mean_each g _ i fun k => ind (¬ G k)
  refine le_trans ?_ (add_le_add le_rfl keys)
  rw [← mean_ind_true, ← mean_ind_true, Model.game, fixed_bind, play_fixed, PMF.bind_bind, mean_bind, watch, fixed_bind,
    mean_bind]
  refine mean_le_add_bad _ (fun ks => mean_le_one _ ind_le_one) fun ks hks hG => ?_
  rw [if_pos fun i => not_not.1 fun hn => hG ⟨i, mem_univ _, hn⟩, fixed_bind, mean_bind, mean_bind]
  refine mean_mono _ fun y hy => ?_
  have I := serve_keeps g _ _ (answer_inv hD) _ _ (start_inv (code := code) (π := π) (C := C) ks hks) y hy
  rw [checkLog_fixed hD, mean_pure]
  refine mean_le _ fun b hb => ind_mono fun hb' hw => leaf _ _ y.1 y.2 I hw b hb hb'

/-- The watched game is won with chance at most `q δ`. -/
theorem watch_le (hD : DetVerifier Γ) {h : (x : Q) → σ → PMF (R x × σ)} (mix : Mixes h) {δ : ℝ≥0∞} {G : Γ.PK × Γ.SK → Prop}
    {Room : Prog (Move (votes code π)) Move.Reply α → σ → Prop}
    (H : ∀ ks : Fin N → Γ.PK × Γ.SK, (∀ i, G (ks i)) → Roomy h (fun i => (ks i).1) (fun i => (ks i).2) δ Room)
    (A : Adversary (votes code π) α) {q : ℕ} (hq : ∀ x, (A x).Calls Move.isSign q) (s : σ)
    (hs : ∀ r ∈ (lawWith h (each N fun _ => Γ.keygen) s).support, ∀ x, Room (A x) r.2) :
    odds h (watch G C A) s ≤ q * δ := by
  rw [watch, odds_bind]
  refine mean_le _ fun r hr => ?_
  split_ifs with hG
  · refine (serve_odds hD mix (H r.1 hG) _ q (hq _) _ r.2 (fun _ => rfl) (hs r hr _)).trans ?_
    exact add_le_add (odds_never h (checkLog_start _) _).le le_rfl |>.trans (zero_add _).le
  · exact (odds_never h (p := pure False) id _).le.trans zero_le

theorem fails_le {μ : PMF Prop} {δ : ℝ} (h : 1 - δ ≤ (μ True).toReal) : μ.map Not True ≤ ENNReal.ofReal δ := by
  have := Env.pr_not (Q := Empty) .closed (sample μ)
  rw [Env.Pr, Env.Pr, Env.law_map, Env.law_sample] at this
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (μ.map Not) True), this]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem close {a w k : ℝ≥0∞} {ε δ : ℝ} {q : ℕ} (hδ : 0 ≤ δ) (hk : k ≠ ⊤) (hε : k.toReal ≤ ε)
    (h : a ≤ w + ∑ _i : Fin N, k) (hw : w ≤ q * ENNReal.ofReal δ) : a.toReal ≤ N * ε + q * δ := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have := toReal_le_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top q) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hk) (h.trans (add_le_add hw le_rfl))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
  have := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg (α := ℝ) N)
  linarith

/-! ## The size of the table -/
theorem step_calls {c : ℕ} (hc : Costs Γ c) (i : Fin N) (run : ℕ) (x : Input N Γ) (d : Desk N Γ) :
    ((votes code π).step i run x () d).Calls (fun _ => true) c := by
  have lift {β : Type} {p : Prog Q R β} (hp : p.Calls (fun _ => true) c) :
      (onOracles (Ask := Empty) (Ans := fun _ => Unit) p).Calls (fun _ => true) c :=
    one_mul c ▸ Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hp
  rcases x with t | v
  · cases t with
    | sign r => exact Prog.Calls.ite (lift (hc.2.1 _ _)).map trivial
    | _ => exact trivial
  · cases v with
    | none => exact trivial
    | some v => exact (lift (hc.2.2 _ _ _)).map
theorem answer_calls {c : ℕ} (hc : Costs Γ c) (x : Move (votes code π)) (cf : Config (votes code π)) :
    ((voteModel code π).answer x cf).Calls (fun _ => true) ((Move.isOracle x).toNat + c * (Move.isStep x).toNat) := by
  cases x with
  | oracle o => exact ((Prog.Calls.call_one o).map).mono (by simp [Move.isOracle])
  | corrupt i => exact trivial
  | ideal _ x => exact x.elim
  | step i run z =>
    by_cases h : ¬ cf.log.Corrupt i ∧ (voteModel code π).allows cf.log i run z ∧ (z.isLeft → ∀ t, ¬ cf.log.Started i run t)
    · rw [Model.answer_step _ _ _ _ _ h]
      refine Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0)
        (Prog.Calls.serve (k := 1) (fun y _ => ?_) (step_calls hc i run z _) _) (fun _ => trivial) (by simp [Move.isStep])
      rcases y with y | y
      exacts [(Prog.Calls.call_one y).map, y.elim]
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact trivial
end Common.Threshold.Witness.GiveUp

namespace Common.Threshold.Witness
open Classical Finset Function Common GiveUp
open scoped ENNReal

theorem votes_meet_except : VotesMeetExcept := by
  intro Q R N Γ code g C G ε δ q hD δ0 hε hδ M W
  have key : ∀ {α : Type} (win : Goal (votes code fair) α) (A : Adversary (votes code fair) α),
      (∀ x, (A x).Calls Move.isSign q) →
      (∀ pub sk a c, VoteInv g code fair pub sk C c → VotedWell g code fair pub c.log.events →
        ∀ b ∈ (fixed g (win a c)).support, ¬ b) → M.adv (.fixed g) C win A ≤ N * ε + q * δ := by
    intro α win A hA leaf
    rw [RareOutside, Env.Pr_fixed] at hε
    rw [Model.adv, Env.Pr_fixed]
    refine close δ0 (PMF.apply_ne_top _ _) hε (split hD G win A leaf) ?_
    rw [← odds_fixed _ ()]
    refine watch_le hD mixes_fixed (Room := fun _ _ => True) (fun ks hG => ⟨fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ _ => trivial, fun _ _ _ i m => ?_⟩) A hA () fun _ _ _ => trivial
    rw [odds_fixed, fixed_map]
    exact fails_le (hδ (ks i) (hG i) m)
  exact ⟨fun A hA => key _ A hA fun pub sk a c I hw => stalled_leaf pub sk a c I hw,
    fun A hA => key _ A hA fun pub sk a c I hw => framed_leaf pub sk a c I hw⟩

theorem votes_meet_random : VotesMeetRandom := by
  intro Q R _ N Γ code ν C G ε δ q s h c hD hc δ0 hε hδ M W
  have key : ∀ {α : Type} (win : Goal (votes code fair) α) (A : Adversary (votes code fair) α), Counted A q s h →
      (∀ g pub sk a c, VoteInv g code fair pub sk C c → VotedWell g code fair pub c.log.events →
        ∀ b ∈ (fixed g (win a c)).support, ¬ b) → M.adv (.random ν) C win A ≤ N * ε + q * δ := by
    intro α win A hA leaf
    rw [RareOutside, Env.Pr, Env.law_random] at hε
    rw [Model.adv, Env.Pr, Env.law_random]
    refine close (w := lazy ν (watch G C A) (fun _ => none) True) δ0 (PMF.apply_ne_top _ _) hε ?_ ?_
    · simpa [Fintype.sum_option] using lazy_le_sum ν univ (M.game C win A)
        (fun o : Option (Fin N) => o.elim (watch G C A) fun _ => (¬ G ·) <$> Γ.keygen) 0 (fun _ => none) fun g => by
          simpa [Fintype.sum_option] using split hD G win A (leaf g)
    rw [← odds_lazy]
    refine watch_le hD (mixes_lazy ν) (Room := fun p T => ∃ s' h' : ℕ, p.Calls Move.isStep s' ∧ p.Calls Move.isOracle h' ∧
      Tab.size T + (h' + c * s' : ℕ) ≤ (h + c * (N + s) : ℕ)) (fun ks hG => ⟨?_, ?_, ?_⟩) A (fun x => (hA x).1) _ ?_
    · rintro β p k T ⟨s', h', a, b, e⟩ y
      exact ⟨s', h', a y, b y, e⟩
    · rintro x k T cf ⟨s', h', a, b, e⟩ r hr
      refine ⟨_, _, a.2 _, b.2 _, le_trans ?_ e⟩
      refine (add_le_add (ro_table_grows ν (answer_calls hc x cf).law (fun _ => rfl) T r hr) le_rfl).trans ?_
      rw [add_assoc, ← Nat.cast_add]
      refine add_le_add le_rfl (Nat.cast_le.2 (le_of_eq ?_))
      have e1 := Nat.add_sub_cancel' a.1
      have e2 := Nat.add_sub_cancel' b.1
      calc _ = ((Move.isOracle x).toNat + (h' - (Move.isOracle x).toNat)) +
          c * ((Move.isStep x).toNat + (s' - (Move.isStep x).toNat)) := by ring
        _ = _ := by rw [e1, e2]
    · rintro p T ⟨s', h', -, -, e⟩ i m
      rw [odds_lazy, lazy_map]
      exact fails_le (hδ (ks i) (hG i) m T (le_self_add.trans e))
    · intro r hr x
      refine ⟨s, h, (hA x).2.1, (hA x).2.2, ?_⟩
      have := ro_table_grows ν (Prog.Calls.each (n := N) fun _ => hc.1).law (fun _ => rfl) _ r hr
      rw [show Tab.size (V := R) (fun _ => none) = 0 by simp [Tab.size, Tab.dom], zero_add] at this
      refine (add_le_add this le_rfl).trans ?_
      rw [← Nat.cast_add]
      exact Nat.cast_le.2 (le_of_eq (by ring))
  exact ⟨fun A hA => key _ A hA fun g pub sk a c I hw => stalled_leaf pub sk a c I hw,
    fun A hA => key _ A hA fun g pub sk a c I hw => framed_leaf pub sk a c I hw⟩
end Common.Threshold.Witness
