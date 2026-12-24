import MoulinHelped.Proof.Approvals.CoreAll
import MoulinHelped.Proof.Approvals.GateEnds
import MoulinHelped.Proof.Approvals.WireAll
import MoulinHelped.Witness.Approvals.Spec
noncomputable section
namespace MoulinHelped.Approvals.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d : Hosts G} {z : St G} {β : Type}

theorem At.good (a : At k o h d z) : WireFacts o h z ∧ Good k o h d z := (reached (wired cored) a.1 a.2.1).imp_right (· a.2.2)
theorem refuses : Refuses := fun G k o h d z a => by
  obtain ⟨w, g⟩ := a.good
  refine ⟨fun j data v kind K r more e k2 k4 u y z' t _ => ?_, fun c a b τ e jn n u y z' t _ => ?_, fun c data a b m kd e ke u y z' t _ => ?_,
    fun j f m y z' t _ => ?_, fun j r u y z' t n => ?_⟩
  · refine (?_ : Wp k o h (act k (.start j data)) d z fun y _ z' => y = none ∧ z' = z) _ _ _ t
    simp only [act, starting, wp_bind, wp_get]
    split
    swap; · exact wp_failure.2 ⟨rfl, rfl⟩
    rename_i e'
    obtain ⟨-, ⟨rfl, -⟩, -⟩ : _ ∧ (_ ∧ True) ∧ _ := by simpa only [e, Option.some.injEq, List.cons.injEq] using e'
    simp only [wp_bind, wp_need]
    refine ⟨fun v => ?_, fun _ => ⟨trivial, trivial⟩⟩
    have nb : ¬ (kind = 2 ∨ kind = 4) := by rintro (h | h); exacts [k2 h, k4 h]
    obtain ⟨x, mx, -⟩ := v.resolve_left nb
    rw [if_neg nb] at mx
    have := List.find?_some (Option.mem_def.1 mx)
    exact (u x (List.mem_of_find?_eq_some mx) (of_decide_eq_true this).1).elim
  · refine (?_ : Wp k o h (act k (.reply c a b)) d z fun y _ z' => y = none ∧ z' = z) _ _ _ t
    have e : d.traces[c]? = some τ := e
    simp only [act, respond, wp_bind, wp_get, e, wp_need]
    refine ⟨fun _ => ?_, fun _ => ⟨trivial, trivial⟩⟩
    rw [if_pos ⟨⟨jn, n⟩, u⟩]
    simp only [wp_bind, wp_set, wp_failure, and_self]
  · refine (?_ : Wp k o h (act k (.sign c data)) d z fun y _ z' => y = none ∧ z' = z) _ _ _ t
    simp only [act, wp_bind, wp_get, e]
    rcases hc : d.traces[c]? with _ | τ
    · exact wp_failure.2 ⟨rfl, rfl⟩
    · simp only [wp_bind, wp_need]
      exact ⟨fun v => (u _ (v.2.2 (ke τ hc)) rfl).elim, fun _ => ⟨trivial, trivial⟩⟩
  · refine (?_ : Wp k o h (OperatorCall.answer k (.approve j f (255 :: m))) d z fun y _ z' => y = none ∧ z' = z) _ _ _ t
    simp [OperatorCall.answer, wp_bind, wp_certified, wp_need]
  · refine (?_ : Wp k o h (OperatorCall.answer k (.vouch j r)) d z fun y d' z' => ¬ Clash h d'.seen → y = none ∧ z' = z) _ _ _ t n
    simp only [OperatorCall.answer, wp_bind, wp_holding, wp_modify]
    exact wp_own (fun _ _ => ⟨trivial, rfl⟩) fun e l v ml n =>
      (u e (read_some v.1).1 (v.eq g n (fun _ m => by simp [Hosts.saw, m]) (by simp [Hosts.saw, ml]))).elim

def Can (p : D G β) (d : Hosts G) (z : St G) (P : β → Hosts G → St G → Prop) : Prop :=
  ∃ r d' z', Path (Makes k o h) (p d) z (some r, d') z' ∧ P r d' z'
theorem can_of {p : D G β} {P} (u : ¬ Wp k o h p d z fun r d' z' => ∀ a ∈ r, ¬ P a d' z') : Can (k := k) (o := o) (h := h) p d z P := by
  by_contra v; exact u fun r d' z' t a e w => v ⟨a, d', z', by cases e; exact t, w⟩
theorem Can.not {p : D G β} {P} (u : Can (k := k) (o := o) (h := h) p d z P) : ¬ Wp k o h p d z fun r d' z' => ∀ a ∈ r, ¬ P a d' z' :=
  fun v => let ⟨_, _, _, t, w⟩ := u; v _ _ _ t _ rfl w
theorem can_bind {α : Type} {p : D G α} {f : α → D G β} {P} (u : Can (k := k) (o := o) (h := h) p d z fun a d z =>
    Can (k := k) (o := o) (h := h) (f a) d z P) : Can (k := k) (o := o) (h := h) (p >>= f) d z P :=
  can_of fun v => let ⟨_, _, _, t, w⟩ := u; w.not ((wp_bind ..).1 v _ _ _ t)
def Opened (logs : Prop) (d d' : Hosts G) : Prop := d'.seen = d.seen ∧ d'.disk = d.disk ∧ d'.approved = d.approved ∧
  d.traces <+: d'.traces ∧ (logs ∨ d'.opened = d.opened)
theorem opens {data : Bytes} {logs : Prop} {z' : St G} (step : ℕ → D G Bytes) (ok : Trace G → Hosts G → Prop)
    (keep : ∀ τ d d', ok τ d → d'.approved = d.approved → ok τ d')
    (one : ∀ c τ d z y z', d.traces[c]? = some τ → ok τ d → Makes k o h (.sign c data) z (some y) z' →
      Can (k := k) (o := o) (h := h) (step c) d z fun _ d' z₁ => z₁ = z' ∧ Opened logs d d') :
    ∀ (cs : List ℕ) (d : Hosts G) z, (∀ c ∈ cs, ∃ τ ∈ d.traces[c]?, ok τ d) → Opens k o h data cs z z' →
      Can (k := k) (o := o) (h := h) (cs.mapM step) d z fun _ d' z₁ => z₁ = z' ∧ Opened logs d d'
  | [], d, z, _, e => ⟨[], d, z, ⟨rfl, rfl⟩, e.symm, rfl, rfl, rfl, List.prefix_rfl, .inr rfl⟩
  | c :: cs, d, z, u, ⟨y, z₁, mv, e⟩ => by
    obtain ⟨τ, a, b⟩ := u c List.mem_cons_self
    rw [List.mapM_cons]
    obtain ⟨r, d₁, _, t, rfl, s⟩ := one c τ d z y z₁ a b mv
    obtain ⟨l, d₂, _, t₂, rfl, s₂⟩ := opens step ok keep one cs d₁ _ (fun c m => let ⟨τ, a, b⟩ := u c (List.mem_cons_of_mem _ m)
      ⟨τ, by obtain ⟨t, e⟩ := s.2.2.2.1; rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a, keep _ _ _ b s.2.2.1⟩) e
    exact can_bind ⟨r, d₁, _, t, can_bind ⟨l, d₂, _, t₂, _, d₂, _, ⟨rfl, rfl⟩, rfl, s₂.1.trans s.1, s₂.2.1.trans s.2.1, s₂.2.2.1.trans s.2.2.1,
      s.2.2.2.1.trans s₂.2.2.2.1, s.2.2.2.2.elim .inl fun a => s₂.2.2.2.2.imp_right (·.trans a)⟩⟩
theorem facts_after (a : At k o h d z) {data cs z'} (e : Opens k o h data cs z z') : WireFacts o h z' := by
  obtain ⟨I, h0, hI, hs⟩ := wired cored G k o h a.1
  have i := (reached_in h0 hI hs a.2.1).1
  clear a
  induction cs generalizing z with
  | nil => exact e ▸ hI _ i
  | cons c cs ih => obtain ⟨y, z₁, mk, e⟩ := e; exact ih e (hs _ _ _ _ i mk).1
theorem verifies {pk : Mat → PK} {rho m σ} (u : fixed o (do verify hash (pk (← call (Ora.a rho))) m σ : X Prop) = pure True) :
    Verifies o (pk (o (.a rho))) m σ := by
  have : fixed o (do verify hash (pk (← call (Ora.a rho))) m σ : X Prop) = pure (Verifies o (pk (o (.a rho))) m σ) := rfl
  have e : Verifies o (pk (o (.a rho))) m σ ∈ (PMF.pure True).support := by
    rw [show PMF.pure True = _ from u.symm.trans this]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  exact of_eq_true ((PMF.mem_support_pure_iff _ _).1 e)
theorem verdict_false {s : State G} {no y m σ} (e : s.stored[no]? = some y) (u : ∃ w ∈ s.sessions, w.1 = y.2.1.keyNo ∧ w.2.2.1 = m ∧ s.Signed w.2.1) :
    fixed o (adversaryWins false (.forged no m σ) s) = pure false := by
  simp only [adversaryWins, e, Option.elim]
  rw [fixed_call (.a _), fixed_verify]
  obtain ⟨w, mw, a, b, c⟩ := u
  exact congrArg PMF.pure (decide_eq_false fun v => by simpa [b] using v.2 w mw a c)
theorem noT13 : NoT13 := fun G k o h d z a cs name m no σ data z' ⟨r1, ⟨x, y, kd, r2⟩, r3, rec, e, r4, r5⟩ u v => by
  obtain ⟨l, d', _, t, rfl, s⟩ := opens (logs := False) (looseWave k · data)
    (fun τ d => τ.live ∧ ¬ τ.joins ∧ ∀ x ∈ d.approved, x.2.2 ≠ m) (fun _ _ _ a b => ⟨a.1, a.2.1, b ▸ a.2.2⟩)
    (fun c τ d z y z' e b mk => can_of fun w => by
      simp only [looseWave, wp_bind, wp_get, e, r2, wp_need, wp_ite, wp_pure, wp_pass, wp_modify] at w
      exact (w.1 ⟨b.1, b.2.1⟩).2 (fun c => b.2.2 _ c.2 rfl) _ _ mk _ rfl ⟨rfl, rfl, rfl, rfl, List.prefix_append .., .inr rfl⟩)
    cs d z (fun c m => let ⟨τ, a, b⟩ := r1 c m; ⟨τ, a, b.1, b.2.1, u⟩) r3
  refine ⟨l, d', t, s.1 ▸ a.2.2, ?_, verdict_false e r4⟩
  have e : _ = some rec := e
  simp only [unapproved, e, Option.elim]
  rw [fixed_call (.a _), fixed_verify]
  refine congrArg PMF.pure (decide_eq_true ⟨verifies r5, fun w mw _ _ => ?_⟩)
  obtain ⟨j, hj⟩ := honest_signer (facts_after a r3) a.1.1 mw
  exact ⟨j, hj, fun c => v _ (s.2.2.2.2.resolve_left id ▸ c) rfl⟩
theorem vouches (r : Report) : ∀ (l : List (Trace G)) (d : Hosts G), Can (k := k) (o := o) (h := h) (l.mapM fun τ => looseVouch k τ.party r) d z
    fun _ d' z' => z' = z ∧ d'.disk = d.disk ∧ d'.traces = d.traces ∧ d'.seen ⊆ holdsIn r :: d.seen ∧ d.approved ⊆ d'.approved ∧
      ∀ τ ∈ l, (k.host τ.party, r.name, holdsOf h r) ∈ d'.approved
  | [], d => ⟨[], d, z, ⟨rfl, rfl⟩, rfl, rfl, rfl, List.subset_cons_self .., fun _ => id, by simp⟩
  | τ :: l, d => by
    rw [List.mapM_cons]
    refine can_bind (can_of fun w => ?_)
    simp only [looseVouch, wp_bind, wp_holding, wp_modify] at w
    refine w _ rfl ?_
    obtain ⟨x, d', z', t, ez, a, b, c, e, f⟩ := vouches r l
      { d.saw [holdsIn r] with approved := (k.host τ.party, r.name, holdsOf h r) :: d.approved, vouched := (τ.party, r) :: d.vouched }
    refine can_bind ⟨x, d', _, t, _, d', _, ⟨rfl, rfl⟩, ez, a, b, fun y m => ?_, fun y m => e (List.mem_cons_of_mem _ m), fun τ' m => ?_⟩
    · simpa [Hosts.saw] using c m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [e List.mem_cons_self, f _ m]
theorem noTest : NoTest := fun G k o h d z a cs r no σ data z' ⟨r1, ⟨x, y, kd, r2⟩, r3, rec, e, r4, r5⟩ u rd n pk => by
  obtain ⟨_, d₁, _, t₁, ez, s1, s2, s3, -, s5⟩ := vouches (k := k) (o := o) (h := h) (z := z) r (cs.filterMap (d.traces[·]?)) d
  rw [ez] at t₁
  obtain ⟨l, d', _, t, ez', s⟩ := opens (logs := True) (fun c => act k (.sign c data))
    (fun τ d => τ.live ∧ ¬ τ.joins ∧ (k.host τ.party, τ.r.name, holdsOf h r) ∈ d.approved) (fun _ _ _ a b => ⟨a.1, a.2.1, b ▸ a.2.2⟩)
    (fun c τ d z y z' e b mk => can_of fun w => by
      simp only [act, wp_bind, wp_get, e, r2, wp_need, wp_ite, wp_set, wp_pure, wp_pass, wp_modify] at w
      have w := w.1 ⟨b.1, b.2.1, fun _ => b.2.2⟩
      by_cases kp : (.ofNat 256 (G.point τ.party) : Fin 256) ∈ (τ.parts.getD 6 []).tail
      · exact w.1 kp _ _ mk _ rfl ⟨rfl, rfl, rfl, rfl, List.prefix_append .., .inl trivial⟩
      · exact w.2 kp _ _ mk _ rfl ⟨rfl, rfl, rfl, rfl, List.prefix_append .., .inl trivial⟩)
    cs d₁ z (fun c m => let ⟨τ, a, b⟩ := r1 c m; ⟨τ, s2 ▸ a, b.1, b.2.1, b.2.2 ▸ s5 τ (List.mem_filterMap.2 ⟨c, m, a⟩)⟩) r3
  rw [ez'] at t
  obtain ⟨l', d₂, _, t', ez₂, rfl⟩ := can_bind (f := fun _ => cs.mapM fun c => act k (.sign c data))
    (P := fun _ d₂ z₂ => z₂ = z' ∧ d₂ = d') ⟨_, d₁, z, t₁, l, d', z', t, rfl, rfl⟩
  rw [ez₂] at t'
  obtain ⟨p1, p2⟩ := pk rec e
  have tk : Takes' o h (r, σ) := ⟨rd, by have := verifies r5; rwa [KeyInfo.pk, p1, p2] at this⟩
  refine ⟨_, _, t', fun c => n (c.mono (s.1 ▸ s3)), ?_, fun j of c => u _ (s1 ▸ s.2.1 ▸ c.1) rfl, verdict_false e r4⟩
  obtain ⟨b, d₃, _, t₃, rfl, ez₃⟩ := can_of (p := certified (r, σ)) (d := d₂) (z := z') (k := k) (o := o) (h := h)
    (P := fun b _ z₃ => b = true ∧ z₃ = z') fun w => (wp_certified _).1 w _ rfl ⟨decide_eq_true tk, rfl⟩
  exact ⟨d₃, ez₃ ▸ t₃⟩
end MoulinHelped.Approvals.Wit
