import MoulinUnaided.Proof.Released.PathWins
/-! # With early notes the relay that stops after round 3 never wins -/
noncomputable section
namespace MoulinUnaided.Joined.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Crs World Tossed Top Outputs)
open MoulinUnaided.Engine.Witness (relaysAt Used Tosses)
open MoulinUnaided.Layout (kindOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay table com request oracle sig0 mem_pure mem_then mem_unif mem_true mem_of_eq party)
open _root_.MoulinUnaided.Joined.Path (pair made loaded keygen sign go round vow str start play_real pos_of fixed_draws fixed_map' still law_still Can At
  Told Fresh clean upto two keyOn Keyed Tried cmd hold bat reheard bump)
variable {α β γ : Type} {h : Answers} {win : Goal (scheme caps) γ}
attribute [local irreducible] Prog.Same handed Engine.crs relaysAt
variable {msg : Bytes}
section
variable {O X σ : Type} {RO : O → Type} {RX : X → Type}
theorem sure_serve (g : (z : O) → RO z) {B : σ → Prop} {mark : X → Bool} {H : (x : X) → σ → Prog O RO (RX x × σ)}
    (hb : ∀ x z, mark x = false → B z → ∀ r ∈ (fixed g (H x z)).support, B r.2) (p : Prog X RX α) (hp : Law.Calls mark p 0) (z) (hz : B z) :
    ∀ r ∈ (fixed g (p.serve H z)).support, B r.2 := by
  induction p generalizing z with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact hz
  | draw d k ih => intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y (hp y hy) z hz r hr
  | ask x k ih =>
    intro r hr
    have m : mark x = false := by have := hp.1; cases e : mark x <;> simp_all
    rw [show fixed g ((Prog.ask x k).serve H z) = _ from Middle.fixed_bind' g (H x z) _] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih y.1 (by simpa [m] using hp.2 y.1) y.2 (hb x z m hz y hy) r hr
theorem of_lazy {ν : (z : O) → PMF (RO z)} {p : Prog O RO α} {a} (T) (m : a ∈ (lazy ν p T).support) :
    ∃ g, (∀ z v, T z = some v → g z = v) ∧ a ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret b => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v e => by show (T z).getD _ = v; rw [e]; rfl, m⟩
  | draw d k ih =>
    obtain ⟨y, hy, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨g, e, m⟩ := ih y T m
    exact ⟨g, e, (PMF.mem_support_bind_iff ..).2 ⟨y, hy, m⟩⟩
  | ask z k ih =>
    unfold lazy at m
    split at m
    · rename_i v q
      obtain ⟨g, e, m⟩ := ih _ T m
      exact ⟨g, e, by have := e z v q; subst this; exact m⟩
    · obtain ⟨y, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨g, e, m⟩ := ih y _ m
      exact ⟨g, fun z' v q => e z' v ((update_of_ne (fun c => by subst c; simp_all) ..).trans q), by have := e z y (update_self ..); subst this; exact m⟩
theorem leaves_fst {P : α → Prop} {p : Prog X RX α} (l : Leaves P p) (H : (x : X) → σ → Prog O RO (RX x × σ)) (s) :
    Leaves (fun r => P r.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw d k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ih r.1 (l r.1) r.2
theorem mem_seq {g : (z : O) → RO z} {p : Prog X RX α} {k : α → Prog X RX β} {H : (x : X) → σ → Prog O RO (RX x × σ)} {s r}
    (m : r ∈ (fixed g ((p >>= k).serve H s)).support) : ∃ y ∈ (fixed g (p.serve H s)).support, r ∈ (fixed g ((k y.1).serve H y.2)).support := by
  rw [serve_seq] at m; erw [Middle.fixed_bind'] at m; exact (PMF.mem_support_bind_iff ..).1 m
end
variable (g : Middle.Table)
/-- The engine's runs leave the log of the scheme's game alone. -/
theorem session_log (s o t v) (u : Under caps pair ∅ 2) :
    ∀ r ∈ (fixed g ((session o t v).serve (real h win s) u)).support, r.2.2.1.1.log = u.2.1.1.log := by
  refine sure_serve g (B := fun z : Under caps pair ∅ 2 => z.2.1.1.log = u.2.1.1.log) (mark := fun | .base _ => true | _ => false)
    (fun y z m hz r hr => ?_) _ (session_calls (k := 0) (fun y n => by cases y <;> first | exact (n _ rfl).elim | exact le_rfl) ..).law u rfl
  rw [real, fixed_map', PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  let e : Top (restBy h win).face → Bool | .base (.inr (none, .toss ..)) => false | .base _ => true | _ => false
  refine sure_serve g (B := fun z : (Cfg caps × Lives) × Tossed (pair.setup ∅ 2) => z.1.1.log = u.2.1.1.log) (mark := e) (fun y z m hz => ?_) _
    (cnt_mode (e := e) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (rules 4) s (cnt_real (fun _ _ => rfl) (rules 4) s) y
      (fun x q => by subst q; cases m) z.1) z.2 hz r hr
  refine Core.fix_leaves g ?_
  rcases y with (y | ⟨_ | v, _ | _⟩) | _ | ⟨v, o⟩ <;> first | cases m | skip
  · show Leaves _ (ite _ _ _)
    split_ifs; exacts [fun _ => hz, hz]
  · exact fun _ => hz
  · show Leaves _ ((restBy h win).handOver v o z)
    rw [Engine.Rest.handOver, if_pos trivial]
    refine Leaves.map _ ?_
    show Leaves _ (ite _ _ _)
    split_ifs; exacts [fun _ => hz, hz]
def stranger : Move (scheme caps) → Bool | .step i _ _ => decide (1 < i) | _ => false
theorem no_stranger : Weighs stranger 0 0 := ⟨fun _ => le_rfl, fun _ => le_rfl, fun i hi _ _ _ => by simp [stranger, hi]⟩
/-- A property of logs that steps of parties 0 and 1 keep. -/
def Stays (B : Log (scheme caps) → Prop) : Prop := ∀ w i n x o l, i ≤ 1 → B w → B (w.add (.step i n x o l))
theorem stays {B} (S : Stays B) (live) {p : Relay α} (hp : p.Calls stranger 0) (c : Cfg caps) (b : B c.log) :
    ∀ r ∈ (fixed g (p.serve (gate caps live (model caps).answer) c)).support, B r.2.log := by
  refine sure_serve g (B := fun c : Cfg caps => B c.log) (fun y c m b r hr => ?_) p hp.law c b
  by_cases ho : Open caps live y
  swap
  · obtain ⟨a, e⟩ := gate_shut ho
    rw [e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact b
  rw [gate_open ho] at hr
  by_cases hy : ∀ i n z, y ≠ .step i n z
  · exact Core.fix_leaves g (other_log hy (w := c.log) rfl).2 r hr ▸ b
  push Not at hy
  obtain ⟨i, n, z, rfl⟩ := hy
  rw [mem_step] at hr
  split_ifs at hr
  · obtain ⟨u, -, rfl⟩ := hr; exact S _ _ _ _ _ _ (by simpa [stranger] using m) b
  · subst hr; exact b
def Took (w : Log (scheme caps)) (i : ℕ) (r : Request τ) : Prop := w.Started i 2 (.sign r) ∧ w.Noted i 2 (.release [])
theorem look_heads (live) (c : Cfg caps) : (Witness.look .heads).serve (gate caps live (model caps).answer) c =
    pure (some c.shared.2.heads, { c with shared := (c.shared.1, reheard c.shared.2 []) }) := by
  rw [Witness.look, serve_call, show gate caps live (model caps).answer (.ideal none (.inr (.inr .heads))) _ = _ from if_pos trivial]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; rfl
/-- If the board shows an act, the party took the request and noted its release at round 1. -/
theorem took (live i key) (c : Cfg caps) : ∀ r ∈ (fixed g ((acts i (.inl (.sign (request key msg)))).serve (gate caps live (model caps).answer) c)).support,
    r.1 = true → Took r.2.log i (request key msg) := fun r hr q => by
  rw [acts, serve_seq, look_heads, pure_bind] at hr
  obtain ⟨y, hy, hr⟩ := mem_seq hr
  rw [serve_seq, look_heads] at hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  replace q : y.2.shared.2.heads ≠ [] := by simpa using q
  rw [go, serve_map, serve_call, fixed_map', PMF.mem_support_map_iff] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  simp only [gate] at hy
  split_ifs at hy
  swap; · cases (PMF.mem_support_pure_iff ..).1 hy; exact (q rfl).elim
  rw [mem_step] at hy
  split_ifs at hy
  swap; · subst hy; exact (q rfl).elim
  obtain ⟨u, hu, rfl⟩ := hy
  refine ⟨Released.started_add.2 (.inr ⟨rfl, rfl, rfl⟩), Released.noted_add.2 (.inr ⟨rfl, rfl, ?_⟩)⟩
  simp only [Machine.step, Machine.start, request] at hu
  split_ifs at hu with v
  swap; · cases (PMF.mem_support_pure_iff ..).1 hu; exact (q rfl).elim
  obtain ⟨b, ld, -⟩ := v.1
  refine Core.fix_leaves g (leaves_fst (P := fun r => Note.release (τ := τ) [] ∈ r.1.2) ?_ _ _) u hu
  unfold Machine.online
  rw [show Machine.loaded _ _ = _ from ld]
  exact fun _ _ _ => List.mem_cons_self
theorem means {a} {c : Cfg caps} : Leaves (fun P : Prop => P → (model caps).Protects c.log true a.origin ∧
    (model caps).New c.log c.log.Answered true 4 a) ((model caps).unanswered 4 a c) := by
  simp only [Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ u => ⟨u.1.2, u.2⟩
theorem halts (live key) (c : Cfg caps) (only : ∀ j n t, c.log.Started j n t → j ≤ 1) :
    ∀ r ∈ (fixed g ((halt key msg).serve (gate caps live (model caps).answer) c)).support,
      True ∉ (fixed g ((model caps).unanswered 4 r.1 r.2)).support := fun r hr won => by
  have S : Stays fun w => ∀ j n t, w.Started j n t → j ≤ 1 := fun w i n x o l hi b j m t q =>
    (Released.started_add.1 q).elim (b _ _ _) fun q => q.1 ▸ hi
  have S' (i) : Stays (Took · i (request key msg)) := fun w _ _ _ _ _ _ b => ⟨Released.started_add.2 (.inl b.1), Released.noted_add.2 (.inl b.2)⟩
  have only := stays g S live (calls_halt no_stranger key msg) c only r hr
  obtain ⟨y, -, hr⟩ := mem_seq hr
  obtain ⟨a, ha, hr⟩ := mem_seq hr
  obtain ⟨b, hb, hr⟩ := mem_seq hr
  obtain ⟨u, hu, hr⟩ := mem_seq hr
  obtain ⟨v, hv, hr⟩ := mem_seq hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  have last {i} (t : Took b.2.log i (request key msg)) : Took v.2.log i (request key msg) :=
    stays g (S' i) live (calls_bet no_stranger ..) _ (stays g (S' i) live (calls_rounds no_stranger ..) _ t u hu) v hv
  obtain ⟨⟨born, -⟩, new⟩ := Core.fix_leaves g means _ won trivial
  dsimp only at born new
  by_cases ran : a.1 ∧ b.1 ∧ u.1
  swap; · simp only [if_neg ran] at born; obtain ⟨_, q, _⟩ := born.resolve_left id; cases q
  simp only [if_pos ran] at new
  have t₀ := last (stays g (S' 0) live (calls_acts no_stranger le_rfl _ rfl) _ (took g live 0 key _ a ha ran.1) b hb)
  have t₁ := last (took g live 1 key _ b hb ran.2.1)
  have all (j) (hj : j ∈ ({0, 1} : Finset ℕ)) : v.2.log.Answered j (request key msg) := by
    rcases mem_insert.1 hj with rfl | e
    exacts [⟨_, party.2 ⟨2, t₀⟩⟩, mem_singleton.1 e ▸ ⟨_, party.2 ⟨2, t₁⟩⟩]
  refine new _ .first ⟨request key msg, ⟨rfl, rfl⟩, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj =>
    mem_filter.2 ⟨hj, .inl (all j hj)⟩), fun j hj _ => all j hj, fun _ j _ ⟨_, p⟩ => ⟨?_, nofun⟩⟩
  obtain ⟨n, p, -⟩ := party.1 p
  exact mem_insert.2 ((Nat.le_one_iff_eq_zero_or_eq_one.1 (only j n _ p)).imp_right mem_singleton.2)
omit g in
theorem never : (((restBy (model caps).answer ((model caps).unanswered 4)).after layout).real (rules 4)).chance (fun _ => halter msg) = 0 := by
  rw [chance_real _ _ _ _ (play_real ((restBy (model caps).answer ((model caps).unanswered 4)).after layout) _ (halter msg) rfl rfl),
    (PMF.apply_eq_zero_iff ..).2 fun m => ?_, ENNReal.toReal_zero]
  obtain ⟨g, -, m⟩ := of_lazy _ m
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 (Middle.fixed_bind' g _ _ ▸ m)
  obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff ..).1 (Middle.fixed_bind' g _ _ ▸ m)
  replace hr : r ∈ (fixed g ((halter msg).serve (real (model caps).answer ((model caps).unanswered 4) s) start)).support := hr
  have won : True ∈ (fixed g ((model caps).unanswered 4 r.1 r.2.2.1.1)).support := by
    obtain ⟨b, m, e⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map' g _ _ ▸ m)
    obtain ⟨P, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map' g _ _ ▸ m)
    rwa [← eq_true (show P by simpa using e)]
  obtain ⟨a, h₁, h₂⟩ := mem_seq hr
  obtain ⟨⟨_, w, ⟨c, live⟩, coins⟩, hb, h₃⟩ := mem_seq h₂
  obtain ⟨⟨_, w₀, ⟨c₀, live₀⟩, coins₀⟩, h₀, h₄⟩ := mem_seq h₁
  clear hr h₁ h₂
  erw [serve_move, fixed_map', PMF.mem_support_map_iff] at h₃ h₄
  obtain ⟨a, ha, rfl⟩ := h₄
  obtain ⟨r, hr, rfl⟩ := h₃
  have e₀ : c₀.log = _ := session_log g _ _ _ _ _ _ h₀
  have e₁ : c.log = a.2.log := session_log g _ _ _ _ _ _ hb
  refine halts g live _ c (e₁ ▸ stays g (B := fun w => ∀ j n t, w.Started j n t → j ≤ 1) (fun w i n x o l hi b j m t q =>
    (Released.started_add.1 q).elim (b _ _ _) fun q => q.1 ▸ hi) live₀ (calls_keygen no_stranger) c₀ ?_ a ha) r hr won
  rw [e₀]; simp [start, Cfg.start, Log.Started]
omit g in
theorem separates : Separates := fun msg => by
  refine ⟨meets (by decide) fun c a b W e => Prog.Calls.bind_le (calls_opening W e) (fun _ => Prog.Calls.bind_le (session_calls e ..)
    (fun _ => move_calls (calls_halt W ..)) le_rfl) (by omega), chance_pos (h := answer caps) (win := (model caps).unreleased 4)
      (leads_batch fun x f G X b B live g L w coins K Tr lv b₁ b₂ b₃ F H q A => ?_), never⟩
  refine (leads (can_halt K Tr lv b₁ b₂ b₃ F (A msg)) (blind_halt ..) H w coins).mono ?_
  rintro _ _ ⟨c, L', ⟨rfl, T⟩, H', q', rfl⟩
  exact wins T H' (q' (calls_halt no_sum ..) q) (by decide) (by simp)
end MoulinUnaided.Joined.Late.Witness
