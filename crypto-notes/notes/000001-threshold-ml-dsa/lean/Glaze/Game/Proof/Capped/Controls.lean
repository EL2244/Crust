import Glaze.Game.Proof.Capped.Opens
import Glaze.Game.Proof.Honest.Choices
import Common.KeyOnly.Proof.Fixed
/-! # Controls: the count is met, and the price is sharp -/
noncomputable section
namespace Glaze.Game.Capped
open Common hiding Vec
open Common.KeyOnly JointTest JointTest.Proof Classical Function
open scoped ENNReal

section
variable {Q W V α β : Type} {R : Q → Type} {Z : ℝ} {plain : W → PMF V} {K : ℕ}
/-- Some path makes this many requests. -/
inductive Reaches : Asks R W V α → ℕ → Prop
  | zero (p) : Reaches p 0
  | draw {β : Type} {l : PMF β} {k m} (b) : b ∈ l.support → Reaches (k b) m → Reaches (.draw l k) m
  | call {x k m} (r) : Reaches (k r) m → Reaches (.ask (.inl x) k) m
  | request {w k m} (v) : Reaches (k v) m → Reaches (.ask (.inr w) k) (m + 1)
theorem Reaches.le {p : Asks R W V α} {m : ℕ} (h : Reaches p m) : ∀ {j}, Law.Calls Sum.isRight p j → m ≤ j := by
  induction h with
  | zero p => exact fun _ => Nat.zero_le _
  | draw b hb _ ih => exact fun c => ih (c b hb)
  | call r _ ih => exact fun c => ih (c.2 r)
  | @request w k m v _ ih =>
    intro j c
    have : 1 ≤ j := c.1
    have : m ≤ j - 1 := ih (c.2 v)
    omega
theorem Reaches.capped (hZ : 1 < Z) {p : Asks R W V α} {m : ℕ} (h : Reaches p m) : ∀ c, c + m ≤ K → Reaches (cappedFrom Z plain K c p) m := by
  induction h with
  | zero p => exact fun _ _ => .zero _
  | draw b hb _ ih => exact fun c l => .draw b hb (ih c l)
  | call r _ ih => exact fun c l => .call r (ih c l)
  | request v _ ih =>
    intro c l
    rw [from_request]
    refine .draw false (false_mem hZ) ?_
    rw [if_neg (by simp; omega)]
    exact .request v (ih _ (by omega))
theorem Reaches.lift (g : (x : Q) → R x) {p : Prog Q R α} {f : α → Asks R W V β} {a m} (ha : a ∈ (fixed g p).support)
    (h : Reaches (f a) m) : Reaches (lift p >>= f) m := by
  induction p with
  | ret b => obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; exact h
  | draw l k ih => obtain ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact .draw b hb (ih b e)
  | ask x k ih => exact .call (g x) (ih _ ha)
theorem from_map (c : ℕ) (g : α → β) (p : Asks R W V α) : cappedFrom Z plain K c (g <$> p) = g <$> cappedFrom Z plain K c p := by
  simp only [cappedFrom, serve_map, Functor.map_map]
end

variable {T : JointTest.Test} (N : JointTest.Test.Counts) (o : T.Open) (k : Public) (B : T.Team) (e : T.Entries)
theorem exists_pick : ∃ g p y, (some p, y) ∈ (fixed (V := fun _ => Out) g ((T.picking k).via fun ct => call (List.ofFn ct))).support := by
  obtain ⟨u, f⟩ := exists_fit_out
  have pick : T.rules.pick k 0 (fun _ => sampleInBall u) = some 0 := by
    simp only [Rules.pick, Pi.zero_apply, ZMod.val_zero, f, if_true, decide_true, List.filter_true]
    rfl
  refine ⟨fun _ => u, (seedOf 0, sampleInBall u), 0, ?_⟩
  rw [fixed_via (g := fun _ => u) (fun ct : Seed => (call (List.ofFn ct) : P Out)) (fun _ => u) fun _ => rfl]
  refine (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩⟩
  show _ ∈ (fixed _ (challenges call 0 >>= _)).support
  rw [fixed_seq, challenges, fixed_each_pure _ (a := fun _ => sampleInBall u) fun _ => rfl, PMF.pure_bind]
  show _ ∈ (PMF.pure (Option.map _ (T.rules.pick k 0 _), _)).support
  rw [pick]
  exact (PMF.mem_support_pure_iff ..).2 rfl
theorem start_step {a : ℕ} {s} (h : s.1.1 a = none) (l : a < N.a) :
    host o N k (.inr (.inr (a, .start B))) s = pure ((), (update s.1.1 a (some { team := B }), s.1.2), s.2) := by
  rw [host, route_none h, if_pos l]; rfl
theorem toss_step {α : Type} {a m : ℕ} {s} (h : s.1.1 a = some { team := B }) {f : _ → Asking T α}
    (next : ∀ r z, r.2.1.1 = update s.1.1 a z → Reaches (f r) m) : Reaches (host o N k (.inr (.inr (a, .toss e))) s >>= f) (m + 1) := by
  obtain ⟨g, p, y, hp⟩ := exists_pick (T := T) k
  obtain ⟨ω, -⟩ := (T.toss B).support_nonempty
  rw [host, route_some h, if_pos ⟨⟨rfl, rfl⟩, nofun⟩, fake, if_neg (by simp), onBall, _root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  exact .lift g hp (.request (ω, 0) (next _ _ rfl))
theorem reaches_tossing (f : Bytes × Sig) : ∀ m ≤ N.a, ∀ s, (∀ a < m, s.1.1 a = none) →
    Reaches (Prod.fst <$> (tossing B e f m).serve (host o N k) s) m
  | 0, _, _, _ => .zero _
  | m + 1, l, s, h => by
    rw [tossing, serve_seq, serve_call, start_step N o k B (h m (by omega)) (by omega), pure_bind, serve_seq, serve_call, _root_.map_bind]
    refine toss_step N o k B e (update_self ..) fun r z q => reaches_tossing f m (by omega) _ fun a ha => ?_
    rw [q, update_of_ne ha.ne]
    exact (update_of_ne ha.ne ..).trans (h a (by omega))
theorem met : Met := fun _ N B e f o k _ _ hZ K l _ lt c =>
  lt.not_ge (((reaches_tossing N o k B e f K l _ fun _ _ => rfl).capped hZ 0 (zero_add K).le).le c)

theorem calls_mapped {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} (f : α → β) : ∀ {n}, Law.Calls o p n → Law.Calls o (f <$> p) n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_allTrue : ∀ m, Law.Calls Sum.isRight (allTrue m) m
  | 0 => trivial
  | m + 1 => ⟨Nat.le_add_left 1 m, fun _ => calls_mapped _ (calls_allTrue m)⟩
variable {Z : ℝ} (g : Empty → Unit)
theorem mean_and (b : Bool) (d) (p : Asks (fun _ : Empty => Unit) Unit Bool Prop) :
    mean (fixed g (drawn d ((b ∧ ·) <$> p))) ind = if b then mean (fixed g (drawn d p)) ind else 0 := by
  rw [drawn, via_map, fixed_map, mean_map]
  cases b <;> simp [drawn]
theorem free_allTrue (hZ : 1 ≤ Z) : ∀ m, mean (fixed g (drawn (mixed Z (fun _ => pure false) fun _ => pure true) (allTrue m))) ind =
    .ofReal (1 - 1 / Z) ^ m
  | 0 => by rw [pow_zero]; exact (mean_pure ..).trans (ind_pos trivial)
  | m + 1 => by
    refine (mean_bind ..).trans ((mean_congr _ fun b _ => mean_and g b _ _).trans ((mean_bind ..).trans ?_))
    rw [mean, tsum_bool, coin_false hZ, free_allTrue hZ m, pow_succ']
    simp [mean_pure']
theorem capped_allTrue (K : ℕ) : ∀ m c, c ≤ K → K < c + m →
    mean (fixed g (drawn (fun _ => pure true) (cappedFrom Z (fun _ => pure false) K c (allTrue m)))) ind = 0
  | 0, c, h, l => by omega
  | m + 1, c, h, l => by
    rw [show allTrue (m + 1) = .ask (.inr ()) fun b => (b ∧ ·) <$> allTrue m from rfl, from_request]
    refine (mean_bind ..).trans ((mean_congr _ fun b _ => ?_).trans (mean_const _ 0))
    dsimp only
    split_ifs with y
    · refine (mean_bind ..).trans ((mean_pure' ..).trans ?_)
      exact (congrArg (fun p => mean (fixed g (drawn (fun _ => pure true) p)) ind) (from_map ..)).trans (mean_and g false _ _)
    · refine (mean_bind ..).trans ((mean_pure' ..).trans ?_)
      exact (congrArg (fun p => mean (fixed g (drawn (fun _ => pure true) p)) ind) (from_map (c + 1) (true = true ∧ ·) (allTrue m))).trans
        ((mean_and g true _ _).trans (capped_allTrue K m _ (by omega) (by omega)))
theorem sharp : Sharp := fun Z K hZ => by
  refine ⟨calls_allTrue _, ?_, ?_⟩
  · rw [Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
    exact (congrArg _ (capped_allTrue _ K _ 0 (Nat.zero_le _) (by omega))).trans ENNReal.toReal_zero
  · rw [Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
    refine (congrArg _ (free_allTrue _ hZ _)).trans ?_
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (rate_nonneg hZ)]

end Glaze.Game.Capped
