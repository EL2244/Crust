import MoulinUnaided.Statement.Sampled
import MoulinUnaided.Proof.Sampled.Factor
import MoulinUnaided.Proof.First.Logs
import Moulin.Proof.Games.Eng.All
import Common.Tools.GaussMass
/-! # The sampler costs one factor for each share conversion -/
noncomputable section
namespace MoulinUnaided.Sampled
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open scoped ENNReal

def one : ℝ := (1 + 2 ^ (-104.04 : ℝ)) ^ 13 * (1 + 2 ^ (-104.61 : ℝ)) ^ 12
theorem one_le : 1 ≤ one :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
theorem factor_le (k : ℕ) : (one ^ 1301) ^ (k + 1) ≤ Real.exp ((1 + k) / 2 ^ 88) := by
  have e (x : ℝ) (hx : x ≤ -104) : 1 + (2 : ℝ) ^ x ≤ Real.exp (1 / 2 ^ 104) :=
    (add_le_add le_rfl ((Real.rpow_le_rpow_of_exponent_le one_le_two hx).trans_eq (show _ = (1 / 2 ^ 104 : ℝ) by
      rw [Real.rpow_neg zero_le_two, one_div, ← Real.rpow_natCast]; norm_num))).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
  have : one ≤ Real.exp (25 * (1 / 2 ^ 104)) := by
    rw [show (25 : ℝ) = (13 : ℕ) + (12 : ℕ) by norm_num, add_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (e _ (by norm_num)) _) (pow_le_pow_left₀ (by positivity) (e _ (by norm_num)) _)
      (by positivity) (by positivity)
  rw [← pow_mul]
  refine (pow_le_pow_left₀ (zero_le_one.trans one_le) this _).trans ?_
  rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
  have : (0 : ℝ) ≤ k := by positivity
  push_cast; linarith
def κ : ℝ≥0∞ := .ofReal one ^ 1301
theorem masks (n : ℕ) : RatioLe (.ofReal one ^ n) (IdealSigner.sampled n) (IdealSigner.wide n) :=
  ratioLe_each_pow n fun _ => Shared.Games.Engine.laws.2 13 0 (by decide) (by decide)
theorem keying (M : PMF Auth) : RatioLe (κ ^ 1) (Keying.sampledLaw M) (Keying.law M) := by
  refine RatioLe.bind_right _ fun _ _ => RatioLe.bind_right _ fun _ _ => ?_
  rw [pow_one, κ, show 1301 = 5 * 256 + 21 from rfl, pow_add]
  exact (masks _).bind fun _ _ => (masks _).bind_left _
variable {Q : Caps} {bad : ℕ → Prop}
/-- The share conversions that can still be drawn are `n` at most. -/
def Room (Q : Caps) (b : Prep) (n : ℕ) : Prop := ∃ L : Finset ℕ,
  (∀ sid t N, b.named sid = some (t, N) → t.receivers.isSome → b.drawn sid = none → sid ∈ L) ∧
    L.card + (1 - b.count.1) + (Q.resharings - b.count.2.1) ≤ n
theorem Room.name {b n} (h : Room Q b n) (sid t N) : Room Q (b.name Q bad sid t N) n := by
  obtain ⟨L, a, c⟩ := h
  unfold Prep.name; dsimp only
  split_ifs with ok
  swap; · exact ⟨L, a, c⟩
  have old {o t' N'} (e : update b.named sid (t, N) o = some (t', N')) (ne : o ≠ sid) := a o t' N' ((update_of_ne ne ..).symm.trans e)
  have le := ok.2.2; have := Finset.card_insert_le sid L
  cases t with
  | batch =>
    refine ⟨L, fun o t' N' e r d => old e (fun x => ?_) r d, c⟩
    subst x; simp only [update_self] at e; cases e; cases r
  | _ =>
    refine ⟨insert sid L, fun o t' N' e r d => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun ne => old e ne r d), ?_⟩
    have x := le.1; have y := le.2.1
    simp only [Prod.fst_add, Prod.snd_add] at x y ⊢; omega
theorem Room.give {b n} (h : Room Q b n) (i sid new f) : Room Q (b.give i sid new f) n := h.imp fun _ h => ⟨fun o t N e r d => h.1 o t N e r (by
  by_cases c : o = sid
  · simp [Prep.give, c] at d
  · exact (update_of_ne c ..).symm.trans d), h.2⟩
theorem Room.draw {b n sid t N} (h : Room Q b n) (e : b.named sid = some (t, N)) (r : t.receivers.isSome) (d : b.drawn sid = none) (i new) :
    ∃ m, n = m + 1 ∧ ∀ f, Room Q (b.give i sid new f) m := by
  obtain ⟨L, a, c⟩ := h
  have := Finset.card_erase_add_one (a _ _ _ e r d)
  refine ⟨n - 1, by omega, fun f => ⟨L.erase sid, fun o t' N' e' r' d' => ?_, by show _ + (1 - b.count.1) + (_ - b.count.2.1) ≤ _; omega⟩⟩
  have ne : o ≠ sid := fun c => by simp [Prep.give, c] at d'
  exact Finset.mem_erase.2 ⟨ne, a o t' N' e' r' ((update_of_ne ne ..).symm.trans d')⟩
abbrev Sh := (Prep × Pair) × Board rounds
def Level (Q : Caps) (m : ℕ) (z z' : Sh) : Prop := z = z' ∧ Room Q z.1.1 m
theorem up_ideal (c y m z z') (h : Level Q m z z') : Up κ (fun m r r' => r.1 = r'.1 ∧ Level Q m r.2 r'.2) m
    ((sampledScheme Q).ideal bad c y z) ((scheme Q).ideal bad c y z') := by
  obtain ⟨rfl, h⟩ := h; obtain ⟨⟨b, s⟩, B⟩ := z
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩) | y | y
  · exact .ret ⟨rfl, rfl, h.name ..⟩
  · cases c with
    | none => exact .ret ⟨rfl, rfl, h⟩
    | some i =>
      simp only [Prep.answer]
      cases e : b.may bad i sid t new with
      | none => exact .ret ⟨rfl, rfl, h⟩
      | some N =>
        have nm : b.named sid = some (t, N) := by
          obtain ⟨x, a, e⟩ := Option.bind_eq_some_iff.1 e
          split_ifs at e <;> cases e <;> (obtain ⟨rfl, -⟩ := ‹_ ∧ _›; exact a)
        cases d : b.drawn sid with
        | some f => exact .ret ⟨rfl, rfl, h.give ..⟩
        | none =>
          cases t with
          | batch => exact .draw _ fun _ => .draw _ fun _ => .ret ⟨rfl, rfl, h.give ..⟩
          | _ =>
            obtain ⟨m, rfl, less⟩ := h.draw nm rfl d i new
            exact .weigh ((keying _).map _) fun _ => .draw _ fun _ => .ret ⟨rfl, rfl, less _⟩
  · refine .ret ⟨rfl, rfl, ?_⟩
    cases c; · exact h
    dsimp only; split_ifs <;> exact h
  · exact .ret ⟨rfl, rfl, h⟩
def upEvent : Event (sampledScheme Q) → Event (scheme Q) | .step i n x o l => .step i n x o l | .corrupt i => .corrupt i
def upLog (w : Log (sampledScheme Q)) : Log (scheme Q) := ⟨w.pub, w.events.map upEvent⟩
theorem agree (w : Log (sampledScheme Q)) : Agree (upLog w) w := by
  have mem (e) : upEvent e ∈ (upLog w).events ↔ e ∈ w.events :=
    List.mem_map_of_injective fun a b h => by cases a <;> cases b <;> cases h <;> rfl
  refine ⟨rfl, rfl, funext fun i => propext (mem (.corrupt i)), ?_, ?_⟩
  · funext i n t; exact propext (exists₂_congr fun o l => mem (.step i n (.inl t) o l))
  · funext i n y; exact propext (exists₃_congr fun x o l => and_congr_left' (mem (.step i n x o l)))
def Tied (m : ℕ) (g : Config (sampledScheme Q)) (g' : Config (scheme Q)) : Prop :=
  g'.log = upLog g.log ∧ g'.state = g.state ∧ Level Q m g.shared g'.shared
theorem step_eq (i n x c m) : (sampledScheme Q).step i n x c m = (scheme Q).step i n x c m :=
  congrArg (Prog.via · (Machine.step i n m x)) (funext fun y => by rcases y with (_ | _) | _ <;> rfl)
theorem up_move (x m g g') (h : Tied m g g') : Up κ (fun m r r' => r.1 = r'.1 ∧ Tied m r.2 r'.2) m
    ((toSampled Q x).serve (capped (sampledScheme Q) Q).answer g) ((model Q).answer x g') := by
  obtain ⟨w', st', z'⟩ := g'; obtain ⟨rfl, rfl, h⟩ := h
  have a := agree g.log
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, x⟩ <;> rw [toSampled, serve_call, Model.answer, Model.answer]
  · exact .ask _ fun _ => .ret ⟨rfl, rfl, rfl, h⟩
  · by_cases ok : ¬ g.log.Corrupt i ∧ (capped (sampledScheme Q) Q).allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t)
    swap; · rw [if_neg ok, if_neg (by simpa only [model, capped, a.corrupt, a.started] using ok)]; exact .ret ⟨rfl, rfl, rfl, h⟩
    rw [if_pos ok, if_pos (by simpa only [model, capped, a.corrupt, a.started] using ok)]
    refine (Up.same (sample (PMF.pure ()))).bind ?_
    rintro _ c _ ⟨rfl, rfl⟩
    rw [step_eq, a.corrupt]
    refine (Up.serve (I := Level Q) (fun y m z z' l => ?_) _ h).bind ?_
    · cases y; exacts [.ask _ fun _ => .ret ⟨rfl, l⟩, up_ideal _ _ _ _ _ l]
    · rintro m ⟨⟨y, s⟩, z⟩ ⟨_, z'⟩ ⟨rfl, t⟩; exact .ret ⟨rfl, rfl, rfl, t⟩
  · rw [if_neg fun e => e.1, if_neg fun e => e.1]; exact .ret ⟨rfl, rfl, rfl, h⟩
  · rw [a.corrupt]
    split_ifs
    swap; · exact .ret ⟨rfl, rfl, rfl, h⟩
    exact (up_ideal _ _ _ _ _ h).bind fun m r r' t => .ret ⟨congrArg some t.1, rfl, rfl, t.2⟩
theorem samplerCost : SamplerCost := fun Q C A => by
  have k1 : 1 ≤ κ := one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le)
  have pos : 0 ≤ (one ^ 1301) ^ (Q.resharings + 1) := by have := one_le; positivity
  refine (Below.pr pos ?_ _).trans (mul_le_mul_of_nonneg_right (factor_le _) (Env.pr_nonneg ..))
  rw [ENNReal.ofReal_pow (by have := one_le; positivity), ENNReal.ofReal_pow (zero_le_one.trans one_le)]
  refine Up.bind (p := (scheme Q).setup) (p' := (scheme Q).setup) (T := fun m a b => a = b ∧ Room Q a.2.2.1.1 m)
    (U := fun m r r' => r.1 = r'.1 ∧ Tied m r.2 r'.2) (.draw _ fun _ => .ret ⟨rfl, ∅, nofun, (add_comm ..).le⟩) ?_ _ _ ?_
  · rintro m ⟨pub, st, z⟩ _ ⟨rfl, room⟩
    dsimp only; rw [serve_via]
    exact Up.serve up_move _ ⟨by simp only [upLog, List.map_map]; rfl, rfl, rfl, room⟩
  · rintro m ⟨f, g⟩ ⟨_, g'⟩ ⟨rfl, e, -⟩
    simp only [Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    refine Up.same _ _ _ ?_
    rintro _ mat _ ⟨rfl, rfl⟩
    refine Up.same _ _ _ ?_
    rintro _ ok _ ⟨rfl, rfl⟩
    exact .ret (one_le_pow₀ k1) fun p => ⟨⟨p.1.1, e ▸ (agree g.log).symm.protects ⟨rfl, rfl⟩ p.1.2⟩, e ▸ (agree g.log).symm.new ⟨rfl, rfl⟩ p.2⟩
theorem secure_of (cost : SamplerCost) (s : Secure) : SampledSecure := fun Q C A α n M w =>
  have pos : 0 ≤ Q.sampler := (Real.exp_pos _).le
  ⟨(cost Q C A).trans (mul_le_mul_of_nonneg_left (s Q C A α n M w).1 pos), (cost Q C A).trans (mul_le_mul_of_nonneg_left (s Q C A α n M w).2 pos)⟩
theorem smallInRange : SmallInRange := fun Q n M h1 hr hb ha hn => by
  have x : hashed n M ≤ 2 ^ 193 := by
    have : ((n + 462 * M + 64 * (96 * M + 2) : ℕ) : ℝ) ≤ (2 ^ 193 : ℕ) := Nat.cast_le.2 (by omega)
    unfold hashed; push_cast at this; linarith
  have x0 : 1 ≤ hashed n M := by unfold hashed; have := n.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ); linarith
  have y : hashed n M * (hashed n M - 1) ≤ 2 ^ 193 * 2 ^ 193 := mul_le_mul x (by linarith) (by linarith) (by positivity)
  have r : (Q.resharings : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hr
  have b : (Q.batches : ℝ) ≤ 2 ^ 61 := by exact_mod_cast hb
  have a : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast ha
  have c : Q.checks ≤ (2 + 3 * 2 ^ 30 + 2 * 2 ^ 61 + 2 ^ 60) / 16476570255361 ^ 3 := by
    rw [Caps.checks, h1, show ((Moulin.P : ℕ) : ℝ) = 16476570255361 by norm_num]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  have z : hashed n M * (hashed n M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 193 * 2 ^ 193 / 2 / 2 ^ 512 := by gcongr
  have w : (2 : ℝ) ^ 193 * 2 ^ 193 / 2 / 2 ^ 512 = 1 / 2 ^ 127 := by
    rw [show (2 : ℝ) ^ 512 = 2 ^ 193 * 2 ^ 193 * 2 ^ 126 by rw [← pow_add, ← pow_add]]; norm_num
  refine ⟨(add_le_add (z.trans_eq w) c).trans (by norm_num), ?_⟩
  have e : (1 + Q.resharings : ℝ) / 2 ^ 88 ≤ (1 + 2 ^ 30) / 2 ^ 88 := by gcongr
  refine (Real.exp_le_exp.2 e).trans ((Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num))
theorem rangeNeeded : RangeNeeded := by
  have : (0 : ℝ) ≤ hashed 0 0 * (hashed 0 0 - 1) / 2 / 2 ^ 512 := by unfold hashed; positivity
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left this)
  rw [Caps.checks, show ((Moulin.P : ℕ) : ℝ) = 16476570255361 by norm_num]; norm_num
theorem samplerDiffers : SamplerDiffers := fun e => by
  have draw : (Sampler.draw 13.2 155 16).support.Finite := by
    rw [Sampler.draw, PMF.monad_map_eq_map, PMF.support_map]; exact (Set.toFinite _).image _
  have fold (ws : List ℕ) (acc : PMF ℤ) (h : acc.support.Finite) : (ws.foldl (fun acc (k : ℕ) => do
      let v ← acc; let x ← Sampler.draw 13.2 155 16; pure (v + k * x)) acc).support.Finite := by
    induction ws generalizing acc with
    | nil => exact h
    | cons k ws ih =>
      refine ih _ ((Set.Finite.image2 (fun v x : ℤ => v + k * x) h draw).subset fun z hz => ?_)
      obtain ⟨v, hv, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz; obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
      exact ⟨v, hv, x, hx, ((PMF.mem_support_pure_iff ..).1 hz).symm⟩
  have w : wideWidth ≠ 0 := by
    refine (mul_pos (by norm_num) (Real.sqrt_pos.2 ?_)).ne'
    simp [Sampler.weights, List.range', Sampler.w]; positivity
  have : (gauss wideWidth).support.Finite := e ▸ fold _ _ (by rw [show (pure 0 : PMF ℤ) = PMF.pure 0 from rfl, PMF.support_pure]; exact Set.finite_singleton _)
  exact Set.infinite_univ (this.subset fun z _ => Gauss.mem_support_gauss w _ _)
end MoulinUnaided.Sampled
