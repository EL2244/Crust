import Pingo.Witness.Signs.Axis
import Pingo.Witness.Signs.Nonce
import Pingo.Witness.Signs.Dealt

/-! # Pingo: one path of the design with the integer programs

The proofs follow `Signs/Turned`. The key is the negative of a unit, so one piece of one step of the grid deals it, and the rests move the nonces by less
than the rounding can take back. The direction is that of `Signs/Axis`. -/
noncomputable section
namespace Pingo.Honest.Keyed.Coded
open Classical Finset Function Common Common.Threshold Toy Aimed Pingo.Witness
open Pingo.Coin (Row rows)
open JointTest (parts offsetVec seedOf)

/-- The chain of each coin has seven ones. -/
def seven {Γ : Family} : Fair Γ := fun _ _ _ => (default, fun i => decide (i.val < 7))
theorem seven_window {Γ : Family} (hr : Γ.row ∈ rows) (pid b k) {v : ℤ} (h : |v| ≤ Γ.row.active * ((1943 * Γ.row.Bt / 16384000 + 7 : ℕ) : ℤ)) :
    Γ.row.InWindow ((Γ.row.coin (seven (Γ := Γ) pid b k) + v : ℤ) : Coin.Score) := by
  have f : ∀ r ∈ rows, let m := r.active * (1943 * r.Bt / 16384000 + 7); 7 < r.nE ∧ r.v0 + m ≤ 1792 ∧ 2047 + m < r.v1 ∧ m ≤ 1792 := by decide +kernel
  obtain ⟨f₁, f₂, f₃, f₄⟩ := f _ hr
  have d := (Coin.high.digit (default : Coin.DigitBits × Coin.DigitBits).2).2
  have d' := (Coin.low.digit (default : Coin.DigitBits × Coin.DigitBits).1).2
  have e : Γ.row.coin (seven (Γ := Γ) pid b k) = 1792 + Coin.digits Coin.low Coin.high default := by
    simp only [Coin.Row.coin, Coin.coin, seven, ones_first f₁.le, if_pos f₁]
  have := ZMod.val_intCast (n := 2 ^ 13) (Γ.row.coin (seven (Γ := Γ) pid b k) + v)
  rw [← Nat.cast_mul, abs_le] at h
  rw [Coin.Row.InWindow]
  rw [e, Coin.digits] at this ⊢
  omega

theorem rho_ne {r P} {z : Squares.Secrets} (h : z.Honest r P) : z.rho ≠ 0 := fun e => by
  have k := h.radius.1
  have := (by decide +kernel : ∀ l < 16, 0 < Squares.least l) _ (z.shell_mem P).1
  rw [Squares.Secrets.radius, e] at k
  omega

variable [Nonempty Scores.KeptWords] {ρ : Row} {w : Scores.printed.W} {hat : Fin 257 → ℤ} {h : ρ.T < prime} {D : ℤ} {X : Type}
  {deal : PMF (Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part))}
/-- The string is not void and has no shift, and the direction lies on an axis that it turns away from the challenge. -/
def Good (w : Scores.printed.W) (hat : Fin 257 → ℤ) : Prop :=
  ¬ Scores.printed.void w ∧ Scores.printed.shift w = 0 ∧ ∃ t, Apart (Scores.printed.turn w) t ∧ ∀ s, s ≠ t → hat s = 0
theorem good_met : ∃ w, ∃ hat ∈ Scores.hatLaw.support, Good w hat := by
  obtain ⟨w, live⟩ := printed_live
  obtain ⟨j, a⟩ := apart (Scores.printed.turn w)
  obtain ⟨hat, m, z⟩ := axis_hat j
  exact ⟨(0, w.2), hat, m, live, rfl, _, a, z⟩
theorem honest (hr : ρ ∈ rows) {x : Part} (ok : x.Passes ρ) (A) : Honest.Draws (Γ := coded ρ h D X deal) A x :=
  Programs.Proof.programs_honest D _ hr Scores.printedHolds.2.1 (fun _ => id) A x ok
def Kept (hat : Fin 257 → ℤ) (a : Secret (coded ρ h D X deal)) : Prop :=
  a.leaf .u = 2 ^ 32 - 1 ∧ a.held.1 = hat ∧ (a.nonce = 0 ∧ a.held.2.1 = 0 ∨ a.nonce = nonce')
theorem steers (hr : ρ ∈ rows) (ramp : ρ.key = .ramp) (D0 : 0 < D) (m : hat ∈ Scores.hatLaw.support) :
    Steers (Γ := coded ρ h D X deal) gate' (Small D) (Kept hat) where
  fix := ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨hat, m, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.support_nonempty _).some_mem,
    (PMF.mem_support_bind_iff ..).2 ⟨2 ^ 32 - 1, (PMF.mem_support_map_iff ..).2 ⟨Fin.last _, PMF.mem_support_uniformOfFintype _, by simp⟩,
      (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩, fun _ => ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩⟩
  commit x w a hx e := by
    obtain ⟨rad, g, k⟩ := commit_small hr ramp D0 hx (A := gate') (y := nonce') nonce_small'
      (fun i => by rw [image_nonce']; exact (by decide : (0 : Fq) ≠ -1))
      w a.leaf a.held (e.2.1 ▸ m)
    exact ⟨_, k, e.1, e.2.1, .inr rfl⟩
  score x c a e := by
    obtain ⟨n, k⟩ := ((coded ρ h D X deal).draws.score x c a.held).support_nonempty
    obtain ⟨_, -, q⟩ := (PMF.mem_support_map_iff ..).1 k
    exact ⟨n, k, by subst q; exact e⟩
theorem proves (hr : ρ ∈ rows) (gd : Good w hat) {x : Part} (ok : x.Passes ρ) (κ : Level x) {a : Secret (coded ρ h D X deal)} (l : Kept hat a)
    {A y y' ϱ} (m₁ : (a.leaf, y) ∈ (coded ρ h D X deal).draws.fix.support)
    (m₂ : (a.nonce, y') ∈ ((coded ρ h D X deal).draws.commit A x w a.leaf y).support)
    (m₃ : (a.score, a.held) ∈ ((coded ρ h D X deal).draws.score x challenge y').support)
    (hϱ : ϱ ∈ ((coded ρ h D X deal).draws.radius a.held).support)
    {L j n o} (sent : o = Coin.shown a.score (Coin.mask j (bitsAt tapes L n.pid n.b n.k j))) :
    16384000 * |a.score| ≤ 1943 * ρ.Bt + 7 * 16384000 ∧ ¬ Failing tapes L j x n (publicOf (Γ := coded ρ h D X deal) challenge w o) a ϱ := by
  have z : Coin.mask j (bitsAt tapes L n.pid n.b n.k j) = 0 := by
    simp [Coin.mask, Coin.maskBit, Coin.bitSum, bitsAt, cellsAt, tapes, value, without]
  obtain ⟨leaf, salt, held, nonce, score⟩ := a
  obtain ⟨l₁, l₂, -⟩ := l
  obtain ⟨live, shift, t, ap, axis⟩ := gd
  dsimp only at *
  obtain ⟨h₀, hh, ha⟩ := (PMF.mem_support_bind_iff ..).1 m₁
  obtain ⟨dir, hd, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨u, hu, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 ha)
  obtain ⟨rad, hrad, hy⟩ := (PMF.mem_support_bind_iff ..).1 m₂
  obtain ⟨y', -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hy)
  obtain ⟨n', hn', e⟩ := (PMF.mem_support_map_iff ..).1 m₃
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hϱ
  obtain ⟨coins, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hd
  have hu' : 0 ≤ u ∧ u < 2 ^ 32 := Game.mem_bits.1 hu
  obtain ⟨w₀, rfl, sorted, ring⟩ := Game.mem_hatLaw hh
  obtain ⟨⟨_, coin⟩, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hrad
  obtain ⟨word, hw, hz⟩ := (PMF.mem_support_bind_iff ..).1 (Game.mem_given hz)
  obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨rfl, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hz)
  obtain ⟨⟨u₁, u₂, u₃⟩, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hn'
  obtain ⟨_, h₁, hz⟩ := (PMF.mem_support_bind_iff ..).1 (Game.mem_given hz)
  obtain ⟨_, h₂, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨_, -, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨rfl, hz'⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hz)
  obtain ⟨rfl, -⟩ := Prod.mk.inj hz'
  let P := publicOf (Γ := coded ρ h D X deal) challenge w o
  let W : Squares.Words := ⟨w₀.s, w₀.x, w₀.y, u, word, u₁, u₂, u₃, x.kappa, 0⟩
  let d := W.draws ρ P (Scores.vectors w.2) (Scores.reach 257)
  have kept : W.Kept := ⟨sorted, ring, hu', Game.mem_bits.1 hw, Game.mem_bits.1 h₁, Game.mem_bits.1 h₂⟩
  have room : ∑ k, W.kc P k ^ 2 ≤ ρ.Bt ^ 2 := (Squares.room ρ x ok).2.1 _ fit
  have core : d.Core ρ P (Scores.printed.turn w) _ _ := Squares.Draws.core (Squares.accurate ρ P _ _ W Relation.quantiles.1 live kept room)
    ⟨room, hu', (Scores.printedHolds.2.1 w).1, kept.dither, (sent.trans (by rw [z]; rfl)).trans (congrArg _ (by simp [d, W, Squares.Words.draws]))⟩
  have near : Relation.Near Squares.close P.matrix (Scores.printed.turn w) := (Scores.printedHolds.2.1 w).2 live
  have one s (hs : s ≠ t) : d.hat s = 0 := (congrFun l₂ s).trans (axis s hs)
  have pass := axis_passes hr near core one coins
  refine ⟨axis_score hr core one ap rfl rfl κ (by
    show Scores.shell (Scores.rank u (Scores.printed.shift w)) = 0
    rw [shift, show u = 2 ^ 32 - 1 from l₁]; decide +kernel), fun f => ?_⟩
  rw [Failing, masks_toy] at f
  refine f.elim (· pass) (· ?_)
  have tab := (Squares.sizes ρ _ _ _ 0 (Relation.allTuned ρ hr) near (core.honest Scores.Proof.ends' _) (core.rounded_le coins)
    (fun _ => .inl (rfl : (0 : ℤ) = 0)) pass).1.each
  exact lengths (Relation.allTuned ρ hr).extra.1 tab (kappa_small hr ok) (mask_small (Coin.Proof.rowSizes.2 ρ hr).corrupt.2.2.2 j)

/-- The end of a run on the chosen values. -/
structure Chosen (w : Scores.printed.W) (hat : Fin 257 → ℤ) (J : Job (coded ρ h D X deal)) (e : End (coded ρ h D X deal)) : Prop where
  good : Good w hat
  (g : e.g = tableAt (Γ := coded ρ h D X deal) w) (A : e.pub.key.1.2 = gate') (tapes : e.ideal.tapes = tapes) (fair : e.ideal.fair = seven)
  (kept : ∀ i, Vault.All (Kept hat) ((e.state i).vault 0))
  (part : ∀ n, ∀ j ∈ (coded ρ h D X deal).actives n, (e.part J n j).Passes ρ ∧ Level (e.part J n j))
variable (hr : ρ ∈ rows) {J : Job (coded ρ h D X deal)} {e : End (coded ρ h D X deal)} {x b k u a} (c : Chosen w hat J e)
include hr c
theorem Chosen.ready {m} (p : e.Pooled J m) : ∃ x, m = .ready x := by
  rcases m with _ | _ | x
  · exact p.elim
  · obtain ⟨⟨j, hj⟩, p⟩ := p
    obtain ⟨n, t, -, act, p⟩ := p j hj
    rw [c.tapes, piece_one] at p
    exact (p (Toy.fits (m := 14) (Relation.allTuned ρ hr).extra.1 (kappa_small hr (c.part n j (mem_actives.2 act)).1 t)
      (mask_small (Coin.Proof.rowSizes.2 ρ hr).corrupt.2.2.2 j))).elim
  · exact ⟨x, rfl⟩
omit hr in
theorem Chosen.twist (i) : e.twist J x b k i = w := by rw [End.twist, c.g]; rfl
theorem Chosen.opens (p : e.Opens J x b k u a) : u.sum k = 0 ∧ u.pick k = some pick ∧ ∀ i, Kept hat (a i) ∧ (a i).nonce = nonce' := by
  have q i : Kept hat (a i) := c.kept _ _ _ _ (p.kept i)
  have s : u.sum k = 0 := p.sum.trans (sum_eq_zero fun i _ => by
    have : image e.pub.key.1.2 (parts (a i).nonce) = 0 := by
      rw [c.A]
      rcases (q i).2.2 with n | n
      · rw [n.1]; exact Common.image_zero _
      · rw [n, image_nonce']
    rw [this]; funext i; simp [JointTest.cells])
  have y : u.pick k = some pick := by
    refine (pure_inj (p.choice.symm.trans ((gives_digest _ _ _).bind (gives_choose _ _ _ _ _)).fixed)).trans ?_
    rw [s, show e.hash = hashOf e.g from rfl, c.g]
    exact chooses (Γ := coded ρ h D X deal) ..
  refine ⟨s, y, fun i => ⟨q i, (q i).2.2.resolve_left fun n => ?_⟩⟩
  obtain ⟨_, _, l, m, z⟩ := p.drawn i
  have live : ¬ (coded ρ h D X deal).tw.void (e.twist J x b k i) := c.twist i ▸ c.good.1
  have z := z pick y live
  rw [show pick.2.c = challenge from rfl] at z
  exact rho_ne (honest (h := h) (deal := deal) hr (c.part b _ (mem_actives.2 (active_seat J.j b i))).1 _ _ _ live fit (_, _) l (_, _) m (_, _) z
    (a i).held.2.1 ((PMF.mem_support_pure_iff ..).2 rfl) 0) n.2
theorem Chosen.passes (p : e.Opens J x b k u a) (i) {ϱ} (hϱ : ϱ ∈ ((coded ρ h D X deal).draws.radius (a i).held).support) :
    16384000 * |(a i).score| ≤ 1943 * ρ.Bt + 7 * 16384000 ∧
      ¬ Failing e.ideal.tapes J.L (J.seat b i) (e.part J b (J.seat b i)) (End.name J x b k u pick i) (e.shows J x b k u pick i) (a i) ϱ := by
  obtain ⟨-, y, l⟩ := c.opens hr p
  obtain ⟨_, _, m₁, m₂, m₃⟩ := p.drawn i
  obtain ⟨ok, κ⟩ := c.part b _ (mem_actives.2 (active_seat J.j b i))
  have sent := p.sent i (by rw [y]; rfl) (c.twist i ▸ c.good.1)
  rw [c.tapes] at sent ⊢
  have m := m₃ pick y (c.twist i ▸ c.good.1)
  rw [End.shows, c.twist]
  rw [c.twist] at m₂
  rw [show pick.2.c = challenge from rfl] at m ⊢
  exact proves hr c.good ok κ (l i).1 m₁ m₂ m hϱ (n := End.name J x b k u pick i) (o := u.o k i) sent
theorem Chosen.answered (one : 0 < J.L.size) {t} (p : e.Ends J x b t) :
    ∃ u k v a, t = .answered u k pick v ∧ k < J.L.size ∧ e.Opens J x b k u a ∧ e.Answers J x b k u pick v a := by
  rcases t with _ | u | ⟨u, k, y, π⟩ | ⟨u, k, y, w⟩
  · exact p.elim
  · obtain ⟨⟨a, p⟩, n⟩ := p 0 one
    obtain ⟨-, y, -⟩ := c.opens hr p
    refine (n ⟨by rw [y]; rfl, ?_⟩).elim
    have s i := (c.passes hr p i (PMF.support_nonempty _).some_mem).1
    have s₁ := (abs_sum_le_sum_abs (fun i => (a i).score) _).trans (sum_le_card_nsmul univ _ ((1943 * ρ.Bt / 16384000 + 7 : ℕ) : ℤ) fun i _ => by have := s i; omega)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at s₁
    rw [p.window (by rw [y]; rfl) fun i => c.twist i ▸ c.good.1, c.fair]
    exact seven_window (Γ := coded ρ h D X deal) hr _ _ _ s₁
  · obtain ⟨n, a, p, ⟨i, hi⟩, z⟩ := p
    obtain rfl := Option.some.inj (n.2.1.symm.trans (c.opens hr p).2.1)
    exact (z i hi).elim (fun v => (c.good.1 (c.twist i ▸ v)).elim) fun ⟨ϱ, hϱ, f⟩ => ((c.passes hr p i hϱ).2 f).elim
  · obtain ⟨n, a, p, q⟩ := p
    obtain rfl := Option.some.inj (n.2.1.symm.trans (c.opens hr p).2.1)
    exact ⟨u, k, w, a, rfl, n.1, p, q⟩
omit c
/-- For a deal whose parts pass, some run takes the block through all steps, and the responses less the locks sum to the nonces plus `c`
times the shares. -/
theorem path (ramp : ρ.key = .ramp) (D0 : 0 < D) {d} (hd : d ∈ deal.support) (full : ∀ i A, Small D (d.2.2 i A))
    (good : ∀ A, #A = ρ.active → ∀ i ∈ A, (d.2.2 i A).Passes ρ ∧ Level (d.2.2 i A)) {C : Finset (Fin ρ.N)} (few : #C < ρ.T)
    (S j) {msg : Bytes × Bytes} (len : msg.1.length < 256) (off) : let J := one (Γ := coded ρ h D X deal) S j msg off
    ∃ w, ∃ r ∈ (fixed (tableAt w) (J.run C)).support, r.2.log.pub = ⟨((0, gate'), image gate' d.1), d.2.1⟩ ∧
      (∀ i, ((r.1.2 i).getD (r.2.state i)).part = d.2.2 i) ∧ ∃ x u v, r.1.1 = ⟨.ready x, [(0, .answered u 0 pick v)]⟩ ∧ u.sum 0 = 0 ∧
        J.nonce 0 (fun i => (r.1.2 i).getD (r.2.state i)) 0 = ρ.active • parts nonce' ∧
        v.sum = modq (ρ.active • parts nonce').1 + scale challenge (∑ i ∈ J.L.team 0, (d.2.2 i (J.L.team 0)).share) := by
  intro J
  let J' := one (Γ := coded ρ h D X deal) S j msg fun _ A => ∑ i ∈ A, (d.2.2 i A).share - modq d.1.1
  let p : Public X := ⟨((0, gate'), image gate' d.1), d.2.1⟩
  obtain ⟨w, hat, mem, gd⟩ := good_met
  obtain ⟨r, m, pub, tp, fr, st⟩ := (steers hr ramp D0 mem).run (tableAt (Γ := coded ρ h D X deal) w) J' C (y := (p, fun i => ⟨p, d.2.2 i, ⟨fun _ => none, fun _ => none⟩,
    fun _ => ⟨fun _ _ => none, 0⟩⟩, ⟨tapes, seven, fun _ _ _ => False, fun _ _ _ => none⟩))
    (can_draw.2 ⟨(0, gate'), PMF.mem_support_uniformOfFintype _, can_draw.2 ⟨d, hd, can_draw.2 ⟨tapes, PMF.mem_support_uniformOfFintype _,
      can_draw.2 ⟨seven, PMF.mem_support_uniformOfFintype _, can_pure.2 ⟨rfl, rfl⟩⟩⟩⟩⟩) (fun _ => rfl) full
    fun _ => ⟨rfl, rfl, fun _ _ _ _ => nofun⟩
  have ro := roomy_of hr
  let e := End.of (tableAt (Γ := coded ρ h D X deal) w) r d.1
  have part n j : e.part J' n j = d.2.2 (S j) (J'.L.team n) := congrFun (st _).2.1 _
  have ok n j (hj : j ∈ (coded ρ h D X deal).actives n) := good _ (card_team ro.2.1 J' n) (S j) (mem_map_of_mem _ hj)
  have c : Chosen w hat J' e := ⟨gd, rfl, congrArg (·.key.1.2) pub, tp, fr, fun i => (st i).2.2 0, fun n j hj => part n j ▸ ok n j hj⟩
  have fit : J'.Fit C := ⟨ro, rfl, few, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide, len⟩
  have all : e.Good J' r.1.1 := (run_good fit m).2 d.1 (by rw [pub]) fun n => by
    simp only [show ∀ n j, (End.of (tableAt (Γ := coded ρ h D X deal) w) r d.1).part J' n j = _ from part]
    exact ⟨(sum_team J'.L n fun i => (d.2.2 i (J'.L.team n)).share).trans (add_sub_cancel ..).symm,
      fun j hj => honest hr (ok n j hj).1 _⟩
  obtain ⟨x, made⟩ := c.ready hr all.1
  obtain ⟨ends, pre, last⟩ := all.2.2 x made
  obtain ⟨t, tried⟩ : ∃ t, r.1.1.tried = [(0, t)] := by
    rw [show J'.numbers = [0] from rfl] at pre last
    rcases q : r.1.1.tried with _ | ⟨⟨b, t⟩, _ | _⟩ <;> rw [q] at pre last
    · simp at last
    · exact ⟨t, by simp at pre; rw [pre]⟩
    · simp at pre
  obtain ⟨u, k, v, a, rfl, hk, o, q⟩ := c.answered hr (show (0 : Serial) < 1 by decide) (ends _ (tried ▸ List.mem_singleton_self _))
  obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.1 hk)
  obtain ⟨s, -, l⟩ := c.opens hr o
  have y : ∑ i, parts (a i).nonce = ρ.active • parts nonce' := by
    simp only [l, sum_const, card_univ, Fintype.card_fin]
  refine ⟨w, r, run_one S j msg _ off C ▸ m, pub, fun i => (st i).2.1, x, u, v, by rw [← made, ← tried], s, o.nonce.symm.trans y, ?_⟩
  rw [q.sum, y]
  exact congrArg _ (congrArg _ (add_sub_cancel ..))
/-- The printed network reaches the goal `Job.needs`. -/
theorem needs_of (ramp : ρ.key = .ramp) (D0 : 0 < D) {off : X → Finset (Fin ρ.N) → Vec 5 Fq} {d} (hd : d ∈ deal.support) (k : d.1 = (-unit, 0))
    (full : ∀ i A, Small D (d.2.2 i A)) (good : ∀ A, #A = ρ.active → ∀ i ∈ A, (d.2.2 i A).Passes ρ ∧ Level (d.2.2 i A))
    (hm : ∀ A, off d.2.1 A = (1024 : Fq)⁻¹ • modq ((1023 : ℤ) • unit)) {C : Finset (Fin ρ.N)} (few : #C < ρ.T)
    (S j) {msg : Bytes × Bytes} (len : msg.1.length < 256) : let J := one (Γ := coded ρ h D X deal) S j msg off
    J.Deals → 0 < (static _).adv (rom _) C J.needs J.network := by
  intro J deals
  have size := Coin.Proof.rowSizes.2 ρ hr
  have T : ρ.active ≤ 17 := size.active.2.1.trans size.corrupt.2.2.2
  obtain ⟨w, r, m₁, pub, -, x, u, v, rep, s, y, sum⟩ := path hr ramp D0 hd full good few S j len off
  replace pub : r.2.log.pub = (⟨key', d.2.1⟩ : Public X) := (show ((0, gate'), image gate' d.1) = key' by rw [k]; rfl) ▸ pub
  have eq {v : Answered _} {a : Vec 5 Fq} (e : v.sum = modq (ρ.active • parts nonce').1 + scale challenge (a + off d.2.1 (J.L.team 0))) :
      J.signature ⟨key', d.2.1⟩ 0 (.answered u 0 pick v) = combine key'.pk 0 pick.2 (modq (offsetVec
        ((coded ρ h D X deal).rules.offset key' 0)) + (modq (ρ.active • parts nonce').1 + scale challenge a)) := by
    have w : (coded ρ h D X deal).rules.high key' 0 pick.1 = 0 := high_key' T ρ.dev2
    rw [Job.signature, s, w, Job.response, e, scale_add, show pick.2.c = challenge from rfl, ← add_assoc (modq _) (scale _ a), ← add_assoc]
    exact congrArg _ (add_sub_cancel_right ..)
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (eq (sum.trans (congrArg _ (congrArg _
    (((sum_team J.L 0 fun i => (d.2.2 i (J.L.team 0)).share).symm.trans (deals d hd 0).1).trans (by rw [k]; rfl))))) ▸ signs' T _ :
      (J.signature ⟨key', d.2.1⟩ 0 (.answered u 0 pick v)).isSome)
  obtain ⟨out, ok⟩ := Aimed.first_valid (J := J) (g := tableAt w) len pub rep (by rw [s]; exact chooses (Γ := coded ρ h D X deal) ..) hσ
  refine Aimed.positive (tableAt_mem w) m₁ (ok.seq.2 (can_pure.2 ⟨(eq_true ⟨trivial, pub ▸ key_ne', 0, u, 0, pick, v, ?_, ?_, ?_, ?_⟩).symm, rfl⟩))
  · rw [rep]; exact List.mem_singleton_self _
  · rw [pub, out]; exact hσ
  · exact y.trans_ne (nonce_ne' (by have := size.active; omega))
  · rw [pub]
    exact (eq (a := -((1024 : Fq)⁻¹ • modq ((1023 : ℤ) • unit))) ((congrArg (modq ·.1) y).trans
      (by rw [hm (J.L.team 0), neg_add_cancel, scale_zero, add_zero]))).trans (silent' _)
omit hr

/-- **The dealers and the programs of the claims**, on the ten rows on a ramp, with ideal coins. -/
def CodedNeeds : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime), ρ ∈ rows → ρ.key = .ramp → ∀ x ∈ Opened.dealers ρ,
  ∀ C : Finset (Fin ρ.N), #C ≤ ρ.f →
  let D : ℤ := 1024 * Ramp.scale ρ; let deal := given ((rampOf ρ).deal ρ x.1) x.2; let Γ := coded ρ h D Pair (deal.map Prod.swap)
  (∃ U, Γ.Programmed D (fun w => Scores.vectors w.2) C (Handed.coded (Γ := Γ) ((rampOf ρ).handed (h := h) x.1 U C)) deal) ∧
  ∀ S j (msg : Bytes × Bytes), msg.1.length < 256 → let J := one (Γ := Γ) S j msg fun φ _ => (1024 : Fq)⁻¹ • modq φ.1
    J.Fit C ∧ J.Deals ∧ 0 < (static Γ).adv (rom Γ) C J.needs J.network
omit [Nonempty Scores.KeptWords] in
theorem codedNeeds : CodedNeeds := fun ρ h row ramp x hx C few => by
  intro D deal Γ
  obtain ⟨U, -, -, -, -, hC, hU, -, keep, -⟩ := ramp_met row ramp few
  obtain ⟨d, mem, pass, strict, k, φ, small, good⟩ := small_deal row ramp x hx
  have L0 := Ramp.Proof.scale_pos row
  have D0 : 0 < D := by positivity
  have lt : #C < ρ.T := by have := (Coin.Proof.rowSizes.2 ρ row).corrupt; omega
  refine ⟨⟨U, Ramp.Proof.proper_of (h := h) row keep hC hU Scores.printedHolds.2.1 strict ⟨d, mem, pass⟩, rfl, ⟨D0, fun d hd T i hi j t =>
    Game.Programs.on_scale D0 (Game.Programs.ramp_scale (Game.mem_given hd) T.2 hi j t)⟩, Scores.printedTurns, fun _ => id⟩, fun S j msg len => ?_⟩
  intro J
  have deals : J.Deals := (Programs.Proof.signs ρ Pair h D _ _ row strict ⟨d, mem, pass⟩ J (Ramp.Proof.shares row)).1
  exact ⟨⟨roomy_of row, rfl, lt, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide, len⟩, deals,
    needs_of row ramp D0 (d := d.swap) ((PMF.mem_support_map_iff ..).2 ⟨d, Keyed.mem_given mem pass, rfl⟩) k small good
      (fun _ => by rw [show d.swap.2.1 = _ from φ]) lt S j len deals⟩
end Pingo.Honest.Keyed.Coded
