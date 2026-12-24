import Pingo.Game.Honest.Witness.Steer
import Pingo.Game.Honest.Witness.Drawn
import Pingo.Game.Honest.Random

/-! # Pingo, an honest run: one path of the design with exact draws

The design lies on any row, its one string turns nothing, and its dealer is free. For a deal whose parts pass the key check with the
constant `κ`, some run takes one block through all nine steps. Its matrix has one entry, and its nonces are one fixed vector. -/
noncomputable section
namespace Pingo.Honest.Keyed
open Classical Finset Function MeasureTheory Common Common.Threshold Toy
open Pingo.Coin (Row rows)
open Pingo.Witness (still flat still_fit)
open JointTest (parts offsetVec seedOf)

/-- The matrix whose only entry is the constant `2²²`, in the first row and the third column. -/
def gate : Mat := fun i j k => if i = 0 ∧ j = 2 ∧ k = 0 then 2 ^ 22 else 0
/-- The nonce of each signer: the constant 1,000 in the fourth polynomial. -/
def nonce : Nonce := Pi.single 768 1000
theorem gate_app (z : Vec 5 Fq) (i) : gate.app z i = if i.divNat = 0 then 2 ^ 22 * z (finProdFinEquiv (2, i.modNat)) else 0 := by
  rw [Mat.app, sum_eq_single 2 (fun j _ hj => by simp [ringMul, gate, hj]) (by simp), ringMul,
    sum_eq_single i.modNat (fun e _ he => by simp [gate, sub_eq_zero, he.symm]) (by simp)]
  simp [gate]
theorem gate_zero {z : Vec 5 ℤ} (h : ∀ i : Fin (5 * 256), i.divNat = 2 → z i = 0) : gate.app (modq z) = 0 := funext fun i => by
  rw [gate_app, modq, h _ (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (2, i.modNat)))]; simp
theorem nonce_off (i : Fin (5 * 256)) (h : i.divNat = 2) : (parts nonce).1 i = 0 :=
  Pi.single_eq_of_ne (fun e => by have := congrArg Fin.val e; have := congrArg Fin.val h; simp at *; omega) _
theorem offset_off (o) (i : Fin (5 * 256)) (h : i.divNat = 2) : offsetVec o i = 0 := by simp [offsetVec, h]
theorem image_nonce : image gate (parts nonce) = 0 := by
  have : (parts nonce).2 = 0 := funext fun i => Pi.single_eq_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega) _
  rw [Common.image, gate_zero nonce_off, this, modq_zero, add_zero]

variable {Γ : Family}
/-- One block of one attempt. -/
def one (S : Place Γ ↪o Party Γ) (j : Place Γ) (msg : Bytes × Bytes) (off : Γ.X → Finset (Party Γ) → Vec 5 Fq) : Job Γ :=
  ⟨⟨S, 1, 1⟩, j, 0, msg, off⟩
theorem run_one (S : Place Γ ↪o Party Γ) (j msg o o' C) : (one S j msg o).run C = (one S j msg o').run C := by
  have b (p x) (o) : (one S j msg o).blocks p x (one S j msg o).numbers = (fun t => [(0, t)]) <$> (one S j msg 0).block p x 0 := by
    show (one S j msg o).blocks p x [0] = _
    rw [Job.blocks, ← bind_pure_comp]
    exact congrArg _ (funext fun t => ite_self _)
  have c (p) : (one S j msg o).coordinate p = (one S j msg o').coordinate p := by
    simp only [Job.coordinate, b]; rfl
  unfold Job.run Job.network
  simp only [c]
/-- The chain of each coin has five ones. -/
def fair : Fair Γ := fun _ _ _ => (default, fun i => decide (i.val < 5))
theorem ones_first {n K : ℕ} (h : K ≤ n) : Coin.ones (fun i : Fin n => decide (i.val < K)) = K := by
  induction n generalizing K with
  | zero => exact (Nat.le_zero.1 h).symm
  | succ n ih =>
    cases K with
    | zero => simp [Coin.ones]
    | succ K =>
      rw [Coin.ones, if_pos (by simp), show Fin.tail (fun i : Fin (n + 1) => decide (i.val < K + 1)) = fun i => decide (i.val < K) from
        funext fun i => by simp [Fin.tail], ih (by omega)]
theorem coin_window (hr : Γ.row ∈ rows) (pid b k) {v : ℤ} (h : -68 ≤ v ∧ v ≤ 17) :
    Γ.row.InWindow ((Γ.row.coin (fair (Γ := Γ) pid b k) + v : ℤ) : Coin.Score) := by
  have f : ∀ r ∈ rows, 5 < r.nE ∧ r.v0 ≤ 1212 ∧ 1552 < r.v1 := by decide +kernel
  obtain ⟨f₁, f₂, f₃⟩ := f _ hr
  have d := (Coin.high.digit (default : Coin.DigitBits × Coin.DigitBits).2).2
  have d' := (Coin.low.digit (default : Coin.DigitBits × Coin.DigitBits).1).2
  have e : Γ.row.coin (fair (Γ := Γ) pid b k) = 1280 + Coin.digits Coin.low Coin.high default := by
    simp only [Coin.Row.coin, Coin.coin, fair, ones_first f₁.le, if_pos f₁]
  have := ZMod.val_intCast (n := 2 ^ 13) (Γ.row.coin (fair (Γ := Γ) pid b k) + v)
  rw [Coin.Row.InWindow]
  rw [e, Coin.digits] at this ⊢
  omega
/-- The pick at the table: the first candidate, with the one challenge. -/
def pick : Fin 64 × Pick := (0, ⟨seedOf Toy.answer, challenge⟩)
theorem chooses (ρ k mu) : chooseOf (hashOf (Γ := Γ) table) ρ k mu 0 = some pick := by
  rw [show hashOf (Γ := Γ) table = fun _ => Toy.answer from rfl, chooseOf]
  simp only [ball]
  rw [JointTest.Rules.pick, if_pos (show ((0 : Pad 10) 0).val % 16 = 0 from rfl), List.finRange_succ,
    List.filter_cons_of_pos (by simpa using fit), List.head?_cons, Option.map_some, pick]

/-! ## The secrets -/
variable {ρ : Row} {h : ρ.T < prime} {X : Type} {deal : PMF (Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part))}
variable (h deal) in
/-- The design with the string that turns nothing. -/
abbrev plain : Family := design ρ h still X deal
def Kept (a : Secret (plain h deal)) : Prop := a.leaf = axis ∧ IsProbabilityMeasure (show Held from a.held).2 ∧
  (a.nonce = 0 ∧ (∀ᵐ z ∂(show Held from a.held).2, z.2 = 0) ∨ a.nonce = nonce)
theorem steers : Steers (Γ := plain h deal) gate (Full ρ) Kept where
  fix := let ⟨y, m, p, q⟩ := fix_axis (r := ρ) (tw := still); ⟨(axis, y), m, fun _ => ⟨rfl, p, .inl ⟨rfl, q⟩⟩⟩
  commit x w a hx e := by
    haveI := e.2.1
    obtain ⟨y, m, p⟩ := commit_any (tw := still) (w := w) (A := gate) hx (y := nonce) (fun i => by rw [image_nonce]; exact (by decide : (0 : Fq) ≠ -1)) a.leaf a.held
    exact ⟨(nonce, y), m, e.1, p, .inr rfl⟩
  score x c a e := by
    haveI := e.2.1
    obtain ⟨n, m, p, q⟩ := score_any (r := ρ) (tw := still) (x := x) (c := c) a.held
    exact ⟨n, m, e.1, p, e.2.2.imp_left fun k => ⟨k.1, q _ k.2⟩⟩

theorem proves (hr : ρ ∈ rows) {x : Part} (ok : x.Passes ρ) (κ : x.kappa = flat 0) {a : Secret (plain h deal)} (l : a.leaf = axis)
    {A w y y' ϱ} (m₁ : (a.leaf, y) ∈ (exact ρ still).fix.support) (m₂ : (a.nonce, y') ∈ ((exact ρ still).commit A x w a.leaf y).support)
    (m₃ : (a.score, a.held) ∈ ((exact ρ still).score x challenge y').support) (hϱ : ϱ ∈ ((exact ρ still).radius a.held).support)
    {L j n o} (sent : o = Coin.shown a.score (Coin.mask j (bitsAt tapes L n.pid n.b n.k j))) :
    (-4 ≤ a.score ∧ a.score ≤ 1) ∧ ¬ Failing tapes L j x n (publicOf (Γ := plain h deal) challenge w o) a ϱ := by
  have z : Coin.mask j (bitsAt tapes L n.pid n.b n.k j) = 0 := by
    simp [Coin.mask, Coin.maskBit, Coin.bitSum, bitsAt, cellsAt, tapes, value, without]
  have honest := exactDraws (plain h deal) A x hr rfl still_fit ok w _ id fit _ m₁ _ m₂ _ m₃ ϱ hϱ 0
  rw [l] at m₁ m₂
  obtain ⟨pass, s⟩ := axis_passes hr ok κ m₁ m₂ m₃ hϱ 0 (s := o) (by rw [sent, z]; simp)
  refine ⟨s, fun f => ?_⟩
  rw [Failing, masks_toy, l] at f
  refine f.elim (· pass) (· ?_)
  have e : o = Coin.shown a.score (Squares.Secrets.mask ⟨x.kappa, fun t => axis (.dir t), axis .u, ϱ, a.score, 0⟩) := by
    rw [sent, z]; simp [Squares.Secrets.mask]
  dsimp only at honest
  rw [l, ← e] at honest
  have near : Relation.Near Squares.close (publicOf (Γ := plain h deal) challenge w o).matrix (still.turn w) := (still_fit w).2 fun f => f
  have tab := (Squares.sizes ρ _ _ _ 0 (Relation.allTuned ρ hr) near honest
    (fun t => by simp only [axis]; split_ifs <;> norm_num) (fun _ => .inl (rfl : (0 : ℤ) = 0)) pass).1.each
  refine lengths (Relation.allTuned ρ hr).extra.1 tab (fun t => ?_) (mask_small (Coin.Proof.rowSizes.2 ρ hr).corrupt.2.2.2 j)
  show |x.kappa t| ≤ _
  rw [κ]; unfold flat; split_ifs <;> norm_num

/-- The end of a run on the chosen values. -/
structure Chosen (J : Job (plain h deal)) (e : End (plain h deal)) : Prop where
  (g : e.g = table) (A : e.pub.key.1.2 = gate) (tapes : e.ideal.tapes = tapes) (fair : e.ideal.fair = fair)
  (kept : ∀ i, Vault.All Kept ((e.state i).vault 0))
  (part : ∀ n, ∀ j ∈ (plain h deal).actives n, (e.part J n j).Passes ρ ∧ (e.part J n j).kappa = flat 0)
variable (hr : ρ ∈ rows) {J : Job (plain h deal)} {e : End (plain h deal)} {x b k u a} (c : Chosen J e)
include hr c
theorem Chosen.ready {m} (p : e.Pooled J m) : ∃ x, m = .ready x := by
  rcases m with _ | _ | x
  · exact p.elim
  · obtain ⟨⟨j, hj⟩, p⟩ := p
    obtain ⟨n, t, -, act, p⟩ := p j hj
    rw [c.tapes, piece_one, (c.part n j (mem_actives.2 act)).2] at p
    refine (p (fits (m := 14) (Relation.allTuned ρ hr).extra.1 ?_ (mask_small (Coin.Proof.rowSizes.2 ρ hr).corrupt.2.2.2 j))).elim
    unfold flat; split_ifs <;> norm_num
  · exact ⟨x, rfl⟩
omit hr in
theorem Chosen.opens (p : e.Opens J x b k u a) : u.sum k = 0 ∧ u.pick k = some pick ∧ ∀ i, (a i).leaf = axis ∧ (a i).nonce = nonce := by
  have q i : Kept (a i) := c.kept _ _ _ _ (p.kept i)
  have s : u.sum k = 0 := p.sum.trans (sum_eq_zero fun i _ => by
    have : image e.pub.key.1.2 (parts (a i).nonce) = 0 := by
      rw [c.A]
      rcases (q i).2.2 with n | n
      · rw [n.1]; exact Common.image_zero _
      · rw [n, image_nonce]
    rw [this]; funext i; simp [JointTest.cells])
  have y : u.pick k = some pick := by
    refine (pure_inj (p.choice.symm.trans ((gives_digest _ _ _).bind (gives_choose _ _ _ _ _)).fixed)).trans ?_
    rw [s, show e.hash = hashOf e.g from rfl, c.g, chooses]
  refine ⟨s, y, fun i => ⟨(q i).1, (q i).2.2.resolve_left fun n => ?_⟩⟩
  obtain ⟨_, _, l, m, z⟩ := p.drawn i
  obtain ⟨_, ae⟩ := origin l m (z _ y id)
  obtain ⟨z, z₁, z₂⟩ := (ae.and n.2).exists
  exact absurd ((le_max_left _ _).trans_lt z₁.2.2.1.1) (by rw [z₂]; norm_num)
theorem Chosen.passes (p : e.Opens J x b k u a) (i) {ϱ} (hϱ : ϱ ∈ ((plain h deal).draws.radius (a i).held).support) :
    (-4 ≤ (a i).score ∧ (a i).score ≤ 1) ∧
      ¬ Failing e.ideal.tapes J.L (J.seat b i) (e.part J b (J.seat b i)) (End.name J x b k u pick i) (e.shows J x b k u pick i) (a i) ϱ := by
  obtain ⟨-, y, l⟩ := c.opens p
  obtain ⟨_, _, m₁, m₂, m₃⟩ := p.drawn i
  obtain ⟨ok, κ⟩ := c.part b _ (mem_actives.2 (active_seat J.j b i))
  have sent := p.sent i (by rw [y]; rfl) id
  rw [c.tapes] at sent ⊢
  have m := m₃ pick y id
  rw [End.shows]
  rw [show pick.2.c = challenge from rfl] at m ⊢
  exact proves hr ok κ (l i).1 (w := e.twist J x b k i) m₁ m₂ m hϱ (n := End.name J x b k u pick i) (o := u.o k i) sent
theorem Chosen.answered (one : 0 < J.L.size) {t} (p : e.Ends J x b t) :
    ∃ u k v a, t = .answered u k pick v ∧ k < J.L.size ∧ e.Opens J x b k u a ∧ e.Answers J x b k u pick v a := by
  rcases t with _ | u | ⟨u, k, y, π⟩ | ⟨u, k, y, w⟩
  · exact p.elim
  · obtain ⟨⟨a, p⟩, n⟩ := p 0 one
    obtain ⟨-, y, -⟩ := c.opens p
    refine (n ⟨by rw [y]; rfl, ?_⟩).elim
    have s i := (c.passes hr p i (PMF.support_nonempty _).some_mem).1
    have t : ρ.active ≤ 17 := have z := Coin.Proof.rowSizes.2 ρ hr; z.active.2.1.trans z.corrupt.2.2.2
    have s₁ := card_nsmul_le_sum univ _ _ fun i _ => (s i).1
    have s₂ := sum_le_card_nsmul univ _ _ fun i _ => (s i).2
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, design] at s₁ s₂
    rw [p.window (by rw [y]; rfl) fun _ => id, c.fair]
    exact coin_window hr _ _ _ ⟨by omega, by omega⟩
  · obtain ⟨n, a, p, ⟨i, hi⟩, z⟩ := p
    obtain rfl := Option.some.inj (n.2.1.symm.trans (c.opens p).2.1)
    exact (z i hi).elim False.elim fun ⟨ϱ, hϱ, f⟩ => ((c.passes hr p i hϱ).2 f).elim
  · obtain ⟨n, a, p, q⟩ := p
    obtain rfl := Option.some.inj (n.2.1.symm.trans (c.opens p).2.1)
    exact ⟨u, k, w, a, rfl, n.1, p, q⟩
omit c
/-- For a deal whose parts pass, some run takes the block through all steps, and the responses less the locks sum to the nonces plus `c`
times the shares. -/
theorem path {d} (hd : d ∈ deal.support) (full : ∀ i A, Full ρ (d.2.2 i A))
    (good : ∀ A, #A = ρ.active → ∀ i ∈ A, (d.2.2 i A).Passes ρ ∧ (d.2.2 i A).kappa = flat 0) {C : Finset (Fin ρ.N)} (few : #C < ρ.T)
    (S j) {msg : Bytes × Bytes} (len : msg.1.length < 256) (off) : let J := one (Γ := plain h deal) S j msg off
    ∃ r ∈ (fixed table (J.run C)).support, r.2.log.pub = ⟨((0, gate), image gate d.1), d.2.1⟩ ∧
      (∀ i, ((r.1.2 i).getD (r.2.state i)).part = d.2.2 i) ∧ ∃ x u v, r.1.1 = ⟨.ready x, [(0, .answered u 0 pick v)]⟩ ∧ u.sum 0 = 0 ∧
        J.nonce 0 (fun i => (r.1.2 i).getD (r.2.state i)) 0 = ρ.active • parts nonce ∧
        v.sum = modq (ρ.active • parts nonce).1 + scale challenge (∑ i ∈ J.L.team 0, (d.2.2 i (J.L.team 0)).share) := by
  intro J
  let J' := one (Γ := plain h deal) S j msg fun _ A => ∑ i ∈ A, (d.2.2 i A).share - modq d.1.1
  let p : Public X := ⟨((0, gate), image gate d.1), d.2.1⟩
  obtain ⟨r, m, pub, tp, fr, st⟩ := steers.run table J' C (y := (p, fun i => ⟨p, d.2.2 i, ⟨fun _ => none, fun _ => none⟩,
    fun _ => ⟨fun _ _ => none, 0⟩⟩, ⟨tapes, fair, fun _ _ _ => False, fun _ _ _ => none⟩))
    (can_draw.2 ⟨(0, gate), PMF.mem_support_uniformOfFintype _, can_draw.2 ⟨d, hd, can_draw.2 ⟨tapes, PMF.mem_support_uniformOfFintype _,
      can_draw.2 ⟨fair, PMF.mem_support_uniformOfFintype _, can_pure.2 ⟨rfl, rfl⟩⟩⟩⟩⟩) (fun _ => rfl) full
    fun _ => ⟨rfl, rfl, fun _ _ _ _ => nofun⟩
  have ro := roomy_of hr
  let e := End.of table r d.1
  have part n j : e.part J' n j = d.2.2 (S j) (J'.L.team n) := congrFun (st _).2.1 _
  have ok n j (hj : j ∈ (plain h deal).actives n) := good _ (card_team ro.2.1 J' n) (S j) (mem_map_of_mem _ hj)
  have c : Chosen J' e := ⟨rfl, congrArg (·.key.1.2) pub, tp, fr, fun i => (st i).2.2 0, fun n j hj => part n j ▸ ok n j hj⟩
  have fit : J'.Fit C := ⟨ro, rfl, few, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide, len⟩
  have all : e.Good J' r.1.1 := (run_good fit m).2 d.1 (by rw [pub]) fun n => by
    simp only [show ∀ n j, (End.of table r d.1).part J' n j = _ from part]
    exact ⟨(sum_team J'.L n fun i => (d.2.2 i (J'.L.team n)).share).trans (add_sub_cancel ..).symm,
      fun j hj => exactDraws _ _ _ hr rfl still_fit (ok n j hj).1⟩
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
  obtain ⟨s, -, l⟩ := c.opens o
  have y : ∑ i, parts (a i).nonce = ρ.active • parts nonce := by
    simp only [l, sum_const, card_univ, Fintype.card_fin]; rfl
  refine ⟨r, run_one S j msg _ off C ▸ m, pub, fun i => (st i).2.1, x, u, v, by rw [← made, ← tried], s, o.nonce.symm.trans y, ?_⟩
  rw [q.sum, y]
  exact congrArg _ (congrArg _ (add_sub_cancel ..))
end Pingo.Honest.Keyed
