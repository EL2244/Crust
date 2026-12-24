import Pingo.Witness.Signs.Aimed

/-! # Pingo: the path of `Game/Honest/Witness/Path` under each rotation that is not void

The proofs follow that file. All strings under twist take one value `w`, each part has a constant `κ` of its own, and the direction is that of `Signs/Aimed`. -/
noncomputable section
namespace Pingo.Honest.Keyed.Aimed
open Classical Finset Function MeasureTheory Common Common.Threshold Toy
open Pingo.Coin (Row rows)
open JointTest (parts offsetVec seedOf)
variable {ρ : Row} {tw : Twists} {w : tw.W} {aim₀ : Glaze.Vec 257} {h : ρ.T < prime} {X : Type} {deal : PMF (Pair × X × (Fin ρ.N → Finset (Fin ρ.N) → Part))}
variable (tw h deal) in
/-- The design with the strings `tw`. -/
abbrev turned : Family := design ρ h tw X deal
/-- The table with the string `w` under the label twist. -/
def tableAt {Γ : Family} (w : Γ.tw.W) : Table Γ
  | .other (.twist ..) => w
  | z => table z
theorem tableAt_mem {Γ : Family} (w : Γ.tw.W) (z : Ora Γ) : tableAt w z ∈ (Folding.answers (unif Dig) (unif F) Other.law z).support := by
  rcases z with _ | _ | _ | _ | z
  iterate 4 exact table_mem _
  cases z <;> first | exact table_mem _ | exact PMF.mem_support_uniformOfFintype (α := Γ.tw.W) _
theorem positive {Γ : Family} {g : Table Γ} (hg : ∀ z, g z ∈ (Folding.answers (unif Dig) (unif F) Other.law z).support) {J : Job Γ} {C win r}
    (m : r ∈ (fixed g (J.run C)).support) (h : Can (fix g) (win r.1 r.2) () True ()) : 0 < (static Γ).adv (rom Γ) C win J.network :=
  ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (to_random hg (mem_fixed.2 (can_bind.2 ⟨r, (), mem_fixed.1 m, h⟩)))) (PMF.apply_ne_top _ _)
theorem first_valid {Γ : Family} {g : Table Γ} {J : Job Γ} {r : (Report Γ × Honest.Kept Γ) × Config (scheme Γ)} {p x u c v σ}
    (len : J.msg.1.length < 256) (pub : r.2.log.pub = p) (rep : r.1.1 = ⟨.ready x, [(0, .answered u 0 c v)]⟩)
    (hc : chooseOf (hashOf g) Γ.rules p.key (muOf (hashOf g) p.key.pk (format J.msg)) (u.sum 0) = some c)
    (hσ : J.signature p 0 (.answered u 0 c v) = some σ) : J.output p r.1.1 = σ ∧ Gives (fix g) (J.first r.1 r.2) () True := by
  have out : J.output p r.1.1 = σ := by
    rw [Job.output, rep]
    simp only [List.filterMap_cons, hσ, List.head?_cons, Option.getD_some]
  refine ⟨out, ?_⟩
  rw [Job.first, pub, out]
  rw [Job.signature] at hσ
  exact combine_accepts len hc hσ
def Kept (v : Glaze.Vec 257) (a : Secret (turned tw h deal)) : Prop := a.leaf = aim v ∧ IsProbabilityMeasure (show Held from a.held).2 ∧
  (show Held from a.held).2 (Prod.fst ⁻¹' Around v) ≠ 0 ∧ (a.nonce = 0 ∧ (∀ᵐ z ∂(show Held from a.held).2, z.2 = 0) ∨ a.nonce = nonce)
theorem steers (u : ‖aim₀‖ = 1) : Steers (Γ := turned tw h deal) gate (Full ρ) (Kept aim₀) where
  fix := let ⟨y, m, p, q, s⟩ := fix_aim (r := ρ) (tw := tw) u; ⟨(aim aim₀, y), m, fun _ => ⟨rfl, p, q, .inl ⟨rfl, s⟩⟩⟩
  commit x w a hx e := by
    have := e.2.1
    obtain ⟨y, m, p⟩ := commit_aim (tw := tw) (w := w) (A := gate) hx (y := nonce)
      (fun i => by rw [image_nonce]; exact (by decide : (0 : Fq) ≠ -1)) a.leaf a.held e.2.2.1
    exact ⟨(nonce, y), m, e.1, p.1, p.2, .inr rfl⟩
  score x c a e := by
    have := e.2.1
    obtain ⟨n, m, p, q, s⟩ := score_aim (r := ρ) (tw := tw) (x := x) (c := c) a.held e.2.2.1
    exact ⟨n, m, e.1, p, q, e.2.2.2.imp_left fun k => ⟨k.1, s _ k.2⟩⟩
theorem proves (hr : ρ ∈ rows) (fits : tw.Fit) (live : ¬ tw.void w) (aims : Aims (tw.turn w) aim₀) {x : Part} (ok : x.Passes ρ) (κ : Level x)
    {a : Secret (turned tw h deal)} (l : Kept aim₀ a)
    {A y y' ϱ} (m₁ : (a.leaf, y) ∈ (exact ρ tw).fix.support) (m₂ : (a.nonce, y') ∈ ((exact ρ tw).commit A x w a.leaf y).support)
    (m₃ : (a.score, a.held) ∈ ((exact ρ tw).score x challenge y').support) (hϱ : ϱ ∈ ((exact ρ tw).radius a.held).support)
    {L j n o} (sent : o = Coin.shown a.score (Coin.mask j (bitsAt tapes L n.pid n.b n.k j))) :
    (-4 ≤ a.score ∧ a.score ≤ 1) ∧ ¬ Failing tapes L j x n (publicOf (Γ := turned tw h deal) challenge w o) a ϱ := by
  have z : Coin.mask j (bitsAt tapes L n.pid n.b n.k j) = 0 := by
    simp [Coin.mask, Coin.maskBit, Coin.bitSum, bitsAt, cellsAt, tapes, value, without]
  have honest := exactDraws (turned tw h deal) A x hr rfl fits ok w _ live fit _ m₁ _ m₂ _ m₃ ϱ hϱ 0
  rw [l.1] at m₁ m₂
  have e : o = Coin.shown a.score (Squares.Secrets.mask ⟨x.kappa, fun t => aim aim₀ (.dir t), aim aim₀ .u, ϱ, a.score, 0⟩) := by
    rw [sent, z]; simp [Squares.Secrets.mask]
  dsimp only at honest
  rw [l.1, ← e] at honest
  have near : Relation.Near Squares.close (publicOf (Γ := turned tw h deal) challenge w o).matrix (tw.turn w) := (fits w).2 live
  obtain ⟨pass, small, s⟩ := aim_passes hr κ aims rfl near (score_near hr ok κ aims m₁ m₂ m₃ l.2.2.1) honest
  refine ⟨s, fun f => ?_⟩
  rw [Failing, masks_toy, l.1] at f
  refine f.elim (· pass) (· ?_)
  have tab := (Squares.sizes ρ _ _ _ 0 (Relation.allTuned ρ hr) near honest small (fun _ => .inl (rfl : (0 : ℤ) = 0)) pass).1.each
  exact lengths (Relation.allTuned ρ hr).extra.1 tab (kappa_small hr ok) (mask_small (Coin.Proof.rowSizes.2 ρ hr).corrupt.2.2.2 j)

/-- The end of a run on the chosen values. -/
structure Chosen (w : tw.W) (v : Glaze.Vec 257) (J : Job (turned tw h deal)) (e : End (turned tw h deal)) : Prop where
  (fits : tw.Fit) (live : ¬ tw.void w) (aims : Aims (tw.turn w) v)
  (g : e.g = tableAt w) (A : e.pub.key.1.2 = gate) (tapes : e.ideal.tapes = tapes) (fair : e.ideal.fair = fair)
  (kept : ∀ i, Vault.All (Kept v) ((e.state i).vault 0))
  (part : ∀ n, ∀ j ∈ (turned tw h deal).actives n, (e.part J n j).Passes ρ ∧ Level (e.part J n j))
variable (hr : ρ ∈ rows) {J : Job (turned tw h deal)} {e : End (turned tw h deal)} {x b k u a} (c : Chosen w aim₀ J e)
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
omit hr in
theorem Chosen.opens (p : e.Opens J x b k u a) : u.sum k = 0 ∧ u.pick k = some pick ∧ ∀ i, Kept aim₀ (a i) ∧ (a i).nonce = nonce := by
  have q i : Kept aim₀ (a i) := c.kept _ _ _ _ (p.kept i)
  have s : u.sum k = 0 := p.sum.trans (sum_eq_zero fun i _ => by
    have : image e.pub.key.1.2 (parts (a i).nonce) = 0 := by
      rw [c.A]
      rcases (q i).2.2.2 with n | n
      · rw [n.1]; exact Common.image_zero _
      · rw [n, image_nonce]
    rw [this]; funext i; simp [JointTest.cells])
  have y : u.pick k = some pick := by
    refine (pure_inj (p.choice.symm.trans ((gives_digest _ _ _).bind (gives_choose _ _ _ _ _)).fixed)).trans ?_
    rw [s, show e.hash = hashOf e.g from rfl, c.g]
    exact chooses (Γ := turned tw h deal) ..
  refine ⟨s, y, fun i => ⟨q i, (q i).2.2.2.resolve_left fun n => ?_⟩⟩
  obtain ⟨_, _, l, m, z⟩ := p.drawn i
  obtain ⟨_, ae⟩ := origin l m (z _ y (c.twist i ▸ c.live))
  obtain ⟨z, z₁, z₂⟩ := (ae.and n.2).exists
  exact absurd ((le_max_left _ _).trans_lt z₁.2.2.1.1) (by rw [z₂]; norm_num)
theorem Chosen.passes (p : e.Opens J x b k u a) (i) {ϱ} (hϱ : ϱ ∈ ((turned tw h deal).draws.radius (a i).held).support) :
    (-4 ≤ (a i).score ∧ (a i).score ≤ 1) ∧
      ¬ Failing e.ideal.tapes J.L (J.seat b i) (e.part J b (J.seat b i)) (End.name J x b k u pick i) (e.shows J x b k u pick i) (a i) ϱ := by
  obtain ⟨-, y, l⟩ := c.opens p
  obtain ⟨_, _, m₁, m₂, m₃⟩ := p.drawn i
  obtain ⟨ok, κ⟩ := c.part b _ (mem_actives.2 (active_seat J.j b i))
  have sent := p.sent i (by rw [y]; rfl) (c.twist i ▸ c.live)
  rw [c.tapes] at sent ⊢
  have m := m₃ pick y (c.twist i ▸ c.live)
  rw [End.shows, c.twist]
  rw [c.twist] at m₂
  rw [show pick.2.c = challenge from rfl] at m ⊢
  exact proves hr c.fits c.live c.aims ok κ (l i).1 m₁ m₂ m hϱ (n := End.name J x b k u pick i) (o := u.o k i) sent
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
    rw [p.window (by rw [y]; rfl) fun i => c.twist i ▸ c.live, c.fair]
    exact coin_window hr _ _ _ ⟨by omega, by omega⟩
  · obtain ⟨n, a, p, ⟨i, hi⟩, z⟩ := p
    obtain rfl := Option.some.inj (n.2.1.symm.trans (c.opens p).2.1)
    exact (z i hi).elim (fun v => (c.live (c.twist i ▸ v)).elim) fun ⟨ϱ, hϱ, f⟩ => ((c.passes hr p i hϱ).2 f).elim
  · obtain ⟨n, a, p, q⟩ := p
    obtain rfl := Option.some.inj (n.2.1.symm.trans (c.opens p).2.1)
    exact ⟨u, k, w, a, rfl, n.1, p, q⟩
omit c
/-- For a deal whose parts pass, some run takes the block through all steps, and the responses less the locks sum to the nonces plus `c`
times the shares. -/
theorem path (fits : tw.Fit) (live : ¬ tw.void w) {d} (hd : d ∈ deal.support) (full : ∀ i A, Full ρ (d.2.2 i A))
    (good : ∀ A, #A = ρ.active → ∀ i ∈ A, (d.2.2 i A).Passes ρ ∧ Level (d.2.2 i A)) {C : Finset (Fin ρ.N)} (few : #C < ρ.T)
    (S j) {msg : Bytes × Bytes} (len : msg.1.length < 256) (off) : let J := one (Γ := turned tw h deal) S j msg off
    ∃ r ∈ (fixed (tableAt w) (J.run C)).support, r.2.log.pub = ⟨((0, gate), image gate d.1), d.2.1⟩ ∧
      (∀ i, ((r.1.2 i).getD (r.2.state i)).part = d.2.2 i) ∧ ∃ x u v, r.1.1 = ⟨.ready x, [(0, .answered u 0 pick v)]⟩ ∧ u.sum 0 = 0 ∧
        J.nonce 0 (fun i => (r.1.2 i).getD (r.2.state i)) 0 = ρ.active • parts nonce ∧
        v.sum = modq (ρ.active • parts nonce).1 + scale challenge (∑ i ∈ J.L.team 0, (d.2.2 i (J.L.team 0)).share) := by
  intro J
  let J' := one (Γ := turned tw h deal) S j msg fun _ A => ∑ i ∈ A, (d.2.2 i A).share - modq d.1.1
  let p : Public X := ⟨((0, gate), image gate d.1), d.2.1⟩
  obtain ⟨v₀, aims⟩ := aims (tw.turn w)
  obtain ⟨r, m, pub, tp, fr, st⟩ := (steers aims.unit).run (tableAt w) J' C (y := (p, fun i => ⟨p, d.2.2 i, ⟨fun _ => none, fun _ => none⟩,
    fun _ => ⟨fun _ _ => none, 0⟩⟩, ⟨tapes, fair, fun _ _ _ => False, fun _ _ _ => none⟩))
    (can_draw.2 ⟨(0, gate), PMF.mem_support_uniformOfFintype _, can_draw.2 ⟨d, hd, can_draw.2 ⟨tapes, PMF.mem_support_uniformOfFintype _,
      can_draw.2 ⟨fair, PMF.mem_support_uniformOfFintype _, can_pure.2 ⟨rfl, rfl⟩⟩⟩⟩⟩) (fun _ => rfl) full
    fun _ => ⟨rfl, rfl, fun _ _ _ _ => nofun⟩
  have ro := roomy_of hr
  let e := End.of (tableAt w) r d.1
  have part n j : e.part J' n j = d.2.2 (S j) (J'.L.team n) := congrFun (st _).2.1 _
  have ok n j (hj : j ∈ (turned tw h deal).actives n) := good _ (card_team ro.2.1 J' n) (S j) (mem_map_of_mem _ hj)
  have c : Chosen w v₀ J' e := ⟨fits, live, aims, rfl, congrArg (·.key.1.2) pub, tp, fr, fun i => (st i).2.2 0, fun n j hj => part n j ▸ ok n j hj⟩
  have fit : J'.Fit C := ⟨ro, rfl, few, show 0 < 1 * 1 by decide, show 1 * 1 ≤ 2 ^ 16 by decide, len⟩
  have all : e.Good J' r.1.1 := (run_good fit m).2 d.1 (by rw [pub]) fun n => by
    simp only [show ∀ n j, (End.of (tableAt w) r d.1).part J' n j = _ from part]
    exact ⟨(sum_team J'.L n fun i => (d.2.2 i (J'.L.team n)).share).trans (add_sub_cancel ..).symm,
      fun j hj => exactDraws _ _ _ hr rfl fits (ok n j hj).1⟩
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
/-- The printed network reaches the goal `Job.needs`. -/
theorem needs_of (fits : tw.Fit) (live : ¬ tw.void w) {off : X → Finset (Fin ρ.N) → Vec 5 Fq} {d} (hd : d ∈ deal.support) (k : d.1 = (unit, 0))
    (full : ∀ i A, Full ρ (d.2.2 i A)) (good : ∀ A, #A = ρ.active → ∀ i ∈ A, (d.2.2 i A).Passes ρ ∧ Level (d.2.2 i A)) {m : Fq}
    (hm : ∀ A, off d.2.1 A = -m • modq unit) (far : ∀ h, useHint h ((m - 1) * 2 ^ 22) ≠ 0) {C : Finset (Fin ρ.N)} (few : #C < ρ.T)
    (S j) {msg : Bytes × Bytes} (len : msg.1.length < 256) : let J := one (Γ := turned tw h deal) S j msg off
    J.Deals → 0 < (static _).adv (rom _) C J.needs J.network := by
  intro J deals
  have size := Coin.Proof.rowSizes.2 ρ hr
  have T : ρ.active ≤ 17 := size.active.2.1.trans size.corrupt.2.2.2
  obtain ⟨r, m₁, pub, -, x, u, v, rep, s, y, sum⟩ := path hr fits live hd full good few S j len off
  replace pub : r.2.log.pub = (⟨key, d.2.1⟩ : Public (turned tw h deal).X) := (show ((0, gate), image gate d.1) = key by rw [k]; rfl) ▸ pub
  have eq {v : Answered _} {a : Vec 5 Fq} (e : v.sum = modq (ρ.active • parts nonce).1 + scale challenge (a + off d.2.1 (J.L.team 0))) :
      J.signature ⟨key, d.2.1⟩ 0 (.answered u 0 pick v) = combine key.pk 0 pick.2 (modq (offsetVec
        ((turned tw h deal).rules.offset key 0)) + (modq (ρ.active • parts nonce).1 + scale challenge a)) := by
    have w : (turned tw h deal).rules.high key 0 pick.1 = 0 := high_key T ρ.dev2
    rw [Job.signature, s, w, Job.response, e, scale_add, show pick.2.c = challenge from rfl, ← add_assoc (modq _) (scale _ a), ← add_assoc]
    exact congrArg _ (add_sub_cancel_right ..)
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (eq (sum.trans (congrArg _ (congrArg _
    (((sum_team J.L 0 fun i => (d.2.2 i (J.L.team 0)).share).symm.trans (deals d hd 0).1).trans (by rw [k]; rfl))))) ▸ signs T _ :
      (J.signature ⟨key, d.2.1⟩ 0 (.answered u 0 pick v)).isSome)
  obtain ⟨out, ok⟩ := first_valid (J := J) (g := tableAt w) len pub rep (by rw [s]; exact chooses (Γ := turned tw h deal) ..) hσ
  refine positive (Γ := turned tw h deal) (tableAt_mem (Γ := turned tw h deal) w) m₁ (ok.seq.2 (can_pure.2 ⟨(eq_true ⟨trivial, pub ▸ key_ne, 0, u, 0, pick, v, ?_, ?_, ?_, ?_⟩).symm, rfl⟩))
  · rw [rep]; exact List.mem_singleton_self _
  · rw [pub, out]; exact hσ
  · exact y.trans_ne (nonce_ne (by have := size.active; omega))
  · rw [pub]
    exact (eq (a := m • modq unit) ((congrArg (modq ·.1) y).trans (by rw [hm (J.L.team 0), neg_smul, add_neg_cancel, scale_zero, add_zero]))).trans
      (silent _ m far)
end Pingo.Honest.Keyed.Aimed
