import RerandomisableKeys.SlotsUnlink
import RerandomisableKeys.TrialBoundModel
import RerandomisableKeys.HashedCoinsUnlink
/-! Statements that pin the games: what the viewer is shown, that leaks are seen, that the budgets admit queries, and what the solver finds. -/
namespace EitherOrderSigning.ManyMessageSet
open DecisionTreeGames Classical Finset Function NegacyclicNorm
open scoped ENNReal
theorem law_avg {Ω X : Type} [Fintype Ω] [Nonempty Ω] (g : Ω → X) (G : X → ℝ) (h : ∀ x, 0 ≤ G x) :
    ∑' x, law (fun t => some (g t)) x * .ofReal (G x) = .ofReal (avg fun t => G (g t)) := by
  have := ex_law (fun t => some (g t)) (fun o => o.elim 0 G) fun o => by cases o <;> simp [h]
  simpa [ex] using this
section
variable {F σ ι κ : Type} [Field F] [Fintype F] [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq σ] [DecidableEq ι] [DecidableEq κ]
  {Rr Ee Cl Ky Rq Y I : Type} [Fintype Rr] [Fintype Ee] [Fintype Cl] [Nonempty Rr] [AddCommGroup Y]
  (ρ : Rr → ι → σ → F) (ε : Ee → κ × σ → F) (del : Cl → κ × σ → F) (ok : Rr → Ee → Prop)
  (ω : (κ × σ → ι → F) × (κ × σ → F)) (s : Ky → (ι → σ → F) × (κ × σ → F))
/-- one challenge: the viewer is within budget (1, 0), and reads t1 and the number of tries of Rand under key i_b -/
theorem world_chal (inj : Injective fun x : Cl × Ee => del x.1 + ε x.2) {P : Rq → Pub Y I} (w c cap) (i j : Ky) (φ : Option (Cl × ℕ) → Bool) (b : Bool) :
    let V : Vw Ky (Option (Cl × ℕ)) Rq Y := .chal i j fun u => .ret (φ u)
    V.Le 1 0 ∧ world ρ ε del ok ω s (P := P) w c cap V b =
      .ofReal (loop (cell ρ ε del ok ω.1 ω.2 (s (if b then j else i))) (fun u => ind (φ u = true)) cap 0) := by
  refine ⟨⟨Nat.one_pos, fun _ => trivial⟩, ?_⟩
  generalize e : (if b then j else i) = k
  unfold cell
  rw [← first_loop (rand ρ ε del ok ω s k) (·.1.2.2) _ fun r j => ?_]
  · refine Eq.trans ?_ (law_avg (first (rand ρ ε del ok ω s k) cap 0) (fun x => ind (φ (Option.map (·.1.2.2) x) = true)) fun _ => ind_nonneg _)
    simp only [world, Vw.val, e]
    exact tsum_congr fun x => congrArg _ (by unfold ind; split <;> simp)
  unfold rand; split
  · next e =>
    refine ⟨fun x z => ?_, nofun⟩
    cases z; obtain ⟨e', u⟩ := e.choose_spec
    exact ⟨rfl, fun c => ⟨fun ⟨e'', t⟩ => congrArg Prod.fst (@inj (c, e'') (_, e') (t.2.symm.trans u.2)), fun z => z ▸ ⟨e', u⟩⟩⟩
  · next e => exact ⟨nofun, fun _ c z => e ⟨c, z⟩⟩
/-- one challenge and one trial: within budget (1, 1), the viewer sees z with the mass that the sweep of that key's witness passes -/
theorem world_sign {P : Rq → Pub Y I} (w c cap) (i j : Ky) (m : Rq) (z : Y) (φ : Option Y → Bool) (h : ∀ o, φ o = true ↔ o = some z) (b : Bool) :
    let V : Vw Ky (Option (Cl × ℕ)) Rq Y := .chal i j fun _ => .sign 0 m fun o => .ret (φ o)
    V.Le 1 1 ∧ world ρ ε del ok ω s (P := P) w c cap V b =
      ∑' x, law (fun t => some (first (rand ρ ε del ok ω s (if b then j else i)) cap 0 t)) x *
        x.elim 0 fun x => (w x m).pass (c x.1.2.2.1 m) fun u => if u = z then 1 else 0 := by
  refine ⟨⟨Nat.one_pos, fun _ => ⟨Nat.one_pos, fun _ => trivial⟩⟩, tsum_congr fun x => congrArg _ ?_⟩
  simp only [Vw.val, ex, List.getD_cons_zero, h]
  rw [tsum_eq_single z fun u e => by simp [e]]; simp
end
/-- a Rand without a shift shows the key: the viewer wins with certainty -/
theorem leak_rand (b : Bool) : world (F := ZMod 2) (σ := Unit) (ι := Unit) (κ := Unit) (Rr := Unit) (Ee := Unit) (Rq := Unit)
    (fun _ => 0) (fun _ => 0) (fun c : ZMod 2 => fun _ => c) (fun _ _ => True) 0 (fun k : Bool => (0, fun _ => if k then 1 else 0))
    (P := fun _ => P0) (fun _ _ => x0) (fun _ _ _ _ => false) 1 (.chal false true fun u => .ret (u = some (0, 0))) b = if b then 0 else 1 := by
  rw [(world_chal _ _ _ _ _ _ (fun x y h => Prod.ext (by simpa using congrFun h ((), ())) rfl) ..).2]
  have : ∀ f : ZMod 2 → ℝ, ∑ c, f c = f 0 + f 1 := Fin.sum_univ_two
  cases b <;> simp [loop, cell, Pr, mv, avg, ind, this, funext_iff]
/-- a test that passes only under key false (allowed at ηs = 1) -/
noncomputable def xk (k : Bool) : Wit { P0 with ηs := 1 } :=
  { x0 with acc := fun _ _ x => if k then 0 else x, acc1 := fun _ _ _ => by cases k <;> simp }
/-- Rand hides the key and the signer leaks it: the viewer sees z = 0 half of the time, or never -/
theorem leak_sign (b : Bool) : world (F := ZMod 2) (σ := Unit) (ι := Unit) (κ := Unit) (Rr := Unit) (Ee := Unit) (Rq := Unit)
    (fun _ => 0) (fun _ => 0) (fun _ : Unit => 0) (fun _ _ => True) 0 (fun _ : Bool => 0)
    (P := fun _ => { P0 with ηs := 1 }) (fun x _ => xk x.1.1) (fun _ _ _ _ => false) 1
    (.chal false true fun _ => .sign 0 () fun o => .ret (o = some 0)) b = if b then 0 else 2⁻¹ := by
  rw [(world_sign _ _ _ _ _ _ _ _ _ _ _ _ 0 _ (fun _ => decide_eq_true_iff) _).2, show (if b then true else false) = b by cases b <;> rfl, ← law_sum]
  refine (congrArg eav (funext fun t => ?_)).trans (eav_const _)
  have s : ∀ k y, (xk b).sweep (fun _ => false) k P0.l y 1 = k 0 (D0 y) := fun k y => sweep0 (fun _ => false) k y
  simp only [first, rand]
  rw [dif_pos ⟨(), (), trivial, by ext; simp [mv]⟩]
  refine (tsum_congr fun y => congrArg _ (s _ y)).trans ((D0_sum _).trans ?_)
  cases b <;> simp [xk, P0, D0, ENNReal.inv_two_add_inv_two, ← add_mul, mul_div_assoc, ENNReal.div_self]
/-- hashed coins: a Rand that shows the key, or a trial that shows it, loses with certainty to a viewer within the budget -/
theorem leak_hashed (b : Bool) : let Λ := lay Unit Unit Bool Unit Unit
    let A : VwD Unit Λ 1 Bool Bool Unit Bool := .chal false true (fun _ => (0, .a false)) .ret
    let B : VwD Unit Λ 1 Bool Unit Unit Bool := .chal false true (fun _ => (0, .a false)) fun _ => .sign 0 () (fun _ => (0, .a true)) fun o => .ret (o.getD false)
    A.Le b 0 1 0 (EitherOrderSigning.D0 Λ 1) ∧ hashed (fun k _ => k) id (fun _ _ _ => none) false b A = (if b then 1 else 0) ∧
    B.Le b 0 1 1 (EitherOrderSigning.D0 Λ 1) ∧ hashed (fun k _ => k) (fun _ => ()) (fun x _ _ => some x) false b B = if b then 1 else 0 := by
  intro Λ A B
  have a : anc (Λ := Λ) (0 : Fin 1) (.a false) = [(0, .a false)] := by rw [anc, dif_neg nofun, anc, dif_pos rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [A, VwD.Le, EitherOrderSigning.D0]
  · cases b <;> simp [A, hashed, VwD.run, Pr, ind, avg_const]
  · simpa [B, VwD.Le, EitherOrderSigning.D0, a] using nofun
  · cases b <;> simp [B, hashed, VwD.run, Pr, ind, avg_const]
theorem le_orc {C Ky Vi Rq Z : Type} [Fintype C] [Nonempty C] {Λ : Lay} {n : ℕ} (b x D) : (VwD.orc x fun _ => .ret true : VwD C Λ n Ky Vi Rq Z).Le b 1 0 0 D :=
  ⟨Nat.one_pos, fun _ => trivial⟩
/-- a viewer that names the seed's point reads the coins: queries are answered by the F that gives them -/
theorem run_orc {C Ky Vi Rq Z X : Type} [Fintype C] [Nonempty C] {Λ : Lay} {n : ℕ} (r : Ky → C → X) (vw : X → Vi) (t x0 b F) (sd : Fin n → Λ.Sd)
    (i : Ky) (s : Fin n) (g : C → Vi → Bool) {u} (h : u ≠ Λ.root) (e : Λ.up u = Λ.root) :
    (VwD.orc (Λ.r0 (sd s)) fun v => .orc (Λ.r1 u v.1) fun v => .chal i i (fun _ => (s, u)) fun o => .ret (g v.2.2.2 o) : VwD C Λ n Ky Vi Rq Z).run r vw t x0 b F sd [] =
      g (vl F (sd s) u).2.2.2 (vw (r i (vl F (sd s) u).2.2.2)) := by
  have : vl F (sd s) u = F (Λ.r1 u (F (Λ.r0 (sd s))).1) := by rw [vl, dif_neg h]; simp only [e]; rw [vl, dif_pos rfl]
  simp only [VwD.run, ite_self, this]
/-- pub_p0 is the mean of the target's mass over challenges, so a trial of the tables passes with chance at least 1 / 2.7474 - d -/
theorem Tables.pass_rate {K : Type} [CommRing K] [Algebra ℝ K] (N : Neg 256 K) (x h0 h1 acc acc1) :
    .ofReal (1 / 2.7474) ≤ eav (fun c : Fin 256 → Bool => (Tables.wit N x h0 h1 acc acc1).pass (fun _ => c) fun _ => 1) + .ofReal (17 / 16 / 2 ^ 168) := by
  have one : ∀ {Ω : Type} [Fintype Ω] {f : Ω → ℝ≥0∞} c, f c ≤ ∑ x, f x := fun c => single_le_sum (fun _ _ => zero_le) (mem_univ c)
  refine (Tables.pub_p0 N).trans ?_
  have k : ∀ c : Fin 256 → Bool, tgt (Tables.pub N) (fun _ => c) (fun _ => 1) ≤ _ :=
    fun c => (Tables.sweep_tables N x h0 h1 acc acc1 (c := fun _ => c) (fun _ _ _ _ => rfl) fun _ => 1).2 fun _ => le_rfl
  rw [← eav_const (Ω := Fin 256 → Bool) (.ofReal (17 / 16 / 2 ^ 168)), eav, eav, ← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum fun c _ => (mul_le_mul_right (k c) _).trans_eq (mul_add ..))
  simp only [tgt, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun z => ?_
  split_ifs with h; swap; · exact zero_le
  have f : Fits (Tables.pub N) (fun _ => fun i => decide ((Tables.pub N).co i z % 2 = 1)) (Tables.pub N).l z := fun i _ => And.intro (h i) (by
    have : ∀ j : ℤ, j % 2 = if decide (j % 2 = 1) then 1 else 0 := fun j => by by_cases e : j % 2 = 1 <;> simp only [e, decide_true, decide_false, if_true] <;> simp <;> omega
    exact this _)
  generalize (fun i => decide ((Tables.pub N).co i z % 2 = 1)) = c at f
  refine le_trans ?_ (one c)
  rw [if_pos f, mul_one, mul_comm, div_eq_mul_inv _ (2 ^ 256)]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, le_refl]
/-- the final test on 192 random bits -/
noncomputable def Tables.coinAcc (w : ℝ≥0∞) : ℝ≥0∞ := eav fun c => if Tables.coinTest w c then 1 else 0
theorem Tables.coinAcc_ok (w) : Tables.coinAcc w ≤ w ∧ (w ≤ 1 → w ≤ Tables.coinAcc w + 33 / 2 ^ 173) := Tables.coinTest_ok (std 256) w
/-- the hypotheses of sweep_tables hold together in ℝ[X]/(X^256 + 1): a secret of norm 8000, the coin test, and any challenge that reads a block on which the secret is 0 -/
theorem Tables.sweep_instance : ∃ x h0 h1, nv (std 256) x = 8000 ∧ ∀ g : (std 256).R → Fin 256 → Bool,
    (Tables.wit (std 256) x h0 h1 (fun _ _ => Tables.coinAcc) fun _ _ => Tables.coinAcc_ok).Inv (fun y => g (y.2 (.inr 0))) (Tables.pub (std 256)).l := by
  let a : Slots.Secret := fun j i => if (j, i) = (.inl 0, 0) then 8000 else 0
  have n : nv (std 256) (fun j => Tables.ofCf (std 256) (a j)) = 8000 := by
    rw [Slots.nv_ofCf, sum_eq_single (.inl 0, 0) (fun p _ h => by simp only [a, if_neg h]; rfl) (by simp), Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    norm_num [a]
  have l : √59694655 ≤ 8000 := Real.sqrt_le_iff.2 (by norm_num)
  have u : 8000 ≤ √66370634 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨_, by linarith, by linarith, n, fun g i _ y j => congrArg g ?_⟩
  show (y + j • dir (fun j => Tables.ofCf (std 256) (a j)) i).2 (.inr 0) = _
  simp [dir, a, Tables.ofCf]
/-- the hypotheses of unlink_tables hold together: two distinct keys of norm 128, the coin test, and a viewer that asks for one shifted key and one trial -/
theorem Slots.unlink_instance : ∃ sk : Unit → Bool → Slots.Secret, Fintype.card Bool ≤ 2 ^ 30 ∧ sk () false ≠ sk () true ∧
    (∀ k i, ∑ p : (Fin 10 ⊕ Fin 6) × Fin 256, sk k i p.1 p.2 ^ 2 = 128 ^ 2) ∧
    (∀ w, Tables.coinAcc w ≤ w ∧ (w ≤ 1 → w ≤ Tables.coinAcc w + 33 / 2 ^ 173)) ∧ ∀ φ : Option (Slots.Cl × ℕ) → Option (Tables.Y (std 256)) → Bool,
      (Vw.chal false true fun u => .sign 0 () fun o => .ret (φ u o) : Vw Bool _ Unit _).Le 1 1 := by
  refine ⟨fun _ b _ _ => if b then 2 else -2, by norm_num, fun e => by simpa using congrFun (congrFun e (.inl 0)) 0, fun _ b => ?_,
    Tables.coinAcc_ok, fun _ => ⟨Nat.one_pos, fun _ => ⟨Nat.one_pos, fun _ => trivial⟩⟩⟩
  cases b <;> simp
/-- H reads A y1 + y2 - y0 rk -/
theorem Slots.Φ_eq {K : Type} [CommRing K] [Algebra ℝ K] (N : Neg 256 K) (A t1 y0) (a : Slots.Secret) (p) :
    Slots.Φ N A t1 (Tables.ofCf N y0, fun j => Tables.ofCf N (a j)) p =
      mv A.1 (Slots.slots a).1 p + (Slots.slots a).2 p - Slots.slotOf y0 p.2 * (Slots.del t1 p - A.2 p) := by
  simp only [Slots.Φ, Slots.nt_ofCf, mv, Slots.slots]
/-- what the solver of sweep_forge_bound finds: a kernel vector of [-t0 | f] with z ≠ 0, of length at most b -/
theorem ker_sis {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {N : Neg d K} {ι κ Z I Kl : Type} [Fintype ι] [Fintype κ] {p : Par N ι κ}
    [AddCommGroup Z] [Fintype I] {P : Kl → Pub Z I} [Fintype p.Y] (J : Impl p P) {b t0 u u'} (h : Ker J.emb b t0 u u') :
    let z : N.R := u.2.1.1.2 - u'.2.1.1.2; let v := u.2.1.2 - u'.2.1.2
    z ≠ 0 ∧ p.f v = z • t0 ∧ nv N (fun o : Option (ι ⊕ κ) => o.elim z v) ^ 2 ≤ b ^ 2 := by
  obtain ⟨g, g', a, a', n, f, l⟩ := h
  have s : ∀ c w h, J.sig.sib c w = some h → h.1 = w.2 := fun c w h e => by simp only at e; split at e <;> cases e; rfl
  simp only [← s _ _ _ a, ← s _ _ _ a']
  refine ⟨fun e => n (Subtype.ext (sub_eq_zero.1 e)), f.trans (sub_smul ..).symm, le_of_eq_of_le ?_ l⟩
  rw [nv, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), s _ _ _ a, s _ _ _ a']
  exact sum_congr rfl fun ⟨o, i⟩ _ => by cases o <;> simp [Impl.emb]
/-- the winning test of sweep_forge_bound, and what a trial shows -/
theorem sol_iff {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {N : Neg d K} {ι κ Z I Kl : Type} [Fintype ι] [Fintype κ] {p : Par N ι κ}
    [AddCommGroup Z] [Fintype I] {P : Kl → Pub Z I} [Fintype p.Y] (J : Impl p P) (t w v c) :
    (Sol (Sg := J.sig) t w v c ↔ J.Sp w.2 ∧ J.par w.2 = c ∧ p.f v - w.2 • t = p.gam w.1 ∧ ∀ s, p.PS s → nv N (v - w.2 • s) ≤ p.B + p.T0 * p.Rx) ∧
    ∀ l k y z, J.ok l (p.f (J.sk k)) → J.tr l k c y = some z → J.sig.run l k c y = (.ok z (J.hiF l (p.f (J.sk k)) z), c) := by
  refine ⟨⟨fun ⟨h, e, a⟩ => ?_, fun ⟨a, b, e⟩ => ⟨⟨w.2, J.spec _ a⟩, dif_pos ⟨a, b⟩, e⟩⟩, fun l k y z o e => by simp [Sig.run, o, e, Impl.out, Oc.vis]⟩
  simp only at e; split at e <;> cases e; next m => exact ⟨m.1, m.2, a⟩
end EitherOrderSigning.ManyMessageSet
namespace EitherOrderSigning
open DecisionTreeGames Classical Function
variable {Sg : Sig} {α : Type}
/-- the fork succeeds only on two outputs at one point in relation R -/
theorem fork_none (R) (h : ∀ u u' : Fin3 Sg α, u'.1 = u.1 → ¬ R u u') (B : Prog Sg α) : ∀ τ, B.fork R τ 0 = 0 := by
  have z : ∀ (B : Prog Sg α) x τ, snap R B x τ 0 = 0 := fun B x τ => funext fun u => by
    unfold snap; split; swap; · rfl
    next e => rw [funext fun u' => ind_neg fun c => h u u' (c.1.trans e.2.symm) c.2]; exact (B.lin τ).map_zero
  induction B <;> intro τ <;> simp only [Prog.fork, z, *, look_const, avg_const, Pi.zero_apply]
/-- the second branch is a fresh run: on a bare output, the two answers are independent -/
theorem fork_out (R x) (a : α) : (Prog.out x a : Prog Sg α).fork R (fun _ => none) 0 = avg fun c => avg fun c' => ind (R (x, a, c) (x, a, c')) := by
  simp [Prog.fork, snap, Prog.ex, look]
/-- one query, then an output: the game is won with the probability of a solution for the answer; a trial shows its outcome; the budget admits a query, a trial and an opening -/
theorem gameT_pins {n} (i : Fin n) (l mu mu' w) (e : mu ≠ mu') (x : Sg.Pt) (v : Sg.Y → Sg.Ct → Sg.X) (g : Sg.O → Sg.X) (s : Fin n → Sg.Sk) :
    real s (fun _ _ _ => 1) (.hash (mu, Sg.wp w) fun c => .fin i mu w (v (Sg.f (Sg.sk (s i))) c)) .init =
      Pr (fun c => Sol (Sg.f (Sg.sk (s i))) w (v (Sg.f (Sg.sk (s i))) c) c) ∧
    real s (fun _ _ _ => 1) (.trial i l mu' fun o => .fin i mu w (g o)) .init =
      (avg fun y => avg fun c' => Pr fun c => Sol (Sg.f (Sg.sk (s i))) w (g (Sg.run l (s i) c' y)) c) ∧
    (Adv.hash x fun _ => .trial i l mu' fun _ => .opn i fun _ _ => .fin i mu w 0 : Adv Sg n).Le 1 1 1 := by
  refine ⟨?_, ?_, Nat.one_pos, fun _ => ⟨Nat.one_pos, fun _ => ⟨Nat.one_pos, fun _ _ => trivial⟩⟩⟩ <;>
    simp [real, look, St.init, Pr, update_apply, e]
end EitherOrderSigning
#print axioms EitherOrderSigning.ManyMessageSet.world_chal
#print axioms EitherOrderSigning.ManyMessageSet.world_sign
#print axioms EitherOrderSigning.ManyMessageSet.leak_rand
#print axioms EitherOrderSigning.ManyMessageSet.leak_sign
#print axioms EitherOrderSigning.ManyMessageSet.leak_hashed
#print axioms EitherOrderSigning.ManyMessageSet.run_orc
#print axioms EitherOrderSigning.ManyMessageSet.Tables.pass_rate
#print axioms EitherOrderSigning.ManyMessageSet.Tables.sweep_instance
#print axioms EitherOrderSigning.ManyMessageSet.Slots.unlink_instance
#print axioms EitherOrderSigning.ManyMessageSet.Slots.Φ_eq
#print axioms EitherOrderSigning.ManyMessageSet.ker_sis
#print axioms EitherOrderSigning.ManyMessageSet.sol_iff
#print axioms EitherOrderSigning.fork_none
#print axioms EitherOrderSigning.fork_out
#print axioms EitherOrderSigning.gameT_pins
