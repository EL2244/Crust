import Faest.Proof.IdealOpenCount
import Faest.Proof.IdealTree
import Faest.Proof.LevelsBase
/-! A2* for an ideal cipher, when the expansion of the revealed nodes is given to the adversary. -/
namespace Faest.Ideal.Tree.Open
open Prog hiding pure bind
open Ctx SimBad
variable {C : Ctx} {α : Type} {H : HFun C} {K : Nat}

/-- Meetings of the old entries with the new inputs, and of the new entries with the old inputs. -/
noncomputable def cross (v : Tab C.P.lam 128) (cs new : List (Chal C.P.lam)) (iv : Block) : Rat :=
  (lsum v fun e => ind (e.x ∈ flat new)) + lsum (pts iv (offs C)) fun x => lsum (flat cs) fun y => ind (y = x)

theorem chosen_step (hP : ParamsOK C.P) {δ iv u v} (hu : Added δ iv u) (hv : ∀ e ∈ v, e.fwd = true)
    {new : List (Chal C.P.lam)} (hn : (flat new).Nodup)
    (hc : (new.map (·.ins)).reverse = (items C δ).map fun it => pts iv (C.levelSet it.1 it.2)) (cs) :
    chosen (u ++ v) (new ++ cs) ≤ chosen v cs + (if C.P.em then 1 else 2) * C.P.L + cross v cs new iv := by
  have h1 := chosen_split (t := u ++ v) (fun e he => List.mem_append.1 he) (new ++ cs)
  have h2 := same_call hP hu hc
  have h3 : chosen v new ≤ lsum v fun e => ind (e.x ∈ flat new) :=
    Rat.le_trans (chosen_fwd hv _) (lsum_mono fun e _ => by
      rw [← lsum_ind_eq_of_nodup hn]; exact sum_mem_le _ _)
  have h4 : chosen u cs ≤ lsum (pts iv (offs C)) fun x => lsum (flat cs) fun y => ind (y = x) := by
    obtain ⟨KL, KS, -, h⟩ := hu.2
    refine Rat.le_trans (chosen_fwd (fun e he => (h e he).1) _) (Rat.le_trans (lsum_mono fun e _ => sum_mem_le cs e.x)
      (Rat.le_trans ?_ (lsum_sublist hu.1 fun _ _ => lsum_nonneg fun _ _ => ind_nonneg _)))
    rw [lsum_map, lsum_perm (List.reverse_perm _)]
    exact Rat.le_refl
  rw [chosen_append u, chosen_append v] at h1
  unfold cross; clear hn hc; grind

theorem cross_le (hP : ParamsOK C.P) (hH : ¬FatK K H) {mu δ s} (hw : C.isWideTree (.tree mu δ) = false) (hs : Inv C H s)
    {v : Tab C.P.lam 128} {cs : List (Chal C.P.lam)} {j : Nat} (hv : v.length ≤ C.W * j)
    (hc : (flat cs).length ≤ C.bStar * j) :
    (call (treeH C H) drawUnif (.tree mu δ) s).expect (fun r => cross v cs r.2 ((H (r.1.1.ivpre, mu)).setWidth 128)) ≤
      2 * j * (C.W * (K * C.bStar / 2 ^ 128)) := by
  have k0 : (0 : Rat) ≤ K / 2 ^ 128 := nd_nonneg _ _
  have h1 := lsum_le_length_mul (l := v) fun e _ => spread hP hH drawUnif (.tree mu δ) s hw hs e.x
  have h2 : avg (fun p : Block => lsum (pts ((H (p, mu)).setWidth 128) (offs C)) fun x =>
      lsum (flat cs) fun y => ind (y = x)) ≤ (offs C).length * ((flat cs).length * (K / 2 ^ 128)) := by
    simp only [pts, lsum_map]
    rw [avg_lsum]
    refine lsum_le_length_mul fun o _ => ?_
    rw [avg_lsum]
    refine lsum_le_length_mul fun y _ => ?_
    simpa using Link.avg_mem_inputs hH mu [o] y
  unfold cross
  rw [expect_add, expect_lsum, call_iv H drawUnif mu δ s fun p => lsum (pts ((H (p, mu)).setWidth 128) (offs C)) fun x =>
    lsum (flat cs) fun y => ind (y = x)]
  have e : (K * C.bStar / 2 ^ 128 : Rat) = C.bStar * (K / 2 ^ 128) := by grind
  rw [e] at h1 ⊢
  generalize (K / 2 ^ 128 : Rat) = x at *
  have a := Rat.mul_le_mul_of_nonneg_right (Levels.cast (Nat.mul_le_mul_right C.bStar hv)) k0
  have b := Rat.mul_le_mul_of_nonneg_right (Levels.cast (Nat.mul_le_mul (offs_length hP) hc)) k0
  simp only [Rat.natCast_mul] at a b
  grind

theorem add_const {β : Type} {P : β → Prop} {p : Prog Sig.empty β} (hp : All P p) {f g : β → Rat} {c : Rat}
    (h : ∀ z, P z → f z ≤ g z + c) : p.expect f ≤ p.expect g + c := by
  rw [← expect_const p c, ← expect_add]; exact expect_mono_on hp h

theorem main (hP : ParamsOK C.P) (hH : ¬FatK K H) {Φ : List (Chal C.P.lam) → Rat}
    (hΦ : ∀ cs x, mIn cs x ≤ Φ cs ∧ mOut cs x ≤ Φ cs) (B : C.Adv C.OpenSig α) :
    ∀ (r p j : Nat) s t cs (a v : Tab C.P.lam 128), B.Asks C.isTree r → B.Calls p → B.Asks C.isWideTree 0 → Inv C H s →
      (∀ e ∈ t, e ∈ a ∨ e ∈ v) → (∀ e ∈ v, e.fwd = true) → v.length ≤ C.W * j → (flat cs).length ≤ C.bStar * j →
      ((B.lift self).simulate (world (treeH C H) drawUnif) (s, t, cs)).expect (fun x => chosen x.2.2.1 x.2.2.2) ≤
        ((B.lift self).simulate (world (treeH C H) drawUnif) (s, t, cs)).expect (fun x => (a.length + p : Nat) * Φ x.2.2.2)
        + (chosen v cs + r * ((if C.P.em then 1 else 2) * C.P.L) + (2 * j * r + r * r) * (C.W * (K * C.bStar / 2 ^ 128))) := by
  have x0 : (0 : Rat) ≤ C.W * (K * C.bStar / 2 ^ 128) :=
    Rat.mul_nonneg Levels.nn (by rw [← Rat.natCast_mul]; exact nd_nonneg _ _)
  have y0 : (0 : Rat) ≤ (if C.P.em then 1 else 2) * C.P.L := Rat.mul_nonneg (by split <;> decide) Levels.nn
  have Φ0 (cs) : 0 ≤ Φ cs := Rat.le_trans Levels.nn (hΦ cs 0).1
  have st := fun δ iv u v hu hv new hn hc cs => chosen_step hP (δ := δ) (iv := iv) (u := u) (v := v) hu hv (new := new) hn hc cs
  have cr := fun mu δ s hw hs v cs j hv hc => cross_le hP hH (mu := mu) (δ := δ) (s := s) hw hs (v := v) (cs := cs) (j := j) hv hc
  generalize (C.W * (K * C.bStar / 2 ^ 128) : Rat) = x at *
  generalize ((if C.P.em then 1 else 2) * C.P.L : Rat) = y at *
  induction B with
  | pure o =>
    intro r p j s t cs a v _ _ _ _ ht _ _ _
    have h1 := chosen_split ht cs
    have h2 := chosen_le a (hΦ cs)
    have h3 := Rat.mul_nonneg (@Levels.nn p) (Φ0 cs)
    have h4 := Rat.mul_nonneg (@Levels.nn r) y0
    have h5 := Rat.mul_nonneg (@Levels.nn (2 * j * r + r * r)) x0
    simp only [lift_pure, simulate_pure, expect_pure, Rat.natCast_add, Rat.natCast_mul] at *
    grind
  | unif n k ih =>
    intro r p j s t cs a v h1 h2 h3 hs ht hv l1 l2
    simp only [lift_unif, simulate_unif, expect_unif]
    refine Rat.le_trans (avg_mono fun i => ih i r p j s t cs a v (h1 i) (h2 i) (h3 i) hs ht hv l1 l2) ?_
    rw [avg_add, avg_const]; exact Rat.le_refl
  | query q k ih =>
    intro r p j s t cs a v h1 h2 h3 hs ht hv l1 l2
    rw [lift_query, simulate_bind, expect_bind, expect_bind]
    match q with
    | .inl (.ro q) =>
      have e : (self (.inl (.ro q))).simulate (world (treeH C H) drawUnif) (s, t, cs) = _ :=
        (simulate_ask (S := TS C) _ (.inl (.ro q)) _).trans (world_ro q s t cs)
      have i := Link.all_eager hs (ask (S := C.O) q)
      rw [simulate_ask] at i
      rw [e, expect_bind, expect_bind]
      refine Rat.le_trans (expect_mono_on i fun z hz => ih z.1 r p j z.2 t cs a v (h1 z.1) (h2 z.1) (h3 z.1) hz ht hv l1 l2) ?_
      rw [expect_add, expect_const]; exact Rat.le_refl
    | .inr c =>
      have e : (self (.inr c)).simulate (world (treeH C H) drawUnif) (s, t, cs) =
          (lazyE c t).bind fun r => .pure (r.1, (s, r.2, cs)) := simulate_ask (S := TS C) _ (.inr c) _
      rw [e, expect_bind, expect_bind]
      refine Rat.le_trans (expect_mono_on (lazyE_tab c t) fun z hz =>
        ih z.1 r (p - 1) j s z.2 cs (mk c z.1 :: a) v (h1 z.1) (h2.2 z.1) (h3 z.1) hs (fun e he => ?_) hv l1 l2) ?_
      · rcases hz with hz | hz <;> rw [hz] at he
        · exact (ht e he).imp_left (.tail _)
        · exact (List.mem_cons.1 he).elim (fun h => .inl (h ▸ .head _)) fun h => (ht e h).imp_left (.tail _)
      · have := h2.1
        rw [expect_add, expect_const]
        simp only [List.length_cons, show a.length + 1 + (p - 1) = a.length + p by omega]
        exact Rat.le_refl
    | .inl (.tree mu δ) =>
      have hw : C.isWideTree (.tree mu δ) = false :=
        Bool.eq_false_iff.2 fun h => absurd ((atMost_query.1 h3).1 h) (by decide)
      have h3 (z) : Asks (S := C.OpenSig) (k z) C.isWideTree 0 := ((atMost_query.1 h3).2 z).mono (by split <;> omega)
      have e : (self (.inl (.tree mu δ))).simulate (world (treeH C H) drawUnif) (s, t, cs) =
          (call (treeH C H) drawUnif (.tree mu δ) s).bind fun r =>
            (after mu δ r.1.1).simulate (world (treeH C H) drawUnif) (r.1.2, t, r.2 ++ cs) := by
        simp only [self, simulate_bind]
        rw [simulate_ask (S := TS C)]
        simp only [world, bind_assoc', pure_bind']
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := h1.1; omega⟩
      rw [e, expect_bind, expect_bind]
      have cr' : (call (treeH C H) drawUnif (.tree mu δ) s).expect (fun z => chosen v cs + y + r * y
          + (2 * (j + 1 : Nat) * r + r * r) * x + cross v cs z.2 ((H (z.1.1.ivpre, mu)).setWidth 128)) ≤
          chosen v cs + (r + 1 : Nat) * y + (2 * j * (r + 1 : Nat) + (r + 1 : Nat) * (r + 1 : Nat)) * x := by
        have := cr mu δ s hw hs v cs j l1 l2
        rw [expect_add, expect_const]
        have := Rat.mul_nonneg (@Levels.nn r) x0
        simp only [Rat.natCast_add] at *
        grind
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 cr')
      rw [← expect_add]
      refine expect_mono_on ((all_call H drawUnif mu δ hs).and ((sized hP H).all drawUnif _ s hw hs)) fun z hz =>
        add_const (world_after hP mu δ z.1.1 hz.1.1 t _) ?_
      · rintro ⟨o, s', t', cs'⟩ ⟨i, u, e, hu⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have ul : u.length ≤ C.W := by
          have := hu.1.length_le; have := offs_length hP; simp [pts] at *; omega
        refine Rat.le_trans (ih o r p (j + 1) s' _ _ a (u ++ v) (h1.2 o) (h2 o) (h3 o) i (fun e he => ?_) (fun e he => ?_)
          (by rw [List.length_append, Nat.mul_succ]; omega)
          (by have := hz.2.2.2.2; rw [flat, List.flatMap_append, List.length_append, Nat.mul_succ]; unfold flat at l2; omega))
          (Rat.add_le_add_left.2 ?_)
        · exact (List.mem_append.1 he).elim (fun h => .inr (List.mem_append_left _ h))
            fun h => (ht e h).imp_right (List.mem_append_right _)
        · obtain ⟨_, _, -, h⟩ := hu.2
          exact (List.mem_append.1 he).elim (fun x => (h e x).1) (hv e)
        · have := st δ _ u v hu hv z.2 hz.2.2.1 hz.1.2 cs
          grind

theorem opened_core (hP : ParamsOK C.P) {B : C.Adv C.OpenSig Bool} {p qs : Nat} (hp : B.Calls p) (hq : B.Asks C.isTree qs)
    (hw : B.Asks C.isWideTree 0) (hK : 2 ≤ K) (hn : qs * C.bStar * C.muBlocks < 2 ^ 128) :
    C.icmProb B (fun E => C.opened (C.treeRealE E) E) ≤ gammaHidden C.bStar C.muBlocks qs *
      (C.icmProb B (C.opened C.treeIdeal) + C.epsHidden K C.nu C.bStar qs p +
      qs * ((if C.P.em then 1 else 2) * C.P.L + 2 * C.W * (K * C.bStar + C.nu) * qs / 2 ^ 128) / 2 ^ C.P.lam)
      + C.deltaK K := by
  have hq' := asks_self (fun _ => rfl) hq
  have hw' := asks_self (fun _ => rfl) hw
  have h2 : (2 * C.bStar / 2 ^ 128 : Rat) ≤ K * C.bStar / 2 ^ 128 :=
    Levels.div (Levels.two _) (Rat.mul_le_mul_of_nonneg_right (Levels.cast hK) Levels.nn)
  have := tree_core hP (calls_self hP hp hq) hq' hw' hK hn
    (X := p * (1 + min (1 : Rat) (qs * C.bStar * (qs * (K * C.bStar / 2 ^ 128))) + qs * C.bStar * (qs * (K * C.bStar / 2 ^ 128)) ^ 2)
      + (qs * ((if C.P.em then 1 else 2) * C.P.L) + qs * qs * (C.W * (K * C.bStar / 2 ^ 128)))) fun H hH => by
    obtain ⟨Φ, h1, h3⟩ := mult_bound drawUnif_ok (sized hP H) (spread hP hH _) h2 hw' hq' (Link.inv_nil H)
    have := main hP hH h1 B qs p 0 [] [] [] [] [] hq hp hw (Link.inv_nil H) (by simp) (by simp) (by simp) (by simp)
    rw [expect_mul_left] at this
    have h4 := Levels.mul (@Levels.nn p) h3
    simp only [eWorld, chosen, lsum_nil, List.length_nil, Nat.zero_add] at *
    grind
  rw [← icmProb_self B _ (fun _ _ => rfl), ← icmProb_self B _ fun _ _ => rfl] at this
  refine Rat.le_trans this (Std.le_of_eq ?_)
  have e : (K * qs * C.bStar / 2 ^ 128 : Rat) = qs * (K * C.bStar / 2 ^ 128) := by grind
  simp only [epsHidden, e, Rat.natCast_add, Rat.natCast_mul, Rat.div_def]
  generalize min (1 : Rat) _ = m
  grind

/-- The constants at `2^64` calls. -/
def numOK (C : Ctx) : Prop :=
  let ρ : Rat := C.P.lam * C.bStar / 2 ^ 128
  2 ≤ C.P.lam ∧ 2 ^ 64 * C.bStar * C.muBlocks < 2 ^ 128 ∧
  1 / (1 - (2 ^ 64 * C.bStar * C.muBlocks : Nat) / 2 ^ 128 : Rat) ≤ 1 + 1 / 2 ^ 45 ∧
  2 + 2 ^ 64 * C.bStar * (2 ^ 64 * ρ) ^ 2 + 2 ^ 64 * ρ + 2 * C.nu * 2 ^ 64 / 2 ^ 128 ≤ 2.0001 ∧
  C.bStar * (2 ^ 64 * ρ) + 2 * C.W * (C.P.lam * C.bStar + C.nu) * 2 ^ 64 / 2 ^ 128 ≤ 1 ∧
  C.deltaK C.P.lam ≤ 1 / 2 ^ C.P.lam

instance : Decidable (numOK C) := by unfold numOK; infer_instance

theorem numOK_faest (s T b) : numOK (faest s T b) := by
  show numOK (faest s (Levels.T0 _) false)
  clear T; cases s <;> decide +kernel

theorem numbers (h : numOK C) {real unif : Rat} {p qs t : Nat} (hu : 0 ≤ unif) (hq : qs ≤ 2 ^ 64) (hp : p ≤ t + C.W)
    (hr : real ≤ gammaHidden C.bStar C.muBlocks qs * (unif + C.epsHidden C.P.lam C.nu C.bStar qs p +
      qs * ((if C.P.em then 1 else 2) * C.P.L + 2 * C.W * (C.P.lam * C.bStar + C.nu) * qs / 2 ^ 128) / 2 ^ C.P.lam)
      + C.deltaK C.P.lam) : real - (1 + 1 / 2 ^ 10) * unif ≤ C.ideal.tree t qs := by
  open Levels in
  obtain ⟨-, n1, n2, n3, n4, n5⟩ := h
  have q : (qs : Rat) ≤ 2 ^ 64 := by exact_mod_cast cast hq
  have g : gammaHidden C.bStar C.muBlocks qs ≤ 1 + 1 / 2 ^ 45 := by
    have a := div (two 128) (cast (Nat.mul_le_mul_right C.muBlocks (Nat.mul_le_mul_right C.bStar hq)))
    have b : ((2 ^ 64 * C.bStar * C.muBlocks : Nat) : Rat) / 2 ^ 128 < 1 := by
      rw [Rat.div_lt_iff (two _), Rat.one_mul]; exact_mod_cast n1
    exact Rat.le_trans (div2 (by decide) Rat.le_refl (by grind) (by grind)) n2
  have e : (C.P.lam * qs * C.bStar / 2 ^ 128 : Rat) = qs * (C.P.lam * C.bStar / 2 ^ 128) := by grind
  have r0 : (0 : Rat) ≤ C.P.lam * C.bStar / 2 ^ 128 := by rw [← Rat.natCast_mul]; exact nd_nonneg _ _
  simp only [epsHidden, e] at hr
  generalize (C.P.lam * C.bStar / 2 ^ 128 : Rat) = ρ at *
  have θ : qs * ρ ≤ 2 ^ 64 * ρ := Rat.mul_le_mul_of_nonneg_right q r0
  have θ0 : 0 ≤ qs * ρ := Rat.mul_nonneg nn r0
  have m2 {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ b) (h' : c ≤ d) : a * c ≤ b * d :=
    Rat.le_trans (mul ha h') (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans hc h'))
  have a1 : qs * C.bStar * (qs * ρ) ^ 2 ≤ 2 ^ 64 * C.bStar * (2 ^ 64 * ρ) ^ 2 :=
    m2 (Rat.mul_nonneg nn nn) (Rat.pow_nonneg θ0) (Rat.mul_le_mul_of_nonneg_right q nn)
      (by have := m2 θ0 θ0 θ θ; grind)
  have a2 : (2 * C.nu * qs / 2 ^ 128 : Rat) ≤ 2 * C.nu * 2 ^ 64 / 2 ^ 128 :=
    div (two _) (mul (Rat.mul_nonneg (by decide) nn) q)
  have a3 : (2 * C.W * (C.P.lam * C.bStar + C.nu) * qs / 2 ^ 128 : Rat) ≤
      2 * C.W * (C.P.lam * C.bStar + C.nu) * 2 ^ 64 / 2 ^ 128 :=
    div (two _) (mul (Rat.mul_nonneg (Rat.mul_nonneg (by decide) nn) (Rat.add_nonneg (Rat.mul_nonneg nn nn) nn)) q)
  have a30 : (0 : Rat) ≤ 2 * C.W * (C.P.lam * C.bStar + C.nu) * qs / 2 ^ 128 := by exact_mod_cast nd_nonneg _ 128
  have a20 : (0 : Rat) ≤ 2 * C.nu * qs / 2 ^ 128 := by exact_mod_cast nd_nonneg _ 128
  have a4 := mul (@nn C.bStar) θ
  have m0 : 0 ≤ min 1 (qs * C.bStar * (qs * ρ)) ∧ min 1 (qs * C.bStar * (qs * ρ)) ≤ 1 := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (@nn qs) (@nn C.bStar)) θ0; grind
  have a10 := Rat.mul_nonneg (Rat.mul_nonneg (@nn qs) (@nn C.bStar)) (Rat.pow_nonneg (n := 2) θ0)
  have a40 := Rat.mul_nonneg (@nn C.bStar) θ0
  have l : (((if C.P.em then 1 else 2) * C.P.L + 1 : Nat) : Rat) = (if C.P.em then 1 else 2) * C.P.L + 1 := by
    split <;> simp
  have l0 : (0 : Rat) ≤ (if C.P.em then 1 else 2) * C.P.L := Rat.mul_nonneg (by split <;> decide) nn
  simp only [ideal, l]
  generalize ((if C.P.em then 1 else 2) * C.P.L : Rat) = y at *
  generalize min 1 (qs * C.bStar * (qs * ρ)) = m at *
  generalize (2 * C.W * (C.P.lam * C.bStar + C.nu) * qs / 2 ^ 128 : Rat) = w at *
  generalize (2 * C.nu * qs / 2 ^ 128 : Rat) = v at *
  generalize qs * C.bStar * (qs * ρ) ^ 2 = u at *
  have b1 : p * (1 + m + u + qs * ρ + v) ≤ (t + C.W : Nat) * 2.0001 := by
    rw [Rat.mul_comm, Rat.mul_comm _ 2.0001]; exact m2 (by grind) nn (by grind) (cast hp)
  have b2 : qs * (C.bStar * (qs * ρ) + w) ≤ qs * 1 := mul nn (by grind)
  have b0 : 0 ≤ p * (1 + m + u + qs * ρ + v) + qs * (C.bStar * (qs * ρ) + w) + qs * y :=
    Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg nn (by grind)) (Rat.mul_nonneg nn (by grind))) (Rat.mul_nonneg nn l0)
  have i0 := Rat.le_of_lt (Rat.inv_pos.2 (two C.P.lam))
  simp only [Rat.div_def _ (2 ^ C.P.lam)] at *
  generalize (2 ^ C.P.lam : Rat)⁻¹ = i at *
  have c1 := Rat.mul_nonneg b0 i0
  have c2 : (p * (1 + m + u + qs * ρ + v) + qs * (C.bStar * (qs * ρ) + w) + qs * y) * i ≤
      (2.0001 * (t + C.W : Nat) + qs * (y + 1)) * i := Rat.mul_le_mul_of_nonneg_right (by grind) i0
  have c3 := Rat.mul_le_mul_of_nonneg_right g (Rat.add_nonneg hu c1)
  grind

end Faest.Ideal.Tree.Open

namespace Faest
open Ideal.Tree.Open in
theorem idealTreeOpened : IdealTreeOpened := fun s T b B p qs hp hq hw => by
  have hP : Ctx.ParamsOK (faest s T b).P := s.paramsOK
  have h := numOK_faest s T b
  refine ⟨fun K hK hn => opened_core hP hp hq hw hK hn, fun h64 t ht => numbers h ?_ h64 ht (opened_core hP hp hq hw h.1
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h64)) h.2.1))⟩
  exact Prog.expect_nonneg _ fun E => by rw [probROM_eq]; exact wp_nonneg _ _ fun _ => ind_nonneg _
end Faest
