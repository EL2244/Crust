import Model.PP.ValSem
import Model.PP.Lay
set_option linter.unusedSectionVars false
namespace E2E.PP
open MM.Index hiding nA base
open Lean.Grind MM Fields MM.Packed MM.Packed.Lay Classical
open E2E.PP.Val
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Par} (h : R.Ok) (k : R.pk) (c0 : List Common)
def sgP (σ : Nat → Nat → Bool) (z g : Nat) : FP := if σ z g then 1 else -1
theorem sgP_sq (σ z g) : sgP σ z g * sgP σ z g = 1 := by unfold sgP; split <;> grind
theorem sgP_dec (σ z g) : decide (sgP σ z g = 1) = σ z g := by
  have : (-1 : FP) ≠ 1 := by decide +kernel
  unfold sgP; cases σ z g <;> simp [this]
theorem bts_sgP (σ ι g) : bts R.task (sgP σ) ι g = coinOf R σ ι g := by funext x; simp only [bts, coinOf, sgP_dec]
theorem kitOf_congr (β : Nat → Bool) {r r' : Nat → Nat} (e : ∀ s, s < 2 → r s = r' s) : kitOf β r = kitOf β r' :=
  congrArg (KitDraw.mk _ _) (funext fun s => if c : s < 2 then by rw [if_pos c, if_pos c, e s c] else by rw [if_neg c, if_neg c])

include h k
theorem real : IsReal (layG R c0) := ⟨⟨_, (layG_ok h k c0).1⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem shp : Val.Shape (layG R c0) := shape (layG_ok h k c0).1
theorem kap_eq : R.task.κ = R.kap := (task_eq h k).2.2.1
theorem true_eqs (a : Nat → Nat → FP) (b : Nat → FP) : TrueOn R c0 a b ↔ Eqs (layG R c0) a b := by
  have d : Distinct (fun g => XP.emb (slP g)) (List.range R.kap) := XP.hom.distinct
    (Distinct.of_inj List.nodup_range fun i hi j hj => (sepP h k).slot i (List.mem_range.1 hi) j (List.mem_range.1 hj))
  rw [← true_iff (L := layG R c0) (A := thru R a) (B := Par.upE b)
    (fun n g hg => interp_pt d _ (List.mem_range.2 (kap_eq h k ▸ hg))) fun _ _ => rfl, kap_eq h k]
  rfl
theorem sg_sign {a b} (e : Eqs (layG R c0) a b) {z g : Nat} (hz : z < R.task.R) (hg : g < R.task.κ) :
    sg R.task a z g = sgP (signOf R a) z g := by
  have s := (sg_sq e hz hg).1
  show _ = if decide (sg R.task a z g = 1) then 1 else -1
  by_cases c : sg R.task a z g = 1
  · simp only [c, decide_true, if_true]
  · simp only [c, decide_false, Bool.false_eq_true, if_false]; grind
theorem rel_sign {a b} (e : Eqs (layG R c0) a b) {r : Nat} {s : RelSpec FP} (hs : (layG R c0).SpecOk r s) {g : Nat}
    (hg : g < R.task.κ) : rel R.task a s g = clear (layG R c0) (sgP (signOf R a)) r s g :=
  (rel_clear (shp h k c0) e hs hg).trans (clear_congr (shp h k c0) (fun _ _ hz hg => sg_sign h k c0 e hz hg) hs hg)
theorem bit_clear (σ : Nat → Nat → Bool) {x : Nat} (hx : x < 2 * R.task.G) (g : Nat) :
    clear (layG R c0) (sgP σ) 11 ((layG R c0).fin x) g = Sig.iv (candR R σ x g < 16291530649) := by
  have := sem_bit (real h k c0) (sgP_sq σ) (ι' := x / 2) (c := x % 2) (by omega) (by omega) g
  rwa [Nat.div_add_mod, bts_sgP] at this

theorem outs {a b} (e : Eqs (layG R c0) a b) (u xk yk) (d : BatchDraw) (hsh : ∀ n, n < 3840 → ((d.sh n : Nat) : FP) = b (oS R.task + n))
    (hx : d.x = (partOf rowL.p1 (signsAt R (signOf R a) false), partOf rowL.p2 (signsAt R (signOf R a) true)))
    (hr : ∀ x, (R.candP c0 x).isSome → d.nonceKit x = kitOf (coinOf R (signOf R a) (x / R.kap) (x % R.kap))
      fun s => candR R (signOf R a) (2 * (x / R.kap) + s) (x % R.kap))
    (hX : ∀ n, R.inX n → ((d.ex (n - xb) : Nat) : FP) = b (oX R.task + R.xNo n)) (n : Nat) :
    (R.outP c0 b u).p n = (newB R.f R.K (fun x => (R.candP c0 x).isSome) R.inX xk yk d).p n := by
  have sp := shp h k c0
  have K := (K_eq h k).1
  have κ := kap_eq h k
  have nc : ∀ x m, x < R.K → m < 3840 → ncV (layG R c0) b (R.task.crd x m).1 (R.task.crd x m).2 = (d.nonce x m : FP) :=
    fun x m x1 m1 => by
      have hp : (R.task.crd x m).1 < R.task.b := R.task.crd_lt (K ▸ x1) m1
      have hg := R.task.crd_slot_lt x m
      rw [← e.non _ hp _ hg, rel_sign h k c0 e (sp.non _) hg, sem_nonce (real h k c0) (sgP_sq _) (K ▸ x1) m1, BatchDraw.nonce, hx]
      simp only [sgP_dec]; rfl
  simp only [newB, Par.outP]
  by_cases c : n < 3840
  · rw [if_pos c, if_pos c, hsh n c]
  rw [if_neg c, if_neg c]
  by_cases c' : xb ≤ n
  · rw [if_pos c', if_pos c']
    split
    · exact (hX n ‹_›).symm
    · rfl
  rw [if_neg c', if_neg c']
  obtain ⟨x, ex⟩ : ∃ x, (n - 3840) / 4734 = x := ⟨_, rfl⟩
  obtain ⟨m, em, hm⟩ : ∃ m, (n - 3840) % 4734 = m ∧ m < 4734 := ⟨_, rfl, Nat.mod_lt _ (by omega)⟩
  simp only [ex, em]
  clear ex em
  by_cases m2 : m < 4488
  · rw [if_pos m2, if_pos m2]
    by_cases x1 : x < R.K
    · rw [if_neg (not_not_intro x1), if_neg (not_not_intro x1)]
      by_cases m1 : m < 3840
      · rw [if_pos m1, if_pos m1, ← nc x m x1 m1]
        simp only [Layout.ncA, Aff.fn, lsum_cons, lsum_nil, ncV]
        show _ = b (R.task.un (R.task.n6 (R.lay c0).live _) _) + _
        grind
      rw [if_neg m1, if_neg m1, ← sem_u (L := layG R c0) (b := b) rfl (K ▸ x1) (by omega) (fun y => (d.nonce x y : FP))
        (fun j => (d.sh j : FP)) (fun y hy => nc x y x1 hy) fun j hj => (hsh j hj).symm, e.u _ (by omega)]
      rfl
    · rw [if_pos x1, if_pos x1]
  rw [if_neg m2, if_neg m2]
  rcases Option.eq_none_or_eq_some (R.candP c0 x) with hc | ⟨t, hc⟩
  · simp [hc]
  have x1 : x < nKit R.K ∧ t = 2 * (x / R.kap) := by
    have hc' := hc
    unfold Par.candP Par.T at hc'
    simp only [] at hc'
    split at hc'
    · rename_i y; exact ⟨y.1, (Option.some.inj hc').symm⟩
    · cases hc'
  have hg : x % R.kap < R.task.κ := κ ▸ Nat.mod_lt _ (κ ▸ R.task.κ_pos)
  have hι : x / R.kap < R.task.G := by rw [← κ]; exact div_lt_of_lt_mul' (by have := R.task.coverT; rw [K] at this; omega)
  simp only [hc, Option.isSome_some, _root_.not_true, if_false]
  have td : ∀ j, 2 * R.task.G ≤ j → j < 248 * R.task.G → ((R.lay c0).tdA j (x % R.kap)).fn (fun m _ => b m) 0
      = clear (layG R c0) (sgP (signOf R a)) 11 ((layG R c0).fin j) (x % R.kap) := fun j h1 h2 => by
    rw [← rel_sign h k c0 e (sp.fin j) hg, e.fin j h2 _ hg, tdV, Layout.tdA, if_neg (by omega), if_neg (by omega)]
    simp only [Aff.fn, lsum_cons, lsum_nil]
    show _ = _ + (R.lay c0).word j _
    grind
  have tu : d.nonceKit x = kitOf (coinOf R (signOf R a) (x / R.kap) (x % R.kap)) (wordR (coinOf R (signOf R a) (x / R.kap) (x % R.kap))) := by
    rw [hr x (by rw [hc]; rfl)]
    exact kitOf_congr _ fun s hs => by
      rw [candR, show (2 * (x / R.kap) + s) / 2 = x / R.kap by omega, show (2 * (x / R.kap) + s) % 2 = s by omega]
  obtain ⟨_, rfl⟩ := x1
  rw [td _ (by omega) (by omega), tu]
  by_cases m3 : (m - 4488) % 123 = 0
  · have := sem_er (real h k c0) (sgP_sq (signOf R a)) hι (c := (m - 4488) / 123) (by omega) (x % R.kap)
    rw [bts_sgP] at this
    rw [if_pos m3, ← this]
    exact congrArg (fun j => clear (layG R c0) (sgP (signOf R a)) 11 ((layG R c0).fin j) (x % R.kap)) (by omega)
  · have := sem_cell (real h k c0) (sgP_sq (signOf R a)) hι (c := (m - 4488) / 123) (j := (m - 4488) % 123 - 1) (by omega) (by omega)
      (x % R.kap)
    rw [bts_sgP] at this
    rw [if_neg m3, ← this]
    exact congrArg (fun j => clear (layG R c0) (sgP (signOf R a)) 11 ((layG R c0).fin j) (x % R.kap)) (by omega)

theorem valSpec : StVal R := fun t c0 s => by
  have sp := shp h k c0
  have κ := kap_eq h k
  have pl := places R.task
  have te := true_eqs h k c0
  have dr : R.pDrawOk (R.pDraw c0).1 (R.pDraw c0).2 := by
    have w := (s.tests 1 (by omega)).2.1
    unfold Par.pDraw
    revert w
    cases (c0.getD 1 .nil).word <;> intro w <;> simp only [Par.WordP] at w
    · simp at w
    · omega
    · simp only [if_pos w.2]; exact w.2
    · omega
    · omega
  refine ⟨{
    ext := fun a b b' tr hb => (te _ _).2 (eqs_ext sp ((te a b).1 tr) hb)
    live := ⟨(live_ok R c0).1, dr, fun a ha => (live_ok R c0).2 a ((K_eq h k).1 ▸ ha)⟩
    bits := fun a b tr x hx g hg => ?_
    mkS := fun a _ σ _ => mkS (layG R c0) a (sgP σ)
    mkW := fun _ b σ sh => mkW (layG R c0) b (sgP σ) sh
    mk_true := fun a b σ sh tr hb => ?_
    unique := fun a b a' b' tr tr' sr sn sh fS fW => ?_
    outs := fun a b u xk yk d tr => outs h k c0 ((te a b).1 tr) u xk yk d }⟩
  · have e := (te a b).1 tr
    have hg' : g < R.task.κ := κ ▸ hg
    rw [← bit_clear h k c0 _ hx, ← rel_sign h k c0 e (sp.fin x) hg', e.fin x (by omega) g hg', tdV, if_pos hx]; rfl
  · obtain ⟨e1, e2⟩ := mk_eqs sh sp ((te a b).1 tr) (sgP_sq σ) fun j hj g hg =>
      (bit_clear h k c0 σ hj g).trans (hb j hj g (κ ▸ hg)).symm
    refine ⟨(te _ _).2 e1, ⟨fun n hn => mkS_hi _ _ _ (by have := hn.1; omega), fun n hn => mkW_hi _ _ _ sp (by have := hn.1; omega)⟩,
      fun n g hn hg => ?_, fun g hg => mkW_sh _ _ _ sp hg, fun n g hn _ => mkS_free _ _ _ hn.1 hn.2 g,
      fun n hn => hn.elim (fun hn => mkW_free _ _ _ sp hn.1 fun r j g u hg => hn.2 r j g u (κ ▸ hg)) fun hn => mkW_hi _ _ _ sp hn.1⟩
    exact (congrArg (fun y : FP => decide (y = 1)) (e2 n g hn (κ ▸ hg))).trans (sgP_dec σ n g)
  · have e := (te a b).1 tr
    have e' := (te a' b').1 tr'
    obtain ⟨u1, u2⟩ := unique sp e e' (fun n x y => sr.1 n ⟨x, y⟩) (fun n x y => sr.2 n ⟨x, y⟩)
      (fun z g hz hg => by rw [sg_sign h k c0 e hz hg, sg_sign h k c0 e' hz hg, sgP, sgP, sn z g hz (κ ▸ hg)]) sh
      (fun n g h1 h2 hg => fS n g ⟨h1, h2⟩ (κ ▸ hg)) fun n h1 h2 => fW n (.inl ⟨h1, fun r j g u hg => h2 r j g u (κ ▸ hg)⟩)
    exact ⟨fun n g hn hg => hn.elim (fun x => u1 n g x (κ ▸ hg)) fun x => congrFun (sr.1 n x) g,
      fun n hn => hn.elim (fun x => if y : n < oX R.task then u2 n y else fW n (.inr ⟨by omega, x⟩)) (sr.2 n)⟩

end E2E.PP
