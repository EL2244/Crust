import Model.SC.Main
import Model.SO.Wide
namespace E2E.RO
open Classical Skel Skel.Dist Skel.Prog E2E E2E.SK E2E.Fig E2E.RO.Open E2E.SC
variable {K : Kem1}

def CWithin {α : Type} (A : CAdv K α) (qH qR qM qA : Nat) : Prop :=
  ∀ E, Budget (CCmd.cost RCmd.isHash) (A E) qH ∧ Budget (CCmd.cost RCmd.isRo) (A E) qR ∧ Budget (CCmd.cost RCmd.isMsg) (A E) qM ∧
    Budget (CCmd.cost RCmd.isKeyed) (A E) qA
theorem CWithin.timed {α : Type} {A : CAdv K α} {qH qR qM qA : Nat} (h : CWithin A qH qR qM qA) (C : Clock) :
    RWithin (timed C A) qH qR qM qA := fun E =>
  ⟨budget_timed C _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) _ _ _ (h E).1,
   budget_timed C _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) _ _ _ (h E).2.1,
   budget_timed C _ (fun _ _ _ _ _ _ => rfl) (fun q _ e => by cases q <;> first | exact Nat.le_refl _ | cases e) _ _ _ (h E).2.2.1,
   budget_timed C _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) _ _ _ (h E).2.2.2⟩
/-- The adversary B without its second output. -/
def drop2 {α β : Type} (B : RAdv K (α × β)) : RAdv K α := fun E => (B E).map (·.1)
theorem RWithin.drop2 {α β : Type} {B : RAdv K (α × β)} {qH qR qM qA : Nat} (h : RWithin B qH qR qM qA) : RWithin (drop2 B) qH qR qM qA :=
  fun E => ⟨(h E).1.bind (m := 0) fun _ => trivial, (h E).2.1.bind (m := 0) fun _ => trivial, (h E).2.2.1.bind (m := 0) fun _ => trivial,
    (h E).2.2.2.bind (m := 0) fun _ => trivial⟩
/-- The end fin under the test pr of the clock's state. -/
noncomputable def under {α : Type} (pr : CSt → Prop) (fin : Env → α → RWorld K → BP K Bool) : Env → α × CSt → RWorld K → BP K Bool :=
  fun E o s => if pr o.2 then fin E o.1 s else .ret false
theorem OnlyH.under {α : Type} {fin : Env → α → RWorld K → BP K Bool} (h : OnlyH fin) (pr : CSt → Prop) : OnlyH (under pr fin) :=
  fun E o s => by unfold RO.under; split; exact h E _ _; trivial

def Clocked (K : Kem1) (simR : SimR K) (simS : SimS K) (v : Forger → Rat) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (m : Dated) (C : Clock), 0 < C.per → ∀ (gap : Bool) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ →
  ∀ qH qR qM qA : Nat, cap.blk ≤ N → c.np ≤ 2 ^ 120 → qH ≤ 2 ^ 128 → qM ≤ 2 ^ 82 →
    let S := boxSys K cd c.nk c.cm
    (∀ named (A : CAdv K _) exc, exc = RSigned U ∨ exc = RLevel1 U ∨ (exc = RLevel4 U ∧ named = true) → CWithin A qH qR qM qA →
      cplay m C U cap c.np named A (rforged exc) S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simR cd U cap c.np c.nk c.cm named (clocked C A)) (forged (Signed (wide U cap)))) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c named gap (timed C A) (cfin m C U (rforged exc)) δ γ qR qM qA) ∧
    (∀ A : CAdv K _, CWithin A qH qR qM qA → cplay m C U cap c.np false A rguessed S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simS cd U cap c.np c.nk c.cm (clocked C A)) guessed) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c false gap (timed C A) (cfin m C U rguessed) δ γ qR qM qA) ∧
    ∀ named (A : CAdv K _), CWithin A qH qR qM qA → cplay m C U cap c.np named A rkeyed S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (keyToForge (simR cd U cap c.np c.nk c.cm named (clocked C A)))
          (forged (Signed (wide U cap)))) + a + seedLoss cap (qH + 600 * qM + 3) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c named gap (timed C A) (cfin m C U rkeyed) δ γ qR qM qA
/-- The premise in time for open descriptions: it is asked of the fit committees. -/
def FitIn (m : Dated) (C : Clock) (W : Nat → Cmt) (c : CSt) : Prop := ∀ d, (W d).Fit2 → m.holds C (W d) d c
def ClockedW (K : Kem1) (simR : SimR K) (simS : SimS K) (v : Forger → Rat) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (m : Dated) (C : Clock), 0 < C.per → ∀ (gap : Bool) (cd : Codec) (W : Nat → Cmt) (cap : Caps) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ →
  ∀ qH qR qM qA : Nat, cap.blk ≤ N → c.np ≤ 2 ^ 120 → qH ≤ 2 ^ 128 → qM ≤ 2 ^ 82 →
    let U := fitted W; let S := boxSys K cd c.nk c.cm; let pr := FitIn m C W
    (∀ named (A : CAdv K _) e e', WExc W named e e' → CWithin A qH qR qM qA → let B := filtered W (timed C A)
      wplay W cap c.np named (fun _ => True) (timed C A) (under pr (rforged e)) S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simR cd U cap c.np c.nk c.cm named (drop2 B)) (forged (Signed (wide U cap)))) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c named gap B (under pr (rforged e')) δ γ qR qM qA) ∧
    (∀ A : CAdv K _, CWithin A qH qR qM qA → let B := filtered W (timed C A)
      wplay W cap c.np false (fun _ => True) (timed C A) (under pr rguessed) S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simS cd U cap c.np c.nk c.cm (drop2 B)) guessed) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c false gap B (under pr rguessed) δ γ qR qM qA) ∧
    ∀ named (A : CAdv K _), CWithin A qH qR qM qA → let B := filtered W (timed C A)
      wplay W cap c.np named (fun _ => True) (timed C A) (under pr rkeyed) S ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (keyToForge (simR cd U cap c.np c.nk c.cm named (drop2 B)))
          (forged (Signed (wide U cap)))) + a + seedLoss cap (qH + 600 * qM + 3) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c named gap B (under pr rkeyed) δ γ qR qM qA
/-- Clock and filter keep the counts of the adversary. With Calls and KemCalls this counts the calls of the solvers. -/
def KeepsC (K : Kem1) : Prop := ∀ (C : Clock) (α : Type) (A : CAdv K α) (qH qR qM qA : Nat), CWithin A qH qR qM qA →
  RWithin (timed C A) qH qR qM qA ∧ RWithin (clocked C A) qH qR qM qA ∧
    ∀ W, RWithin (filtered W (timed C A)) qH qR qM qA ∧ RWithin (drop2 (filtered W (timed C A))) qH qR qM qA
def FinalC (K : Kem1) (simR : SimR K) (simS : SimS K) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  (Clocked K simR simS succKL H N κ a ∧ Clocked K simR simS hard H N κ a) ∧
    (ClockedW K simR simS succKL H N κ a ∧ ClockedW K simR simS hard H N κ a) ∧ KeepsC K ∧ Calls K simR simS H ∧ KemCalls K

theorem filt_fil (W : Nat → Cmt) {α : Type} (T : Prog (RCmd K) (RAns K) α) : filt W T = fil (Pass W) T := by
  induction T with
  | ret x => rfl
  | ask q k ih => simp only [filt, fil, ih]
  | coin d k ih => simp only [filt, fil, ih]
section
variable {simR : SimR K} {simS : SimS K} (H2 : Hops2 K simR simS) {v : Forger → Rat} (hv : ∀ B, succKL B ≤ v B) {H : AnaL} (hH : H.Holds)
  {N : Nat} {κ a : Rat} (T : Tier H N κ a)
include H2 hv hH T
attribute [local irreducible] rplay in
theorem bounds (gap cd U cap) (c : Caps2) {δ γ} (g : K.toKem.Good δ γ) {qH qR qM qA : Nat} (hn : cap.blk ≤ N) (hp : c.np ≤ 2 ^ 120)
    (_ : qH ≤ 2 ^ 128) (_ : qM ≤ 2 ^ 82) (pr : CSt → Prop) (ok : {α : Type} → RAdv K (α × CSt) → Prop)
    (le : ∀ named {α : Type} (B : RAdv K (α × CSt)) fin, ok B →
      rplay U cap c.np named (fun _ => True) B (under pr fin) (boxISys K cd c.nk c.cm true false) ≤
        rplay U cap c.np named (Borne U) (drop2 B) fin (boxISys K cd c.nk c.cm true false)) :
    (∀ named (B : RAdv K _) exc, exc = RSigned U ∨ exc = RLevel1 U ∨ (exc = RLevel4 U ∧ named = true) → ok B → RWithin B qH qR qM qA →
      rplay U cap c.np named (fun _ => True) B (under pr (rforged exc)) (boxSys K cd c.nk c.cm) ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simR cd U cap c.np c.nk c.cm named (drop2 B)) (forged (Signed (wide U cap)))) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c named gap B (under pr (rforged exc)) δ γ qR qM qA) ∧
    (∀ B : RAdv K _, ok B → RWithin B qH qR qM qA → rplay U cap c.np false (fun _ => True) B (under pr rguessed) (boxSys K cd c.nk c.cm) ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (simS cd U cap c.np c.nk c.cm (drop2 B)) guessed) + a +
          seedLoss cap (qH + 600 * qM) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c false gap B (under pr rguessed) δ γ qR qM qA) ∧
    ∀ named (B : RAdv K _), ok B → RWithin B qH qR qM qA →
      rplay U cap c.np named (fun _ => True) B (under pr rkeyed) (boxSys K cd c.nk c.cm) ≤
        cap.kg * (κ * v (forger (wide U cap) cap H false (keyToForge (simR cd U cap c.np c.nk c.cm named (drop2 B)))
          (forged (Signed (wide U cap)))) + a + seedLoss cap (qH + 600 * qM + 3) (2 ^ 18 * qM)) +
        cap.run * (1 / 2 ^ 249) + storeLoss (fun _ => True) cd U cap c named gap B (under pr rkeyed) δ γ qR qM qA :=
  have R := fun named => H2.ref cd U cap c.np c.nk c.cm named hp
  have h1 : qH + 600 * qM + 3 ≤ 2 ^ 128 + 2 ^ 127 := by omega
  have h2 : 2 ^ 18 * qM ≤ 2 ^ 100 := by omega
  ⟨fun named B exc he o hA => by
    have w := fun E => (R named).2.2 _ (drop2 B) E qH qM (hA.drop2 E).1 (hA.drop2 E).2.2.1
    refine add_left_le (to_store H2 gap _ cd U cap c named g B _ ((onlyH_forged exc).under pr) hA) (Rat.le_trans (le named B _ o)
      (Rat.le_trans ?_ (Rat.le_trans ((R named).1 _) (zero_loss hv T hn (by omega) h2 (unforgeable (wide U cap) cap hH false _ w).1))))
    rcases he with e | e | ⟨e, e'⟩ <;> subst e
    · exact Rat.le_refl
    · exact (H2.rl cd U cap c.np c.nk c.cm _ _).1 named
    · subst e'; exact (H2.rl cd U cap c.np c.nk c.cm _ _).2,
   fun B o hA =>
    have S := H2.refS cd U cap c.np c.nk c.cm (drop2 B) hp
    have w := fun E => S.2 E qH qM (hA.drop2 E).1 (hA.drop2 E).2.2.1
    add_left_le (to_store H2 gap _ cd U cap c false g B _ (onlyH_guessed.under pr) hA) (Rat.le_trans (le false B _ o) (Rat.le_trans S.1
      (zero_loss hv T hn (by omega) h2 (bounded_of hH fun _ => share_bound hops hH (wide U cap) cap _ (fun E => (w E).1) fun E => (w E).2)))),
   fun named B o hA =>
    have w := fun E => (R named).2.2 _ (drop2 B) E qH qM (hA.drop2 E).1 (hA.drop2 E).2.2.1
    add_left_le (to_store H2 gap _ cd U cap c named g B _ (onlyH_keyed.under pr) hA) (Rat.le_trans (le named B _ o)
      (Rat.le_trans ((R named).2.1 _) (zero_loss hv T hn h1 h2
        (bounded_of hH fun _ => key_bound hops hH (wide U cap) cap hopKey _ (fun E => (w E).1) fun E => (w E).2))))⟩
theorem clockedOf : Clocked K simR simS v H N κ a := fun m C hC gap cd U cap c _ _ g _ _ _ _ h1 h2 h3 h4 =>
  have b := bounds H2 hv hH T gap cd U cap c g h1 h2 h3 h4 (fun x => ∀ d, m.holds C (U.com d) d x) (fun B => ∃ A, B = timed C A)
    fun named _ B fin ⟨A, e⟩ => by
      have := timed_le (U := U) (named := named) cd cap c.np c.nk c.cm m hC (pass := fun _ => True) (fun _ n => absurd trivial n) A fin
        (fun x => ∀ d, m.holds C (U.com d) d x) fun _ _ _ _ _ _ y _ => y _
      simp only [fil_true] at this
      rw [e]; exact this
  ⟨fun named A exc he hA => b.1 named _ exc he ⟨A, rfl⟩ (hA.timed C), fun A hA => b.2.1 _ ⟨A, rfl⟩ (hA.timed C),
   fun named A hA => b.2.2 named _ ⟨A, rfl⟩ (hA.timed C)⟩
attribute [local irreducible] wplay rplay in
theorem clockedW : ClockedW K simR simS v H N κ a := fun m C hC gap cd W cap c _ _ g _ _ _ _ h1 h2 h3 h4 =>
  have b := bounds H2 hv hH T gap cd (fitted W) cap c g h1 h2 h3 h4 (FitIn m C W) (fun B => ∃ A, B = filtered W (timed C A))
    fun named _ B fin ⟨A, e⟩ => by
      have := timed_le (U := fitted W) (named := named) cd cap c.np c.nk c.cm m hC (pass := Pass W)
        (fun q n => by cases q <;> first | exact absurd trivial n | exact .inl ⟨_, _, _, _, _, rfl⟩ | exact .inr ⟨_, _, rfl⟩) A fin
        (FitIn m C W) fun _ _ _ _ _ _ y z => by rw [fitted_com z.2.1.1]; exact y _ z.2.1.1
      simp only [← filt_fil] at this
      rw [e]; exact this
  have o : ∀ named {α : Type} (A : CAdv K α) (f f' : Env → α → RWorld K → BP K Bool),
      (∀ E x s, WInv W s → f E x s = f' E x s ∨ f E x s = .ret false) →
      wplay W cap c.np named (fun _ => True) (timed C A) (under (FitIn m C W) f) (boxSys K cd c.nk c.cm) ≤
        rplay (fitted W) cap c.np named (fun _ => True) (filtered W (timed C A)) (under (FitIn m C W) f') (boxSys K cd c.nk c.cm) :=
    fun named _ A f f' h => wplay_le cap c.np named _ _ (fun _ _ _ => trivial) _ _ fun E x s I => by
      unfold under; split
      · exact h E _ s I
      · exact .inl rfl
  ⟨fun named A e e' x hA => by
    have hB := (hA.timed C).filtered W
    rcases x with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, n⟩
    · exact Rat.le_trans (o named A _ _ fun E x s I => forged_cases E x s (signed_back I)) (b.1 named _ _ (.inl rfl) ⟨A, rfl⟩ hB)
    · exact Rat.le_trans (o named A _ _ fun E x s I => forged_cases E x s (level1_back I)) (b.1 named _ _ (.inr (.inl rfl)) ⟨A, rfl⟩ hB)
    · exact Rat.le_trans (o named A _ _ fun E x s I => forged_cases E x s (level4_back I)) (b.1 named _ _ (.inr (.inr ⟨rfl, n⟩)) ⟨A, rfl⟩ hB),
   fun A hA => Rat.le_trans (o false A _ _ fun _ _ _ _ => .inl rfl) (b.2.1 _ ⟨A, rfl⟩ ((hA.timed C).filtered W)),
   fun named A hA => Rat.le_trans (o named A _ _ fun _ _ _ _ => .inl rfl) (b.2.2 named _ ⟨A, rfl⟩ ((hA.timed C).filtered W))⟩
end

theorem givenC {simR : SimR K} {simS : SimS K} (hD : StmtDraw K) (hB : StmtBox K) (hR : StmtRef K simR) (hS : StmtRefS K simS)
    {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (T : Tier H N κ a) : FinalC K simR simS H N κ a :=
  have h : Hops2 K simR simS := ⟨hD, hB, hopGood K, hopRL K, hR, hS⟩
  ⟨⟨clockedOf h (fun _ => Rat.le_refl) hH T, clockedOf h hopKL hH T⟩, ⟨clockedW h (fun _ => Rat.le_refl) hH T, clockedW h hopKL hH T⟩,
   fun C _ _ _ _ _ _ w => ⟨w.timed C, (w.timed C).drop2, fun W => ⟨(w.timed C).filtered W, ((w.timed C).filtered W).drop2⟩⟩,
   calls hR hS H, kemCalls K⟩

theorem window_nil (U : Setup) (d Λ : Nat) : Window (U.com d) d Λ [] := fun _ => by
  have b := (U.fit d).2.2.2; have t := (U.fit d).1
  have f : (U.com d).f = ((U.com d).T - 1) / 2 := rfl
  rw [List.filter_congr (q := (U.com d).cor) fun i _ => by simp]; omega
end E2E.RO
