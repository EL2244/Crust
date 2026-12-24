import Adaptive.JSim
import Adaptive.JBud
import Adaptive.JCoins
import Moulin.JNum
import Model.AX.Stmt
/-! From the game on the code to the typed game. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat}

/-- The end in the model, after the last program T. -/
noncomputable def endA (Z : Size) (E : Env) {β : Type} (pr : Setup → RWorld K → Prop) (fin : EndA K β) (T : RCA β) (z : ZA K) (b : BK) : PP (Bool × BK) :=
  (playA Z E T z b).bind fun r =>
    (if pr r.1.2.U r.1.2.s then AX.up (fin E r.1.1 r.1.2.U r.1.2.s) else .ret false).via (boxPA codec Z.k Z.r) r.2
theorem endA_eq (U : Setup) (E : Env) {β : Type} (pr) (fin : EndA K β) (B : RAdvA K β) :
    (rprogA U Z.cap Z.n false pr B fin E).via (boxPA codec Z.k Z.r) ({}, {}) = endA Z E pr fin (B E) { U := U } ({}, {}) := by
  unfold rprogA endA playA; rw [via_bind]
theorem endA_bind (E : Env) {α β : Type} (pr) (fin : EndA K β) (T : RCA α) (f : α → RCA β) (z b) :
    endA Z E pr fin (T.bind f) z b = (playA Z E T z b).bind fun r => endA Z E pr fin (f r.1.1) r.1.2 r.2 := by
  unfold endA; rw [playA_bind, bind_bind]
attribute [local irreducible] rprogA in
/-- A family of programs under the law of pads. -/
theorem pads_le (hN : StmtCountA K) (U : Setup) {β : Type} (pr) {fin : EndA K β} (hf : OnlyHA fin) (B : Orc.Pad → RAdvA K β) {a m : Nat}
    (h1 : ∀ pad E, (B pad E).Budget (RCmdA.cost RCmd.isRo 0) a) (h2 : ∀ pad E, (B pad E).Budget (RCmdA.cost RCmd.isMsg 1) m)
    (G : Env → Orc.Pad → PP Bool) (h : ∀ E pad Ω, envLaw.Supp E → Orc.goodPads.Supp pad → (under Ω (G E pad)).E ind ≤
      (under Ω (endA Z E pr fin (B pad E) { U := U } ({}, {}))).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (G E pad) ind) ≤
      rplayA U Z.cap Z.n false pr (fun E => .coin Orc.padLaw fun pad => B pad E) fin (boxRA K codec Z.k Z.r) + ((a + 2 ^ 15 * m : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  generalize hc : ((a + 2 ^ 15 * m : Nat) : Rat) ^ 2 / 2 ^ 512 = c
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (by decide +kernel))
  have one : ∀ E pad, envLaw.Supp E → Orc.goodPads.Supp pad → runP (G E pad) ind ≤
      ((rprogA U Z.cap Z.n false pr (B pad) fin E).out (boxRA K codec Z.k Z.r)).E ind + c := fun E pad hE hp => by
    refine Rat.le_trans (runP_le _ _ _ _ fun Ω => h E pad Ω hE hp) ?_
    rw [← endA_eq, ← unboxA, ← hc]
    exact Rat.le_trans (le_of_eq' (E_add ..)) (Rat.add_le_add_left.2
      (coll_leA codec Z.k Z.r _ _ (hN U Z.cap Z.n false pr _ (B pad) fin E a m hf (h1 pad E) (h2 pad E)).2.1))
  have two : ∀ E, envLaw.Supp E → (Orc.goodPads.E fun pad => runP (G E pad) ind) ≤
      ((rprogA U Z.cap Z.n false pr (fun E => .coin Orc.padLaw fun pad => B pad E) fin E).out (boxRA K codec Z.k Z.r)).Pr id + c := fun E hE => by
    refine Rat.le_trans (E_mono_supp fun pad hp => one E pad hE hp) ?_
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2
      (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => ind_nonneg _) (le_of_eq' ?_)))
    unfold rprogA Dist.Pr
    simp only [out, via, Prog.bind, Prog.run, E_map, E_bind, id]
    rw [E_comm]
  refine Rat.le_trans (E_mono_supp two) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
attribute [local irreducible] endA playA onto in
/-- **The join, for each end.** e commands are left for the last program. -/
theorem to_typed (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) (hW : ∀ d, (W d).Fit) {α β τ : Type} {f} {t₀ : τ}
    {I : Env → Orc.Pad → (Pt → Big) → _} (hI : ∀ E pad Ω, envLaw.Supp E → Orc.goodPads.Supp pad → Beside code room Rep E pad Ω Z.lim f (I E pad Ω) ∧
      I E pad Ω W (start _) t₀ .init {}) (A : AdvA (Cmd XQ) α) {q n e a m : Nat} (l : n + e ≤ Z.n) (h0 : A.Budget (·.cost Cmd.isXof 0) q)
    (h1 : A.Budget (·.cost Cmd.isCall 1) n) (h2 : A.Budget (·.cost Cmd.isMake 0) Z.k) (h3 : A.Budget (·.cost Cmd.isKeyRun 0) Z.r)
    (h4 : A.Budget (·.cost Cmd.isKeygen 0) Z.g) (h5 : A.Budget (·.cost Cmd.isFirst 0) Z.u) (fin : α → State Lang.Store τ → Orc Bool)
    (last : Env → Orc.Pad → α → Shade → RCA β) (pr) {fin' : EndA K β} (hf : OnlyHA fin')
    (hl : ∀ E pad o x, (last E pad o x).Budget (RCmdA.cost RCmd.isRo 0) a ∧ (last E pad o x).Budget (RCmdA.cost RCmd.isMsg 1) m)
    (he : ∀ E pad Ω o w t x h0 z b gs fs u v, envLaw.Supp E → Orc.goodPads.Supp pad → RelA code Rep E pad Ω w x h0 z b gs fs u v → u.le Z.lim →
      u.n + e ≤ Z.n → v ≤ Z.u → I E pad Ω x.W0 w t x.s z.s → (under Ω (onto (askE E pad) (fin o (x.W, w, t)))).E ind ≤
        (under Ω (endA Z E pr fin' (last E pad o x) z b)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (gamePA (over1 f) code W t₀ E pad A fin) ind) ≤
      rplayA (setupOf W) Z.cap Z.n false pr (advLate code room W A last) fin' (boxRA K codec Z.k Z.r) +
        ((q + 2 ^ 32 * n + a + 2 ^ 15 * (2 * n + m) : Nat) : Rat) ^ 2 / 2 ^ 512 := by
  have b := fun pad E => padA_within (room := room) hR.cost W A h0 h1 pad E
  refine pads_le hN _ pr hf (fun pad E => (A.via (redA code room E pad) { W := W, W0 := W }).bind fun r => last E pad r.1 r.2)
    (fun pad E => (b pad E).2.1.bind fun _ => (hl ..).1) (fun pad E => (b pad E).2.2.1.bind fun _ => (hl ..).2) _ fun E pad Ω hE hp => ?_
  rw [gamePA, endA_bind, under_bind, under_bind, setupOf_eq hW]
  exact sim_runA hR hE hp hB (hI E pad Ω hE hp).1 (fun r => (under Ω (onto (askE E pad) (fin r.1 r.2))).E ind)
    (fun r => (under Ω (endA Z E pr fin' (last E pad r.1.1.1 r.1.1.2) r.1.2 r.2)).E fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) e
    (fun o w t x h0 z b gs fs u v => he E pad Ω o w t x h0 z b gs fs u v hE hp) A _ t₀ { W := W, W0 := W } hW _ _ _ _ _ _
    (relA_init hW) (hI E pad Ω hE hp).2 _ _ _ _ _ h1 h2 h3 h4 h5 (by dsimp only; omega) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))

/-- The end of a forgery, where c gives the premise pr unless two answers meet. -/
theorem forged_le {E pad Ω w x h0 z b gs fs u v} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : RelA code Rep E pad Ω w x h0 z b gs fs u v)
    (o : Forgery) {c pr : Prop} [Decidable pr] (hc : c → ¬ Coll b.1.ro → pr) :
    (under Ω (onto (askE E pad) (judge (·.flag) (fun o w => c ∧ w.Born (codeMachine code) o.1.nat ∧ ¬ w.Signed x.W o.1.nat o.2.1.nat) Orc.strict o w))).E ind ≤
      (under Ω ((if pr then AX.up (rforgedA E (forgery o x.s) z.U z.s) else .ret false).via (boxPA codec Z.k Z.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have n : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  simp only [judge, h.rel.flag, Bool.false_eq_true, if_false]
  split
  · next c =>
    obtain ⟨y, hv⟩ := (show NoCoin (Orc.strict o.1.nat o.2.1.nat o.2.2.nat) from
      (verify_noCoin ..).bind fun _ => trivial).gives (oracleOf Ω E pad)
    rw [gives_under (gives_onto (gives_askE Ω E pad) (hv.map _))]
    by_cases e : y = some false
    · subst e; exact Rat.le_trans (le_of_eq' rfl) (E_nonneg _ n)
    obtain ⟨k1, k2⟩ := born h.rel c.2.1
    have one : ∀ x, ind x ≤ (1 : Rat) := fun x => (test_ind id x).2
    split
    · unfold rforgedA rforged
      rw [up_via, if_pos ⟨k1, fun hs => c.2.2 (k2 ▸ h.signed hs)⟩]
      rw [← k2] at hv
      obtain ⟨b', g⟩ := liftB_gives codec Z.k Z.r (strict_gives Ω hE hp _ _ _ hv e) b
      rw [show (forgery o x.s).2.1 = o.2.1.nat from rfl, show (forgery o x.s).2.2 = o.2.2.nat from rfl, gives_under g]
      have := ind_nonneg (decide (Coll b'.1.ro))
      have := one (y != some false)
      simp only [ind, if_true] at *
      grind
    · next hb =>
      rw [via, under_ret, decide_eq_true (Classical.byContradiction fun a => hb (hc c.1 a))]
      exact Rat.le_trans (one _) (by simp [ind])
  · exact Rat.le_trans (le_of_eq' (under_ret Ω false ind)) (E_nonneg _ n)
theorem won_judge {τ : Type} (y) : (fun o (s : State Lang.Store τ) => won (codeMachine code) s.1 s.2.1 y o) = judge (·.2.1.flag) (fun o s =>
    ¬ s.2.1.NoGood s.1 ∧ s.2.1.Born (codeMachine code) o.1.nat ∧ ¬ s.2.1.Signed s.1 o.1.nat o.2.1.nat) y := by
  funext o s; unfold won judge; congr
theorem beside_true {E pad Ω L} {τ : Type} {f} : Beside code room Rep E pad Ω L (τ := τ) f fun _ _ _ _ _ => True :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ => trivial⟩
theorem times_le {m : Nat} (hm : m ≤ 2 ^ 256) {G : Env → Orc.Pad → PP Bool} {y : Rat}
    (h : (envLaw.E fun E => Orc.goodPads.E fun pad => runP (G E pad) ind) ≤ y) :
    fac m * (envLaw.E fun E => Orc.goodPads.E fun pad => runP (G E pad) ind) ≤ 21 / 20 * y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (factor_le hm) (E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _))
    (Rat.mul_le_mul_of_nonneg_left h (by decide +kernel))

theorem advF_within (hR : Refines code room Rep) {A : AdvA (Cmd XQ) Forgery} (h : Within some W A Z ν γ) :
    WithinA (advF code room W A) (Z.q + 2 ^ 32 * Z.n) (Z.q + 2 ^ 32 * Z.n) (2 * Z.n) Z.n := fun E =>
  have b := fun pad => padA_within (room := room) hR.cost W A h.2.2.2.2.1 h.2.2.2.2.2.1 pad E
  ⟨fun pad _ => budget_map (b pad).1 _, fun pad _ => budget_map (b pad).2.1 _, fun pad _ => budget_map (b pad).2.2.1 _,
    fun pad _ => budget_map (b pad).2.2.2 _⟩
theorem join_le (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) {A : AdvA (Cmd XQ) Forgery} (h : Within some W A Z ν γ) :
    chance (stepA (codeMachine code)) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A ≤
      21 / 20 * (rplayA (setupOf W) Z.cap Z.n false BorneA (advF code room W A) rforgedA (boxRA K codec Z.k Z.r) +
        ((Z.q + 2 ^ 32 * Z.n + 2 ^ 16 * Z.n : Nat) : Rat) ^ 2 / 2 ^ 512) + 1 / 2 ^ 278 + ((Z.q + 2 ^ 31 * Z.n + 31 : Nat) : Rat) / 2 ^ 400 := by
  obtain ⟨hW, -, hq, hn, h0, h1, h2, h3, h4, h5⟩ := h
  rw [stepA_eq, won_judge]
  obtain ⟨s1, s2⟩ := strict_leA _ (W, start _, ()) A (·.2.1.flag) (fun o s => ¬ s.2.1.NoGood s.1 ∧ s.2.1.Born (codeMachine code) o.1.nat ∧
    ¬ s.2.1.Signed s.1 o.1.nat o.2.1.nat) (late_budget (over1 fun _ _ _ _ => ()) code _ A hR.cost_le h0 h1 _)
  refine Rat.le_trans s1 (Rat.add_le_add_right.2 (Rat.le_trans (to_ptA _ code W () A (fun d => (hW d).1) _ s2) (Rat.add_le_add_right.2
    (times_le (by omega) ?_))))
  rw [show Z.q + 2 ^ 32 * Z.n + 2 ^ 16 * Z.n = Z.q + 2 ^ 32 * Z.n + 0 + 2 ^ 15 * (2 * Z.n + 0) by omega]
  exact to_typed hR hB hN (fun d => (hW d).1) (fun _ _ _ _ _ => ⟨beside_true, trivial⟩) A (e := 0) (Nat.le_refl _) h0 h1 h2 h3 h4 h5 _ _ BorneA
    (fun E o U s => SK.onlyH_forged (RSigned U) E o s) (fun _ _ _ _ => ⟨trivial, trivial⟩)
    fun E pad Ω o w t x h0 z b gs fs u v hE hp r _ _ _ _ => forged_le hE hp r o fun a c => borneA (r.borne c a)
end Threshold.Moulin
