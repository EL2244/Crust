import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Proof.Math.Quantum.AimCore
import Sylvanite.Proof.Math.Quantum.AimCount
import Sylvanite.Proof.Math.Quantum.AimList
import Sylvanite.Proof.Math.Quantum.SeekClaims
import Sylvanite.Proof.Math.Quantum.SimCost
import Sylvanite.Proof.Math.Quantum.ThinExt
/-! Pseudorandomness and password guessing with reductions on two lists. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding Sylvanite.Cost
open Quantum hiding hon
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {α : Type}

theorem QSim.Cheap.mapLeak {Leak Leak'} {X : QSim (RB Bytes Block) (RB Bytes Block) M Leak} {u}
    (h : X.Cheap u) (f : Leak → Leak') : (X.mapLeak f).Cheap u := by
  have w : ∀ {w r b a g c}, X.Works w r b a g c → (X.mapLeak f).Works w r b a g c := fun h =>
    ⟨h.wake, h.query, fun
      | .inl q, s => h.call (.inl q) s
      | .inr q, s => ⟨(h.call (.inr q) s).1.map _,
          Ends.bind (h.call (.inr q) s).2 fun _ e => .pure _ e⟩⟩
  obtain ⟨a, r, b, c⟩ := h
  exact ⟨a.mapLeak f, r, w b, fun v => w (c v)⟩

theorem Setting.PrfKit.Calm.thin {κ : T.PrfKit} {cc cv} (h : κ.Calm cc cv) {E : (C.suite N).cl.Thin}
    (hE : ∀ u, E.Implements (κ.X u)) (π phys) : (κ.swap π (fun _ => E.qext _ _ _) phys).Calm cc cv :=
  have ⟨a, _, _, _, b, c, d, e⟩ := h
  ⟨a, _, _, _, b, c, d, fun u ctx M _ _ A H j n m h₁ h₂ h₃ h₄ k s L W =>
    (e u ctx M A H j n m h₁ h₂ h₃ h₄ k s L W).trans_eq (by rw [E.pr_qext (hE u)])⟩

namespace Setting.PrfKit
variable (κ : T.PrfKit) (ρ E Y c pub) (κ₁ : ∀ u, (regE T E (u + 1) M).D ↪ K₁)
  (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂)

/-- The searches on `B` are those on lists, and their resources. -/
def Listed {G RG β} (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) (A : (Qrom M).Adv G RG β)
    (V o e : ℕ) : Prop :=
  (∀ two (m : ℕ+), κ.Stops ρ E Y c pub u B two m
    (expRun T E ρ (standIn κ.π) (κ₁ u) (κ₂ u) V (T.restS B) two m)) ∧
  (T.thin ρ E Y c pub).FrugalM T κ.π (.plain T) u (T.restS B) A V o e

open Classical in
/-- `four` on the runs in which all keys were made. -/
noncomputable def fourMade (u : ℕ) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) (W : α → Prop) : ℝ≥0∞ :=
  Ex (phase T (u + 1)) fun o => if Distinct (u + 1) o.1 ∧ failed (u + 1) o.1 = [] then
    Ex (PMF.uniformOfFintype _) fun Z => val4Z T (κ.X (u + 1)) (Par.real T (standIn κ.π) (κ.points _))
      (T.restFrom [] B) o.1 (fun r => if (κ.X (u + 1)).ok r.2 ∧ W r.1 then 1 else 0) Z o.2 else 0

theorem four_le_made {u} (hf : Pr (phase T (u + 1)) (fun o => failed (u + 1) o.1 ≠ []) ≤
      (u + 1 : ℕ) * (1 / 2 ^ 230)) (B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α) (W) :
    rt (κ.four u B W) ≤ rt (κ.fourMade u B W) + rt (u + 1 : ℕ) / 2 ^ 115 := by
  classical
  have a : κ.four u B W ≤ κ.fourMade u B W +
      Pr (phase T (u + 1)) (fun o => failed (u + 1) o.1 ≠ []) := by
    rw [pr_eq_ex, fourMade, ← ex_add]
    refine ex_mono _ fun o _ => ?_
    by_cases e : failed (u + 1) o.1 = []
    · simp only [e, and_true]; exact le_self_add
    · refine le_add_left (le_trans ?_ (if_pos e).ge)
      split_ifs
      · exact ex_le_of_le _ fun Z _ => ex_le_of_le _ fun _ _ => by
          beta_reduce; split_ifs <;> simp
      · exact zero_le
  refine (rt_mono a).trans ((rt_add_le ..).trans (add_le_add le_rfl ?_))
  refine (rt_le_pow (rt (u + 1 : ℕ)) 1 230 115 0 (hf.trans_eq ?_) (by norm_num) rfl).trans_eq
    (div_eq_mul_inv ..).symm
  rw [rt_sq, one_mul, one_div]

variable {ρ E Y c pub} [Nonempty (Fin (C.suite N).P.m)] {K b b' : ℕ} (h : κ.Ready ρ E Y c pub K b)
  {Leak : Type} (f : ℕ → Leak) (good)
include h

theorem Ready.guessing (hs : ∀ g p A n u V, Within A Pw.srvCalls Pw.cliCalls n → n.key = u + 1 →
      Calls A (Pw.wLoose g p) 0 → n.work + 2 ^ 11 * n.session ≤ V → κ.Listed ρ E Y c pub κ₁ κ₂ u
        (pwPlain T.sim g (upA T.β.lower askStr (seeing (Pw.relabel f) A))) A V n.ops n.eval) :
    (T.thin ρ E Y c pub).Guessing T κ.π κ₁ κ₂
      (((T.sch.lower T.β.lower).mapLeak f).play good (Qrom M)) ⟨K, b, b'⟩ f := by
  intro g p A n q u e l V a hq hu he wl hl w
  obtain ⟨_, _, hp, hX, hκ⟩ := h.calm
  obtain ⟨s, t⟩ := hs g p A n u V a hu hl w
  refine ⟨(Scheme.pwAdv_mapLeak _ f g p A).trans_le ?_, t⟩
  dsimp only
  have sh := t.short_aim hq (h := l) (by simp only [Count.aim] at wl; omega) κ₁ κ₂
  obtain ⟨qa, h₁, h₂⟩ := aim_pw h.outer (a.seeing (Pw.relabel f)) hq.seeing g p
  rw [Thin.dist, sh, sh, Thin.stops, Thin.stops, ← hu]
  rw [pwPlain_eq (M := T.qmodel M) T.sim (.upA (hl.seeing _))] at s ⊢
  exact κ.guess_aim h.outer hp hX h.key hκ h.tight h.simKey good (a.seeing _) hu he (h₂ []) (h₁.trans wl) w (s _ _) (s _ _)

theorem Ready.pseudorandom {X : ℕ → ℕ → QSim (TR C N) (RB Bytes Block) (regS C N M) ℕ}
    (hS : ∀ u V, (X u V).Steady) (hT : ∀ u V, (T.thinOuter (u + 1) (X u V)).Cheap (u + 1))
    (hf : ∀ u, Pr (phase T (u + 1)) (fun o => failed (u + 1) o.1 ≠ []) ≤ (u + 1 : ℕ) * (1 / 2 ^ 230))
    (hi : ∀ (A : (Qrom M).Adv Srv (Srv.Ans ℕ) Bool) u V, Calls A Srv.wKey (u + 1) → Aims A V →
      ∀ W, κ.fourMade u (upA T.β.lower askStr A) W ≤
        Pr ((T.sch.lower T.β.lower).ideal (T.thinOuter (u + 1) (X u V)).simulator A) W)
    (hs : ∀ (A : (Qrom M).Adv Srv (Srv.Ans Leak) Bool) n u V, AtServers A n → n.key = u + 1 →
      n.work + 2 ^ 11 * n.session ≤ V → κ.Listed ρ E Y c pub κ₁ κ₂ u
        (upA T.β.lower askStr (seeing (Srv.relabel f) A)) A V n.ops n.eval) :
    (T.thin ρ E Y c pub).Pseudorandom T κ.π κ₁ κ₂
      (((T.sch.lower T.β.lower).mapLeak f).play good (Qrom M)) ((T.sch.lower T.β.lower).mapLeak f)
      ⟨K, b, b'⟩ f fun u V => (T.thinOuter (u + 1) (X u V)).mapLeak f := by
  refine ⟨fun u V => (hT u V).mapLeak f, fun A n r u e l V a hq hu he wl w => ?_⟩
  obtain ⟨_, _, hp, hX, hκ⟩ := h.calm
  obtain ⟨s, t⟩ := hs A n u V a hu w
  have rl : r ≤ l := by simp only [Count.aim] at wl; omega
  have sh := t.short_aim hq rl κ₁ κ₂
  have a' := a.seeing (Srv.relabel f)
  obtain ⟨qa, h₁, h₂⟩ := aim_prf (T := T) a' hq.seeing
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  simp only [Count.work] at w
  have ky : Calls (seeing (Srv.relabel f) A) Srv.wKey (u + 1) := a'.key.mono_weight (by simp)
  have q := AtServers.qbound (C := C) (N := N) a' T.β.lower
  have co := κ.core_aim (b' := b') (n := V) (l := Count.few ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩)
    (s := Count.heard ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩) h.outer hp hX h.key q
    (q.hash.lite wLite_le) he (h₂ []) (h₁.trans wl) (by simp only [Count.few]; omega)
    (fun hn => κ.extracts_heard h.outer hκ hp (hX _) q q.hash.hushed (by simp only [Count.loud]; omega)
      (by simp only [Count.proved, Count.few]; omega) (by simp only [Count.proved, Count.few]; omega)
      (by clear hn; simp only [Count.proved, Count.few]; omega) (by clear hn; dsimp only; omega) hn)
    (by dsimp only; omega) le_rfl (s false l) (s true e) (μ := T.thinIdeal (X u l) (u + 1) _) fun W =>
      (κ.four_le_made (hf u) _ W).trans (add_le_add (rt_mono ((hi _ u l ky
        (hq.seeing.mono rl) W).trans_eq (by rw [ideal_thin (hS u l) ky]))) le_rfl)
  have x := thin_via (hS u l) q.key (near_fit (k := ⟨K, b, b'⟩)
    (g := Count.light ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ 13 + 2 ^ 39 * mS) (U := V) h.outer
    h.tight q (by simp only [Count.light]; omega) (by dsimp only; omega)) co
  rw [ideal_thin_via (hS u l) q.key, ← ideal_thin (hS u l) ky, ← real_up T.sch (askStr_lower T.β),
    zero_add] at x
  have y := x (· = true)
  rw [pr_true_eq, pr_true_eq] at y
  simp only [Scheme.play, real_mapLeak, QSim.mapLeak_simulator, ideal_mapLeak, Thin.dist, sh]
  exact ⟨y, adv_le_of_close x.close, t⟩

end Setting.PrfKit
end Sylvanite.Final
