import Refine.GyreHelpedBatch.Proof.KeyNamed
import GyreHelped.Engine.Proof.Key.Form
import GyreHelped.Engine.Proof.Check.Combination
/-! # The test of form across helpers -/
noncomputable section
namespace Refine.GyreHelpedBatch.KeyJoin
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open gyre_helped.wire (Abort)
set_option maxRecDepth 100000

variable {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256}
theorem Chain.three {M S T r d V g} (h : Chain O M S T r d 3 V g) :
    ∃ ps δ L, V = [.listed ps, .coin δ, .echoed, .listed (polysOf M 32 L)] ∧ T δ L := by
  cases h with | form h _ _ t =>
  cases h with | echoed h =>
  cases h with | coins h =>
  cases h
  exact ⟨_, _, _, rfl, t _ _ rfl⟩
variable {c : Committee} {u : Crew c} {Ch : Finset (Fin c.M)} {l : Fin c.M → List Bytes}
/-- A helper that waits for the lists of rho has passed the test of form. -/
theorem tested {a : Fin c.M} (ha : a ∉ Ch) {m} (hm : m <+: l a) (h : (u.after O K raw a m).Waits O (u.member a) a 0) :
    ∃ ps δ L, (u.after O K raw a m).view = [.listed ps, .coin δ, .echoed, .listed (polysOf c.M 32 L)] ∧
      TookForm (u.member a) a ((u.after O K raw a m).forms O (u.member a) a) δ L ∧ Key.LaneTest [c.l] (polysOf c.M 32 L) := by
  obtain ⟨n, ch⟩ := (chained (O := O) (K := K) (raw := raw) (u := u) ha m hm).2 h.1
  have gd := good (O := O) (K := K) (raw := raw) (u := u) a m
  obtain rfl : n = 3 := waits_at (w := u.member a) gd h ch
  obtain ⟨ps, δ, L, v, t⟩ := ch.three
  refine ⟨ps, δ, L, v, t, by_contra fun q => ?_⟩
  obtain ⟨hp, hs⟩ := h
  unfold Good at gd
  rw [hp] at gd
  obtain ⟨-, o, ho, -⟩ := gd
  have : Party.node O (u.member a) (u.after O K raw a m) a = .stop := by
    rw [Party.node, rest_some O (u.member a) a _ ho, v, show ∀ x y z t : Input 1, [x, y, z, t] = [x, y, z] ++ [t] from fun _ _ _ _ => rfl,
      Plan.run_concat, run_three]
    split_ifs
    · rw [tailF, Plan.after_list_listed]
      split_ifs <;> rfl
    · rfl
  rw [this] at hs
  exact hs
theorem seals_listed {w : Member} (y : Party w.c) (b ps) : ((y.absorb O w b).after w [.listed ps]).seals w = y.seals w := by
  simp [Party.seals, Party.after, Party.absorb]
theorem seals_echoed {w : Member} (y : Party w.c) (d) : (Party.after w { y with dg := d } [.echoed]).seals w = y.seals w := by
  simp [Party.seals, Party.after]
/-- A helper with one sealed list has accepted the MACs of stage 0. -/
theorem accepted (a : Fin c.M) (m) : (u.after O K raw a m).phase = .middle → (u.after O K raw a m).seals (u.member a) = 1 →
    ∃ m₀ b, m₀ ++ [b] <+: m ∧ let y₀ := u.after O K raw a m₀
      y₀.Waits O (u.member a) a 0 ∧ (y₀.round O K (u.member a) b).1.isOk ∧ y₀.view <+: (u.after O K raw a m).view := by
  induction m using List.reverseRecOn with
  | nil => intro p; cases p
  | append_singleton m b ih =>
    have gd := good (O := O) (K := K) (raw := raw) (u := u) a m
    have t := turn (O := O) (w := u.member a) (j := a) rfl K (u.after O K raw a m) b
    have now : (u.after O K raw a m).Waits O (u.member a) a 0 → ((u.after O K raw a m).round O K (u.member a) b).1.isOk → ∀ V,
        (u.after O K raw a m).view <+: V → ∃ m₀ b₀, m₀ ++ [b₀] <+: m ++ [b] ∧ let y₀ := u.after O K raw a m₀
          y₀.Waits O (u.member a) a 0 ∧ (y₀.round O K (u.member a) b₀).1.isOk ∧ y₀.view <+: V := fun x y V z => ⟨m, b, List.prefix_rfl, x, y, z⟩
    have old : (u.after O K raw a m).phase = .middle → (u.after O K raw a m).seals (u.member a) = 1 → ∀ V,
        (u.after O K raw a m).view <+: V → ∃ m₀ b₀, m₀ ++ [b₀] <+: m ++ [b] ∧ let y₀ := u.after O K raw a m₀
          y₀.Waits O (u.member a) a 0 ∧ (y₀.round O K (u.member a) b₀).1.isOk ∧ y₀.view <+: V := fun x y V z =>
      let ⟨m₀, b₀, p, q, r, s⟩ := ih x y; ⟨m₀, b₀, p.trans (List.prefix_append ..), q, r, s.trans z⟩
    clear ih
    rw [show u.after O K raw a (m ++ [b]) = ((u.after O K raw a m).round O K (u.member a) b).2 from after_snoc' (w := u.member a) m]
    generalize u.after O K raw a m = y at *
    generalize y.round O K (u.member a) b = z at *
    cases t with
    | same e hp => intro p; rcases hp with hp | hp <;> cases hp.symm.trans p
    | early r ph lk la rk hp hq => rcases hq with rfl | rfl | rfl <;> intro p <;> cases p
    | one r hp | two r hp => intro p; cases hp.symm.trans p
    | fails | deals | finish | ends => intro p; cases p
    | drawn r r₁ y' hp _ _ s =>
      intro p s1
      rcases spoken s with rfl | rfl
      · rw [Party.seals, show Party.view _ = y.view from rfl, view_nil gd hp] at s1; cases s1
      · cases p
    | middle r y₁ y' hp e s =>
      intro p s1
      obtain rfl : y' = y₁.toss O _ a := (spoken s).resolve_right fun e => by rw [e] at p; cases p
      have v₂ : y₁.view <+: (y₁.toss O (u.member a) a).view := by
        rcases tosses (O := O) (w := u.member a) (j := a) y₁ with ⟨_, _, _, -, q⟩ | q <;> rw [q]
        exact List.prefix_append ..
      have v₀ : y.view <+: y₁.view := by
        rcases hears e with ⟨_, _, _, -, -, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, -, -, -, -, rfl⟩
        · exact List.prefix_append y.view _
        · exact List.prefix_append y.view _
        · unfold sealedAs; dsimp only; split_ifs <;> exact List.prefix_append y.view _
      replace v₂ := v₀.trans v₂
      replace s1 : Party.seals (u.member a) (y₁.toss O (u.member a) a) = 1 := s1
      rw [(toss_still (O := O) (w := u.member a) (j := a) y₁).2.2.2] at s1
      show ∃ m₀ b₀, m₀ ++ [b₀] <+: m ++ [b] ∧ let y₀ := u.after O K raw a m₀
        y₀.Waits O (u.member a) a 0 ∧ (y₀.round O K (u.member a) b₀).1.isOk ∧ y₀.view <+: (y₁.toss O (u.member a) a).view
      generalize (y₁.toss O (u.member a) a).view = V at v₂ ⊢
      rcases hears e with ⟨_, _, _, -, -, -, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨v, k, L, τ, n, -, -, -, rfl⟩
      · exact old hp ((seals_listed (w := u.member a) y ..).symm.trans s1) _ v₂
      · exact old hp ((seals_echoed (w := u.member a) y _).symm.trans s1) _ v₂
      · obtain ⟨o', -, ⟨s0, -⟩ | ⟨s0, -⟩⟩ := sealed_list gd hp n
        · exact now ⟨hp, by rw [n]; exact s0.symm⟩ rfl _ v₂
        · exact old hp s0 _ v₂

theorem poly_at {M n : ℕ} (L : Fin M → List Fq) {i : ℕ} (h : i < n) : (polysOf M n L).getD i 0 = throughPts fun a => (L a).getD i 0 := by
  unfold polysOf
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
theorem formList_get (w : Member) (F δ) (k : Fin 16) : (formList w F δ).getD k (0, 0) = (F.shareComb δ k, w.c.h) ∧
    (formList w F δ).getD (16 + k) (0, 0) = (F.levelComb w.c.l δ k, w.c.l + w.c.h - 1) ∧ (formList w F δ).length = 32 := by
  have := k.2
  unfold formList
  rw [List.flatMap_singleton]
  refine ⟨?_, ?_, by simp⟩
  · rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_ofFn]
  · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_ofFn]
    simp
theorem form_bad {M : ℕ} (h levels) (J : Finset (Fin M)) (R mask n)
    (q : (∃ u < n, ¬ Key.Formed h levels J (R u)) ∨ ∃ k, ¬ Key.Formed h levels J (mask k)) :
    ∃ bad : Finset (Ext Fq), #bad ≤ n ∧ ∀ δ, (∀ k, Key.Formed h levels J (combine mask R n δ k)) → δ ∈ bad :=
  ⟨_, Key.formSound Check.combination M h levels J R mask n q, fun δ h => by simpa only [mem_filter, mem_univ, true_and] using h⟩
theorem formsTrue_holds : FormsTrue := by
  intro c Ch F
  let mask : Ext ((Fin c.M → Fq) × (ℕ → Fin c.M → Fq)) := fun k => (fun a => (∑ b, (F a).blind b) k, fun l a => (∑ b, (F a).blindAt l b) k)
  by_cases all : (∀ n < c.N * 284 * 11, Key.Formed c.h [c.l] (univ \ Ch) (formsAt F n)) ∧ ∀ k, Key.Formed c.h [c.l] (univ \ Ch) (mask k)
  · exact ⟨∅, by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => all⟩
  rw [not_and_or] at all
  push_neg at all
  obtain ⟨bad, few, hit⟩ := form_bad c.h [c.l] (univ \ Ch) (formsAt F) mask _ all
  refine ⟨bad, few, ?_⟩
  intro O K raw u l m₁ hF ap tm j hj m hm y wt hb
  exfalso
  obtain ⟨n, ch⟩ := (chained (O := O) (K := K) (raw := raw) (u := u) hj m hm).2 wt.1
  have gd := good (O := O) (K := K) (raw := raw) (u := u) j m
  obtain rfl : n = 4 := waits_at (w := u.member j) gd wt ch
  obtain ⟨_, -, s1⟩ := shape_of (w := u.member j) gd wt.1 ch
  obtain ⟨m₀, b, p₀, w₀, ok, pv⟩ := accepted j m wt.1 s1
  have p₁ := p₀.trans hm
  obtain ⟨ps, δ, L, v, t, lane⟩ := tested hj ((List.prefix_append ..).trans p₁) w₀
  rw [hF j hj _ ((List.prefix_append ..).trans p₁) w₀.1] at t
  have inj := Deal.helper_inj (M := c.M) (by have := (sizes u).1; omega)
  have pts (e) (he : e ∉ Ch) (i) (hi : i < 32) :
      ((polysOf c.M 32 L).getD i 0).eval (helperPt e) = ((formList (u.member e) (F e) δ).getD i (0, 0)).1 := by
    obtain ⟨m', pm, w', dg, -⟩ := tm j hj m₀ b 0 p₁ w₀ ok e he
    have ev := (keyNamed_holds O K raw c u Ch l m₁ ap j hj e he m₀ m' 0 ((List.prefix_append ..).trans p₁) pm w₀ w' dg).2.2
    obtain ⟨ps', δ', L', v', t', -⟩ := tested he pm w'
    rw [hF e he _ pm w'.1] at t'
    have := v.symm.trans (ev.trans v')
    simp only [List.cons.injEq, Input.listed.injEq, Input.coin.injEq, and_true, true_and] at this
    rw [this.2.2, this.2.1, poly_at _ hi, throughPts_eval inj, t'.1]
    exact List.getD_map _ (0, 0) (·.1)
  have deg (i) (hi : i < 32) : ((polysOf c.M 32 L).getD i 0).natDegree ≤ ((formList (u.member j) (F j) δ).getD i (0, 0)).2 ∨
      c.M ≤ ((formList (u.member j) (F j) δ).getD i (0, 0)).2 := by
    refine (lt_or_ge _ _).imp_left fun lt => ?_
    rw [poly_at _ hi]
    exact throughPts_natDegree_le inj lt (t.2 i (by rw [(formList_get _ _ _ 0).2.2]; exact hi))
  obtain ⟨-, ⟨v1, v2, v3, v4⟩, -⟩ := u.valid
  refine hb δ (pv.subset (by rw [v]; simp)) (hit δ fun k => ?_)
  have hk := k.2
  refine ⟨(polysOf c.M 32 L).getD k 0, ?_, fun e he => ?_, fun l' hl => ?_⟩
  · have := deg k (by omega)
    rw [(formList_get _ _ _ k).1] at this
    exact this.resolve_right (by show ¬ c.M ≤ c.h; omega)
  · rw [pts e (mem_sdiff.1 he).2 k (by omega), (formList_get _ _ _ k).1]
    simp [mask, formsAt, combine, Ext.scale, Key.Forms.shareComb, Prod.fst_sum, Finset.sum_apply]
  · obtain rfl := List.mem_singleton.1 hl
    refine ⟨(polysOf c.M 32 L).getD (16 + k) 0, ?_, fun e he => ?_, fun s hs => by simpa using lane k hk 0 (by simp) s (by simpa using hs)⟩
    · have := deg (16 + k) (by omega)
      rw [(formList_get _ _ _ k).2.1] at this
      exact this.resolve_right (by show ¬ c.M ≤ c.l + c.h - 1; omega)
    · rw [pts e (mem_sdiff.1 he).2 (16 + k) (by omega), (formList_get _ _ _ k).2.1]
      simp [mask, formsAt, combine, Ext.scale, Key.Forms.levelComb, Prod.snd_sum, Finset.sum_apply]
end Refine.GyreHelpedBatch.KeyJoin
