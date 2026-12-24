import Refine.RimeOpen.Proof.JudgeReveal
import Refine.RimeOpen.Proof.JudgeSign
/-! # What the calls of a session need of the tests on one signer's values -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open Rime.OpenForm.Blame
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}
variable (hX : Computes φ O) (h : Keyed O y g) {t : Record φ κ} {j : Fin ℓ.n} (hj : j ∈ t.S.1) {c : judge.Record}
include hX h hj

theorem commit_need (ht : t.step = 0) (hc : IsRec O g t.S 0 j (t.batch j) c) (b : Slice U8) :
    judge.Record.commit c y b ⦃ r c' => c'.l = c.l ∧ (t.Fails O g (· matches .commit _) j (bytes b.val) → ∃ e, r = .Err e) ∧
      ∀ v, commitBytes v = bytes b.val → Judged O g t j (t.request j) (.commit v) →
        Gives r (fun n => bytes n.val = v.2.2.2.bytes) ∧ IsRec O g t.S 1 j { t.batch j with kept := some (v.1, v.2.1, v.2.2.1) } c' ⦄ := by
  have e (v) : Judged O g t j (t.request j) (.commit v) ↔ hs O (.handle v.2.2.1) = dig c.hd := by
    rw [Judged, Record.request, ht, hc.hd]; exact judge_commit ..
  refine spec_mono (record_commit_spec hX h c b hc.party) ?_
  rintro ⟨r, c'⟩ ⟨⟨⟨s1, s2, s3⟩, s4, s5⟩, no, yes⟩
  refine ⟨s1, fun f => ?_, fun v ev ok => ?_⟩
  · obtain ⟨w, hw, -⟩ := no fun ⟨v, ev, ok⟩ => f ⟨.commit v, rfl, ev, (e v).2 ok⟩
    exact ⟨w, hw⟩
  · obtain ⟨a, k1, k2, k3⟩ := yes v ev ((e v).1 ok)
    exact ⟨a, s1 ▸ hc.party, s2 ▸ hc.hd, s3 ▸ hc.tk, fun _ => ⟨_, rfl, k1, k2, fun _ => k3, fun n => absurd n (by decide)⟩,
      fun n => absurd n (by decide), fun _ => s4 ▸ s5 ▸ hc.fresh (by decide)⟩
theorem reveal_need (ht : t.step = 2) {x : judge.OpenSession} (hx : Knows O g t x) (hc : IsRec O g t.S 2 j (t.batch j) c) (b : Slice U8) :
    judge.Record.reveal c y x b ⦃ r c' => c'.l = c.l ∧
      (t.Fails O g (· matches .reveal _) j (bytes b.val) → Refuses r (.party (j.val + 1))) ∧
      ∀ z : Seed × List Seed × B 4627, revealBytes z = bytes b.val → Judged O g t j (t.request j) (.reveal z) →
        Gives r (fun p => ∀ a ∈ (t.batch j).asked, ∃ d : Dig,
          bytes p.val = d.bytes ++ wraps fun m : Fin ℓ.K => (hs O (.cm g.gid j t.S z.1)).2 (live ℓ.K a.pick m)) ∧
        IsRec O g t.S 3 j { t.batch j with sd := some z.1 } c' ∧ bytes c'.sig.val = z.2.2.bytes ⦄ := by
  obtain ⟨a, asked, -, -, -, ct, live, -⟩ := hx.asked (by omega) (by omega)
  obtain ⟨⟨cm, sw, list⟩, kept, k1, k2, k3, -⟩ := hc.kept (by decide)
  have e (v) : Judged O g t j (t.request j) (.reveal v) ↔
      RevealOk O g j t.S (hs O (.tau g.gid j (t.batch j).u (t.batch j).salt t.S)) cm sw list a.pick (dig x.ssid) v := by
    have eb : t.batch j = ⟨(t.batch j).u, (t.batch j).salt, t.S, some (cm, sw, list), some a, (t.batch j).sd⟩ := by
      rw [← hx.sets j hj, ← asked j hj, ← show (t.batch j).kept = _ from kept]
    rw [Judged, Record.request, ht, asked j hj, ct, Record.content, value_content]
    conv_lhs => rw [eb]
    exact judge_reveal ..
  refine spec_mono (record_reveal_spec hX h hc.party hj hx.set hc.tk k2 k1 (k3 le_rfl) x rfl live b) ?_
  rintro ⟨r, c'⟩ ⟨⟨⟨⟨s1, s2, s3⟩, s4, s5⟩, s6, s7⟩, no, yes⟩
  refine ⟨s1, fun f => no fun ⟨v, ev, ok⟩ => f ⟨.reveal v, rfl, ev, (e v).2 ok⟩, fun v ev ok => ?_⟩
  obtain ⟨⟨p, rfl, hp⟩, a1, a2, a3⟩ := yes v ev ((e v).1 ok)
  refine ⟨⟨p, rfl, fun a' ha => ?_⟩, ⟨s1 ▸ hc.party, s2 ▸ hc.hd, s3 ▸ hc.tk,
    fun _ => ⟨_, kept, s6 ▸ k1, s7 ▸ k2, fun n => absurd n (by decide), fun _ => ⟨_, rfl, a1, a3⟩⟩, fun _ w hw sd hsd => ?_,
    fun _ => s4 ▸ s5 ▸ hc.fresh (by decide)⟩, a2⟩
  · obtain rfl : a = a' := Option.some.inj ((asked j hj).symm.trans ha)
    exact hp
  · obtain rfl : (cm, sw, list) = w := Option.some.inj ((show (t.batch j).kept = _ from kept).symm.trans hw)
    obtain rfl : v.1 = sd := Option.some.inj hsd
    exact ((e v).1 ok).2.2.1
theorem sign_need (ht : t.step = 3) {x : judge.OpenSession} (hx : Knows O g t x) (hc : IsRec O g t.S 3 j (t.batch j) c) (b : Slice U8) :
    judge.Record.sign c y x b ⦃ r c' => c'.l = c.l ∧ (t.Fails O g (· matches .sign _) j (bytes b.val) → ∃ e, r = .Err e) ∧
      ∀ z, signBytes z = bytes b.val → Judged O g t j (t.request j) (.sign z) →
        r = .Ok () ∧ IsRec O g t.S 4 j (t.batch j) c' ∧ Outs c' z ⦄ := by
  obtain ⟨a, asked, -, -, -, ct, live, -, picks⟩ := hx.asked (by omega) (by omega)
  obtain ⟨⟨cm, sw, list⟩, kept, k1, k2, -, k4⟩ := hc.kept (by decide)
  obtain ⟨sd, hsd, k5, k6⟩ := k4 le_rfl
  have esd : t.sd j = sd := by rw [Record.sd, show (t.batch j).sd = some sd from hsd]; rfl
  have e (v) : Judged O g t j (t.request j) (.sign v) ↔
      SignOk O g j t.S list (dig x.ssid) a.pick (lessPad O g j t.S sw sd) (t.picks O g a) v := by
    have eb : t.batch j = ⟨(t.batch j).u, (t.batch j).salt, t.S, some (cm, sw, list), some a, (t.batch j).sd⟩ := by
      rw [← hx.sets j hj, ← asked j hj, ← show (t.batch j).kept = _ from kept]
    rw [Judged, Record.request, ht, asked j hj, ct, Record.picks, Record.pad, value_picks, Record.content, value_content, ← esd]
    conv_lhs => rw [eb]
    exact judge_sign O g j t.S hj ..
  refine spec_mono (record_sign_spec hX h hj hx.set rfl live (picks (by omega)) c hc.party k2 k6 (hc.range le_rfl _ kept sd hsd)
    (hc.fresh le_rfl).2 b) ?_
  rintro ⟨r, c'⟩ ⟨⟨⟨s1, s2, s3⟩, s4, s5, s6, s7, -⟩, no, yes⟩
  refine ⟨s1, fun f => ?_, fun v ev ok => ?_⟩
  · obtain ⟨w, hw, -⟩ := no fun ⟨v, ev, ok⟩ => f ⟨.sign v, rfl, ev, (e v).2 ok⟩
    exact ⟨w, hw⟩
  · obtain ⟨a1, a2⟩ := yes v ev ((e v).1 ok)
    exact ⟨a1, ⟨s1 ▸ hc.party, s2 ▸ hc.hd, s3 ▸ hc.tk, fun _ => ⟨_, kept, s4 ▸ k1, s5 ▸ k2, fun n => absurd n (by decide),
      fun _ => ⟨sd, hsd, s7 ▸ k5, s6 ▸ k6⟩⟩, fun _ => hc.range le_rfl, fun n => absurd n (by decide)⟩, a2⟩
end Rime.Tie.OpenTie
