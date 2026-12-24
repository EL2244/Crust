import MoulinProg.SJudgeA1
/-! The next message of a run before its outputs, in the form that the rest of the step takes. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {rid th : Y} {t : RunSt} {x : Reply} {hd ks px sx kt res to : Vec}

theorem seals_pass {cs : List Common} {z : Sec} {first : E2E.Vec} (adm : Adm W U P) (hp : P.phases = [])
    (hr : P.round = (P.t.tr P.i).length + 2 ∧ (P.t.tr P.i).length < (U.par P.hd).stop P.i) (aft : After P t x)
    (c : (P.t.tr P.i).length + 1 = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i) (hc : cs.length = (P.t.tr P.i).length + 1)
    (hkg : P.hd.kind = .reshare → rd hd 1 % 2 ≠ 0) (ht : Has hd 544 (bytesOf th))
    (h : Sends o U W { P with th := th, t := t, cs := some cs, out := z } rid th
      (passed o U { P with th := th, t := t, cs := some cs, out := z } cs first) cs.length ((64 + 64 * rd to 3) * rd to 2) hd px sx res kt) :
    Seals W U o P rid 2 (passed o U { P with th := th, t := t, cs := some cs, out := z } cs first) hd ks px sx kt res to := by
  obtain ⟨P', m, tags, file, cs', e, al, eth, ecs, said, post, hf⟩ := h
  have pass : Passes U P 2 := (passes_iff adm.ok adm.me hr).2 c
  have sf := stop_facts (U.par P.hd) P.i
  have fl : file.isSome ↔ P.hd.kind = .reshare := by
    have g : (passed o U { P with th := th, t := t, cs := some cs, out := z } cs first).2.2 = file := by rw [e]; rfl
    have nm := adm.named
    rw [← g]
    unfold Spec.passed
    dsimp only
    cases k : P.hd.kind
    · exact iff_of_false (fun h => absurd (show false = true from h) nofun) nofun
    · exact iff_of_false (fun h => absurd (show false = true from h) nofun) nofun
    · obtain ⟨kk, hk⟩ := Option.isSome_iff_exists.1 (nm (by rw [k]; decide)).2
      rw [hk]
      exact iff_of_true rfl rfl
  have h1 : P'.ω = P.ω := (congrArg SP.ω al).trans rfl
  have h2 : P'.t = t := (congrArg SP.t al).trans rfl
  have h3 : P'.out = z := (congrArg SP.out al).trans rfl
  have h4 : P'.round = P.round := (congrArg SP.round al).trans rfl
  have h5 : P'.hd = P.hd := (congrArg SP.hd al).trans rfl
  have h6 : P'.i = P.i := (congrArg SP.i al).trans rfl
  have h7 : P'.phases = P.phases := (congrArg SP.phases al).trans rfl
  have h8 : P'.p = P.p := (congrArg SP.p al).trans rfl
  have sh := short_of_body (Nat.le_trans said.sent.2 (by unfold holdLen; split <;> omega))
  have sr := said.res
  have s0 := said.short
  have ss : (plain (m, tags) []).length ≤ 170000 := by split at s0 <;> omega
  refine ⟨P', (m, tags), [], file, e, Eq.trans al (by rw [h1, h2, h3]), eth ▸ ht,
    ⟨fun h => .inr ⟨pass, fl.1 h⟩, fun h => h.elim (fun a => absurd a (by omega)) fun a => fl.2 a.2⟩,
    ⟨sr.1, sr.2.2.1, by omega, by omega⟩, ⟨said.text, by omega, by omega, fun a => by rwa [if_neg (hkg (fl.1 a))] at s0, fun _ => ss⟩, ?_⟩
  rw [if_neg pass.2.2, if_pos (.inr pass), e]
  refine ⟨cs', post.emit _ _ _, ⟨?_, fun k => ?_, h7.trans hp⟩, ⟨?_, ?_, ?_⟩, said.sent, fun y hy => ?_⟩
  · show P'.round + 1 = _; omega
  · have := sf.2.2 (show P.hd.kind = _ from h5 ▸ k) c.2; omega
  · show (U.par P'.hd).keeps P'.i; rw [h5, h6]; exact c.2
  · show P'.t.dead P'.i = false; rw [h2, h6]; exact aft.2.2
  · show (P'.t.tr P'.i).length = (U.par P'.hd).stop P'.i
    rw [h2, h6, h5, aft.1, List.length_append]; exact c.1
  · obtain ⟨k1, k2, k3, k4⟩ := hf y hy
    obtain ⟨k, a, -, b⟩ := post.key (.inr (h5 ▸ fl.1 (by rw [hy]; rfl)))
    rw [k1] at a; cases a
    show _ ∧ y.name = P'.th ∧ FileOk W P'.p y ∧ Has sx _ (fileSec W P'.p y)
    rw [h8]
    exact ⟨b, k2.trans eth.symm, k3, k4⟩

theorem seals_on {J : Join} {ω : Om} {m : Inner} {keys : List Bytes} (adm : Adm W U P) (hrid : P.rid = some rid)
    (st : P.cs = none ∧ P.t.dead P.i = false ∧ P.t.join P.i = some J ∧ J.link = (fun _ => true) ∧ J.key = P.share ∧ P.phases = [] ∧ P.key = none)
    (hr : P.round = (P.t.tr P.i).length + 2 ∧ (P.t.tr P.i).length < (U.par P.hd).stop P.i) (aft : After P t x)
    (c : ¬ ((P.t.tr P.i).length + 1 = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i)) (ht : Has hd 544 (bytesOf th))
    (hω : ω.1 = zeroOm.1 ∧ ω.2.1 = zeroOm.2.1) {v : View} (hv : v = view (alone (U.par P.hd) P.i).C ω P.i J)
    (keys_ok : Keys o (U.par P.hd) P.i rid v.s P.share hd ks) (hs : res.size = 4)
    (h : eng.St o (U.par P.hd) P.i v.s P.share (keyOr P) (P.t.tr P.i ++ [x]) px sx ∧
      Has sx (word hd 288 + (64 + 64 * rd to 3) * rd to 2) (plain m keys) ∧ rd res 1 = (plain m keys).length ∧
      (plain m keys).length ≤ eng.mx (U.par P.hd) + 40000 ∧ (plain m keys).length ≤ 2 ^ 25 ∧
      Has sx 0 (body ((U.par P.hd).send v P.share P.i (P.t.tr P.i ++ [x])).ent) ∧
      (body ((U.par P.hd).send v P.share P.i (P.t.tr P.i ++ [x])).ent).length ≤ 8192 ∧
      rd res 2 = ((U.par P.hd).send v P.share P.i (P.t.tr P.i ++ [x])).ent.p.length ∧
      rd res 3 = ((U.par P.hd).send v P.share P.i (P.t.tr P.i ++ [x])).ent.q.length) :
    Seals W U o P rid 2 (emit o U { P with th := th, ω := ω, t := t } m keys) hd ks px sx kt res to := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  have np : ¬ Passes U P 2 := fun p => c ((passes_iff adm.ok adm.me hr).1 p)
  have sf := stop_facts (U.par P.hd) P.i
  have sh := short_of_body (Nat.le_trans a7 (by decide))
  have lv := leaves_iff U P adm.ok adm.me hr.1 hr.2
  have ln : (t.tr P.i).length = (P.t.tr P.i).length + 1 := by rw [aft.1, List.length_append]; rfl
  refine ⟨_, m, keys, none, rfl, rfl, ht, ⟨nofun, fun h => h.elim (fun a => absurd a (by omega)) fun a => absurd a.1 np⟩,
    ⟨hs, a3, by omega, by omega⟩, ⟨a2, by omega, a5, nofun, fun h => absurd h (by decide)⟩, ?_⟩
  by_cases l : Spec.Leaves U P
  · rw [if_pos l]
    refine ⟨over_left adm.ok (show P.rid.isSome = true by rw [hrid]; rfl) st.1 st.2.2.2.2.2.1 (lv.1 l).2 ?_ ?_, rfl⟩
    · show (t.tr P.i).length = (U.par P.hd).stop P.i; rw [ln]; exact (lv.1 l).1
    · show P.round + 1 = (t.tr P.i).length + 2; omega
  · rw [if_neg l, if_neg (fun h => h.elim nofun np)]
    subst hv
    refine ⟨⟨J, ⟨st.1, aft.2.2, aft.2.1.trans st.2.2.1, st.2.2.2⟩, ⟨?_, ?_⟩, hω, keys_ok, ?_⟩, rfl⟩
    · show P.round + 1 = (t.tr P.i).length + 2; omega
    · show (t.tr P.i).length < (U.par P.hd).stop P.i
      have : ¬ (P.t.tr P.i).length + 1 = (U.par P.hd).stop P.i := fun e => l (lv.2 ⟨e, fun k => c ⟨e, k⟩⟩)
      omega
    · rw [← aft.1] at a1 a6 a7 a8 a9
      exact ⟨a1, a6, a7, a8, a9⟩
end Threshold.JPf
