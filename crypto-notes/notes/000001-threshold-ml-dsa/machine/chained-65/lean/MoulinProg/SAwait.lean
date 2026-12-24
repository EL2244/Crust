import MoulinProg.SOutcome
import MoulinProg.SFormC
/-! The awaited form. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {U : Setup} {P : SP}
open Pl Fm

namespace Fm
theorem word_slice {hd : Vec} {x : Nat} (_ : x + 8 ≤ hd.size) : Num.le (slice hd x 8).toList 0 8 = word hd x := le_slice_zero (Nat.le_refl _)
theorem round_at {pub : Vec} (h : 104704 ≤ pub.size) : rd (hdOf pub) 9 = rd pub 6569 := rd_slice_lt (by omega)
theorem tag_iff {r rc : Nat} (e : (P.t.tr P.i).length = r) (j : Place) : (runPlan (U.par P.hd) P.i r rc).tag j ↔ j ∈ sendersOf U P := by
  subst e
  show (∃ L, (U.par P.hd).lst (P.t.tr P.i).length = some L ∧ L.nm.isSome ∧ P.i ∈ L.rcv ∧ j ∈ L.snd ∧ j ≠ P.i) ↔ _
  unfold sendersOf
  cases (U.par P.hd).lst (P.t.tr P.i).length with
  | none => simp
  | some L =>
    obtain ⟨nm, snd, rcv, len⟩ := L
    cases nm with
    | none => simp
    | some nm =>
      by_cases c : P.i ∈ rcv
      · simp [c]
      · simp [c]
theorem name_ok {li : Vec} (h : IsLst (U.par P.hd) (P.t.tr P.i).length li) (hs : sendersOf U P ≠ []) :
    [(rd li 0 + 254) % 2 ^ 8] = encTn (nameOf U P) ∧ TnOk (nameOf U P) := by
  obtain ⟨-, b, -, -, h⟩ := h
  unfold sendersOf at hs
  unfold nameOf
  have b0 := b 0
  cases e : (U.par P.hd).lst (P.t.tr P.i).length with
  | none => rw [e] at hs; exact absurd rfl hs
  | some L =>
    rw [e] at h hs
    obtain ⟨nm, snd, rcv, len⟩ := L
    cases nm with
    | none => exact absurd rfl hs
    | some nm =>
      obtain ⟨-, -, ⟨h1, h2, h3⟩, -⟩ := h
      exact ⟨by rw [show (rd li 0 + 254) % 2 ^ 8 = rd li 0 - 2 by omega]; exact h2.symm, h3⟩
theorem own_iff {R : Par} {i : Place} {li : Vec} {r : Nat} (me : i ∈ R.places) (h : IsLst R r li) (Q : Prop) :
    (∀ L, R.lst r = some L → i ∈ L.snd → Q) ↔ (R.places.idxOf i < rd li 1 → Q) := by
  obtain ⟨-, -, -, -, h⟩ := h
  cases e : R.lst r with
  | none => rw [e] at h; exact ⟨fun _ z => by omega, fun _ _ z => nomatch z⟩
  | some L =>
    rw [e] at h
    have m : i ∈ L.snd ↔ R.places.idxOf i < rd li 1 := by rw [h.1, span_zero, mem_take_iff me]
    exact ⟨fun z y => z L rfl (m.2 y), fun z L' y x => by cases y; exact z (m.1 x)⟩
theorem fl_facts {fl : Vec} (h : fl.size = 2) (a b : Nat) : (wr (wr fl 0 a) 1 b).size = 2 ∧ rd (wr (wr fl 0 a) 1 b) 0 = a ∧ rd (wr (wr fl 0 a) 1 b) 1 = b :=
  ⟨by simp [h], by rw [rd_wr_ne (by omega), rd_wr_same (by omega)], rd_wr_same (by simp; omega)⟩
theorem bnd_one {nm : Vec} (h : nm.size = 1) {c : Nat} (hc : c < 256) : Bnd (wr nm 0 c) 256 :=
  Pf.bnd_of_bytes (one_list h c) fun x hx => by rw [List.mem_singleton.1 hx]; exact hc
end Fm

theorem await_run {o : Ops} (W : Num → Com) (U : Setup) (P : SP) (rid : Y) (pub sec pl nm fl : Vec) (hp : Pub eng W U P pub sec)
    (hl : Live U P pub sec) (hk : Keyed U P rid pub sec) {J : Join} (h : Running eng U o P rid J pub sec) (hz : pl = Lang.zeros 2320)
    (hn : nm.size = 1 ∧ fl.size = 2) :
    j_await.Does O [2] [pl, nm, fl, hdOf pub] fun _ out => ∃ p, Awaits U P 2 p (out 0) (out 1) (out 2) (hdOf pub) := by
  have r0 := (round_at hp.size.1).trans hl.round
  have pa := hp.hdr.toParams
  have ok := hp.adm.ok
  have so := hp.adm.sorted
  obtain ⟨r1, r2⟩ := h.round
  have sp : stepPlan U P = some (runPlan (U.par P.hd) P.i (P.t.tr P.i).length (listed U P.hd P.round).length) := by
    simp only [stepPlan, hk.rid_eq.1, h.state.1]
    rw [if_neg (by rw [h.state.2.1]; simp; omega)]
  have ky : (runPlan (U.par P.hd) P.i (P.t.tr P.i).length (listed U P.hd P.round).length).key = if P.round = 2 then 0 else 48 := by
    show (if _ then 0 else 48) = _
    by_cases z : P.round = 2
    · rw [if_pos z, if_pos (by omega)]
    · rw [if_neg z, if_neg (by omega)]
  generalize hdOf pub = hd at *
  obtain ⟨n1, n2⟩ := hn
  have s4 := pa.size; have s5 := pa.bnd
  have sz : pl.size = 2320 := by rw [hz]; exact size_zeros
  obtain ⟨-, p2, -, -, -, -, -, -, p10⟩ := pa.par
  have il := P.i.isLt
  vc_start
  vc_step 2
  vc_split
  · vc_call runform_run O _ _ _ (P.t.tr P.i).length hz size_zeros pa ok so ⟨by omega, r2⟩
    obtain ⟨a1, a2⟩ := h_j_runform
    rw [← r1] at a1
    have b1 := a2.2.1
    have b2 := a1.2.2.1
    vc_step 1
    have ent : (rd pl (16 + 2 * rd hd 2), rd pl (17 + 2 * rd hd 2)) = (runPlan (U.par P.hd) P.i (P.t.tr P.i).length (listed U P.hd P.round).length).ent P.i := by
      rw [p2]; exact (a1.2.1.2.2.2 P.i).1
    vc_split
    · vc
      refine ⟨_, sp, a1, by simp [n1], bnd_one n1 (by omega), by simp [n2], rfl, ky, ?_⟩
      rw [if_pos rfl, Fm.one_list n1]
      refine ⟨by rw [rd_wr_ne (by omega)]; exact (fl_facts n2 0 1).2.1, name_ok a2, tag_iff rfl, ?_⟩
      rw [rd_wr_same (by simp; omega)]
      refine bit_congr ?_
      rw [own_iff pa.me a2, ← ent, h_load64.1, h_load64_0.1, word_slice (by omega), word_slice (by omega), Prod.mk.injEq]
      exact ⟨fun z _ => z, fun z => z (by omega)⟩
    · vc
      refine ⟨_, sp, a1, by simp [n1], bnd_one n1 (by omega), by simp [n2], rfl, ky, ?_⟩
      rw [if_pos rfl, Fm.one_list n1]
      refine ⟨(fl_facts n2 0 1).2.1, name_ok a2, tag_iff rfl, ?_⟩
      rw [(fl_facts n2 0 1).2.2, bit_pos ((own_iff pa.me a2 _).2 fun z => by omega)]
  · omega
theorem Fm.keeps_at (ok : (U.par P.hd).Ok) (me : P.i ∈ (U.par P.hd).places) (h : (U.par P.hd).keeps P.i) : P.i ∈ (P.at U).G := by
  have m := List.mem_append.1 me
  by_cases k : P.hd.kind = .reshare
  · rw [at_N k, span_N]
    exact m.resolve_left (h.1.resolve_left fun z => z k)
  · rw [(at_S k).1, span_S]
    by_cases q : (U.par P.hd).pk
    · exact Classical.byContradiction fun z => h.2 ⟨q, z⟩
    · rw [ok.N_nil k q] at m
      exact m.resolve_right List.not_mem_nil
theorem await_post {o : Ops} (W : Num → Com) (U : Setup) (P : SP) (rid : Y) (pub sec pl nm fl : Vec) (hp : Pub eng W U P pub sec)
    (hl : Live U P pub sec) (hk : Keyed U P rid pub sec) {cs : List Common} (h : Kept3 U o P rid cs pub sec) (hz : pl = Lang.zeros 2320)
    (hn : nm.size = 1 ∧ fl.size = 2) :
    j_await.Does O [3] [pl, nm, fl, hdOf pub] fun _ out => ∃ p, Awaits U P 3 p (out 0) (out 1) (out 2) (hdOf pub) := by
  have r0 := (round_at hp.size.1).trans hl.round
  have pa := hp.hdr.toParams
  have ok := hp.adm.ok
  have so := hp.adm.sorted
  have r1 := h.round.1
  have po := h.post
  have r2 : P.round ≠ 2 := by
    have a := po.len
    have b := h.round.2.1
    cases k : P.hd.kind <;> rw [k] at a <;> simp only at a
    · omega
    · omega
    · have := b k; omega
  have hi := keeps_at ok pa.me h.keeps.1
  generalize hdOf pub = hd at *
  obtain ⟨n1, n2⟩ := hn
  have s4 := pa.size
  have sz : pl.size = 2320 := by rw [hz]; exact size_zeros
  vc_start
  vc_step 2
  vc_split
  · omega
  · vc_call postform_run O _ _ _ hz n1 pa ok so hk.rid_eq.1 po ⟨by omega, r1⟩ hi
    obtain ⟨a1, a2, p, a3, a4, a5, a6, a7, a8, a9⟩ := h_j_postform
    vc
    refine ⟨p, a3, a4, sz_nm, Pf.bnd_of_bytes a2 ?_, by simp [n2], a7, by rw [a6, if_neg r2], ?_⟩
    · unfold postName
      repeat' split
      all_goals (intro x hx; simp [encTn] at hx; omega)
    · rw [if_neg (by omega)]
      exact ⟨cs, po.cs_eq, by rw [rd_wr_same (by simp; omega)]; exact a1, by rw [rd_wr_ne (by omega)]; exact (fl_facts n2 0 1).2.2, a2, a5, a8, a9⟩
theorem j_passes.spec {U : Setup} {P : SP} (hd to : Vec) (st : Nat) (h : Params (U.par P.hd) P.i hd) (ok : (U.par P.hd).Ok)
    (hr : rd hd 9 = P.round ∧ 1 ≤ P.round) (ht : to.size = 4 ∧ rd to 3 = bit (Spec.Leaves U P)) :
    j_passes.Does O [st] [hd, to] fun r _ => r = bit (Passes U P st) := by
  have s4 := h.size; have s5 := h.bnd
  obtain ⟨r1, r2⟩ := hr
  obtain ⟨t1, t2⟩ := ht
  vc_start
  vc_call j_stop.spec O hd h ok
  vc
  rw [t2, h_j_stop.1, r1]
  unfold Passes
  have e : P.round - 1 = (U.par P.hd).stop P.i ↔ P.round = (U.par P.hd).stop P.i + 1 := by omega
  by_cases a : st = 2 <;> by_cases b : P.round = (U.par P.hd).stop P.i + 1 <;> by_cases c : Spec.Leaves U P <;> simp [bit, a, b, c, e]
end Threshold.JPf
