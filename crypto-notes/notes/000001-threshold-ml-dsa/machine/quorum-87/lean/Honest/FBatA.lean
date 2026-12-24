import Honest.FGen
import Honest.SMain
import Honest.FPhDef
/-! The last rounds of an honest batch. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
open E2E.PB.Alg (tab_len tab_congr)

theorem fb_flat {α : Type} (n : Nat) (g : Nat → Nat → α) (z : α) {m : Nat} (hm : m < n) : ∀ (K c : Nat), c < K →
    ((List.range K).flatMap fun a => tab n (g a)).getD (n * c + m) z = g c m
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | K + 1, c, h => by
    have l : ((List.range K).flatMap fun a => tab n (g a)).length = n * K := by rw [PB.Alg.flat_len, List.length_range]
    rw [List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD]
    by_cases e : c < K
    · have : n * (c + 1) ≤ n * K := Nat.mul_le_mul_left n e
      rw [Nat.mul_succ] at this
      rw [List.getElem?_append_left (by rw [l]; omega), ← List.getD_eq_getElem?_getD]
      exact fb_flat n g z hm K c e
    · obtain rfl : c = K := by omega
      rw [List.getElem?_append_right (by rw [l]; omega), l, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, PB.Alg.tab_getD, if_pos hm]
theorem fb_abar (A : Mat) (u w : Nat → Fq) (o r m : Nat) :
    (abar A (polyQ u o) r).coeff m + (abar A (polyQ w 0) r).coeff m = (abar A (polyQ (fun n => u (o + n) + w n) 0) r).coeff m := by
  have e1 : (fun n => u (o + n) + w n) = fun n => u (o + n) + w n * 1 := funext fun n => by grind
  have e2 : polyQ (fun n => u (o + n)) 0 = polyQ u o := funext fun i => by
    unfold polyQ; simp only [Nat.zero_add, Nat.add_assoc]
  rw [e1, PB.Alg.polyQ_lc (fun n => u (o + n)) w 1 0, PB.Alg.abar_lc, PB.Alg.cf_lc, e2]
  grind
theorem fb_ypub {R : Par} {cs cs' : List Common} {h h' : List Msgs} (h1 : cs.getD 1 .nil = cs'.getD 1 .nil) (h2 : h.getD 1 .nil = h'.getD 1 .nil)
    (h3 : h.getD 4 .nil = h'.getD 4 .nil) (h4 : h.headD .nil = h'.headD .nil) : ypub R cs h = ypub R cs' h' := by
  have l : R.live cs = R.live cs' := by unfold Par.live Par.pDraw; rw [h1]
  have d : deal h = deal h' := by unfold deal; rw [h4]
  unfold ypub opened off
  rw [l, d, h2, show h.getD (6 - 2) .nil = h'.getD (6 - 2) .nil from h3]
section
variable (R : Par) (A : Mat) (ω : Om) (key : Place → Vec) (sd : Side)
theorem fb_get {r m : Nat} (h : r < m) : (play R A ω key sd m).h.getD r .nil = msg R A ω key sd r := by rw [h_eq, PB.Alg.tab_getD, if_pos h]
theorem fb_head (m : Nat) : (play R A ω key sd (m + 1)).h.headD .nil = msg R A ω key sd 0 := by
  rw [← fb_get R A ω key sd (Nat.zero_lt_succ m)]; cases (play R A ω key sd (m + 1)).h <;> rfl
theorem fb_wpub (pk : R.pk) (hK : R.K = 32) (B : Mat) {c m : Nat} (hc : c < 32) (hm : m < 2048) :
    wpub B R (play R A ω key sd 17).cs c m =
      (abar A (polyQ (ypub R (play R A ω key sd 17).cs (play R A ω key sd 17).h c) 0) (m / 256)).coeff (m % 256) := by
  have y : ypub R (play R A ω key sd 5).cs (play R A ω key sd 6).h = ypub R (play R A ω key sd 17).cs (play R A ω key sd 17).h :=
    fb_ypub (by rw [cs_get R A ω key sd (by omega), cs_get R A ω key sd (by omega)])
      (by rw [fb_get R A ω key sd (by omega), fb_get R A ω key sd (by omega)])
      (by rw [fb_get R A ω key sd (by omega), fb_get R A ω key sd (by omega)]) (by rw [fb_head R A ω key sd 5, fb_head R A ω key sd 16])
  have w : (E2E.Hon.comAt R A ω key sd 5).word = .wrnd (wpubs R A (play R A ω key sd 5).cs (play R A ω key sd 6).h) := by
    simp only [E2E.Hon.comAt, com, h_len, pk, not_true_eq_false, if_false]
    rfl
  unfold wpub
  rw [cs_get R A ω key sd (by omega), w]
  show (wpubs R A _ _).getD _ 0 = _
  unfold wpubs
  rw [hK, fb_flat 2048 _ 0 hm 32 c hc, y]
end

theorem fb_lp (E : Env) (a b : Sec) (ρ : Rho) : (form E a b (.load ρ 32)).p = tab 3840 fun n => b.p n - a.p n := by
  simp only [form]
theorem fb_lq (E : Env) (a b : Sec) (ρ : Rho) : (form E a b (.load ρ 32)).q =
    (List.range 32).flatMap fun c => tab 2048 fun n => (abar (E.xa ρ) (polyQ a.q (3840 * c)) (n / 256)).coeff (n % 256) := by
  simp only [form]
theorem fb_k {R : Par} (ok : R.Ok) (h : R.kind = .batch) : R.pk ∧ R.k = 10 ∧ R.K = 32 := by
  have p : R.pk := ⟨h, (ok.K_ok h).2⟩
  exact ⟨p, by unfold Par.k; rw [if_pos p], (ok.K_ok h).1⟩
theorem fb_dm {m q r : Nat} (h : r < m) : (m * q + r) % m = r ∧ (m * q + r) / m = q :=
  ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h], by rw [Nat.mul_add_div (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, Nat.add_zero]⟩
theorem fb_num {m a p i n : Nat} (e : m = 262144 * a + 8192 * p + 60 * i + n) (hp : p < 32) (hi : i < 128) (hn : n < 60) :
    m % 8192 / 60 = i ∧ m % 8192 % 60 = n ∧ m % 262144 / 8192 = p := by
  have r : 60 * i + n < 8192 := by omega
  have e1 : m = 8192 * (32 * a + p) + (60 * i + n) := by omega
  have e2 : m = 262144 * a + (8192 * p + (60 * i + n)) := by omega
  have x : m % 8192 = 60 * i + n := by rw [e1]; exact (fb_dm r).1
  have y : m % 262144 = 8192 * p + (60 * i + n) := by rw [e2]; exact (fb_dm (by omega)).1
  rw [x, y]
  exact ⟨(fb_dm hn).2, (fb_dm hn).1, (fb_dm r).2⟩
theorem fb_fin (i : Place) : Fin.ofNat 256 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem fb_rows {st a b : Lab → Place → Place → Nat → FP} {G : List Place} {i j : Place} (ha : Reads i st a) (hb : Reads j st b)
    (hi : i ∈ G ∧ i.val < 128) (hj : j ∈ G ∧ j.val < 128) (ne : j ≠ i) {p n : Nat} (hp : p < 32) (hn : n < 60) :
    privAt a G i (pd + (8192 * p + 60 * j.val + n)) = privAt b G j (pd + (262144 + 8192 * p + 60 * i.val + n)) := by
  obtain ⟨a1, a2, a3⟩ := fb_num (m := 8192 * p + 60 * j.val + n) (a := 0) (by omega) hp hj.2 hn
  obtain ⟨b1, b2, b3⟩ := fb_num (m := 262144 + 8192 * p + 60 * i.val + n) (a := 1) (by omega) hp hi.2 hn
  have l1 : 8192 * p + 60 * j.val + n < 262144 := by have := hj.2; clear a1 a2 a3 b1 b2 b3; omega
  have l2 : 262144 + 8192 * p + 60 * i.val + n < 524288 ∧ ¬ 262144 + 8192 * p + 60 * i.val + n < 262144 := by
    have := hi.2; clear a1 a2 a3 b1 b2 b3; omega
  have v : ∀ u, ¬ pd + u < pv ∧ ¬ pd + u < pd := fun u => by unfold pd pv; clear a1 a2 a3 b1 b2 b3; omega
  unfold privAt
  simp only [Nat.add_sub_cancel_left, a1, a2, a3, b1, b2, b3, fb_fin]
  rw [if_neg (v _).1, if_neg (v _).2, if_pos ⟨Nat.lt_trans l1 (by decide), hj.1, ne⟩, if_pos l1, if_neg (v _).1, if_neg (v _).2,
    if_pos ⟨l2.1, hi.1, ne.symm⟩, if_neg l2.2]
  unfold rowAt
  split
  · rw [ha, hb, if_neg fun z => z.1 rfl, if_neg fun z => z.2 rfl]
  · rw [ha, hb, if_neg fun z => z.2 rfl, if_neg fun z => z.1 rfl]
variable {o : Ops} {U : Setup}
theorem fb_reply {Q : SP} {r cs} (h1 : Q.rid = some r) (h2 : Q.cs = some cs) (h3 : Q.hd.kind = .batch) (x sum rc) :
    reply o U Q x sum rc = Spec.batch o U Q cs x sum rc := by
  unfold reply; rw [h1, h2]; simp only [h3]
theorem fb_spread {Q : SP} {cs : List Common} {x sum rc c th} (hk : (U.par Q.hd).k = 10) (hl : cs.length = 17)
    (hr : ∀ k, receive o U Q x sum rc k = k c th) : Spec.batch o U Q cs x sum rc = spreadIn o U Q Q.th .load Q.sent x fun e =>
      let v := valV (Q.at U).G e (groups (Q.at U).f 3840, groups (Q.at U).f (2048 * Q.hd.K))
      let P' : SP := { Q with cs := some (cs ++ [c]), th := th, sent := v }
      emit o U P' ({ ent := v }, tagsFor o U P' th .loaded fun _ => v) := by
  unfold Spec.batch
  simp only []
  rw [if_neg (by omega), hr, if_pos (by omega)]
theorem fb_echo {Q : SP} {cs : List Common} {x sum rc c th} (hk : (U.par Q.hd).k = 10) (hl : cs.length = 18)
    (hr : ∀ k, receive o U Q x sum rc k = k c th) : Spec.batch o U Q cs x sum rc =
      echoIn o U Q Q.th .loaded Q.sent (groups (Q.at U).f 3840, groups (Q.at U).f (2048 * Q.hd.K)) x fun e => still { Q with
        cs := some (cs ++ [bare c]), th := th, st := readLong ptP (Q.at U).f (Q.at U).G (fun j => (e j).p) 3840
        wh := readLong ptQ (Q.at U).f (Q.at U).G (fun j => (e j).q) (2048 * Q.hd.K), unused := (U.par Q.hd).codes cs, psk := [] } := by
  unfold Spec.batch
  simp only []
  rw [if_neg (by omega), hr, if_neg (by omega)]

/-- The two rounds of loading the key. -/
theorem fb_load {C : Crew} (g : C.Good o U) (hk : C.hd.kind = .batch) {P : Place → SP} {cs : List Common} (hl : cs.length = 17)
    (rid : (session o U C 18).rs.rid = C.rid o U) {v : Vec} (hv : v.Len (3840, 2048 * 32))
    (hP : ∀ i ∈ (U.par C.hd).S, PartySlot o U C 18 (session o U C 18).rs.th i (P i) ∧ (P i).cs = some cs ∧ ∃ z,
      ((session o U C 18).out i, (session o U C 18).P i, (session o U C 18).file i) = passed o U (P i) cs z)
    (fit : FitVec (U.par C.hd).f (U.par C.hd).S (fun i => form o.E (P i).out (P i).share.sec (.load (rhoAt C.hd.kh) 32)) v) :
    let s := session o U C 20
    s.rs.cs = (session o U C 18).rs.cs ∧ s.rs.h = (session o U C 18).rs.h ∧
    v.q = loaded o U C.hd (session o U C 19).rs (fun i => outOf ((session o U C 19).out i)) ∧ ∀ i ∈ (U.par C.hd).S, let Q := s.P i
      PartySlot o U C 20 s.rs.th i Q ∧ (∃ c c', Q.cs = some (cs ++ [c, c'])) ∧ Q.out = (P i).out ∧ Q.ω = (P i).ω ∧ Q.st = v.p ∧ Q.wh = v.q ∧
      Q.unused = (U.par C.hd).codes cs ∧ Q.psk = [] := by
  have ok : (U.par C.hd).Ok := g.sound.1.1
  have k10 := (fb_k ok hk).2.1
  have K32 := (fb_k ok hk).2.2
  have hK : C.hd.K = 32 := K32
  have i17 : inner (U.par C.hd) = 17 := (inner_vals ok).2.1 hk
  have nr : ¬ (U.par C.hd).kind = .reshare := by rw [show (U.par C.hd).kind = .batch from hk]; decide
  have gS : grp (U.par C.hd) = (U.par C.hd).S := by unfold grp; rw [if_neg nr]
  have dF : dg (U.par C.hd) = (U.par C.hd).f := by unfold dg; rw [if_neg nr]
  have r20 : rounds (U.par C.hd) = 20 := by unfold rounds; rw [show (U.par C.hd).kind = .batch from hk]
  have G := grp_ok ok
  unfold loaded
  simp only []
  rw [← gS] at hP fit ⊢; rw [← dF] at fit ⊢
  let e : Place → Vec := fun i => form o.E (P i).out (P i).share.sec (.load (rhoAt C.hd.kh) 32)
  have el : ∀ i, (e i).Len (3840, 2048 * 32) := fun i => PB.form_len _ _ _ _ fun _ _ _ h => by cases h
  have p0 : post (U.par C.hd) (18 - 1 - inner (U.par C.hd)) = (.spread, 3840, 2048 * 32) := by
    rw [i17, ← K32]; unfold post; rw [show (U.par C.hd).kind = .batch from hk]; rfl
  let len : Nat × Nat := (groups (dg (U.par C.hd)) 3840, groups (dg (U.par C.hd)) (2048 * 32))
  have p1 : post (U.par C.hd) 1 = (.echo, len) := by
    show _ = (Post.echo, groups (dg (U.par C.hd)) 3840, groups (dg (U.par C.hd)) (2048 * 32))
    rw [dF, ← K32]; unfold post; rw [show (U.par C.hd).kind = .batch from hk]; rfl
  let T : Place → Text := fun i => if i ∈ grp (U.par C.hd) then ⟨[], { ent := e i }, tagsFor o U (P i) (P i).th .load (syms (dg (U.par C.hd)) (e i))⟩ else {}
  have t : ∀ i ∈ grp (U.par C.hd), T i = ⟨[], { ent := e i }, tagsFor o U (P i) (P i).th .load (syms (dg (U.par C.hd)) (e i))⟩ := fun i hi => if_pos hi
  have z := step_emit g (n := 18) (by omega) rid (T := T) (P := fun i => { P i with sent := e i }) (fl := fun _ => none) (fun i hi => if_neg hi) fun i hi => by
    obtain ⟨s, -, y, q⟩ := hP i hi
    have s' : PartySlot o U C 18 (session o U C 18).rs.th i { P i with sent := e i } :=
      ⟨s.hd, s.name, s.me, s.party, s.rid, s.pk, s.sv, s.share, s.alive, s.round, s.th, s.phases⟩
    have kk : (P i).hd.kind = .batch := by rw [s.hd]; exact hk
    have ee : form o.E (P i).out (P i).share.sec (.load (rhoAt (P i).hd.kh) (P i).hd.K) = e i := by rw [s.hd, hK]
    have ff : (U.par (P i).hd).f = dg (U.par C.hd) := by rw [s.hd, dF]
    have q' : passed o U (P i) cs y = emit o U { P i with sent := e i } ({ ent := e i }, tagsFor o U (P i) (P i).th .load (syms (dg (U.par C.hd)) (e i))) := by
      unfold Spec.passed; rw [kk]; simp only []; rw [ee, ff]
    rw [q'] at q
    rw [t i hi, p0]
    exact ⟨s', congrArg (·.1) q, congrArg (·.2.1) q, fits_ent (x := .spread) (by decide) (el i) (tags_partySlot s _ _ _)⟩
  have st := z.1
  have q18 : ∀ i ∈ grp (U.par C.hd), let Q := (session o U C 18).P i
      Q.cs = some cs ∧ Q.sent = e i ∧ Q.out = (P i).out ∧ Q.ω = (P i).ω ∧
      tagsFor o U Q Q.th .load (syms (dg (U.par C.hd)) (e i)) = tagsFor o U (P i) (P i).th .load (syms (dg (U.par C.hd)) (e i)) := fun i hi => by
    obtain ⟨sk, q⟩ := z.2 i hi
    intro Q; rw [show Q = _ from q]; exact ⟨(hP i hi).2.1, rfl, rfl, rfl, rfl⟩
  have sl : ∀ j, (syms (dg (U.par C.hd)) v j).Len len := fun j => syms_len _ hv j
  obtain ⟨T', st', q19⟩ := go_step g (m := 18) (by omega) (by omega) st (fun j hj => (q18 j hj).1) (by omega)
    (c := { comOut o U C.hd C.salt 19 (session o U C 18).rs T with aux := [listOf o U C.hd C.salt 19 (session o U C 18).rs T (C.sums o U 18)] })
    (v := fun j => syms (dg (U.par C.hd)) v j) (nm := .loaded) (y := fun j _ => syms (dg (U.par C.hd)) v j) (x := .echo) (len := len)
    (by rw [i17]; exact p1) (by decide) (fun j _ => sl j) fun j hj => by
      intro Q y th P'
      have s := st.at g (by omega) hj
      have kk : Q.hd.kind = .batch := by rw [show Q.hd = _ from s.hd]; exact hk
      rw [fb_reply s.rid (q18 j hj).1 kk, fb_spread (by rw [show Q.hd = _ from s.hd]; exact k10) hl
        (receive_ok g (by omega) st ((post_speaks g (m := 18) (by omega) j).2.2 hj)), show Q.sent = e j from (q18 j hj).2.1]
      obtain ⟨e', fe, he⟩ := spread_ok g (m := 18) (by omega) st p0 (nm := .load) (e := e)
        (fun i hi => by rw [t i hi]; exact ⟨rfl, (q18 i hi).2.2.2.2.symm, el i⟩) fit hv hj _
      refine he.trans ?_
      have a := s.at
      have b : valV (Q.at U).G e' (groups (Q.at U).f 3840, groups (Q.at U).f (2048 * Q.hd.K)) = syms (dg (U.par C.hd)) v j := by
        rw [show (Q.at U).G = _ from a.1, show (Q.at U).f = _ from a.2.1, show Q.hd = _ from s.hd, hK]
        exact fitVec_val G fe (sl j)
      simp only []
      rw [b]; rfl
  obtain ⟨j0, h0⟩ : ∃ j, j ∈ grp (U.par C.hd) := List.exists_mem_of_length_pos (by have := G.len; omega)
  obtain ⟨-, -, -, -, c1, c2, -⟩ := post_round g (m := 18) (by omega) (by omega) st h0 (q18 j0 h0).1 (Or.inr (by omega))
  have l19 : ∀ c : Common, (cs ++ [c]).length = 18 := fun c => by rw [List.length_append, hl]; rfl
  obtain ⟨-, -, -, -, d1, d2, -⟩ := post_round g (m := 19) (by omega) (by omega) st' h0 (q19 j0 h0).2.2.1 (Or.inr (by rw [l19]))
  refine ⟨d1.trans c1, d2.trans c2, ?_, fun j hj => ?_⟩
  · rw [show 2048 * 32 = v.q.length from hv.2.symm]
    refine (readQ_syms G v fun i hi => ⟨[], ?_⟩).symm
    have x := congrFun (heard g (m := 19) (by omega) st').1 i
    have ng : ¬ Goes (U.par C.hd) (19 + 1) i := fun z => by rcases z with z | z <;> have := z.2.1 <;> omega
    unfold textsOf formAt at x
    rw [if_neg (not_not_intro ((post_speaks g (m := 19) (by omega) i).1.2 hi)), if_neg (by omega), if_neg (by omega), if_neg ng, i17] at x
    rw [List.append_nil, ← (q19 i hi).1, ← x]
  obtain ⟨-, a2, -, a4, -⟩ := post_round g (m := 19) (by omega) (by omega) st' hj (q19 j hj).2.2.1 (Or.inr (by rw [l19]))
  have s := st'.at g (by omega) hj
  have kk : ((session o U C 19).P j).hd.kind = .batch := by rw [s.hd]; exact hk
  obtain ⟨w, fw, -⟩ := syms_fit (G := grp (U.par C.hd)) (f := dg (U.par C.hd)) v
  have a := s.at
  rw [fb_reply s.rid (q19 j hj).2.2.1 kk, fb_echo (by rw [s.hd]; exact k10) (l19 _)
    (receive_ok g (by omega) st' ((post_speaks g (m := 19) (by omega) j).2.2 hj)), (q19 j hj).2.2.2.1, a.1, a.2.1,
    show ((session o U C 19).P j).hd.K = 32 by rw [s.hd]; exact hK,
    echo_ok g (m := 19) (by omega) st' (len := len) (by rw [i17]; exact p1) (nm := .loaded) (e := fun j => syms (dg (U.par C.hd)) v j)
      (fun i hi => ⟨(q19 i hi).1, (q19 i hi).2.1, sl i⟩) fw hj] at a2
  rw [show (session o U C 20).P j = _ from a2, show (session o U C 20).rs = _ from a4]
  refine ⟨⟨s.hd, s.name, s.me, s.party, s.rid, s.pk, s.sv, s.share, s.alive, s.round, rfl, s.phases⟩, ⟨_, _, congrArg some (List.append_assoc _ _ _)⟩,
    (q19 j hj).2.2.2.2.1.trans (q18 j hj).2.2.1, (q19 j hj).2.2.2.2.2.1.trans (q18 j hj).2.2.2.1, ?_, ?_, ?_, rfl⟩
  · dsimp only [Spec.still]
    rw [show 3840 = v.p.length from hv.1.symm]; exact readP_syms G v fun i hi => ⟨[], by simp only [if_pos hi, List.append_nil]⟩
  · dsimp only [Spec.still]
    rw [show 2048 * 32 = v.q.length from hv.2.symm]; exact readQ_syms G v fun i hi => ⟨[], by simp only [if_pos hi, List.append_nil]⟩
  · show (U.par ((session o U C 19).P j).hd).codes _ = _
    rw [s.hd]; exact (cs_ext _ hl _ o.E (fun _ _ => 0) [] (fun _ => 0) [] []).2.2

end
end Threshold.Moulin.Hon
