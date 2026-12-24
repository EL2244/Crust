import Honest.FGen
import Honest.SMain
import Honest.FPhDef
/-! An honest batch. -/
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
theorem fb_wpub (pk : R.pk) (hK : R.K = 32) (B : Mat) {c m : Nat} (hc : c < 32) (hm : m < 1536) :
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
  rw [hK, fb_flat 1536 _ 0 hm 32 c hc, y]
end

theorem fb_lp (E : Env) (a b : Sec) (ρ : Rho) : (form E a b (.load ρ 32)).p = tab 2816 fun n => b.p n - a.p n := by
  simp only [form]
theorem fb_lq (E : Env) (a b : Sec) (ρ : Rho) : (form E a b (.load ρ 32)).q =
    (List.range 32).flatMap fun c => tab 1536 fun n => (abar (E.xa ρ) (polyQ a.q (2816 * c)) (n / 256)).coeff (n % 256) := by
  simp only [form]
theorem fb_k {R : Par} (ok : R.Ok) (h : R.kind = .batch) : R.pk ∧ R.k = 10 ∧ R.K = 32 := by
  have p : R.pk := ⟨h, (ok.K_ok h).2⟩
  exact ⟨p, by unfold Par.k; rw [if_pos p], (ok.K_ok h).1⟩
variable {o : Ops} {U : Setup}
theorem fb_reply {Q : SP} {r cs} (h1 : Q.rid = some r) (h2 : Q.cs = some cs) (h3 : Q.hd.kind = .batch) (x sum rc) :
    reply o U Q x sum rc = Spec.batch o U Q cs x sum rc := by
  unfold reply; rw [h1, h2]; simp only [h3]
theorem fb_spread {Q : SP} {cs : List Common} {x sum rc c th} (hk : (U.par Q.hd).k = 10) (hl : cs.length = 17)
    (hr : ∀ k, receive o U Q x sum rc k = k c th) : Spec.batch o U Q cs x sum rc = spreadIn o U Q Q.th .load Q.sent x fun e =>
      let v := valV (Q.at U).G e (groups (Q.at U).f 2816, groups (Q.at U).f (1536 * Q.hd.K))
      let P' : SP := { Q with cs := some (cs ++ [c]), th := th, sent := v }
      emit o U P' ({ ent := v }, tagsFor o U P' th .loaded fun _ => v) := by
  unfold Spec.batch
  simp only []
  rw [if_neg (by omega), hr, if_pos (by omega)]
theorem fb_echo {Q : SP} {cs : List Common} {x sum rc c th} (hk : (U.par Q.hd).k = 10) (hl : cs.length = 18)
    (hr : ∀ k, receive o U Q x sum rc k = k c th) : Spec.batch o U Q cs x sum rc =
      echoIn o U Q Q.th .loaded Q.sent (groups (Q.at U).f 2816, groups (Q.at U).f (1536 * Q.hd.K)) x fun e => still { Q with
        cs := some (cs ++ [bare c]), th := th, st := readLong ptP (Q.at U).f (Q.at U).G (fun j => (e j).p) 2816
        wh := readLong ptQ (Q.at U).f (Q.at U).G (fun j => (e j).q) (1536 * Q.hd.K), unused := (U.par Q.hd).codes cs, psk := [] } := by
  unfold Spec.batch
  simp only []
  rw [if_neg (by omega), hr, if_neg (by omega)]

/-- The two rounds of loading the key. -/
theorem fb_load {C : Crew} (g : C.Good o U) (hk : C.hd.kind = .batch) {P : Place → SP} {cs : List Common} (hl : cs.length = 17)
    (rid : (session o U C 18).rs.rid = C.rid o U) {v : Vec} (hv : v.Len (2816, 1536 * 32))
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
  have el : ∀ i, (e i).Len (2816, 1536 * 32) := fun i => PB.form_len _ _ _ _ fun _ _ _ h => by cases h
  have p0 : post (U.par C.hd) (18 - 1 - inner (U.par C.hd)) = (.spread, 2816, 1536 * 32) := by
    rw [i17, ← K32]; unfold post; rw [show (U.par C.hd).kind = .batch from hk]; rfl
  let len : Nat × Nat := (groups (dg (U.par C.hd)) 2816, groups (dg (U.par C.hd)) (1536 * 32))
  have p1 : post (U.par C.hd) 1 = (.echo, len) := by
    show _ = (Post.echo, groups (dg (U.par C.hd)) 2816, groups (dg (U.par C.hd)) (1536 * 32))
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
      have b : valV (Q.at U).G e' (groups (Q.at U).f 2816, groups (Q.at U).f (1536 * Q.hd.K)) = syms (dg (U.par C.hd)) v j := by
        rw [show (Q.at U).G = _ from a.1, show (Q.at U).f = _ from a.2.1, show Q.hd = _ from s.hd, hK]
        exact fitVec_val G fe (sl j)
      simp only []
      rw [b]; rfl
  obtain ⟨j0, h0⟩ : ∃ j, j ∈ grp (U.par C.hd) := List.exists_mem_of_length_pos (by have := G.len; omega)
  obtain ⟨-, -, -, -, c1, c2, -⟩ := post_round g (m := 18) (by omega) (by omega) st h0 (q18 j0 h0).1 (Or.inr (by omega))
  have l19 : ∀ c : Common, (cs ++ [c]).length = 18 := fun c => by rw [List.length_append, hl]; rfl
  obtain ⟨-, -, -, -, d1, d2, -⟩ := post_round g (m := 19) (by omega) (by omega) st' h0 (q19 j0 h0).2.2.1 (Or.inr (by rw [l19]))
  refine ⟨d1.trans c1, d2.trans c2, ?_, fun j hj => ?_⟩
  · rw [show 1536 * 32 = v.q.length from hv.2.symm]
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
    rw [show 2816 = v.p.length from hv.1.symm]; exact readP_syms G v fun i hi => ⟨[], by simp only [if_pos hi, List.append_nil]⟩
  · dsimp only [Spec.still]
    rw [show 1536 * 32 = v.q.length from hv.2.symm]; exact readQ_syms G v fun i hi => ⟨[], by simp only [if_pos hi, List.append_nil]⟩
  · show (U.par ((session o U C 19).P j).hd).codes _ = _
    rw [s.hd]; exact (cs_ext _ hl _ o.E (fun _ _ => 0) [] (fun _ => 0) [] []).2.2

theorem batch_ok (eng : TrueP) : Batch := by
  intro o U C y k x snd hk kh nm R s kept hw few
  obtain ⟨sh, kt, tt, F, fit, fs⟩ := kept
  have ok : R.Ok := snd.1.1
  have hk' : R.kind = .batch := hk
  have pk := (fb_k ok hk').1
  have k10 := (fb_k ok hk').2.1
  have K32 := (fb_k ok hk').2.2
  have kp : ∀ i, keyPlaces R i = [] := fun i => by unfold keyPlaces; rw [hk']
  have old : ∀ i ∈ R.places, (C.start o U i).2.pk = (F i).pk := fun i hi => by
    show ((C.file i).map (·.pk)).getD _ = _
    rw [(fs i hi).1]; rfl
  have g : C.Good o U := ⟨snd, fun h => (by rw [hk] at h; cases h), fun i hi j hj ne _ => (by
    rw [old i hi, old j hj]; exact ((fs i hi).2.2.2.2 j hj ne).1), fun ⟨i, _, z, hz, _⟩ => by
    rw [start_cts', show keyPlaces (U.par C.hd) _ = [] from kp _] at hz; cases hz⟩
  have sub : ∀ i ∈ R.S, i ∈ R.places := fun i hi => List.mem_append_left _ hi
  have key : ∀ i ∈ R.S, C.key o U i = (F i).share := fun i hi => by
    have m := start_me g (sub i hi)
    show (if (C.start o U i).2.i ∈ R.S then ((C.file i).map (·.share)).getD .nil else .nil) = _
    rw [m, if_pos hi, (fs i (sub i hi)).1]; rfl
  obtain ⟨dn, d, ⟨fa, sup, av, rnd⟩, drawn⟩ := done_batch eng g hk hw few
  have i17 : inner R = 17 := (inner_vals ok).2.1 hk'
  have nr : ¬ R.kind = .reshare := by rw [hk']; decide
  have gS : grp R = R.S := by unfold grp; rw [if_neg nr]
  obtain ⟨P, hP⟩ := dn.pick
  have dcs := dn.cs; have drid := dn.rid; have dh := dn.h
  rw [show inner (U.par C.hd) = 17 from i17] at hP dcs drid dh
  rw [show grp (U.par C.hd) = R.S from gS] at hP
  let σ := shr R (C.mat o) (C.om o U) (C.key o U) (C.side o U)
  let a := val R (C.mat o) (C.om o U) (C.key o U) (C.side o U)
  have out : ∀ i ∈ R.S, (P i).out = (σ i).add (R.priv (vw (C.om o U) i) i) := fun i hi => by
    rw [(hP i hi).2.2.1]
    have st : R.stop i = 17 := by unfold Par.stop; rw [if_neg nr, if_neg fun z => z.2 hi, k10]
    show R.out _ _ _ = (shr R _ _ _ _ i).add _
    unfold shr Par.out; rw [st]; simp only [hk']; rfl
  have lo : ∀ i ∈ R.S, (∀ n, n < pv → (P i).out.p n = (σ i).p n) ∧ (P i).out.q = (σ i).q := fun i hi => by
    rw [out i hi]
    have z := PB.priv_low R (vw (C.om o U) i) i
    refine ⟨fun n hn => ?_, funext fun n => ?_⟩
    · show _ + _ = _
      rw [z.1 n hn]; grind
    · show _ + _ = _
      rw [z.2 n]; grind
  have kf : FitS R.f R.S (fun i => (P i).share.sec) (keySec x) :=
    ⟨fun n => ((fit.1 n).subset sub).congr fun i hi => by simp only [(hP i hi).1.share, key i hi],
     fun n => ((fit.2 n).subset sub).congr fun i hi => by simp only [(hP i hi).1.share, key i hi]⟩
  have ρ : rhoAt C.hd.kh = k.ρ := by rw [kh]; rfl
  let v := form o.E a (keySec x) (.load (rhoAt C.hd.kh) 32)
  have hl : (session o U C 18).rs.cs.length = 17 := by rw [dcs]; exact cs_len _ _ _ _ _ 17
  obtain ⟨c1, c2, c3, Q⟩ := fb_load g hk (P := P) hl drid (v := v) (PB.form_len _ _ _ _ fun _ _ _ h => by cases h)
    (fun i hi => ⟨(hP i hi).1, (hP i hi).2.1, _, (hP i hi).2.2.2.2⟩)
    (fitVec_congr (fitVec_form o.E fa kf _ rfl) fun i hi => PB.form_low o.E _ (lo i hi).1 (lo i hi).2 _ rfl trivial)
  have cs : s.rs.cs = (C.play o U 17).cs := c1.trans dcs
  have yp : ypub R s.rs.cs s.rs.h = ypub R (C.play o U 17).cs (C.play o U 17).h := by
    rw [cs, show s.rs.h = strips (C.play o U 17).h from c2.trans dh, ypub_strips]
  rw [show (U.par C.hd).K = 32 from K32] at sup av
  refine ⟨d, a, v.q, ⟨⟨snd.1, hk, kh⟩, ⟨sh, kt, tt, ⟨fun n => (kf.1 n).congr fun i hi => ?_, fun n => (kf.2 n).congr fun i hi => ?_⟩⟩,
    ⟨sup, fun n _ => by rw [cs]; exact av n⟩, ⟨fun n hn => (fa.1 n).congr fun i hi => ?_, fun n => (fa.2 n).congr fun i hi => ?_⟩,
    fun p e hp he => ?_, fun c m hc hm => ?_, fun c hc n hn => ?_, fun c hc => ⟨List.not_mem_nil, ?_⟩, fun i hi => ?_⟩, by rw [cs]; exact drawn, c3, fun i hi => ?_⟩
  · exact congrArg (·.sec.p n) ((Q i hi).1.share.trans (hP i hi).1.share.symm)
  · exact congrArg (·.sec.q n) ((Q i hi).1.share.trans (hP i hi).1.share.symm)
  · exact (congrArg (·.p n) (Q i hi).2.2.1).trans ((lo i hi).1 n hn)
  · exact (congrArg (·.q n) (Q i hi).2.2.1).trans (congrFun (lo i hi).2 n)
  · refine Eq.trans (lsum_congr fun i hi => ?_) (pad_sum Fin.val R.S fun a b => stP (C.om o U) .late a b (8192 * p + e))
    rw [← (reads_p (C.om o U) i).padAt]
    refine (congrArg (·.p (pv + 8192 * p + e)) ((Q i hi).2.2.1.trans (out i hi))).trans ?_
    have z : (σ i).p (pv + 8192 * p + e) = 0 := by
      show (shr R _ _ _ _ i).p _ = 0
      unfold shr; simp only [hk']; unfold Par.outP; simp only []
      rw [if_neg (by unfold pv; omega), if_pos (by unfold pv xb; omega), if_neg (by
        unfold Par.inX; rw [decide_eq_true_eq]; unfold pv xb nPh; omega)]
    show (σ i).p _ + (R.priv _ i).p _ = _
    rw [z]; unfold Par.priv; simp only []
    rw [if_pos ⟨hk', by omega, by omega⟩, show pv + 8192 * p + e - pv = 8192 * p + e by omega, if_pos (by omega)]
    grind
  · unfold wFull
    have w : wpub (o.E.xa k.ρ) R (C.play o U 17).cs c m =
        (abar (C.mat o) (polyQ (ypub R (C.play o U 17).cs (C.play o U 17).h c) 0) (m / 256)).coeff (m % 256) :=
      fb_wpub R (C.mat o) (C.om o U) (C.key o U) (C.side o U) pk K32 _ hc hm
    rw [yp, cs, w,
      show v.q = _ from fb_lq _ _ _ _, fb_flat 1536 _ 0 hm 32 c hc, ρ, show C.mat o = o.E.xa k.ρ by unfold Crew.mat; rw [ρ]]
    exact fb_abar (o.E.xa k.ρ) a.q (ypub R (C.play o U 17).cs (C.play o U 17).h c) (2816 * c) (m / 256) (m % 256)
  · obtain ⟨X, δ, e1, e2⟩ := rnd c hc n hn
    refine ⟨X, δ, e1, ?_⟩
    rw [yp, cs]
    refine e2.trans (congrArg (· + _) (lsum_congr fun i hi => ?_))
    have hi' : i ∈ R.S := by unfold Par.D at hi; rw [if_neg nr] at hi; exact List.mem_of_mem_take hi
    have w : (s.P i).ω = C.blocks o U i := (Q i hi').2.2.2.1.trans ((hP i hi').2.2.2.1 hk)
    rw [w]; unfold Par.dither; rw [vw_blk]; rfl
  · split
    · trivial
    · rcases List.mem_append.1 hc with h | h
      · have := List.mem_range.1 h; omega
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        have := List.mem_range.1 hz
        show 1024 + z - 1024 < R.nph s.rs.cs
        omega
  · obtain ⟨b, b2, -, -, b5, b6, b7, b8⟩ := Q i hi
    refine ⟨b.hd, b.me, b.alive, by rw [b.rid]; rfl, by rw [b.name, nm]; rfl, b.th, by rw [show s.rs.cs = _ from c1]; exact b2,
      by rw [show s.rs.cs = _ from c1]; exact hl, b6, b5.trans ((fb_lp _ _ _ _).trans (tab_congr fun n hn => ?_)), by rw [show s.rs.cs = _ from c1]; exact b7,
      by rw [b.phases]; rfl, by rw [b.phases]; rfl, by rw [b8]; rfl, fun j hj ne => ?_⟩
    · show (keySec x).p n - a.p n = _
      rw [show a.p n = _ from av n]
      simp only [keySec, newB, if_pos hn]
    · rw [b.pk, (Q j hj).1.pk]
      refine ⟨pk_symm g (sub i hi) (sub j hj) ne, ?_⟩
      rw [pk_old g (sub i hi) (by rw [show keyPlaces (U.par C.hd) i = [] from kp i]; exact List.not_mem_nil), old i (sub i hi)]
      exact ((fs i (sub i hi)).2.2.2.2 j (sub j hj) ne).2
  · have hi' : i ∈ R.S := by unfold Par.D at hi; rw [if_neg nr] at hi; exact List.mem_of_mem_take hi
    refine ((Q i hi').2.2.2.1.trans ((hP i hi').2.2.2.1 hk)).trans ?_
    obtain ⟨_, t, -, e, -⟩ := first_res g (sub i hi')
    have np : nPairs R = 40 := by
      unfold nPairs; rw [if_pos pk]; unfold Index.Task.Kc Index.Task.Ka; rw [R.task.K_eq]; rfl
    have sd : C.seeds o U i = (List.range 40).map fun c => derive o (C.start o U i).2.sv (.seed (session o U C 1).rs.th i c) := by
      unfold Crew.seeds; rw [e]; show List.map _ (if _ then _ else _) = _
      rw [if_pos ⟨hk, hi⟩, show nPairs (U.par C.hd) = 40 from np]
    unfold Crew.blocks Crew.dithers
    rw [hk, sd]
    refine congrArg omOf (List.ext_getElem (by simp [tab]) fun n h1 h2 => ?_)
    simp [tab]
end
end Threshold.Moulin.Hon
