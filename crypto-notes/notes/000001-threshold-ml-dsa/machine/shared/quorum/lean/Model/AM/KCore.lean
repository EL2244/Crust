import Model.AM.KCoreB
set_option linter.unusedSectionVars false
namespace E2E.AD.MK
open Lean.Grind MM MM.Pg Fields Classical E2E.PE
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2 Par.k

variable {R : Par} {i : Id} (h : R.Ok) (h' : (R.addC i).Ok) [Plain R] (hk : R.kind ≠ .reshare) {t : RunSt} {c0 : List Common}
  (S : Struct R t c0) (σ : Bool) (D0 : Nat → FP) (Q0 : Nat → Fq) {ω0 ω1 : Om}
include h h' hk S

theorem core_send' (g : ConsAll R ω0 t) (N : Near ω1 (tr (coreAmt R t c0 i σ D0 Q0 ω0) ω0)) :
    ∀ j ∈ R.hon R.S, ∀ r, r ≤ R.k + 6 →
      let m := R.sendKB (R.viewAt ω0 t j) j ((t.tr j).take r); let m' := R.sendKB (R.viewAt ω1 t j) j ((t.tr j).take r)
      m'.sum = m.sum ∧ m'.ent = m.ent ∧ m'.plain = m.plain ∧ m'.kept = m.kept := by
  intro j hj r hr
  have gP : ∀ v, InP R v → Cons ptP R.f (rcvH R v) fun j => shAtP R ω0 t j v := by
    unfold ConsAll at g; rw [if_neg hk, if_neg (npk R)] at g; exact g.1
  have kr := k_range (R := R)
  have cs : ((t.tr j).take r).map (·.com) = c0.take r := by rw [← S.coms j hj, List.take_take, Nat.min_eq_left hr, List.map_take]
  have len : ((t.tr j).take r).length = r := by
    have := congrArg List.length cs; rw [List.length_map, List.length_take (l := c0), S.len] at this; omega
  obtain ⟨x, y⟩ := core_sh' h h' hk σ D0 Q0 N
  have hP := (lt_P_q (Nat.le_refl 256)).1; have hQ := (lt_P_q (Nat.le_refl 256)).2
  have mD : j ∈ R.D → ∀ v, j ∈ rcvH R v := fun hi v => (rcvH_facts h hP v).2.2 (mem_hon.2 ⟨hi, (mem_hon.1 hj).2⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [send_sum, send_sum, cs, len]
    split
    · rename_i hi
      obtain ⟨f1, f2⟩ := forms_l h S hr
      congr 1
      refine addPad_ext _ fun n F hF => ?_
      have r0 : r ≠ 0 := fun e => by subst e; simp [forms] at hF
      have rk : r ≤ R.k + 3 := by
        refine byContradiction fun c => ?_
        have : forms R (c0.take r) = [] := by
          unfold forms; rw [List.length_take, S.len, Nat.min_eq_left hr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [this] at hF; cases hF
      have hn : n < 2 ^ 22 := by have := (List.getElem?_eq_some_iff.1 hF).1; omega
      have FO := f2 F (List.mem_of_getElem? hF)
      have md : Mid (.show (r + 2)) := by
        constructor <;> intro e <;> have := congrArg Fin.val (Sum.inr.inj e) <;> simp only [] at this <;> omega
      rw [padAt_sh (view_core' h h' hk σ D0 Q0 N j).1 md, (core_sh_take _ _ _ r0).1, (core_sh_take _ _ _ r0).1]
      have e1 : (fun a b => (coreAmt R t c0 i σ D0 Q0 ω0).p (.show (r + 2)) a b n) = star (R.hon R.D)
          (showU R (c0.take r) (shAtP R ω0 t) (dm (InP R) (fillP R c0 D0) (mu R i σ)) n) := by
        funext a b
        simp only [coreAmt, Lab.show, dealD_pad, showS, hn, and_true, Nat.mod_lt _ (show 0 < 32 by omega), if_true,
          show (r + 2) % 32 - 2 = r by omega]; grind
      have e2 : showU R (c0.take r) (shAtP R ω0 t) (dm (InP R) (fillP R c0 D0) (mu R i σ)) n = fun k => R.wt ptP k *
          (F (shAtP R ω0 t k) - F fun v => shAtP R ω0 t k v + dm (InP R) (fillP R c0 D0) (mu R i σ) v (ptP k)) := by
        funext k; simp only [showU, hF]
      rw [e1, e2, star_hon_spec R (D_nodup h) (sum_zero' h h' gP _ σ FO) j (mem_hon.2 ⟨hi, (mem_hon.1 hj).2⟩)]
      have e3 : F (R.shP (R.viewAt ω1 t j) j (t.tr j)) =
          F fun v => shAtP R ω0 t j v + dm (InP R) (fillP R c0 D0) (mu R i σ) v (ptP j) :=
        FO.reads _ _ fun v hv => (x v hv j (mD hi v)).trans (by rw [dm, if_pos hv])
      rw [e3]; unfold shAtP; grind
    · rfl
  · rw [send_ent, send_ent, cs]
    by_cases r0 : r = 0
    · subst r0; unfold entOf
      simp only [List.take_zero, List.length_nil, show ¬ 0 = R.k + 5 by omega, show ¬ 0 = R.k by omega,
        show ¬ 0 = R.k + 2 by omega, show ¬ 0 = R.k + 4 by omega, if_false]
    · rw [(core_sh_take _ _ _ r0).1, (core_sh_take _ _ _ r0).1, (core_sh_take _ _ _ r0).2, (core_sh_take _ _ _ r0).2]
      exact ent_move' h S (lsame D0 h S Q0) (fun n hn => x (.inr n) hn j hj) (fun hi v hv => x v hv j (mD hi v))
        (fun n hn => y (.inr n) hn j hj) (fun hi n hn => y (.inl n) hn j (mD hi _)) hr
  · obtain ⟨u, w⟩ := view_deal' h h' hk σ D0 Q0 N j
    rw [(send_deal _ _ _).1, (send_deal _ _ _).1, (send_deal _ _ _).2, (send_deal _ _ _).2]
    unfold Par.dealMsg
    simp only [piece_sh h hP (dm_adm h h' hk _ _ _) u _ (ndeal_small h hk _).1,
      piece_sh h hQ (dm_adm h h' hk _ _ _) w _ (ndeal_small h hk _).2]
    exact ⟨trivial, trivial⟩

theorem core_cancel (N : Near ω1 (tr (coreAmt R t c0 i false D0 Q0 ω0) ω0)) (l : Lab) (a b : Id) (n : Nat) :
    (coreAmt R t c0 i false D0 Q0 ω0).p l a b n + (coreAmt R t c0 i true D0 Q0 ω1).p l a b n = 0 ∧
    (coreAmt R t c0 i false D0 Q0 ω0).q l a b n + (coreAmt R t c0 i true D0 Q0 ω1).q l a b n = 0 := by
  refine ⟨?_, dealD_cancel (dm_neg _ _) l a b n⟩
  have e1 := dealD_cancel (R := R) (dm_neg (R := R) (i := i) (InP R) (fillP R c0 D0)) l a b n
  have e2 : showS R c0 (shAtP R ω0 t) (dm (InP R) (fillP R c0 D0) (mu R i false)) l a b n +
      showS R c0 (shAtP R ω1 t) (dm (InP R) (fillP R c0 D0) (mu R i true)) l a b n = 0 := by
    cases l with
    | inl _ => simp only [showS]; grind
    | inr z =>
      simp only [showS]; split
      · refine star_cancel _ (fun j hj => ?_) a b
        have tk : c0.take (z.val - 2) = c0.take (min (z.val - 2) (R.k + 6)) := by
          rw [← List.take_take, List.take_of_length_le (l := c0) (i := R.k + 6) (Nat.le_of_eq S.len)]
        rw [tk]
        unfold showU
        cases hF : (forms R (c0.take (min (z.val - 2) (R.k + 6))))[n]? with
        | none => grind
        | some F =>
          have FO := (forms_l h S (Nat.min_le_right _ _)).2 F (List.mem_of_getElem? hF)
          have x := fun v hv => (core_sh' h h' hk false D0 Q0 N).1 v hv j ((rcvH_facts h (lt_P_q (Nat.le_refl 256)).1 v).2.2 hj)
          have a1 : F (shAtP R ω1 t j) = F fun v => shAtP R ω0 t j v + dm (InP R) (fillP R c0 D0) (mu R i false) v (ptP j) :=
            FO.reads _ _ fun v hv => (x v hv).trans (by rw [dm, if_pos hv])
          have a2 : F (fun v => shAtP R ω1 t j v + dm (InP R) (fillP R c0 D0) (mu R i true) v (ptP j)) = F (shAtP R ω0 t j) :=
            FO.reads _ _ fun v hv => by
              have := mu_opp (R := R) (i := i) (ptP j)
              rw [x v hv, dm, if_pos hv]; grind
          simp only [a1, a2]; grind
      · grind
  show _ + _ + (_ + _) = _
  grind

theorem core_out (N : Near ω1 (tr (coreAmt R t c0 i false D0 Q0 ω0) ω0)) : ∀ j ∈ R.hon R.S,
    R.outAt ω0 t c0 j = (R.outAt ω1 t c0 j).add (mAt (linOut R c0 D0 Q0) R i j) := by
  intro j hj
  obtain ⟨x, y⟩ := out_forms h hk S
  obtain ⟨u, v⟩ := core_sh' h h' hk false D0 Q0 N
  refine sec_ext (funext fun n => ?_) (funext fun n => ?_)
  · obtain ⟨w, a, b⟩ := x n
    simp only [core_outAt, Sec.add, Sec.sub, Sec.at, mAt, linOut, b]
    rw [aff_move w (s := shAtP R ω0 t j) (s' := shAtP R ω1 t j) (a := fun _ => 0) (a' := fillP R c0 D0) (c := mu R i false (ptP j))
      fun z hz => by obtain ⟨m, rfl, hm⟩ := a z hz; rw [u (.inr m) hm j hj]; grind]
    simp only [mu, Bool.false_eq_true, if_false]; grind
  · obtain ⟨w, a, b⟩ := y n
    simp only [core_outAt, Sec.add, Sec.sub, Sec.at, mAt, linOut, b]
    rw [aff_move w (s := shAtQ R ω0 t j) (s' := shAtQ R ω1 t j) (a := fun _ => 0) (a' := fillQ R c0 Q0) (c := mu R i false (ptQ j))
      fun z hz => by obtain ⟨m, rfl, hm⟩ := a z hz; rw [v (.inr m) hm j hj]; grind]
    simp only [mu, Bool.false_eq_true, if_false]; grind

omit h h' hk S in
theorem coreM : StCoreM := fun R i t c0 h h' _ hk np S =>
  have : Plain R := .of_ok h np
  have lp : ∀ D0 n, n < R.nP → fillP R c0 D0 (.inr n) = D0 n := fun _ _ hn => if_pos hn
  have lq : ∀ Q0 n, n < R.nq → fillQ R c0 Q0 (.inr n) = Q0 n := fun _ _ hn => if_pos hn
  { lowP := lp
    lowW := fun _ _ hn => if_pos hn
    lowQ := lq
    wsumP := wsum h h' (lt_P_q (Nat.le_refl 256)).1
    wsumQ := wsum h h' (lt_P_q (Nat.le_refl 256)).2
    quiet := fun σ D0 Q0 ω => core_quiet h h' hk σ D0 Q0 ω
    far := fun σ D0 Q0 ω l a b n hl => core_far' σ D0 Q0 ω l a b n hl
    sh := fun σ D0 Q0 _ _ N j hj =>
      ⟨fun n hn => lp D0 n hn ▸ (core_sh' h h' hk σ D0 Q0 N).1 (.inr n) (by show n < _; omega) j hj,
       fun n hn => lq Q0 n hn ▸ (core_sh' h h' hk σ D0 Q0 N).2 (.inr n) (by show n < _; omega) j hj⟩
    send := fun σ D0 Q0 _ _ g N => core_send' h h' hk S σ D0 Q0 g N
    cancel := fun D0 Q0 _ _ N => core_cancel h h' hk S D0 Q0 N
    out := fun D0 Q0 _ _ N => core_out h h' hk S D0 Q0 N
    peek := fun σ D0 Q0 _ _ N => core_peek' h h' hk σ D0 Q0 N }

end E2E.AD.MK
