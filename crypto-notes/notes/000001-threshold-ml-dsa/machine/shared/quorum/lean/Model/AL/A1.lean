import Model.AL.A1a
/-! The answers of the vault on the true runs are sane. -/
namespace E2E.AL.A1
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E.AD
open E2E.PG (Ext supp_ask scrub form_sane pars_cons joined_cons passed_cons passCs_scrub passCs RI StepOk)
open E2E.PC.Real (LowSt eng_act eng_init low_hash supp_liftL supp_callRun)
attribute [local irreducible] unifT form

structure VI (h : VH) (s : VSt × LowSt) : Prop where
  len : s.1.kinds.length = h.pars.length
  run : ∀ n R, h.pars[n]? = some R → ∃ ω t, s.2.2[n]? = some (some (R, ω, t)) ∧ RunOk h n R t
  old : ∀ n i cs, h.Passed n i cs → n < h.pars.length
  tbl : Ext h.tbl s.2.1

theorem VI.other {h : VH} {s s' : VSt × LowSt} (k : VI h s) {q : VQ} {a : VA} (h1 : ∀ R, q ≠ .new R)
    (h2 : ∀ n i x, q ≠ .reply n i x) (e1 : s'.1.kinds = s.1.kinds) (e2 : s'.2.2 = s.2.2)
    (e3 : Ext (VH.tbl ((q, a) :: h)) s'.2.1) : VI ((q, a) :: h) s' := by
  have p : VH.pars ((q, a) :: h) = h.pars := by rw [pars_cons]; cases q <;> first | exact absurd rfl (h1 _) | simp
  refine ⟨by rw [p, e1]; exact k.len, fun n R e => ?_, fun n i cs e => ?_, e3⟩
  · obtain ⟨ω, t, a1, a2⟩ := k.run n R (p ▸ e)
    exact ⟨ω, t, e2 ▸ a1, a2.cons fun i x _ _ _ c => absurd c (h2 _ _ _)⟩
  · rcases passed_cons e with e | ⟨x, _, _, c, _⟩
    · rw [p]; exact k.old n i cs e
    · exact absurd c (h2 _ _ _)

theorem VI.act {m : Nat} {h : VH} {s : VSt × LowSt} (k : VI h s) {v : VSt} (hv : v.kinds = s.1.kinds) {n : Nat} {i : Id}
    {x : RunIn} {q : VQ} (hn : n < h.pars.length) (p : ∀ a, VH.pars ((q, a) :: h) = h.pars)
    (tb : ∀ a, VH.tbl ((q, a) :: h) = h.tbl)
    (hj : ∀ j J, x = .join j J → (∃ l kn src, q = .join n j l kn src) ∧ ∀ R, h.pars[n]? = some R → R.C j = false)
    (hr : ∀ n' j y, q = .reply n' j y → n' = n ∧ x = .reply j y) {r}
    (hs : ((callRun v n i (.act x)).run (low eng m).step s.2).Supp r) :
    VI ((q, r.1.1) :: h) (r.1.2, r.2) ∧ ∃ R t t' o, h.pars[n]? = some R ∧ RunOk h n R t ∧
      r.1.1 = .out (scrub o) ∧ StepOk R t t' x (passCs o) := by
  obtain ⟨st, u, e, hu, a1, a2, a3⟩ := supp_callRun hs
  obtain ⟨ω, t, b1, b2⟩ := k.run n _ (List.getElem?_eq_getElem hn)
  rw [b1] at e; cases e
  obtain ⟨t', c1, c2⟩ := eng_act b2.inv x hu
  refine ⟨⟨by rw [p]; exact (congrArg List.length (a2.trans hv)).trans k.len, fun n' R e => ?_, fun n' j cs e => ?_,
    by rw [tb, a3]; exact k.tbl⟩, _, t, t', u.1, List.getElem?_eq_getElem hn, b2, a1, c2⟩
  · rw [p] at e
    by_cases c : n' = n
    · subst c
      have e0 := e
      rw [List.getElem?_eq_getElem hn] at e; cases e
      refine ⟨ω, t', ?_, c2.inv, fun j hj' => ?_, fun j hj' => ?_, fun j cs e => ?_⟩
      · rw [a3, c1]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 b1).1
      · rcases c2.new j hj' with d | ⟨J, d⟩
        · exact b2.hon j d
        · exact (hj j J d).2 _ e0
      · rcases c2.new j hj' with d | ⟨J, d⟩
        · exact (b2.joined j d).imp fun _ => joined_cons _
        · obtain ⟨l, kn, src, rfl⟩ := (hj j J d).1
          exact ⟨src, l, kn, _, List.mem_cons_self⟩
      · rcases passed_cons e with d | ⟨y, o, f, d1, d2⟩
        · exact (b2.passed j cs d).imp id fun this => ⟨(c2.mono j this.1).1, Nat.le_trans this.2 (c2.mono j this.1).2⟩
        · rw [a1] at d2
          obtain ⟨i', y', f1, -, -, -, f2, f3, -⟩ := c2.pass cs (passCs_scrub (VA.out.inj d2))
          rw [(hr _ _ _ d1).2] at f1; cases f1
          exact .inr ⟨f2, f3⟩
    · obtain ⟨ω', s', d1, d2⟩ := k.run n' R e
      refine ⟨ω', s', ?_, d2.cons fun j y _ _ _ d _ => c (hr _ _ _ d).1⟩
      rw [a3]; exact (List.getElem?_set_ne (Ne.symm c)).trans d1
  · rw [p]
    rcases passed_cons e with d | ⟨y, _, _, d, _⟩
    · exact k.old n' j cs d
    · rw [(hr _ _ _ d).1]; exact hn

theorem VI.step (G : End) (E : Env) (cap : Caps) {h : VH} {s : VSt × LowSt} {q : VQ} (k : VI h s) (hl : LegalN G E h cap q) {r}
    (hs : ((vaultN G E s.1 q).run (low eng cap.run).step s.2).Supp r) :
    SaneStep h q r.1.1 ∧ VI ((q, r.1.1) :: h) (r.1.2, r.2) := by
  cases q with
  | hash x =>
    simp only [vaultN, vault, askH, liftL, Prog.map, Prog.bind] at hs
    obtain ⟨u, hu, hs⟩ := supp_ask hs
    obtain ⟨y, τ', rfl, e1, e2⟩ := low_hash hu
    rw [supp_pure hs]
    refine ⟨⟨y, rfl, fun y' e => ?_⟩, k.other (fun _ => nofun) (fun _ _ _ => nofun) rfl rfl fun z w e => ?_⟩
    · have := e2 _ _ (k.tbl _ _ e); rw [e1] at this; cases this; rfl
    · change look ((x, y) :: h.tbl) z = some w at e
      simp only [look] at e
      split at e
      · rename_i c; cases e; exact c ▸ e1
      · exact e2 _ _ (k.tbl _ _ e)
  | new R =>
    obtain ⟨st, u, e, hu, a1, a2, a3⟩ := supp_callRun hs
    obtain ⟨b1, ω, b2⟩ := eng_init hu
    have p : ∀ a, VH.pars ((.new R, a) :: h) = h.pars ++ [R] := fun a => pars_cons ..
    refine ⟨trivial, ⟨by rw [p, a2]; simp [k.len], fun n R' c => ?_, fun n i cs c => ?_, by rw [a3]; exact k.tbl⟩⟩
    · rw [p] at c
      by_cases d : n < h.pars.length
      · rw [List.getElem?_append_left d] at c
        obtain ⟨ω', t, d1, d2⟩ := k.run n R' c
        refine ⟨ω', t, ?_, d2.cons fun _ _ _ _ _ => nofun⟩
        rw [a3]; exact (List.getElem?_set_ne (by rw [k.len]; omega)).trans d1
      · have f : n = h.pars.length := by have := (List.getElem?_eq_some_iff.1 c).1; simp at this; omega
        subst f
        simp at c; subst c
        refine ⟨ω, .init, ?_, RI.init _, fun _ => nofun, fun _ => nofun, fun i cs c => ?_⟩
        · rw [a3, b2, ← k.len]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1
        · rcases passed_cons c with c | ⟨_, _, _, c, _⟩
          · exact absurd (k.old _ i cs c) d
          · cases c
    · rcases passed_cons c with c | ⟨_, _, _, c, _⟩
      · have := k.old n i cs c; rw [p]; simp; omega
      · cases c
  | join n i l kn src =>
    obtain ⟨R, e, -, hc, -⟩ := hl.2.2.2
    simp only [vaultN, vault] at hs
    exact ⟨trivial, (k.act (q := .join n i l kn src) (x := .join i ⟨l, kn, _⟩) (by rfl) (List.getElem?_eq_some_iff.1 e).1
      (fun a => by simp [pars_cons]) (fun _ => rfl)
      (fun j J c => by cases c; exact ⟨⟨_, _, _, rfl⟩, fun R' e' => by rw [e] at e'; cases e'; exact hc⟩) (fun _ _ _ => nofun) hs).1⟩
  | reply n i x =>
    obtain ⟨a, R, t, t', o, b1, b2, b3, b4⟩ := k.act (q := .reply n i x) (x := .reply i x) rfl hl.2.2.2
      (fun a => by simp [pars_cons]) (fun _ => rfl) (fun _ _ => nofun) (fun _ _ _ c => by cases c; exact ⟨rfl, rfl⟩) hs
    refine ⟨?_, a⟩
    rw [b3]
    cases o with
    | pass o cs f =>
      obtain ⟨i', y, c1, c2, c3, c4, c6, -, c5⟩ := b4.pass cs rfl
      cases c1
      refine ⟨R, b1, c2, c3, fun cs' d => ?_, fun j hj => b2.joined j (c5 j hj)⟩
      rcases b2.passed i cs' d with z | z
      · rcases b4.new i c6 with w | ⟨J, w⟩
        · rw [b2.hon i w] at z; cases z
        · cases w
      · have := z.2; omega
    | _ => trivial
  | fin n i =>
    obtain ⟨a, R, t, t', o, b1, b2, b3, b4⟩ := k.act (q := .fin n i) (x := .fin i) rfl hl.2.2.2
      (fun a => by simp [pars_cons]) (fun _ => rfl) (fun _ _ => nofun) (fun _ _ _ => nofun) hs
    refine ⟨?_, a⟩
    rw [b3]
    cases o with
    | pass o cs f => obtain ⟨_, _, c, -⟩ := b4.pass cs rfl; cases c
    | _ => trivial
  | peek n i l kn =>
    exact ⟨trivial, (k.act (q := .peek n i l kn) (x := .peek i ⟨l, kn, .nil⟩) rfl hl.2.2.2 (fun a => by simp [pars_cons]) (fun _ => rfl)
      (fun _ _ => nofun) (fun _ _ _ => nofun) hs).1⟩
  | form n i w =>
    rw [supp_pure hs]
    exact ⟨form_sane .., k.other (fun _ => nofun) (fun _ _ _ => nofun) rfl rfl k.tbl⟩
  | store n i p ky d => rw [supp_pure hs]; exact ⟨trivial, k.other (fun _ => nofun) (fun _ _ _ => nofun) rfl rfl k.tbl⟩
  | guess n p g => rw [supp_pure hs]; exact ⟨trivial, k.other (fun _ => nofun) (fun _ _ _ => nofun) rfl rfl k.tbl⟩
  | encResp n i I y =>
    obtain ⟨⟨b, a1⟩, a2, a3⟩ := supp_liftL _ _ hs
    exact ⟨trivial, k.other (fun _ => nofun) (fun _ _ _ => nofun) (by rw [a1]) a2 fun z w e => a3 z w (k.tbl z w e)⟩
  | forge n ky M σ =>
    obtain ⟨⟨b, a1⟩, a2, a3⟩ := supp_liftL _ _ hs
    exact ⟨trivial, k.other (fun _ => nofun) (fun _ _ _ => nofun) (by rw [a1]) a2 fun z w e => a3 z w (k.tbl z w e)⟩

theorem VI.corruption {m : Nat} {h : VH} {s : VSt × LowSt} (k : VI h s) {pl : List (Nat × Id)} {r : List Om × LowSt}
    (hs : ((corruptionAll pl).run (stL m) s.2).Supp r) : VI (remark pl h) (s.1, r.2) := by
  obtain ⟨a, b⟩ := supp_corruptionAll (g := h) pl hs
  refine ⟨by rw [remark_len]; exact k.len, fun n R e => ?_, fun n i cs e => by rw [remark_len]; exact k.old n i cs (remark_passed.1 e), ?_⟩
  · rw [remark_par] at e
    obtain ⟨R0, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨ω, t, c, d⟩ := k.run n R0 e0
    obtain ⟨t', c', d'⟩ := b n R0 ω t c d
    exact ⟨ω, t', c', d'.inv, d'.hon, fun j x => (d'.joined j x).imp fun _ => remark_joined.2,
      fun i cs x => d'.passed i cs (remark_passed.1 x)⟩
  · show Ext _ r.2.1
    rw [a, remark_tbl]; exact k.tbl

theorem _root_.E2E.AL.hopA1A : StmtA1 := fun G E _ cap =>
  ⟨fun h s => VI (flat h) s, fun s hs => by
    obtain ⟨u, hu, rfl⟩ := supp_map hs
    exact ⟨rfl, fun _ _ => nofun, fun _ _ _ ⟨_, _, _, e⟩ => (nomatch e), fun _ _ => nofun⟩,
   fun h s q r k hl hs => by
    obtain ⟨u, hu, rfl⟩ := supp_map hs
    cases q with
    | q x N =>
      obtain ⟨y, hy, rfl⟩ := supp_pmap hu
      exact k.step G E cap hl.1 (supp_liftE _ hy)
    | corruption pl ps =>
      obtain ⟨y, hy, rfl⟩ := supp_pmap hu
      exact ⟨trivial, k.corruption hy⟩⟩

end E2E.AL.A1
