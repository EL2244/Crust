import Model.PG.Step
import Model.PG.CSim
namespace E2E.PG
open MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] unifT form

abbrev ESt := Option (Par × Om × RunSt × Option Fix)
abbrev LowSt := Table Bytes Y × List ESt
def Ext (τ τ' : Table Bytes Y) : Prop := ∀ x y, look τ x = some y → look τ' x = some y

theorem lazy_ext {τ : Table Bytes Y} {x : Bytes} {r} (h : (lazy (univ Y) τ x).Supp r) : look r.2 x = some r.1 ∧ Ext τ r.2 := by
  unfold lazy at h
  split at h
  · rename_i y hy; rw [supp_pure h]; exact ⟨hy, fun _ _ e => e⟩
  · rename_i hn
    obtain ⟨y, -, rfl⟩ := supp_map h
    refine ⟨by simp [look], fun z w e => ?_⟩
    simp only [look]; split
    · rename_i c; rw [← c, hn] at e; cases e
    · exact e

theorem low_hash {m : Nat} {s : LowSt} {x : Bytes} {r} (h : ((low engI m).step s (.inl x)).Supp r) :
    ∃ y τ', r = (.inl y, (τ', s.2)) ∧ look τ' x = some y ∧ Ext s.1 τ' := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  exact ⟨v.1, v.2, rfl, lazy_ext hv⟩
theorem low_run {m : Nat} {s : LowSt} {n : Nat} {q : EngQ} {r} (h : ((low engI m).step s (.inr (n, q))).Supp r) :
    ∃ st u, s.2[n]? = some st ∧ (engI.step st q).Supp u ∧ r = (.inr u.1, (s.1, s.2.set n u.2)) := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  change (vecStep engI.step s.2 (n, q)).Supp v at hv
  unfold vecStep at hv
  split at hv
  · exact (not_supp_zero hv).elim
  · obtain ⟨w, hw, rfl⟩ := supp_map hv
    exact ⟨_, w, ‹_›, hw, rfl⟩
theorem supp_ask {Q A α σ : Type} {st : Step σ Q A} {s : σ} {q : Q} {k : A → Prog Q A α} {r}
    (h : ((Prog.ask q k).run st s).Supp r) : ∃ u, (st s q).Supp u ∧ ((k u.1).run st u.2).Supp r := supp_bind h

theorem supp_liftL {α β : Type} {m : Nat} (T : Prog Bytes Y α) (g : α → β) {s : LowSt} {r}
    (h : (((liftL T).map g).run (low engI m).step s).Supp r) : (∃ x, r.1 = g x) ∧ r.2.2 = s.2 ∧ Ext s.1 r.2.1 := by
  induction T generalizing s with
  | ret x => rw [supp_pure h]; exact ⟨⟨x, rfl⟩, rfl, fun _ _ e => e⟩
  | ask x k ih =>
    simp only [liftL, Prog.map, Prog.bind] at h
    obtain ⟨u, hu, h⟩ := supp_ask h
    obtain ⟨y, τ', rfl, -, e⟩ := low_hash hu
    obtain ⟨a, b, c⟩ := ih y (s := (τ', s.2)) h
    exact ⟨a, b, fun z w hz => c z w (e z w hz)⟩
  | coin d k ih => obtain ⟨b, -, h⟩ := supp_bind h; exact ih b h

def scrub : RunOut → RunOut
  | .pass _ cs first => .pass Vec.nil.sec cs first
  | o => o
theorem supp_callRun {m : Nat} {v : VSt} {n : Nat} {i : Id} {q : EngQ} {s : LowSt} {r}
    (h : ((callRun v n i q).run (low engI m).step s).Supp r) :
    ∃ st u, s.2[n]? = some st ∧ (engI.step st q).Supp u ∧ r.1.1 = .out (scrub u.1) ∧ r.1.2.kinds = v.kinds ∧
      r.2 = (s.1, s.2.set n u.2) := by
  obtain ⟨a, ha, h⟩ := supp_ask h
  obtain ⟨st, u, e, hu, rfl⟩ := low_run ha
  refine ⟨st, u, e, hu, ?_⟩
  obtain ⟨o, st'⟩ := u
  cases o <;> (rw [supp_pure h]; exact ⟨rfl, rfl, rfl⟩)

theorem length_blocks {α β : Type} (l : List α) (n : Nat) (g : α → Nat → β) :
    (l.flatMap fun a => tab n (g a)).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]; simp [tab]
theorem length_tab {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem form_len (E : Env) (o key : Sec) (w : What) (hw : ∀ I j x, w ≠ .key I j x) : (form E o key w).Len w.len := by
  unfold form
  cases w <;> first | exact absurd rfl (hw _ _ _) | simp only [List.length_range, Vec.Len, What.len, partOf, partAt_len, length_tab, length_blocks, List.length_append, List.length_map, List.length_nil,
    List.length_zipIdx, and_self]

theorem form_sane (E : Env) (o key : Sec) (h : VH) (n : Nat) (i : Id) (w : What) : SaneStep h (.form n i w) (.vec (form E o key w)) := by
  cases w with
  | key I j x =>
    unfold form
    show _ = _ ∨ _ = _
    dsimp only
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | _ => exact ⟨_, rfl, form_len _ _ _ _ fun _ _ _ => nofun⟩

theorem pars_cons (h : VH) (q : VQ) (a : VA) :
    VH.pars ((q, a) :: h) = h.pars ++ match q with | .new R => [R] | _ => [] := by
  cases q <;> simp [VH.pars]

structure RunOk (h : VH) (n : Nat) (R : Par) (t : RunSt) : Prop where
  inv : RI R t
  joined : ∀ j, (t.join j).isSome → ∃ src, h.Joined n j src
  passed : ∀ i cs, h.Passed n i cs → (t.join i).isSome ∧ R.stop i ≤ (t.tr i).length
structure VI (h : VH) (s : VSt × LowSt) : Prop where
  len : s.1.kinds.length = h.pars.length
  run : ∀ n R, h.pars[n]? = some R → ∃ ω t fx, s.2.2[n]? = some (some (R, ω, t, fx)) ∧ RunOk h n R t
  old : ∀ n i cs, h.Passed n i cs → n < h.pars.length
  tbl : Ext h.tbl s.2.1

theorem joined_cons {h : VH} {n j src} (x : VQ × VA) : h.Joined n j src → VH.Joined (x :: h) n j src :=
  fun ⟨l, k, a, e⟩ => ⟨l, k, a, List.mem_cons_of_mem _ e⟩
theorem passed_cons {h : VH} {n i cs} {q : VQ} {a : VA} (e : VH.Passed ((q, a) :: h) n i cs) :
    h.Passed n i cs ∨ ∃ x o first, q = .reply n i x ∧ a = .out (.pass o cs first) := by
  obtain ⟨x, o, first, e⟩ := e
  rcases List.mem_cons.1 e with e | e
  · cases e; exact Or.inr ⟨x, o, first, rfl, rfl⟩
  · exact Or.inl ⟨x, o, first, e⟩
theorem RunOk.cons {h : VH} {n R t} (k : RunOk h n R t) {q : VQ} {a : VA}
    (hq : ∀ i x o cs first, q = .reply n i x → a ≠ .out (.pass o cs first)) : RunOk ((q, a) :: h) n R t :=
  ⟨k.inv, fun j hj => (k.joined j hj).imp fun _ => joined_cons _, fun i cs e => by
    rcases passed_cons e with e | ⟨x, o, f, a1, a2⟩
    · exact k.passed i cs e
    · exact absurd a2 (hq i x o cs f a1)⟩

theorem VI.other {h : VH} {s s' : VSt × LowSt} (k : VI h s) {q : VQ} {a : VA} (h1 : ∀ R, q ≠ .new R)
    (h2 : ∀ n i x, q ≠ .reply n i x) (e1 : s'.1.kinds = s.1.kinds) (e2 : s'.2.2 = s.2.2)
    (e3 : Ext (VH.tbl ((q, a) :: h)) s'.2.1) : VI ((q, a) :: h) s' := by
  have p : VH.pars ((q, a) :: h) = h.pars := by rw [pars_cons]; cases q <;> first | exact absurd rfl (h1 _) | simp
  refine ⟨by rw [p, e1]; exact k.len, fun n R e => ?_, fun n i cs e => ?_, e3⟩
  · obtain ⟨ω, t, fx, a1, a2⟩ := k.run n R (p ▸ e)
    exact ⟨ω, t, fx, e2 ▸ a1, a2.cons fun i x _ _ _ c => absurd c (h2 _ _ _)⟩
  · rcases passed_cons e with e | ⟨x, _, _, c, _⟩
    · rw [p]; exact k.old n i cs e
    · exact absurd c (h2 _ _ _)

theorem passCs_scrub {o : RunOut} {x cs f} (e : scrub o = .pass x cs f) : passCs o = some cs := by
  cases o <;> cases e; rfl

theorem VI.act {m : Nat} {h : VH} {s : VSt × LowSt} (k : VI h s) {v : VSt} (hv : v.kinds = s.1.kinds) {n : Nat} {i : Id}
    {x : RunIn} {q : VQ} (hn : n < h.pars.length) (p : ∀ a, VH.pars ((q, a) :: h) = h.pars)
    (tb : ∀ a, VH.tbl ((q, a) :: h) = h.tbl)
    (hj : ∀ j J, x = .join j J → ∃ l kn src, q = .join n j l kn src)
    (hr : ∀ n' j y, q = .reply n' j y → n' = n ∧ x = .reply j y) {r}
    (hs : ((callRun v n i (.act x)).run (low engI m).step s.2).Supp r) :
    VI ((q, r.1.1) :: h) (r.1.2, r.2) ∧ ∃ R t t' o, h.pars[n]? = some R ∧ RunOk h n R t ∧ r.1.1 = .out (scrub o) ∧
      StepOk R t t' x (passCs o) := by
  obtain ⟨st, u, e, hu, a1, a2, a3⟩ := supp_callRun hs
  obtain ⟨ω, t, fx, b1, b2⟩ := k.run n _ (List.getElem?_eq_getElem hn)
  rw [b1] at e; cases e
  obtain ⟨t', fx', c1, c2⟩ := engI_act b2.inv x hu
  refine ⟨⟨by rw [p]; exact (congrArg List.length (a2.trans hv)).trans k.len, fun n' R e => ?_, fun n' j cs e => ?_,
    by rw [tb, a3]; exact k.tbl⟩, _, t, t', u.1, List.getElem?_eq_getElem hn, b2, a1, c2⟩
  · rw [p] at e
    by_cases c : n' = n
    · subst c
      rw [List.getElem?_eq_getElem hn] at e; cases e
      refine ⟨ω, t', fx', ?_, c2.inv, fun j hj' => ?_, fun j cs e => ?_⟩
      · rw [a3, c1]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 b1).1
      · rcases c2.new j hj' with d | ⟨J, d⟩
        · exact (b2.joined j d).imp fun _ => joined_cons _
        · obtain ⟨l, kn, src, rfl⟩ := hj j J d
          exact ⟨src, l, kn, _, List.mem_cons_self⟩
      · rcases passed_cons e with d | ⟨y, o, f, d1, d2⟩
        · have := b2.passed j cs d
          exact ⟨(c2.mono j this.1).1, Nat.le_trans this.2 (c2.mono j this.1).2⟩
        · rw [a1] at d2
          obtain ⟨i', y', f1, -, -, -, f2, f3, -⟩ := c2.pass cs (passCs_scrub (VA.out.inj d2))
          rw [(hr _ _ _ d1).2] at f1; cases f1
          exact ⟨f2, f3⟩
    · obtain ⟨ω', s', fx'', d1, d2⟩ := k.run n' R e
      refine ⟨ω', s', fx'', ?_, d2.cons fun j y _ _ _ d _ => c (hr _ _ _ d).1⟩
      rw [a3]; exact (List.getElem?_set_ne (Ne.symm c)).trans d1
  · rw [p]
    rcases passed_cons e with d | ⟨y, _, _, d, _⟩
    · exact k.old n' j cs d
    · rw [(hr _ _ _ d).1]; exact hn

theorem VI.step (E : Env) (cap : Caps) {h : VH} {s : VSt × LowSt} {q : VQ} (k : VI h s) (hl : Legal E h cap q) {r}
    (hs : ((vault E s.1 q).run (low engI cap.run).step s.2).Supp r) :
    SaneStep h q r.1.1 ∧ VI ((q, r.1.1) :: h) (r.1.2, r.2) := by
  cases q with
  | hash x =>
    simp only [vault, askH, liftL, Prog.map, Prog.bind] at hs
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
    obtain ⟨b1, ω, b2⟩ := engI_init hu
    have p : ∀ a, VH.pars ((.new R, a) :: h) = h.pars ++ [R] := fun a => pars_cons ..
    refine ⟨trivial, ⟨by rw [p, a2]; simp [k.len], fun n R' c => ?_, fun n i cs c => ?_, by rw [a3]; exact k.tbl⟩⟩
    · rw [p] at c
      by_cases d : n < h.pars.length
      · rw [List.getElem?_append_left d] at c
        obtain ⟨ω', t, fx, d1, d2⟩ := k.run n R' c
        refine ⟨ω', t, fx, ?_, d2.cons fun _ _ _ _ _ => nofun⟩
        rw [a3]; exact (List.getElem?_set_ne (by rw [k.len]; omega)).trans d1
      · have f : n = h.pars.length := by have := (List.getElem?_eq_some_iff.1 c).1; simp at this; omega
        subst f
        simp at c; subst c
        refine ⟨ω, .init, none, ?_, RI.init _, fun _ => nofun, fun i cs c => ?_⟩
        · rw [a3, b2, ← k.len]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1
        · rcases passed_cons c with c | ⟨_, _, _, c, _⟩
          · exact absurd (k.old _ i cs c) d
          · cases c
    · rcases passed_cons c with c | ⟨_, _, _, c, _⟩
      · have := k.old n i cs c; rw [p]; simp; omega
      · cases c
  | join n i l kn src =>
    obtain ⟨R, e, -⟩ := hl.2.2.2
    simp only [vault] at hs
    exact ⟨trivial, (k.act (q := .join n i l kn src) (x := .join i ⟨l, kn, _⟩) (by rfl) (List.getElem?_eq_some_iff.1 e).1 (fun a => by simp [pars_cons]) (fun _ => rfl)
      (fun j J c => by cases c; exact ⟨_, _, _, rfl⟩) (fun _ _ _ => nofun) hs).1⟩
  | reply n i x =>
    obtain ⟨a, R, t, t', o, b1, b2, b3, b4⟩ := k.act (q := .reply n i x) (x := .reply i x) rfl hl.2.2.2
      (fun a => by simp [pars_cons]) (fun _ => rfl) (fun _ _ => nofun) (fun _ _ _ c => by cases c; exact ⟨rfl, rfl⟩) hs
    refine ⟨?_, a⟩
    rw [b3]
    cases o with
    | pass o cs f =>
      obtain ⟨i', y, c1, c2, c3, c4, -, -, c5⟩ := b4.pass cs rfl
      cases c1
      exact ⟨R, b1, c2, c3, fun cs' d => by have := (b2.passed i cs' d).2; omega, fun j hj => b2.joined j (c5 j hj)⟩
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
  | encResp n i I x =>
    obtain ⟨⟨b, a1⟩, a2, a3⟩ := supp_liftL _ _ hs
    exact ⟨trivial, k.other (fun _ => nofun) (fun _ _ _ => nofun) (by rw [a1]) a2 fun z w e => a3 z w (k.tbl z w e)⟩
  | store n i p ky d => rw [supp_pure hs]; exact ⟨trivial, k.other (fun _ => nofun) (fun _ _ _ => nofun) rfl rfl k.tbl⟩
  | guess n p g => rw [supp_pure hs]; exact ⟨trivial, k.other (fun _ => nofun) (fun _ _ _ => nofun) rfl rfl k.tbl⟩
  | forge n ky M σ =>
    obtain ⟨⟨b, a1⟩, a2, a3⟩ := supp_liftL _ _ hs
    exact ⟨trivial, k.other (fun _ => nofun) (fun _ _ _ => nofun) (by rw [a1]) a2 fun z w e => a3 z w (k.tbl z w e)⟩

theorem _root_.E2E.hopA1 : StmtA1 := fun E cap =>
  ⟨VI, fun s hs => by
    obtain ⟨u, hu, rfl⟩ := supp_map hs
    exact ⟨rfl, fun _ _ => nofun, fun _ _ _ ⟨_, _, _, e⟩ => (nomatch e), fun _ _ => nofun⟩,
   fun h s q r k hl hs => by
    obtain ⟨u, hu, rfl⟩ := supp_map hs
    exact k.step E cap hl hu⟩

end E2E.PG
