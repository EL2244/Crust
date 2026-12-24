import Model.PL.Eff
namespace E2E.PL
open MM Classical Skel

theorem W_prefix (hd : Head) : hd.W <+: hd.S := by
  unfold Head.W; split
  · exact List.take_prefix _ _
  · exact List.prefix_refl _
def HeadOk (U : Setup) (hd : Head) : Prop :=
  hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < (U.com hd.desc).N) ∧ (U.com hd.desc).T ≤ hd.W.length ∧
    (hd.kind = .batch → ∃ i ∈ hd.W, (U.com hd.desc).cor i = false)
theorem headOk_of_admit {U : Setup} {s p hd name} (H : Admit U s p hd name) : HeadOk U hd := by
  have hT : (U.com hd.desc).T ≤ hd.W.length := by
    unfold Head.W; split
    · rename_i c
      have := H.2.2.2; rw [c.1] at this
      have := (this.2.2.2 c.2).2.2
      rw [List.length_take]; omega
    · exact H.2.2.1
  refine ⟨H.1, H.2.1, hT, fun _ => Classical.byContradiction fun c => ?_⟩
  have nd : hd.W.Nodup := (H.1.sublist (W_prefix hd).sublist).imp fun h => Fin.ne_of_lt h
  have le := nd.length_le_of_subset (l₂ := (U.com hd.desc).parties.filter (U.com hd.desc).cor) fun i hi =>
    List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true (H.2.1 i ((W_prefix hd).subset hi))⟩,
      Bool.of_not_eq_false fun e => c ⟨i, hi, e⟩⟩
  obtain ⟨a1, _, _, a4⟩ := U.fit hd.desc
  unfold Cmt.f at a4; omega
def ProcOk (U : Setup) (s : World) (P : Proc) : Prop :=
  HeadOk U P.hd ∧ (P.hd.kind = .batch → P.i = oldId P.p.2 ∧ Loads s P.p P.hd P.name) ∧
    ∀ n ns, P.run = some (n, ns) → s.runs[n]? = some ⟨P.hd, P.name, ns⟩
def BegunOk (named : Bool) (s : World) (n : Nat) (i : Id) (M : Bytes) : Prop :=
  ∃ r j d W, s.runs[n]? = some r ∧ i = oldId j ∧ s.disk (r.hd.desc, j) = some d ∧ d.name = r.name ∧ r.hd.kh = some d.key ∧
    .approved (r.hd.desc, j) ⟨r.name, M, W⟩ ∈ s.log ∧ (named = true → W = some r.hd.W)
structure Inv (U : Setup) (named : Bool) (s : World) : Prop where
  appr : ∀ p a, (p, a) ∈ s.appr → .approved p a ∈ s.log ∧ ¬ (named = true ∧ a.set = none)
  procs : ∀ P ∈ s.procs, ProcOk U s P
  runs : ∀ r ∈ s.runs, HeadOk U r.hd
  begun : ∀ n i cs I M, .begun n i cs I M ∈ s.log → BegunOk named s n i M

structure Grow (s t : World) : Prop where
  disk : ∀ p d, s.disk p = some d → t.disk p = some d
  runs : ∀ (n : Nat) (r : Rid), s.runs[n]? = some r → t.runs[n]? = some r
  log : s.log ⊆ t.log

variable {U : Setup} {named : Bool} {s t : World} {q : Cmd}
theorem ProcOk.grow {P : Proc} (h : ProcOk U s P) (g : Grow s t) : ProcOk U t P :=
  ⟨h.1, fun e => let ⟨a, b, c, d, x, y⟩ := h.2.1 e; ⟨a, b, c, d, g.disk _ _ x, y⟩, fun n ns e => g.runs _ _ (h.2.2 n ns e)⟩
theorem ProcOk.same {P P' : Proc} (h : ProcOk U s P) (e : Same P P') : ProcOk U s P' := by
  obtain ⟨a, b, c, d, f⟩ := e
  unfold ProcOk; rw [a, b, c, d, f]; exact h
theorem BegunOk.grow {n i M} (h : BegunOk named s n i M) (g : Grow s t) : BegunOk named t n i M :=
  let ⟨r, j, d, W, a, b, c, e, f, x, y⟩ := h; ⟨r, j, d, W, g.runs _ _ a, b, g.disk _ _ c, e, f, g.log x, y⟩

theorem Eff.grow (h : Eff U named s q t) : Grow s t := by
  cases h with
  | same _ b c d => exact ⟨b ▸ fun _ _ h => h, c ▸ fun _ _ h => h, d ▸ List.Subset.refl _⟩
  | put _ _ _ _ _ _ b c d => exact ⟨b ▸ fun _ _ h => h, c ▸ fun _ _ h => h, d ▸ List.Subset.refl _⟩
  | approve _ _ _ _ b c d => exact ⟨b ▸ fun _ _ h => h, c ▸ fun _ _ h => h, d ▸ List.subset_cons_self _ _⟩
  | task _ _ _ _ _ _ b c d => exact ⟨b ▸ fun _ _ h => h, c ▸ fun _ _ h => h, d ▸ List.Subset.refl _⟩
  | first _ _ _ _ _ _ _ _ _ _ _ _ b c _ d =>
    refine ⟨b ▸ fun _ _ h => h, fun n r h => ?_, d ▸ List.Subset.refl _⟩
    rcases c with c | c <;> rw [c]
    · exact h
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  | look _ _ _ b c d =>
    refine ⟨b ▸ fun _ _ h => h, fun n r h => ?_, d ▸ List.Subset.refl _⟩
    rw [c, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  | write _ P _ _ _ _ _ _ hd _ b c d =>
    refine ⟨fun p x h => ?_, c ▸ fun _ _ h => h, d ▸ List.subset_cons_self _ _⟩
    rw [b]; unfold upd
    rw [if_neg fun e => by rw [e, hd] at h; cases h]; exact h
  | begin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b c d =>
    exact ⟨b ▸ fun _ _ h => h, c ▸ fun _ _ h => h, d ▸ List.subset_append_right _ _⟩

theorem Eff.begun_new (h : Eff U named s q t) {n i cs I M} (hm : .begun n i cs I M ∈ t.log) :
    .begun n i cs I M ∈ s.log ∨ ∃ h, q = .request h I M := by
  cases h with
  | same _ _ _ d => exact .inl (d ▸ hm)
  | put _ _ _ _ _ _ _ _ d => exact .inl (d ▸ hm)
  | approve _ _ _ _ _ _ d => rw [d] at hm; exact .inl (by simpa using hm)
  | task _ _ _ _ _ _ _ _ d => exact .inl (d ▸ hm)
  | first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d => exact .inl (d ▸ hm)
  | look _ _ _ _ _ d => exact .inl (d ▸ hm)
  | write _ _ _ _ _ _ _ _ _ _ _ _ d => rw [d] at hm; exact .inl (by simpa using hm)
  | begin h _ _ _ _ _ _ _ hq _ _ _ _ _ _ _ _ d =>
    rw [d] at hm
    rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact .inr ⟨h, hq⟩
      · split at hm <;> simp at hm
    · exact .inl hm

theorem mem_set_ok {P' X : Proc} {h : Nat} (I : Inv U named s) (g : Grow s t) (hP' : ProcOk U t P')
    (e : t.procs = s.procs.set h P') (hX : X ∈ t.procs) : ProcOk U t X := by
  rcases List.mem_or_eq_of_mem_set (e ▸ hX) with x | x
  · exact (I.procs X x).grow g
  · exact x ▸ hP'

theorem headOk_of_form {hd : Head} (H : HeadForm U hd) : HeadOk U hd := by
  have hT : (U.com hd.desc).T ≤ hd.W.length := by
    unfold Head.W; split
    · rename_i c
      have := ((H.2.2.2.2.1 c.1).2.2 c.2).2.2
      rw [List.length_take]; omega
    · exact H.2.2.1
  refine ⟨H.1, H.2.1, hT, fun _ => Classical.byContradiction fun c => ?_⟩
  have nd : hd.W.Nodup := (H.1.sublist (W_prefix hd).sublist).imp fun h => Fin.ne_of_lt h
  have le := nd.length_le_of_subset (l₂ := (U.com hd.desc).parties.filter (U.com hd.desc).cor) fun i hi =>
    List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true (H.2.1 i ((W_prefix hd).subset hi))⟩,
      Bool.of_not_eq_false fun e => c ⟨i, hi, e⟩⟩
  obtain ⟨a1, _, _, a4⟩ := U.fit hd.desc
  unfold Cmt.f at a4; omega

theorem Inv.step (I : Inv U named s) (h : Eff U named s q t) : Inv U named t := by
  have g := h.grow
  have ap : t.appr ⊆ s.appr → ∀ p a, (p, a) ∈ t.appr → .approved p a ∈ t.log ∧ ¬ (named = true ∧ a.set = none) :=
    fun e p a x => ⟨g.log (I.appr p a (e x)).1, (I.appr p a (e x)).2⟩
  have bg : (∀ n i cs J M, Ev.begun n i cs J M ∈ t.log → .begun n i cs J M ∈ s.log) →
      ∀ n i cs J M, Ev.begun n i cs J M ∈ t.log → BegunOk named t n i M :=
    fun e n i cs J M x => (I.begun n i cs J M (e _ _ _ _ _ x)).grow g
  have pm : ∀ {h : Nat} {P : Proc}, s.procs[h]? = some P → ProcOk U t P := fun e => (I.procs _ (List.mem_of_getElem? e)).grow g
  cases h with
  | same a _ c d e => exact ⟨ap e, fun P x => (I.procs P (a ▸ x)).grow g, c ▸ I.runs, bg fun _ _ _ _ _ x => d ▸ x⟩
  | put _ P _ hP sm a _ c d e =>
    exact ⟨ap (e ▸ List.Subset.refl _), fun X => mem_set_ok I g ((pm hP).same sm) a, c ▸ I.runs, bg fun _ _ _ _ _ x => d ▸ x⟩
  | approve p x hn a _ c d e =>
    refine ⟨fun p' x' m => ?_, fun P x => (I.procs P (a ▸ x)).grow g, c ▸ I.runs, bg fun _ _ _ _ _ x => by rw [d] at x; simpa using x⟩
    rcases List.mem_cons.1 (e ▸ m) with m | m
    · cases m; exact ⟨d ▸ List.mem_cons_self, hn⟩
    · exact ⟨g.log (I.appr _ _ m).1, (I.appr _ _ m).2⟩
  | task P hc ad hr hi a _ c d e =>
    refine ⟨ap (e ▸ List.Subset.refl _), fun X x => ?_, c ▸ I.runs, bg fun _ _ _ _ _ x => d ▸ x⟩
    rcases List.mem_append.1 (a ▸ x) with x | x
    · exact (I.procs X x).grow g
    · rw [List.mem_singleton.1 x]
      have ld : P.hd.kind = .batch → Loads s P.p P.hd P.name := fun k => by
        have := ad.2.2.2; rw [k] at this; exact this.1
      refine ProcOk.grow ⟨headOk_of_admit ad, fun k => ⟨hi k, ld k⟩,
        fun n ns x => ?_⟩ g
      rw [hr] at x; cases x
  | first _ P P' n ns hP e1 e2 e3 e4 e5 a _ c c' d e =>
    have o := pm hP
    refine ⟨ap (e ▸ List.Subset.refl _), fun X => mem_set_ok I g ?_ a, fun r x => ?_, bg fun _ _ _ _ _ x => d ▸ x⟩
    · unfold ProcOk; rw [e1, e2, e3, e4, e5]
      exact ⟨o.1, o.2.1, fun _ _ x => by cases x; exact c'⟩
    · rcases c with c | c <;> rw [c] at x
      · exact I.runs r x
      · rcases List.mem_append.1 x with x | x
        · exact I.runs r x
        · rw [List.mem_singleton.1 x]; exact o.1
  | look r hr a _ c d e =>
    refine ⟨ap (e ▸ List.Subset.refl _), fun P x => (I.procs P (a ▸ x)).grow g, fun r' x => ?_, bg fun _ _ _ _ _ x => d ▸ x⟩
    rcases List.mem_append.1 (c ▸ x) with x | x
    · exact I.runs r' x
    · rw [List.mem_singleton.1 x]; exact headOk_of_form hr
  | write _ P _ _ _ _ hP sm _ a _ c d e =>
    exact ⟨ap (e ▸ List.Subset.refl _), fun X => mem_set_ok I g ((pm hP).same sm) a, c ▸ I.runs,
      bg fun _ _ _ _ _ x => by rw [d] at x; simpa using x⟩
  | begin _ P _ n ns cs J M _ hP sm hr hk ad a _ c d e =>
    refine ⟨ap (e ▸ List.Subset.refl _), fun X => mem_set_ok I g ((pm hP).same sm) a, c ▸ I.runs, fun n' i' cs' J' M' x => ?_⟩
    have o := pm hP
    obtain ⟨hi, l1, _, dk, l3, l4, l5⟩ := o.2.1 hk
    have ep : (P.hd.desc, P.p.2) = P.p := by rw [← l1]
    rcases List.mem_append.1 (d ▸ x) with x | x
    · rcases List.mem_cons.1 x with x | x
      · cases x
        have key : ∃ W, Ev.approved P.p ⟨P.name, M, W⟩ ∈ t.log ∧ (named = true → W = some P.hd.W) := by
          rcases ad with ⟨⟨nm, M', W⟩, m, e1, e2, e3⟩ | ⟨_, _, b, _, _, e1⟩
          · cases e1; cases e2
            refine ⟨W, g.log (I.appr _ _ m).1, fun hn => ?_⟩
            cases W with
            | none => exact absurd ⟨hn, rfl⟩ (I.appr _ _ m).2
            | some W => rw [e3 W rfl]
          · exact ⟨_, by rw [d, e1]; simp, fun _ => rfl⟩
        obtain ⟨W, k1, k2⟩ := key
        exact ⟨_, P.p.2, dk, W, o.2.2 _ _ hr, hi, ep ▸ l3, l4, l5, ep ▸ k1, k2⟩
      · split at x <;> simp at x
    · exact (I.begun _ _ _ _ _ x).grow g

theorem Inv.init (U : Setup) (named : Bool) : Inv U named {} :=
  ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩

theorem inv_via (U : Setup) (cap : Caps) (E : Env) (named : Bool) {α : Type} (T : Prog Cmd Ans α) :
    All (fun r => Inv U named r.2) (T.via (ctrl U cap E named) {}) :=
  All.via (fun s q hs => (ctrl_eff U cap E named s q).mono fun _ h => hs.step h) T _ (Inv.init U named)

theorem oldId_inj {i j : Fin 128} (h : oldId i = oldId j) : i = j := Fin.ext (congrArg (·.val) h :)
theorem mem_hon {hd : Head} {i : Fin 128} (hi : i ∈ hd.W) (hc : (U.com hd.desc).cor i = false) :
    oldId i ∈ (U.par hd).hon (U.par hd).S := by
  refine List.mem_filter.2 ⟨List.mem_map_of_mem hi, ?_⟩
  have : (U.par hd).C (oldId i) = (U.com hd.desc).bad i := dif_pos i.isLt
  rw [this]; simp [Cmt.bad, hc]

theorem Inv.signed (I : Inv U named s) {k : Key} {M : Bytes} (h : Signed U s k M) : ∃ d W name, Quorum U d W ∧
    ∀ i ∈ W, (U.com d).cor i = true ∨ ∃ W', TookPart s k M name W' (d, i) ∧ (named = true → W' = some W) := by
  obtain ⟨n, r, k', cs, J, hr, _, hk, hpk, hall⟩ := h
  have o := I.runs r (List.mem_of_getElem? hr)
  refine ⟨r.hd.desc, r.hd.W, r.name, ⟨(o.1.sublist (W_prefix _).sublist).imp fun h => Fin.ne_of_lt h, fun i hi => ?_, o.2.2.1⟩,
    fun i hi => ?_⟩
  · exact List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true (o.2.1 i ((W_prefix _).subset hi))⟩
  · cases hc : (U.com r.hd.desc).cor i
    · obtain ⟨r', j, d, W, a, b, c, e, f, x, y⟩ := I.begun _ _ _ _ _ (hall _ (mem_hon hi hc))
      rw [hr] at a; cases a
      rw [← oldId_inj b] at c x
      rw [hk] at f; cases f
      exact .inr ⟨W, ⟨d, c, hpk, e, x⟩, y⟩
    · exact .inl rfl

theorem Inv.signed_begun (I : Inv U named s) {k : Key} {M : Bytes} (h : Signed U s k M) :
    ∃ n i cs J, .begun n i cs J M ∈ s.log := by
  obtain ⟨n, r, k', cs, J, hr, hb, _, _, hall⟩ := h
  obtain ⟨i, hi, hc⟩ := (I.runs r (List.mem_of_getElem? hr)).2.2.2 hb
  exact ⟨n, _, cs, J, hall _ (mem_hon hi hc)⟩

end E2E.PL
