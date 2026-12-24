import Model.PA.Mono
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups)

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}
attribute [local irreducible] Par.cand readLong valV

theorem choose_vec {l : List Id} {p : Id → Vec → Prop} (H : ∀ j ∈ l, ∃ v, p j v) : ∃ v : Id → Vec, ∀ j ∈ l, p j (v j) :=
  ⟨fun j => if x : j ∈ l then choose (H j x) else .nil, fun j x => by simp only [dif_pos x]; exact choose_spec (H j x)⟩
theorem at_old (hk : P.hd.kind ≠ .reshare) (th : Th) :
    P.at U n th = ⟨n, P.i, (U.par P.hd).S, (U.par P.hd).f, (U.par P.hd).C, P.link, th⟩ := by simp [Proc.at, hk]
theorem Core.ent (I : Core U E s h) {r nm i j th x} (hr : s.runs[n]? = some r) (ht : (⟨n, nm, i, j, th, x⟩ : PTag) ∈ s.tags) :
    EntFact U E s h n r i j th x nm := by
  obtain ⟨r', a, b⟩ := I.tags _ ht
  cases hr.symm.trans a
  exact b
theorem Core.formedLen (I : Core U E s h) {i w v} (x : h.Formed n i w v) : LenOk w v := (I.calls _ x).1
theorem PostFact.nil {r} (f : PostFact U E s h n r P cs) (hl : cs.length ≠ (U.par r.hd).k + 9) : P.phases = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun φ x => hl (f.ph φ x).2.1

theorem Core.put' {s' : World} {h' : VH} {P' : Proc} (I : Core U E s h) (hP : s.procs[t]? = some P)
    (procs : s'.procs = s.procs.set t P') (le : PLe P P') (e : Ext h h') (runs : s'.runs = s.runs) (pars : h'.pars = h.pars)
    (logm : ∀ x ∈ s.log, x ∈ s'.log) (diskm : ∀ p d, s.disk p = some d → s'.disk p = some d)
    (new : Grow s h s' h' → ProcFact U E s' h' t P' ∧ (∀ x ∈ s'.tags, x ∈ s.tags ∨ TagFact U E s' h' x) ∧
      (∀ x ∈ h', x ∈ h ∨ CallFact U E s' h' x) ∧
      (∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v) ∧
      (∀ x ∈ s'.log, x ∈ s.log ∨ LogFact s' h' x) ∧
      ∀ p dk, s'.disk p = some dk → s.disk p = some dk ∨ ∃ m j d, h'.Stored m j p dk.key d)
    (hb : Back s P P' := by exact .inl rfl) : Core U E s' h' :=
  I.put hP le e procs runs pars logm diskm new hb

theorem safe_batchPost (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hc : P.cs = some cs)
    (hk : P.hd.kind = .batch) (x) : Safe E cap (batchPost U s t P n cs x) h (Keeps U E cap) := by
  have pf := I.1.procs t P hP
  obtain ⟨hrun, hns, hj, post⟩ := pf.run n ns hr
  have post := post cs hc
  have ok := par_ok pf.st.head
  have hne : P.hd.kind ≠ .reshare := by rw [hk]; decide
  have hkg : P.hd.kind ≠ .keygen := by rw [hk]; decide
  obtain ⟨c0, hc0, hpre, hl0⟩ := post.pass
  have hpre' : c0 <+: cs ++ [x.com] := hpre.trans (List.prefix_append _ _)
  have le : ∀ P' : Proc, P'.p = P.p → P'.hd = P.hd → P'.name = P.name → P'.i = P.i → P'.run = P.run →
      P'.cs = some (cs ++ [x.com]) → P.phases = [] → PLe P P' := fun P' a b c d e f g =>
    ⟨a, b, c, d, fun _ y => e ▸ y, fun c y => ⟨_, f, by cases hc.symm.trans y; exact List.prefix_append _ _, fun z => absurd g z⟩,
      fun _ y => by simp [g] at y⟩
  unfold batchPost
  simp only [at_old hne]
  split
  · rename_i hl
    have hph := post.nil (by dsimp only; omega)
    refine safe_onOk I hP fun e he => ?_
    obtain ⟨own, fit, tg⟩ := spread_ok he
    have hs := post.b16 hk hl
    obtain ⟨v, hv⟩ := choose_vec (l := (U.par P.hd).hon (U.par P.hd).S)
      (p := fun j v => h.Formed n j (ldW P.hd) v ∧ e j = syms (U.par P.hd).f v P.i) fun j hj => by
        by_cases c : j = P.i
        · subst c; exact ⟨_, hs, own⟩
        · exact I.1.ent hrun (tg j (mem_hon.1 hj).1 c (mem_hon.1 hj).2)
    have e1 : P.sent.p.length = 2048 := (I.1.formedLen hs).1
    have e2 : P.sent.q.length = 1024 * P.hd.K := (I.1.formedLen hs).2
    rw [e1, e2] at fit
    have fst := And.intro
      (firstP_of_fit ok (m' := groups (U.par P.hd).f (1024 * P.hd.K)) (j := P.i) fit fun i hi => ⟨(hv i hi).2, (I.1.formedLen (hv i hi).1).1⟩)
      (firstQ_of_fit ok (m' := groups (U.par P.hd).f 2048) (j := P.i) fit fun i hi => ⟨(hv i hi).2, (I.1.formedLen (hv i hi).1).2⟩)
    refine ⟨I.1.put' hP rfl (le _ rfl rfl rfl rfl rfl rfl hph) (Ext.refl h) rfl rfl (fun _ y => y) (fun _ _ y => y) fun g => ?_,
      I.2.same rfl rfl rfl⟩
    have st := g.static pf.st
    refine ⟨⟨⟨st.head, st.lt, st.hon, st.key, st.role⟩, fun y => by simp [hr] at y, fun _ => hph, fun n' ns' y => ?_⟩,
      fun y hy => ?_, fun _ y => .inl y, fun _ _ _ _ _ y => .inl y, fun _ y => .inl y, fun _ _ y => .inl y⟩
    · cases hr.symm.trans y
      refine ⟨hrun, g.solo hns, hj, fun c y => ?_⟩
      cases y
      exact ⟨⟨c0, hc0, hpre', hl0⟩, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg,
        fun _ y => by simp at y; omega, fun _ _ => ⟨v, fun j y => (hv j y).1, fst⟩, fun _ y => by simp at y; omega,
        fun _ y => by simp [hph] at y, fun _ _ _ _ y => by simp [hph] at y⟩
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨j, rfl⟩ := mem_mkTags hy
        exact .inr ⟨_, hrun, v, fun j y => (hv j y).1, fst⟩
      · exact .inl hy
  · split
    · rename_i hl
      have hph := post.nil (by dsimp only; omega)
      refine safe_onOk I hP fun e he => ?_
      obtain ⟨he, -, -, own, fit, tg⟩ := echo_ok he
      obtain ⟨v, hv, hf⟩ := post.b17 hk hl
      have both : ∀ j ∈ (U.par P.hd).hon (U.par P.hd).S,
          FirstP (U.par P.hd) v 2048 j (e j).p ∧ FirstQ (U.par P.hd) v (1024 * P.hd.K) j (e j).q := fun j hj => by
        by_cases c : j = P.i
        · subst c; exact own ▸ hf
        · obtain ⟨v', a, b⟩ := I.1.ent hrun (tg j (mem_hon.1 hj).1 c (mem_hon.1 hj).2)
          have eq : ∀ i ∈ (U.par P.hd).hon (U.par P.hd).S, v i = v' i := fun i hi => I.1.once _ _ (ldW P.hd) _ _ trivial (hv i hi) (a i hi)
          exact ⟨b.1.congr eq, b.2.congr eq⟩
      have lng := And.intro (longP_of_fit ok (v := v) (len := 2048) fit (Nat.le_refl _) fun j hj => (both j hj).1)
        (longQ_of_fit ok (v := v) (len := 1024 * P.hd.K) fit (Nat.le_refl _) fun j hj => (both j hj).2)
      refine ⟨I.1.put' hP rfl (le _ rfl rfl rfl rfl rfl rfl hph) (Ext.refl h) rfl rfl (fun _ y => y) (fun _ _ y => y) fun g => ?_,
        I.2.same rfl rfl rfl⟩
      have st := g.static pf.st
      refine ⟨⟨⟨st.head, st.lt, st.hon, st.key, st.role⟩, fun y => by simp [hr] at y, fun _ => hph, fun n' ns' y => ?_⟩,
        fun _ y => .inl y, fun _ y => .inl y, fun _ _ _ _ _ y => .inl y, fun _ y => .inl y, fun _ _ y => .inl y⟩
      cases hr.symm.trans y
      refine ⟨hrun, g.solo hns, hj, fun c y => ?_⟩
      cases y
      have l0 : 16 ≤ c0.length := by
        have := k_batch (R := U.par P.hd) hk
        have e : c0.length = (U.par P.hd).k + 7 := hl0.1.trans (stop_batch (R := U.par P.hd) hk hl0.2)
        omega
      refine ⟨⟨c0, hc0, hpre', hl0⟩, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg,
        fun _ y => by simp at y; omega, fun _ y => by simp at y; omega, fun _ _ => ⟨?_, ⟨v, hv, lng⟩, fun a ha => ?_⟩,
        fun _ y => by simp [hph] at y, fun _ _ _ _ y => by simp [hph] at y⟩
      · have : (cs ++ [x.com]).getD ((U.par P.hd).k + 8) .nil = x.com := by simp [List.getD_eq_getElem?_getD, hl]
        simp only [stC, whC, this, he]
        exact ⟨trivial, rfl⟩
      · show CodeOk h (U.par P.hd) n (cs ++ [x.com]) a
        have kb := (ok.K_ok hk).1
        rcases List.mem_append.1 ha with m | m
        · have := List.mem_range.1 m
          exact ⟨fun _ => ⟨by omega, fun _ => by omega⟩, fun _ => by omega⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 m
          have := List.mem_range.1 hp
          refine ⟨fun _ => by omega, fun _ => ?_⟩
          rw [nph_prefix hk hpre' l0, ← nph_prefix hk hpre l0]; omega
    · exact I

theorem safe_begin (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hc : P.cs = some cs)
    {k : Key} (hk : P.key = some k) (J M) : Safe E cap (begin U s t P n cs k J M) h (Keeps U E cap) := by
  unfold begin
  split
  · exact I
  rename_i hx
  obtain ⟨hb, hl, -, hsh, hun⟩ := Classical.not_not.1 hx
  refine (I.liftV _).bind fun μ h' ⟨I, _, tr⟩ => ?_
  have pf := I.1.procs t P hP
  obtain ⟨hrun, hns, hj, post⟩ := pf.run n ns hr
  have post := post cs hc
  have hkg : P.hd.kind ≠ .keygen := by rw [hb]; decide
  have lt : t < s.procs.length := (List.getElem?_eq_some_iff.1 hP).1
  refine ⟨I.1.put' hP rfl ⟨rfl, rfl, rfl, rfl, fun _ y => y, fun c y => ⟨c, y, List.prefix_refl _, fun _ => rfl⟩,
      fun φ y => ⟨φ, List.mem_append_left _ y, rfl, rfl, Nat.le_refl _⟩⟩ (Ext.refl h') rfl rfl
      (fun _ y => List.mem_cons_of_mem _ (List.mem_append_right _ y)) (fun _ _ y => y) fun g => ?_, I.2.same rfl rfl rfl⟩
  have st := g.static pf.st
  have post' := g.postFact post
  have b18 := post'.b18 hb hl
  refine ⟨⟨⟨st.head, st.lt, st.hon, st.key, st.role⟩, fun y => by simp [hr] at y, fun y => by simp [hc] at y, fun n' ns' y => ?_⟩,
    fun y hy => ?_, fun _ y => .inl y, fun _ _ _ _ _ y => .inl y, fun y hy => ?_, fun _ _ y => .inl y⟩
  · cases hr.symm.trans y
    refine ⟨hrun, g.solo hns, hj, fun c y => ?_⟩
    cases hc.symm.trans y
    refine ⟨post'.pass, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg,
      fun _ y => by dsimp only at y; omega, fun _ y => by dsimp only at y; omega, fun _ _ => ⟨b18.1, b18.2.1, fun a ha => b18.2.2 a (List.mem_filter.1 ha).1⟩,
      fun φ y => ⟨hb, hl, ?_⟩, fun u u' φ φ' a b c => ?_⟩
    · rcases List.mem_append.1 y with y | y
      · exact ⟨(post'.ph φ y).2.2.1, fun a ha z => (post'.ph φ y).2.2.2 a ha (List.mem_filter.1 z).1⟩
      · cases List.mem_singleton.1 y
        refine ⟨⟨List.mem_cons_self, hsh, fun a ha => b18.2.2 a (hun a ha), fun k' y => ?_, Nat.zero_le _,
          fun y => by simp at y, fun y => by simp at y, fun y => by simp at y⟩,
          fun a ha z => by simpa [ha] using (List.mem_filter.1 z).2⟩
        cases (hk.symm.trans pf.st.key).trans y
        exact traced_mu tr
    · have old : ∀ (w : Nat) (ψ : Phase), (P.phases ++ [({ I := J, M := M, μ := μ } : Phase)])[w]? = some ψ →
          P.phases[w]? = some ψ ∨ (w = P.phases.length ∧ ψ.I = J) := fun w ψ y => by
        by_cases z : w < P.phases.length
        · rw [List.getElem?_append_left z] at y; exact .inl y
        · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at y
          split at y
          · cases y; exact .inr ⟨by omega, rfl⟩
          · cases y
      rcases old u φ a with a | a <;> rcases old u' φ' b with b | b
      · exact post.apart u u' φ φ' a b c
      · exact fun z y y' => (post.ph φ (List.mem_of_getElem? a)).2.2.2 z y (hun z (b.2 ▸ y'))
      · exact fun z y y' => (post.ph φ' (List.mem_of_getElem? b)).2.2.2 z y' (hun z (a.2 ▸ y))
      · omega
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨j, rfl⟩ := mem_mkTags hy
      refine .inr ⟨_, hrun, fun J' M' ps y => ?_⟩
      cases y
      exact List.mem_cons_self
    · exact .inl hy
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact .inr ⟨_, { I := J, M := M, μ := μ }, ⟨t, ns, List.getElem?_set_self lt, hr, rfl⟩, hc,
        List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
    · rcases List.mem_append.1 hy with hy | hy
      · split at hy
        · cases List.mem_singleton.1 hy; exact .inr trivial
        · cases hy
      · exact .inl hy

end E2E.PA
