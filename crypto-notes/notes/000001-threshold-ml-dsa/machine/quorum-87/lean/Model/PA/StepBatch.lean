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

theorem Core.put' {s' : World} {h' : VH} {P' : Proc} (I : Core U E s h) (hP : s.procs[t]? = some P)
    (procs : s'.procs = s.procs.set t P') (le : PLe P P') (e : Ext h h') (runs : s'.runs = s.runs) (pars : h'.pars = h.pars)
    (logm : ∀ x ∈ s.log, x ∈ s'.log) (diskm : ∀ p d, s.disk p = some d → s'.disk p = some d)
    (new : Grow s h s' h' → ProcFact U E s' h' t P' ∧ (∀ x ∈ s'.tags, x ∈ s.tags ∨ TagFact U E s' h' x) ∧
      (∀ x ∈ h', x ∈ h ∨ CallFact U E s' h' x) ∧
      (∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v) ∧
      (∀ x ∈ s'.log, x ∈ s.log ∨ LogFact s' h' x) ∧
      ∀ p dk, s'.disk p = some dk → s.disk p = some dk ∨ ∃ m j d, h'.Stored m j p dk.key d)
    (hb : Back s P P' := by exact .inl rfl) (sd : s'.said = s.said := by rfl) : Core U E s' h' :=
  I.put hP le e procs runs pars logm diskm new hb sd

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
      P'.cs = some (cs ++ [x.com]) → PLe P P' := fun P' a b c d e f =>
    ⟨a, b, c, d, fun _ y => e ▸ y, fun c y => ⟨_, f, by cases hc.symm.trans y; exact List.prefix_append _ _⟩⟩
  unfold batchPost
  simp only [at_old hne]
  split
  · rename_i hl
    refine safe_onOk I hP fun e he => ?_
    obtain ⟨own, fit, tg⟩ := spread_ok he
    have hs := post.b16 hk hl
    obtain ⟨v, hv⟩ := choose_vec (l := (U.par P.hd).hon (U.par P.hd).S)
      (p := fun j v => h.Formed n j (ldW P.hd) v ∧ e j = syms (U.par P.hd).f v P.i) fun j hj => by
        by_cases c : j = P.i
        · subst c; exact ⟨_, hs, own⟩
        · exact I.1.ent hrun (tg j (mem_hon.1 hj).1 c (mem_hon.1 hj).2)
    have e1 : P.sent.p.length = 3840 := (I.1.formedLen hs).1
    have e2 : P.sent.q.length = 2048 * P.hd.K := (I.1.formedLen hs).2
    rw [e1, e2] at fit
    have fst := And.intro
      (firstP_of_fit ok (m' := groups (U.par P.hd).f (2048 * P.hd.K)) (j := P.i) fit fun i hi => ⟨(hv i hi).2, (I.1.formedLen (hv i hi).1).1⟩)
      (firstQ_of_fit ok (m' := groups (U.par P.hd).f 3840) (j := P.i) fit fun i hi => ⟨(hv i hi).2, (I.1.formedLen (hv i hi).1).2⟩)
    refine ⟨I.1.put' hP rfl (le _ rfl rfl rfl rfl rfl rfl) (Ext.refl h) rfl rfl (fun _ y => y) (fun _ _ y => y) fun g => ?_,
      I.2.same rfl rfl rfl⟩
    have st := g.static pf.st
    refine ⟨⟨⟨st.head, st.lt, st.hon, st.key, st.role⟩, fun y => by simp [hr] at y, fun n' ns' y => ?_⟩,
      fun y hy => ?_, fun _ y => .inl y, fun _ _ _ _ _ y => .inl y, fun _ y => .inl y, fun _ _ y => .inl y⟩
    · cases hr.symm.trans y
      refine ⟨hrun, g.solo hns, hj, fun c y => ?_⟩
      cases y
      exact ⟨⟨c0, hc0, hpre', hl0⟩, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg,
        fun _ y => by simp at y; omega, fun _ _ => ⟨v, fun j y => (hv j y).1, fst⟩, fun _ y => by simp at y; omega⟩
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨j, rfl⟩ := mem_mkTags hy
        exact .inr ⟨_, hrun, v, fun j y => (hv j y).1, fst⟩
      · exact .inl hy
  · split
    · rename_i hl
      refine safe_onOk I hP fun e he => ?_
      obtain ⟨he, -, -, own, fit, tg⟩ := echo_ok he
      obtain ⟨v, hv, hf⟩ := post.b17 hk hl
      have both : ∀ j ∈ (U.par P.hd).hon (U.par P.hd).S,
          FirstP (U.par P.hd) v 3840 j (e j).p ∧ FirstQ (U.par P.hd) v (2048 * P.hd.K) j (e j).q := fun j hj => by
        by_cases c : j = P.i
        · subst c; exact own ▸ hf
        · obtain ⟨v', a, b⟩ := I.1.ent hrun (tg j (mem_hon.1 hj).1 c (mem_hon.1 hj).2)
          have eq : ∀ i ∈ (U.par P.hd).hon (U.par P.hd).S, v i = v' i := fun i hi => I.1.once _ _ (ldW P.hd) _ _ trivial (hv i hi) (a i hi)
          exact ⟨b.1.congr eq, b.2.congr eq⟩
      have lng := And.intro (longP_of_fit ok (v := v) (len := 3840) fit (Nat.le_refl _) fun j hj => (both j hj).1)
        (longQ_of_fit ok (v := v) (len := 2048 * P.hd.K) fit (Nat.le_refl _) fun j hj => (both j hj).2)
      refine ⟨I.1.put' hP rfl (le _ rfl rfl rfl rfl rfl rfl) (Ext.refl h) rfl rfl (fun _ y => y) (fun _ _ y => y) fun g => ?_,
        I.2.same rfl rfl rfl⟩
      have st := g.static pf.st
      refine ⟨⟨⟨st.head, st.lt, st.hon, st.key, st.role⟩, fun y => by simp [hr] at y, fun n' ns' y => ?_⟩,
        fun _ y => .inl y, fun _ y => .inl y, fun _ _ _ _ _ y => .inl y, fun _ y => .inl y, fun _ _ y => .inl y⟩
      cases hr.symm.trans y
      refine ⟨hrun, g.solo hns, hj, fun c y => ?_⟩
      cases y
      exact ⟨⟨c0, hc0, hpre', hl0⟩, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg, fun y => absurd y hkg,
        fun _ y => by simp at y; omega, fun _ y => by simp at y; omega, fun _ _ => ⟨v, hv, lng⟩⟩
    · exact I

end E2E.PA
