import Model.AL.PMono
namespace E2E.AL.P
open Lean.Grind MM Fields Classical Skel E2E.PA
open MM.Share (groups)

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}

theorem Inv.eqv {s' : World} (I : Inv U E s h cap) (procs : s'.procs = s.procs) (runs : s'.runs = s.runs)
    (tags : s'.tags = s.tags) (log : s'.log = s.log) (disk : s'.disk = s.disk) (e1 : s'.kgs = s.kgs) (e2 : s'.bats = s.bats)
    (e3 : s'.blocks = s.blocks) (sd : s'.said = s.said := by rfl) : Inv U E s' h cap := by
  refine ⟨I.1.step ⟨Ext.refl h, runs ▸ List.prefix_refl _, fun e x => log ▸ x, fun p d x => disk ▸ x,
    fun t P x => ⟨P, procs ▸ x, PLe.refl P⟩, fun _ Q _ _ a b => .inl ⟨Q, procs ▸ a, b, rfl⟩, fun _ x => sd ▸ x⟩ (runs ▸ I.1.pars) (runs ▸ I.1.nodup) (fun r x => Or.inl (runs ▸ x))
    (fun t P x => Or.inl (procs ▸ x)) (fun t x => Or.inl (tags ▸ x)) (fun x y => Or.inl y) (fun _ _ _ _ _ x => Or.inl x)
    (fun e x => Or.inl (log ▸ x)) (fun p d x => Or.inl (disk ▸ x))
    (fun _ _ _ _ x => .inl (by unfold World.Said at x ⊢; exact sd ▸ x)), I.2.same e1 e2 e3⟩

theorem Core.reply (I : Core U E s h) {i x a} (hs : SaneStep h (.reply n i x) a) (hn : n < s.runs.length) :
    Core U E s ((.reply n i x, a) :: h) :=
  I.step (Grow.hist (ext_cons hs)) ((pars_other fun _ e => by cases e).trans I.pars) I.nodup (fun _ x => Or.inl x)
    (fun _ _ x => Or.inl x) (fun _ x => Or.inl x)
    (fun y hy => by
      rcases List.mem_cons.1 hy with e | e
      · subst e; exact Or.inr hn
      · exact Or.inl e)
    (fun _ _ _ _ _ x => Or.inl ((formed_cons x).resolve_left fun e => by cases e.1)) (fun _ x => Or.inl x) (fun _ _ x => Or.inl x)

theorem Core.post (I : Core U E s h) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns))
    {s' : World} {h' : VH} {v : Vec} (hle : ∀ c, P.cs = some c → c <+: cs) (e : Ext h h')
    (procs : s'.procs = s.procs.set t { P with cs := some cs, sent := v }) (runs : s'.runs = s.runs) (pars : h'.pars = h.pars)
    (logm : ∀ x ∈ s.log, x ∈ s'.log) (diskm : ∀ p d, s.disk p = some d → s'.disk p = some d)
    (new : Grow s h s' h' → AtRun s' n P.i { P with cs := some cs, sent := v } →
      PostFact U E s' h' n ⟨P.hd, P.name, ns⟩ { P with cs := some cs, sent := v } cs ∧
      (∀ x ∈ s'.tags, x ∈ s.tags ∨ TagFact U E s' h' x) ∧ (∀ x ∈ h', x ∈ h ∨ CallFact U E s' h' x) ∧
      (∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v) ∧
      (∀ x ∈ s'.log, x ∈ s.log ∨ LogFact s' h' x) ∧
      ∀ p dk, s'.disk p = some dk → s.disk p = some dk ∨ ∃ m j d, h'.Stored m j p dk.key d)
    (sd : s'.said = s.said := by rfl) : Core U E s' h' := by
  have F := I.procs t P hP
  have lt : t < s.procs.length := (List.getElem?_eq_some_iff.1 hP).1
  refine I.put (P' := { P with cs := some cs, sent := v }) hP ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c x => ⟨cs, rfl, hle c x⟩⟩
    e procs runs pars logm diskm (fun g => ?_) (.inl rfl) sd
  have N := new g ⟨t, ns, by rw [procs, List.getElem?_set_self lt], hr, rfl⟩
  have S := gStatic g F.st
  refine ⟨⟨⟨S.head, S.lt, S.hon, S.key, S.role⟩, fun x => ?_, fun n' ns' x => ?_⟩, N.2⟩
  · rw [show P.run = none from x] at hr; cases hr
  · have : (n', ns') = (n, ns) := Option.some.inj ((show P.run = some (n', ns') from x).symm.trans hr)
    cases this
    have R := F.run n ns hr
    exact ⟨g.run R.1, g.solo R.2.1, g.ext.joined R.2.2.1, fun c y => by cases y; exact N.1⟩

theorem write_facts (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) {k : Key} {c0 : List Common}
    (hp : h.Passed n P.i c0)
    (hk : (P.hd.kind = .keygen ∧ cs.length = 26 ∧ TieOk (.tie (tieC cs)) ∧ LegalStore E h (U.par P.hd) n c0 k (dC .keygen cs)) ∨
      (P.hd.kind = .reshare ∧ cs = c0 ∧ P.hd.kh = some k ∧ P.i ∉ (U.par P.hd).S ∧
        ∀ j ∈ (U.par P.hd).hon (U.par P.hd).places, ∃ src, h.Joined n j src)) :
    LegalStore E h (U.par P.hd) n c0 k (dC P.hd.kind cs) ∧
    ((P.hd.kind = .keygen ∧ P.p.1 = P.hd.desc ∧ P.i = oldId P.p.2 ∧ ∃ e tt, h.All (U.par P.hd) n (.tz k.ρ (dC P.hd.kind cs)) e ∧
        LongQ (U.par P.hd) e 1536 tt ∧ k.t = moveT (E.xa k.ρ) tt (dOf (dC P.hd.kind cs))) ∨
      (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc ∧ P.i = newId P.p.2 ∧ P.hd.kh = some k)) ∧
    ∃ m r', (Name.at P.hd P.name ns cs).root = some r' ∧ s.runs[m]? = some r' ∧ h.Root n m ∧ r'.hd.kind = .keygen ∧
      ∃ i c, h.Passed m i c := by
  have F := I.1.procs t P hP
  have R := F.run n ns hr
  rcases hk with ⟨kg, _, _, L⟩ | ⟨kr, ec, kh, nS, J⟩
  · refine ⟨kg ▸ L, Or.inl ?_, n, _, by simp only [Name.root, if_pos kg], R.1, .self (I.1.par R.1) kg, kg, _, _, hp⟩
    have L' := L
    unfold LegalStore at L'
    rw [if_pos (show (U.par P.hd).kind = .keygen from kg)] at L'
    rw [← kg] at L'
    obtain ⟨e, _, tt, _, a1, a2, _, _, a3⟩ := L'
    rcases F.st.role with ⟨_, b1, b2⟩ | ⟨b, _⟩ | ⟨b, _⟩
    · exact ⟨kg, b1, b2, e, tt, a1, a2, a3⟩
    · exact absurd kg b
    · rw [kg] at b; cases b
  · have nk : P.hd.kind ≠ .keygen := by rw [kr]; exact fun e => by cases e
    obtain ⟨i0, hi0⟩ := hon_exists (par_ok F.st.head)
    obtain ⟨m1, m2⟩ := mem_hon.1 hi0
    obtain ⟨src, l, kn, a, hj⟩ := J i0 (mem_hon.2 ⟨List.mem_append_left _ m1, m2⟩)
    obtain ⟨P0, ⟨t0, ns0, hP0, hr0, e0⟩, _⟩ := I.1.calls _ hj
    have F0 := I.1.procs t0 P0 hP0
    have eq := Option.some.inj ((F0.run n ns0 hr0).1.symm.trans R.1)
    have ehd : P0.hd = P.hd := congrArg Rid.hd eq
    obtain ⟨m, k0, d0, par, kh0⟩ := I.1.parent_of hP0 hr0 (ehd ▸ nk) (by rw [ehd, e0]; exact m1)
    have ek : k0 = k := Option.some.inj (kh0.symm.trans (ehd ▸ kh))
    subst ek
    obtain ⟨_, _, j, p, dk, ⟨dk', r, c, d1, _, _, _, _, _, _, m', r', r1, r2, r3, r4, r5⟩, d2, d3, _⟩ := I.1.parent R.1 par
    have : dk' = dk := Option.some.inj (d1.symm.trans d2)
    subst this
    refine ⟨?_, Or.inr ?_, m', r', by simp only [Name.root, if_neg nk]; exact (show dk'.name = P.name from d3) ▸ r1, r2,
      .step par r3, r4, r5⟩
    · unfold LegalStore
      rw [if_neg (show ¬ (U.par P.hd).kind = .keygen from nk)]
      exact ⟨kr, by rw [← ec]; simp only [dC, if_neg nk], m, d0, par⟩
    · rcases F.st.role with ⟨b, _⟩ | ⟨_, _, b⟩ | ⟨_, b1, b2⟩
      · exact absurd b nk
      · exact absurd (F.st.place.2.2.2 (not_pk (by rw [show (U.par P.hd).kind = .reshare from kr]; decide))
          (by rw [b]; exact P.p.2.isLt)) nS
      · exact ⟨kr, b1, b2, kh⟩

theorem safe_write (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) {k : Key} {c0 : List Common}
    (hp : h.Passed n P.i c0) (hpre : c0 <+: cs) (hl : c0.length = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i)
    (hle : ∀ c, P.cs = some c → c <+: cs)
    (hk : (P.hd.kind = .keygen ∧ cs.length = 26 ∧ TieOk (.tie (tieC cs)) ∧ LegalStore E h (U.par P.hd) n c0 k (dC .keygen cs)) ∨
      (P.hd.kind = .reshare ∧ cs = c0 ∧ P.hd.kh = some k ∧ P.i ∉ (U.par P.hd).S ∧
        ∀ j ∈ (U.par P.hd).hon (U.par P.hd).places, ∃ src, h.Joined n j src)) :
    Safe E cap (write U s t P n ns cs k (dC P.hd.kind cs)) h (Keeps U E cap) := by
  unfold write
  split
  · exact safe_refuse I hP none
  rename_i hd
  have hd : s.disk P.p = none := Decidable.not_not.1 hd
  have R := (I.1.procs t P hP).run n ns hr
  obtain ⟨W1, W2, m, r', W3, W4, W5, W6, W7⟩ := write_facts I hP hr hp hk
  have G := I.general
  refine ⟨⟨G.1, G.2.1, G.2.2, _, c0, I.1.par R.1, hp, fun m j k' d' ⟨a, x⟩ => ?_, W1⟩, fun a hs => ⟨?_, ?_⟩⟩
  · obtain ⟨dk, _, _, x, _⟩ := I.1.calls _ x
    rw [hd] at x; cases x
  · have kb : P.hd.kind ≠ .batch := by rcases hk with x | x <;> rw [x.1] <;> exact fun e => by cases e
    have kk : P.hd.kind = .keygen → cs.length = 26 ∧ TieOk (.tie (tieC cs)) := fun y => by
      rcases hk with x | x
      · exact ⟨x.2.1, x.2.2.1⟩
      · rw [x.1] at y; cases y
    have e := ext_cons hs
    refine I.1.post hP hr hle e rfl rfl (pars_other fun _ e => by cases e) (fun x y => List.mem_cons_of_mem _ y)
      (fun p d x => ?_) fun g A => ⟨?_, fun x hx => ?_, fun x hx => ?_, fun _ _ _ _ _ x => ?_, fun x hx => ?_, fun p dk x => ?_⟩
    · show E2E.upd s.disk P.p _ p = some d
      rw [PA.upd_ne _ _ fun y => by rw [y, hd] at x; cases x]; exact x
    · exact ⟨⟨c0, e.passed hp, hpre, hl⟩, fun y z => by have := (kk y).1; omega, fun y z => by have := (kk y).1; omega,
        fun y _ => (kk y).2, fun y z => by have := (kk y).1; omega, fun y => absurd y kb, fun y => absurd y kb,
        fun y => absurd y kb⟩
    · rcases List.mem_append.1 hx with y | y
      · obtain ⟨j, rfl⟩ := mem_mkTags y
        exact Or.inr ⟨_, g.run R.1, trivial⟩
      · exact Or.inl y
    · rcases List.mem_cons.1 hx with y | y
      · subst y
        refine Or.inr ⟨_, ⟨P.hd, P.name, ns⟩, cs, upd_self _ _ _, rfl, g.run R.1, rfl, rfl, ⟨c0, e.passed hp⟩, ?_, m, r', W3,
          g.run W4, e.root W5, W6, let ⟨i, c, z⟩ := W7; ⟨i, c, e.passed z⟩⟩
        rcases W2 with ⟨b1, b2, b3, e', tt, b4, b5⟩ | b
        · exact Or.inl ⟨b1, b2, b3, e', tt, e.all b4, b5⟩
        · exact Or.inr b
      · exact Or.inl y
    · exact Or.inl ((formed_cons x).resolve_left fun e => by cases e.1)
    · rcases List.mem_cons.1 hx with y | y
      · subst y; exact Or.inr ⟨_, _, a, List.mem_cons_self⟩
      · exact Or.inl y
    · by_cases y : p = P.p
      · subst y
        have x : E2E.upd s.disk P.p _ P.p = some dk := x
        rw [upd_self] at x; cases x
        exact Or.inr ⟨_, _, _, a, List.mem_cons_self⟩
      · have x : E2E.upd s.disk P.p _ p = some dk := x
        rw [PA.upd_ne _ _ y] at x; exact Or.inl x
  · exact I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl

end E2E.AL.P
