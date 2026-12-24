import Model.PA.Mono
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups)

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}

theorem formed_cons {q a m i w v} (x : VH.Formed ((q, a) :: h) m i w v) : (q = .form m i w ∧ a = .vec v) ∨ h.Formed m i w v := by
  rcases List.mem_cons.1 x with e | e
  · cases e; exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr e

theorem Inv.eqv {s' : World} (I : Inv U E s h cap) (procs : s'.procs = s.procs) (runs : s'.runs = s.runs)
    (tags : s'.tags = s.tags) (log : s'.log = s.log) (disk : s'.disk = s.disk) (e1 : s'.kgs = s.kgs) (e2 : s'.bats = s.bats)
    (e3 : s'.blocks = s.blocks) : Inv U E s' h cap := by
  refine ⟨I.1.step ⟨Ext.refl h, runs ▸ List.prefix_refl _, fun e x => log ▸ x, fun p d x => disk ▸ x,
    fun t P x => ⟨P, procs ▸ x, PLe.refl P⟩, fun _ Q _ _ a b => .inl ⟨Q, procs ▸ a, b, rfl⟩⟩ (runs ▸ I.1.pars) (runs ▸ I.1.nodup) (fun r x => Or.inl (runs ▸ x))
    (fun t P x => Or.inl (procs ▸ x)) (fun t x => Or.inl (tags ▸ x)) (fun x y => Or.inl y) (fun _ _ _ _ _ x => Or.inl x)
    (fun e x => Or.inl (log ▸ x)) (fun p d x => Or.inl (disk ▸ x)), I.2.same e1 e2 e3⟩

theorem Core.reply (I : Core U E s h) {i x a} (hs : SaneStep h (.reply n i x) a) (hn : n < s.runs.length) :
    Core U E s ((.reply n i x, a) :: h) :=
  I.step (Grow.hist (ext_cons hs)) ((pars_other fun _ e => by cases e).trans I.pars) I.nodup (fun _ x => Or.inl x)
    (fun _ _ x => Or.inl x) (fun _ x => Or.inl x)
    (fun y hy => by
      rcases List.mem_cons.1 hy with e | e
      · subst e; exact Or.inr hn
      · exact Or.inl e)
    (fun _ _ _ _ _ x => Or.inl ((formed_cons x).resolve_left fun e => by cases e.1)) (fun _ x => Or.inl x) (fun _ _ x => Or.inl x)

theorem Core.post (I : Core U E s h) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hph : P.phases = [])
    {s' : World} {h' : VH} {v : Vec} (hle : ∀ c, P.cs = some c → c <+: cs) (e : Ext h h')
    (procs : s'.procs = s.procs.set t { P with cs := some cs, sent := v }) (runs : s'.runs = s.runs) (pars : h'.pars = h.pars)
    (logm : ∀ x ∈ s.log, x ∈ s'.log) (diskm : ∀ p d, s.disk p = some d → s'.disk p = some d)
    (new : Grow s h s' h' → AtRun s' n P.i { P with cs := some cs, sent := v } →
      PostFact U E s' h' n ⟨P.hd, P.name, ns⟩ { P with cs := some cs, sent := v } cs ∧
      (∀ x ∈ s'.tags, x ∈ s.tags ∨ TagFact U E s' h' x) ∧ (∀ x ∈ h', x ∈ h ∨ CallFact U E s' h' x) ∧
      (∀ n i w v, spread w → h'.Formed n i w v → h.Formed n i w v ∨ ∀ v', h'.Formed n i w v' → v' = v) ∧
      (∀ x ∈ s'.log, x ∈ s.log ∨ LogFact s' h' x) ∧
      ∀ p dk, s'.disk p = some dk → s.disk p = some dk ∨ ∃ m j d, h'.Stored m j p dk.key d) : Core U E s' h' := by
  have F := I.procs t P hP
  have lt : t < s.procs.length := (List.getElem?_eq_some_iff.1 hP).1
  refine I.put (P' := { P with cs := some cs, sent := v }) hP ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c x => ⟨cs, rfl, hle c x, fun y => absurd hph y⟩,
    fun φ x => ⟨φ, x, rfl, rfl, Nat.le_refl _⟩⟩ e procs runs pars logm diskm fun g => ?_
  have N := new g ⟨t, ns, by rw [procs, List.getElem?_set_self lt], hr, rfl⟩
  have S := g.static F.st
  refine ⟨⟨⟨S.head, S.lt, S.hon, S.key, S.role⟩, fun x => ?_, fun _ => hph, fun n' ns' x => ?_⟩, N.2⟩
  · rw [show P.run = none from x] at hr; cases hr
  · have : (n', ns') = (n, ns) := Option.some.inj ((show P.run = some (n', ns') from x).symm.trans hr)
    cases this
    have R := F.run n ns hr
    exact ⟨g.run R.1, g.solo R.2.1, g.ext.joined R.2.2.1, fun c y => by cases y; exact N.1⟩

theorem nil_ph {α : Type} {l : List α} (hl : l = []) {Q : α → Prop} : ∀ x ∈ l, Q x := by subst hl; intro x hx; cases hx
theorem nil_apart {l : List Phase} (hl : l = []) :
    ∀ (t t' : Nat) (φ φ' : Phase), l[t]? = some φ → l[t']? = some φ' → t ≠ t' → ∀ a ∈ φ.I, a ∉ φ'.I := by
  subst hl; intro t t' φ φ' x; simp at x

theorem upd_self {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : E2E.upd g a b a = b := by simp [E2E.upd]
theorem upd_ne {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β) (hx : x ≠ a) : E2E.upd g a b x = g x := by
  simp [E2E.upd, hx]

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
    obtain ⟨_, _, j, p, dk, ⟨dk', r, c, d1, _, _, _, _, _, _, m', r', r1, r2, r3, r4, r5⟩, d2, d3⟩ := I.1.parent R.1 par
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
    (hp : h.Passed n P.i c0) (hpre : c0 <+: cs) (hl : c0.length = (U.par P.hd).stop P.i ∧ (U.par P.hd).keeps P.i) (hph : P.phases = [])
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
    refine I.1.post hP hr hph hle e rfl rfl (pars_other fun _ e => by cases e) (fun x y => List.mem_cons_of_mem _ y)
      (fun p d x => ?_) fun g A => ⟨?_, fun x hx => ?_, fun x hx => ?_, fun _ _ _ _ _ x => ?_, fun x hx => ?_, fun p dk x => ?_⟩
    · show E2E.upd s.disk P.p _ p = some d
      rw [upd_ne _ _ fun y => by rw [y, hd] at x; cases x]; exact x
    · exact ⟨⟨c0, e.passed hp, hpre, hl⟩, fun y z => by have := (kk y).1; omega, fun y z => by have := (kk y).1; omega,
        fun y _ => (kk y).2, fun y z => by have := (kk y).1; omega, fun y => absurd y kb, fun y => absurd y kb,
        fun y => absurd y kb, nil_ph hph, nil_apart hph⟩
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
        rw [upd_ne _ _ y] at x; exact Or.inl x
  · exact I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl

theorem safe_passed (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hc : P.cs = none)
    {x o first} (hs : SaneStep h (.reply n P.i x) (.out (.pass o cs first))) :
    Safe E cap (passed U cap s t P n ns cs first) ((.reply n P.i x, .out (.pass o cs first)) :: h) (Keeps U E cap) := by
  have F := I.1.procs t P hP
  have R := F.run n ns hr
  have hph := F.nophase hc
  have C := I.1.reply hs (List.getElem?_eq_some_iff.1 R.1).1
  have hR := I.1.par R.1
  have e := ext_cons hs
  obtain ⟨R', hR', len, keeps, _, J⟩ := hs
  have : R' = U.par P.hd := Option.some.inj (hR'.symm.trans hR)
  subst this
  have pass : VH.Passed ((.reply n P.i x, .out (.pass o cs first)) :: h) n P.i cs := ⟨x, o, first, List.mem_cons_self⟩
  have ip : IsPass (.reply n P.i x) (.out (.pass o cs first)) n := ⟨_, _, _, _, _, rfl, rfl⟩
  have f1 := firsts_pass ip hR .keygen
  have f2 := firsts_pass ip hR .batch
  have f3 := blocks_pass ip hR
  have kk : (U.par P.hd).kind = P.hd.kind := rfl
  have hle : ∀ c, P.cs = some c → c <+: cs := fun c y => by rw [hc] at y; cases y
  rw [kk] at f1 f2 f3
  generalize ((VQ.reply n P.i x, VA.out (.pass o cs first)) :: h : VH) = h1 at *
  unfold passed
  split
  · rename_i kg
    have l22 := len.trans (stop_keygen (R := U.par P.hd) kg _)
    split
    · exact safe_fail
    rename_i cp
    rw [kg] at f1 f2 f3
    refine ⟨C.post hP hr hph hle (Ext.refl _) rfl rfl rfl (fun _ y => y) (fun _ _ y => y) fun g A =>
      ⟨⟨⟨cs, pass, List.prefix_refl _, len, keeps⟩, fun _ z => by omega, fun _ z => by omega, fun _ z => by omega, fun _ z => by omega,
        fun y => Kind.noConfusion (kg.symm.trans y), fun y => Kind.noConfusion (kg.symm.trans y), fun y => Kind.noConfusion (kg.symm.trans y),
        nil_ph hph, nil_apart hph⟩, fun _ y => Or.inl y, fun _ y => Or.inl y, fun _ _ _ _ _ y => Or.inl y,
        fun _ y => Or.inl y, fun _ _ y => Or.inl y⟩, ?_, ?_, ?_, ?_, I.2.blk_le⟩
    · show VH.firsts h1 .keygen = if n ∈ s.kgs then s.kgs else s.kgs ++ [n]
      rw [f1, I.2.kg]; by_cases y : n ∈ s.kgs <;> simp [y]
    · intro m; show m ∈ VH.firsts h1 .batch ↔ m ∈ s.bats; rw [f2]; simpa using I.2.bat m
    · show VH.blocks h1 = s.blocks; rw [f3]; simpa using I.2.blk
    · show (if n ∈ s.kgs then s.kgs else s.kgs ++ [n]).length ≤ cap.kg
      have := I.2.kg_le
      by_cases y : n ∈ s.kgs
      · simpa [y] using this
      · have : ¬ cap.kg ≤ s.kgs.length := fun z => cp ⟨y, z⟩
        simp only [y, if_false, List.length_append, List.length_singleton]; omega
  · rename_i kb
    have l16 := len.trans (stop_batch (R := U.par P.hd) kb keeps)
    split
    · exact safe_fail
    rename_i cp
    rw [kb] at f1 f2 f3
    have K : Cnt { s with bats := if n ∈ s.bats then s.bats else n :: s.bats
                          blocks := if n ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4 } h1 cap := by
      have b := I.2.bat n
      refine ⟨by rw [f1]; simpa using I.2.kg, fun m => ?_, ?_, I.2.kg_le, ?_⟩
      · show m ∈ VH.firsts h1 .batch ↔ m ∈ if n ∈ s.bats then s.bats else n :: s.bats
        have := I.2.bat m
        rw [f2]; by_cases y : n ∈ s.bats <;> simp [y, b, this, or_comm]
      · show VH.blocks h1 = if n ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4
        rw [f3, I.2.blk]; by_cases y : n ∈ s.bats <;> simp [y, b, Setup.par]
      · show (if n ∈ s.bats then s.blocks else s.blocks + P.hd.K / 4) ≤ cap.blk
        have := I.2.blk_le
        by_cases y : n ∈ s.bats
        · simpa [y] using this
        · have : ¬ cap.blk < s.blocks + P.hd.K / 4 := fun z => cp ⟨y, z⟩
          simp only [y, if_false]; omega
    have nf : ∀ y ∈ h1, ¬ y.1.final := fun y hy z => by
      have := C.calls y hy
      obtain ⟨q, a⟩ := y
      cases q <;> first | exact z | exact this
    obtain ⟨m0, k0, d0, par, kh⟩ := C.parent_of hP hr (by rw [kb]; decide)
      (keeps_S (par_ok F.st.head) (by rw [kk, kb]; decide) F.st.place.1 keeps)
    rw [show What.load (rhoAt P.key) P.hd.K = ldW P.hd by rw [F.st.key]; rfl]
    refine safe_askVec ⟨nf, K.blk ▸ K.blk_le, K.kg ▸ K.kg_le, _, cs, e.par hR, pass, kb, rfl, m0, k0, d0, par, by rw [kh]; rfl⟩
      fun v hv hs' => ⟨?_, ?_⟩
    · have e' := ext_cons hs'
      refine C.post hP hr hph hle e' rfl rfl (pars_other fun _ e => by cases e) (fun _ y => y) (fun _ _ y => y) fun g A =>
        ⟨⟨⟨cs, e'.passed pass, List.prefix_refl _, len, keeps⟩, fun y => Kind.noConfusion (kb.symm.trans y), fun y => Kind.noConfusion (kb.symm.trans y),
          fun y => Kind.noConfusion (kb.symm.trans y), fun y => Kind.noConfusion (kb.symm.trans y), fun _ _ => List.mem_cons_self,
          fun _ z => by dsimp only at z; omega, fun _ z => by dsimp only at z; omega, nil_ph hph, nil_apart hph⟩,
          fun y hy => ?_, fun y hy => ?_,
          fun m i w u sp y => ?_, fun _ y => Or.inl y, fun _ _ y => Or.inl y⟩
      · rcases List.mem_append.1 hy with z | z
        · obtain ⟨j, rfl⟩ := mem_mkTags z
          exact Or.inr ⟨_, g.run R.1, v, List.mem_cons_self, rfl⟩
        · exact Or.inl z
      · rcases List.mem_cons.1 hy with z | z
        · subst z; exact Or.inr ⟨hv, _, cs, A, rfl⟩
        · exact Or.inl z
      · rcases formed_cons y with ⟨z1, z2⟩ | z
        · cases z1; cases z2
          refine Or.inr fun v' y' => ?_
          rcases formed_cons y' with ⟨_, z2⟩ | z
          · cases z2; rfl
          · obtain ⟨_, P', c, A', hc'⟩ := C.calls _ z
            rw [C.atRun_unique hP hr A', hc] at hc'; cases hc'
        · exact Or.inl z
    · exact K.other C.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl
  · rename_i kr
    rw [kr] at f1 f2 f3
    split
    · rename_i k hk
      have I1 : Inv U E s h1 cap := ⟨C, by rw [f1]; simpa using I.2.kg, fun m => by rw [f2]; simpa using I.2.bat m,
        by rw [f3]; simpa using I.2.blk, I.2.kg_le, I.2.blk_le⟩
      have d : (cs.getD 2 .nil).sum = dC P.hd.kind cs := by simp [dC, kr]
      rw [d]
      exact safe_write I1 hP hr pass (List.prefix_refl _) ⟨len, keeps⟩ hph hle (Or.inr ⟨kr, rfl, F.st.key ▸ hk,
        keeps.1.resolve_left fun y => y kr, fun j hj => let ⟨src, y⟩ := J j hj; ⟨src, e.joined y⟩⟩)
    · exact safe_fail

theorem safe_lastEcho (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (x) :
    Safe E cap (lastEcho U s t P n cs x) h (Keeps U E cap) := by
  unfold lastEcho
  refine safe_onOk I hP fun _ _ => ?_
  split
  · exact (I.dead hP).eqv rfl rfl rfl rfl rfl rfl rfl rfl
  · exact safe_fail

end E2E.PA
