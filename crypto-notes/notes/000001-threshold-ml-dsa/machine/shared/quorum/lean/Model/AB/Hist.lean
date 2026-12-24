import Model.AB.Gen
/-! What a legal history holds for ever. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

structure Hs (E : Env) (cap : Caps) (g : VH) : Prop where
  ok : ∀ (n : Nat) R, g.pars[n]? = some R → R.Ok
  len : g.pars.length ≤ cap.run
  plt : ∀ n i cs, g.Passed n i cs → n < g.pars.length
  sto1 : ∀ m i p k d m' i' k' d', g.Stored m i p k d → g.Stored m' i' p k' d' → m = m' ∧ i = i' ∧ k = k' ∧ d = d'
  join1 : ∀ n i s s', g.Joined n i s → g.Joined n i s' → s = s'
  src : ∀ n i src, g.Joined n i src → ∃ R, g.pars[n]? = some R ∧ i ∈ R.places ∧ if R.kind = .keygen ∨ i ∉ R.S then src = none else
    ∃ p m j k d R', src = some p ∧ g.Stored m j p k d ∧ g.pars[m]? = some R' ∧ down R' j = i
  par1 : ∀ n m k d m' k' d', g.Parent n m k d → g.Parent n m' k' d' → m = m' ∧ k = k' ∧ d = d'
  fol : ∀ n m k d R R', g.Parent n m k d → g.pars[n]? = some R → g.pars[m]? = some R' → R.kind ≠ .keygen ∧ Follows R R'
  sto : ∀ n i p k d, g.Stored n i p k d → ∃ R cs, g.pars[n]? = some R ∧ g.Passed n i cs ∧ R.kind ≠ .batch
  formed : ∀ n i w v, g.Formed n i w v → ∃ g' R' R cs, Le g' g ∧ g.pars[n]? = some R ∧ Was R' R ∧ R'.Ok ∧ g.Passed n i cs ∧
    LegalForm E g' R' n i cs w
  tz1 : ∀ n i ρ d v i' ρ' d' v', g.Formed n i (.tz ρ d) v → g.Formed n i' (.tz ρ' d') v' → d' = d
  fresh : ∀ n i I M v, g.Formed n i (.psi I M) v → Fresh (g.Formed n) I M
variable {G : End} {E : Env} {nC : Nat} {cap : Caps} {h : VHA} {g g' : VH} {q : VQ} {a : VA} {R R' : Par}
theorem Was.refl (R : Par) : Was R R := ⟨rfl, fun _ x => x⟩
theorem Was.hon (w : Was R' R) {l : List Id} {i : Id} (x : i ∈ R.hon l) : i ∈ R'.hon l :=
  E2E.PE.mem_hon.2 ⟨(E2E.PE.mem_hon.1 x).1, Bool.eq_false_iff.2 fun c => by have := (E2E.PE.mem_hon.1 x).2; rw [w.2 i c] at this; cases this⟩
theorem Was.trans {R'' : Par} (a : Was R'' R') (b : Was R' R) : Was R'' R :=
  ⟨b.1.trans (show withC R' R.C = withC (withC R'' R'.C) R.C from congrArg (withC · R.C) a.1), fun i x => b.2 i (a.2 i x)⟩
theorem Was.more (pl n) (R : Par) : Was R (more pl n R) := ⟨rfl, fun i x => by simp [AL.more, x]⟩
theorem Was.ex (w : Was R' R) : ∃ C, R = withC R' C := ⟨_, w.1⟩
theorem Le.refl (g : VH) : Le g g := ⟨fun _ _ _ x => x, fun _ R e => ⟨R, e, .refl R⟩⟩
theorem Le.cons (g : VH) (x : VQ × VA) : Le g (x :: g) :=
  ⟨fun _ _ _ m => List.mem_cons_of_mem _ m, fun _ R e => ⟨R, PB.prefix_get (PB.pars_prefix x g) e, .refl R⟩⟩
theorem Le.remark (g : VH) (pl) : Le g (remark pl g) :=
  ⟨fun _ _ c m => (mem_remark c).2 m, fun n R e => ⟨AL.more pl n R, by rw [remark_par, e]; rfl, .more pl n R⟩⟩
theorem Le.trans {g'' : VH} (a : Le g'' g') (b : Le g' g) : Le g'' g :=
  ⟨fun q x c m => b.mem q x c (a.mem q x c m), fun n R e => let ⟨R1, e1, w1⟩ := a.par n R e; let ⟨R2, e2, w2⟩ := b.par n R1 e1
    ⟨R2, e2, w1.trans w2⟩⟩
theorem Le.passed (l : Le g' g) {n i cs} (x : g'.Passed n i cs) : g.Passed n i cs := let ⟨a, b, c, y⟩ := x; ⟨a, b, c, l.mem _ _ nofun y⟩
theorem Le.joined (l : Le g' g) {n i s} (x : g'.Joined n i s) : g.Joined n i s := let ⟨a, b, c, y⟩ := x; ⟨a, b, c, l.mem _ _ nofun y⟩
theorem Le.stored (l : Le g' g) {n i p k d} (x : g'.Stored n i p k d) : g.Stored n i p k d := let ⟨a, y⟩ := x; ⟨a, l.mem _ _ nofun y⟩
theorem Le.formed (l : Le g' g) {n i w v} (x : g'.Formed n i w v) : g.Formed n i w v := l.mem _ _ nofun x
theorem Le.parent (l : Le g' g) {n m k d} (x : g'.Parent n m k d) : g.Parent n m k d :=
  let ⟨i, p, j, a, b⟩ := x; ⟨i, p, j, l.joined a, l.stored b⟩
theorem Le.root (l : Le g' g) {n m} (x : g'.Root n m) : g.Root n m := by
  induction x with
  | self e k => obtain ⟨R, e', w⟩ := l.par _ _ e; obtain ⟨C, rfl⟩ := w.ex; exact .self e' k
  | step p _ ih => exact .step (l.parent p) ih
theorem Le.lt (l : Le g' g) {n : Nat} (x : n < g'.pars.length) : n < g.pars.length :=
  let ⟨_, e, _⟩ := l.par n _ (List.getElem?_eq_getElem x); (List.getElem?_eq_some_iff.1 e).1
theorem Le.step (h : VHA) (x : VQA × VAA) : Le (flat h) (flat (x :: h)) := by
  obtain ⟨_ | _, _ | _⟩ := x
  · exact .cons _ _
  · exact .refl _
  · exact .remark _ _
  · exact .remark _ _
theorem mem_flat {x : VQA × VAA} (c : ∀ R, q ≠ .new R) (m : (q, a) ∈ flat (x :: h)) : (∃ N, x = (.q q N, .a a)) ∨ (q, a) ∈ flat h := by
  obtain ⟨_ | _, _ | _⟩ := x
  · exact (List.mem_cons.1 m).imp_left fun e => by cases e; exact ⟨_, rfl⟩
  · exact .inr m
  · exact .inr ((mem_remark c).1 m)
  · exact .inr ((mem_remark c).1 m)
section
variable (l : AllLegal G E nC cap h)
include l
theorem AllLegal.at (c : ∀ R, q ≠ .new R) (m : (q, a) ∈ flat h) :
    ∃ t, AllLegal G E nC cap t ∧ Le (flat t) (flat h) ∧ LegalN G E (flat t) cap q := by
  induction h with
  | nil => cases m
  | cons x h ih =>
    rcases mem_flat c m with ⟨N, rfl⟩ | m
    · exact ⟨h, l.2, .step _ _, l.1.1⟩
    · exact let ⟨t, a, b, d⟩ := ih l.2 m; ⟨t, a, b.trans (.step _ _), d⟩
theorem AllLegal.two {q' a'} (c : ∀ R, q ≠ .new R) (c' : ∀ R, q' ≠ .new R) (m : (q, a) ∈ flat h) (m' : (q', a') ∈ flat h) :
    (q, a) = (q', a') ∨ (∃ t, AllLegal G E nC cap t ∧ Le (flat t) (flat h) ∧ LegalN G E (flat t) cap q ∧ (q', a') ∈ flat t) ∨
      ∃ t, AllLegal G E nC cap t ∧ Le (flat t) (flat h) ∧ LegalN G E (flat t) cap q' ∧ (q, a) ∈ flat t := by
  induction h with
  | nil => cases m
  | cons x h ih =>
    rcases mem_flat c m with ⟨N, e⟩ | e <;> rcases mem_flat c' m' with ⟨N', e'⟩ | e'
    · rw [e] at e'; cases e'; exact .inl rfl
    · subst e; exact .inr (.inl ⟨h, l.2, .step _ _, l.1.1, e'⟩)
    · subst e'; exact .inr (.inr ⟨h, l.2, .step _ _, l.1.1, e⟩)
    · rcases ih l.2 e e' with z | ⟨t, a, b, d⟩ | ⟨t, a, b, d⟩
      · exact .inl z
      · exact .inr (.inl ⟨t, a, b.trans (.step _ _), d⟩)
      · exact .inr (.inr ⟨t, a, b.trans (.step _ _), d⟩)
theorem AllLegal.ok : (flat h).pars.length ≤ cap.run ∧ ∀ (n : Nat) R, (flat h).pars[n]? = some R → R.Ok := by
  induction h with
  | nil => exact ⟨Nat.zero_le _, nofun⟩
  | cons x h ih =>
    have ih := ih l.2
    obtain ⟨⟨y, N⟩ | ⟨pl, ps⟩, b⟩ := x
    · cases b with
      | opened => exact ih
      | a b =>
        by_cases c : ∃ R, y = .new R
        · obtain ⟨R, rfl⟩ := c
          rw [flat, PB.pars_cons_new]
          refine ⟨by rw [List.length_append]; exact l.1.2.1, fun n R' e => ?_⟩
          rcases List.mem_append.1 (List.mem_of_getElem? e) with m | m
          · exact let ⟨u, e⟩ := List.getElem?_of_mem m; ih.2 u _ e
          · rw [List.mem_singleton.1 m]; exact l.1.1.2.2.2
        · rw [flat, PB.pars_cons_of fun R z => c ⟨R, z⟩]; exact ih
    · rw [flat, remark_len]
      refine ⟨ih.1, fun n R e => ?_⟩
      rw [remark_par] at e
      obtain ⟨R0, e0, rfl⟩ := Option.map_eq_some_iff.1 e
      by_cases c : ∃ j, (n, j) ∈ pl
      · obtain ⟨j, m⟩ := c
        obtain ⟨R1, _, e1, _, _, _, k⟩ := LegalCorruption.can l.1 _ m
        rw [e0] at e1; cases e1; exact k
      · rw [more_off fun j m => c ⟨j, m⟩]; exact ih.2 n _ e0
theorem AllLegal.sto1 {m i p k d m' i' k' d'} (c : (flat h).Stored m i p k d) (c' : (flat h).Stored m' i' p k' d') :
    m = m' ∧ i = i' ∧ k = k' ∧ d = d' := by
  obtain ⟨a, c⟩ := c; obtain ⟨a', c'⟩ := c'
  rcases l.two (by nofun) (by nofun) c c' with e | ⟨t, _, _, g, e⟩ | ⟨t, _, _, g, e⟩
  · cases e; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨R, cs, _, _, no, _⟩ := g.2.2.2; exact absurd ⟨_, e⟩ (no _ _ _ _)
  · obtain ⟨R, cs, _, _, no, _⟩ := g.2.2.2; exact absurd ⟨_, e⟩ (no _ _ _ _)
theorem AllLegal.src {n i src} (c : (flat h).Joined n i src) : ∃ R, (flat h).pars[n]? = some R ∧ i ∈ R.places ∧
    if R.kind = .keygen ∨ i ∉ R.S then src = none else
      ∃ p m j k d R', src = some p ∧ (flat h).Stored m j p k d ∧ (flat h).pars[m]? = some R' ∧ down R' j = i := by
  obtain ⟨_, kn, a, c⟩ := c
  obtain ⟨t, _, le, g⟩ := l.at (by nofun) c
  obtain ⟨R, c1, c2, _, _, c5⟩ := g.2.2.2
  obtain ⟨R1, e1, w⟩ := le.par _ _ c1
  obtain ⟨C, rfl⟩ := w.ex
  refine ⟨_, e1, c2, ?_⟩
  by_cases e : R.kind = .keygen ∨ i ∉ R.S
  · rw [if_pos e] at c5; exact (if_pos e).mpr c5
  · rw [if_neg e] at c5
    obtain ⟨p, m, j, k, d, R', d1, d2, d3, _, d5, _⟩ := c5
    obtain ⟨R2, e2, w⟩ := le.par _ _ d3
    obtain ⟨C', rfl⟩ := w.ex
    exact (if_neg e).mpr ⟨p, m, j, k, d, _, d1, le.stored d2, e2, d5⟩
theorem AllLegal.held {n i p} (c : (flat h).Joined n i (some p)) : ∃ R m j k d R', (flat h).pars[n]? = some R ∧ R.kind ≠ .keygen ∧
    (flat h).Stored m j p k d ∧ (flat h).pars[m]? = some R' := by
  obtain ⟨R, c1, _, c4⟩ := l.src c
  split at c4
  · cases c4
  · rename_i e
    obtain ⟨p', m, j, k, d, R', d1, d2, d3, _⟩ := c4
    cases d1
    exact ⟨R, m, j, k, d, R', c1, fun z => e (.inl z), d2, d3⟩
theorem AllLegal.par1 {n m k d m' k' d'} (c : (flat h).Parent n m k d) (c' : (flat h).Parent n m' k' d') : m = m' ∧ k = k' ∧ d = d' := by
  have key : ∀ {i p j m k d i' p' j' m' k' d' u kn t u' kn' a'}, AllLegal G E nC cap t → Le (flat t) (flat h) →
      LegalN G E (flat t) cap (.join n i u kn (.some p)) → (flat h).Stored m j p k d → (VQ.join n i' u' kn' (.some p'), a') ∈ flat t →
      (flat h).Stored m' j' p' k' d' → m = m' ∧ k = k' ∧ d = d' := by
    intro i p j m k d i' p' j' m' k' d' u kn t u' kn' a' lt hs g s1 e s2
    obtain ⟨R, _, _, _, _, c5⟩ := g.2.2.2
    split at c5
    · cases c5
    · obtain ⟨p0, m0, j0, k0, d0, R', d1, d2, _, _, _, d6⟩ := c5
      cases d1
      obtain ⟨_, m1, j1, k1, d1, _, _, _, s3, _⟩ := lt.held ⟨_, _, _, e⟩
      have u1 := l.sto1 s1 (hs.stored d2)
      have u2 := l.sto1 s2 (hs.stored s3)
      have u3 := d6 m1 k1 d1 ⟨_, _, _, ⟨_, _, _, e⟩, s3⟩
      exact ⟨u1.1.trans (u3.1.symm.trans u2.1.symm), u1.2.2.1.trans (u3.2.1.symm.trans u2.2.2.1.symm),
        u1.2.2.2.trans (u3.2.2.symm.trans u2.2.2.2.symm)⟩
  obtain ⟨i, p, j, ⟨u, kn, a, c⟩, s1⟩ := c; obtain ⟨i', p', j', ⟨u', kn', a', c'⟩, s2⟩ := c'
  rcases l.two (by nofun) (by nofun) c c' with e | ⟨t, lt, hs, g, e⟩ | ⟨t, lt, hs, g, e⟩
  · cases e; have := l.sto1 s1 s2; exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  · exact key lt hs g s1 e s2
  · have := key lt hs g s2 e s1; exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
theorem AllLegal.fol {n m k d R R'} (c : (flat h).Parent n m k d) (e : (flat h).pars[n]? = .some R) (e' : (flat h).pars[m]? = .some R') :
    Follows R R' := by
  induction h generalizing R R' with
  | nil => cases e
  | cons x h ih =>
    obtain ⟨⟨y, N⟩ | ⟨pl, ps⟩, b⟩ := x
    · cases b with
      | opened => exact ih l.2 c e e'
      | a b =>
        obtain ⟨i, p, j, c1, c2⟩ := c
        rcases PB.joined_cons.1 c1 with ⟨u, kn, rfl⟩ | b1
        · rw [flat, PB.pars_cons_of (fun _ z => by cases z)] at e e'
          obtain ⟨R0, e0, _, _, _, c5⟩ := l.1.1.2.2.2
          rw [e] at e0; cases e0
          split at c5
          · cases c5
          · obtain ⟨p0, m0, j0, k0, d0, R1, d1, d2, d3, d4, _⟩ := c5
            cases d1
            cases (l.2.sto1 ((PB.stored_cons.1 c2).resolve_left nofun) d2).1
            rw [e'] at d3; cases d3; exact d4
        · obtain ⟨R0, m0, j0, k0, d0, R1, e0, _, s, e1⟩ := l.2.held b1
          obtain ⟨rfl, rfl, rfl, rfl⟩ := l.sto1 c2 ((Le.cons _ _).stored s)
          rw [flat, PB.prefix_get (PB.pars_prefix _ _) e0] at e
          rw [flat, PB.prefix_get (PB.pars_prefix _ _) e1] at e'
          cases e; cases e'
          exact ih l.2 ⟨i, p, _, b1, s⟩ e0 e1
    · rw [flat] at c e e'
      rw [remark_par] at e e'
      obtain ⟨R0, e0, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨R1, e1, rfl⟩ := Option.map_eq_some_iff.1 e'
      exact LegalCorruption.follows l.1 n m k d _ _ (remark_parent.1 c) e0 e1
end
theorem AllLegal.hs (l : AllLegal G E nC cap h) : Hs E cap (flat h) where
  ok := l.ok.2
  len := l.ok.1
  plt _ _ _ := fun ⟨_, _, _, c⟩ => let ⟨_, _, le, g⟩ := l.at (by nofun) c; le.lt g.2.2.2
  sto1 _ _ _ _ _ _ _ _ _ := l.sto1
  join1 _ _ _ _ := fun ⟨_, _, _, c⟩ ⟨_, _, _, c'⟩ => by
    rcases l.two (by nofun) (by nofun) c c' with e | ⟨t, _, _, g, e⟩ | ⟨t, _, _, g, e⟩
    · cases e; rfl
    · obtain ⟨R, _, _, _, no, _⟩ := g.2.2.2; exact absurd ⟨_, _, _, e⟩ (no _)
    · obtain ⟨R, _, _, _, no, _⟩ := g.2.2.2; exact absurd ⟨_, _, _, e⟩ (no _)
  src _ _ _ := l.src
  par1 _ _ _ _ _ _ _ := l.par1
  fol _ _ _ _ _ _ c e e' := ⟨by
    obtain ⟨_, _, _, c, _⟩ := c
    obtain ⟨_, _, _, _, _, _, e0, k, _⟩ := l.held c
    rw [e] at e0; cases e0; exact k, l.fol c e e'⟩
  sto _ _ _ _ _ := fun ⟨_, c⟩ => by
    obtain ⟨t, _, le, g⟩ := l.at (by nofun) c
    obtain ⟨R, cs, c1, c2, _, c4⟩ := g.2.2.2
    obtain ⟨R1, e1, w⟩ := le.par _ _ c1
    obtain ⟨C, rfl⟩ := w.ex
    refine ⟨_, cs, e1, le.passed c2, fun z => ?_⟩
    have z : R.kind = .batch := z
    unfold LegalStore at c4
    rw [if_neg (by rw [z]; decide), z] at c4
    cases c4.1
  formed _ _ _ _ c := by
    obtain ⟨t, lt, le, g⟩ := l.at (by nofun) c
    obtain ⟨R, cs, c1, c2, c3⟩ := g.2.2.2
    obtain ⟨R1, e1, w⟩ := le.par _ _ c1
    exact ⟨_, R, R1, cs, le, e1, w, lt.ok.2 _ _ c1, le.passed c2, c3⟩
  tz1 _ _ _ _ _ _ _ _ _ c c' := by
    rcases l.two (by nofun) (by nofun) c c' with e | ⟨t, _, _, g, e⟩ | ⟨t, _, _, g, e⟩
    · cases e; rfl
    · obtain ⟨_, _, _, _, f⟩ := g.2.2.2; exact f.2.2 _ _ _ _ e
    · obtain ⟨_, _, _, _, f⟩ := g.2.2.2; exact (f.2.2 _ _ _ _ e).symm
  fresh _ _ _ _ _ c := by
    refine ⟨fun j I' M' v' c' => ?_, fun u m b => ?_⟩
    · rcases l.two (by nofun) (by nofun) c c' with e | ⟨t, _, _, g, e⟩ | ⟨t, _, _, g, e⟩
      · cases e; exact .inl ⟨rfl, rfl⟩
      · obtain ⟨_, _, _, _, f⟩ := g.2.2.2; exact f.2.2.2.1 _ _ _ _ e
      · obtain ⟨_, _, _, _, f⟩ := g.2.2.2
        exact (f.2.2.2.1 _ _ _ _ e).imp (fun z => ⟨z.1.symm, z.2.symm⟩) fun z u a b => z u b a
    · obtain ⟨t, _, le, g⟩ := l.at (by nofun) c
      obtain ⟨_, _, _, _, f⟩ := g.2.2.2
      obtain ⟨j, I', u, x, y, z⟩ := f.2.2.2.2 u m b
      exact ⟨j, I', u, x, le.formed y, z⟩
theorem LegalN.gen (l : LegalN G E g cap q) : Gen g cap := by
  cases q <;> first | exact ⟨l.1, l.2.1, l.2.2.1⟩ | exact l.1

end E2E.AB
