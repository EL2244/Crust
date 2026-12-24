import Model.PB.BaseA
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel Skel.Dist

attribute [local irreducible] form hidK hidB hk liveOf stored

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g g' : G2} {q : VQ} {a : VA}

theorem set_get {α : Type} {l : List α} {n m : Nat} {r r' : α} (e : (l.set n r)[m]? = some r') :
    (m = n ∧ r' = r) ∨ (m ≠ n ∧ l[m]? = some r') := by
  by_cases c : m = n
  · subst c
    have := (List.getElem?_eq_some_iff.1 e).1
    rw [List.getElem?_set_self (by simpa using this)] at e
    exact .inl ⟨rfl, (Option.some.inj e).symm⟩
  · rw [List.getElem?_set_ne (Ne.symm c)] at e; exact .inr ⟨c, e⟩
theorem set_map {α β : Type} {l : List α} {n : Nat} {r r' : α} (f : α → β) (e : l[n]? = some r) (c : f r' = f r) (m : Nat) :
    ((l.set n r')[m]?).map f = (l[m]?).map f := by
  by_cases z : m = n
  · subst z; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, e]; simp [c]
  · rw [List.getElem?_set_ne (Ne.symm z)]
theorem set_map_eq {α β : Type} {l : List α} {n : Nat} {r r' : α} (f : α → β) (e : l[n]? = some r) (c : f r' = f r) :
    (l.set n r').map f = l.map f :=
  List.ext_getElem? fun m => by rw [List.getElem?_map, List.getElem?_map, set_map f e c]

theorem base_act (B : Base E cap k j h g) (L : Legal E h cap q) {n x R ω t fx t' fx' pc}
    (hq : (∃ i y, q = .reply n i y ∧ x = .reply i y) ∨ (∃ i, q = .fin n i ∧ x = .fin i) ∨
      ∃ i l kn, q = .peek n i l kn ∧ x = .peek i ⟨l, kn, .nil⟩)
    (hr : g.s.runs[n]? = some (R, ω, t, fx)) (A : ActRes j g n x a g' R ω t fx t' fx' pc) : Base E cap k j ((q, a) :: h) g' := by
  have h1 : ∀ R, q ≠ .new R := fun _ z => by rcases hq with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, e, _⟩ <;> rw [e] at z <;> cases z
  have h2 : ∀ n i l k s, q ≠ .join n i l k s := fun _ _ _ _ _ z => by
    rcases hq with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, e, _⟩ <;> rw [e] at z <;> cases z
  have h3 : ∀ n i p k d, q ≠ .store n i p k d := fun _ _ _ _ _ z => by
    rcases hq with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, e, _⟩ <;> rw [e] at z <;> cases z
  have h5 : ∀ n i w, q ≠ .form n i w := fun _ _ _ z => by rcases hq with ⟨_, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, e, _⟩ <;> rw [e] at z <;> cases z
  have P : VH.pars ((q, a) :: h) = h.pars := pars_cons_of h1
  have hR := B.run_par hr
  have J : t'.join = t.join := by
    rcases A.trans.join with c | ⟨i, J, e, _⟩
    · exact c.1
    · rcases hq with ⟨_, _, _, z⟩ | ⟨_, _, z⟩ | ⟨_, _, _, _, z⟩ <;> rw [z] at e <;> cases e
  have run : ∀ (m : Nat) r, g'.s.runs[m]? = some r → (m = n ∧ r = (R, ω, t', fx')) ∨ (m ≠ n ∧ g.s.runs[m]? = some r) :=
    fun m r e => set_get (A.runs ▸ e)
  have p0 : pc = none → passOf (q, a) = none := fun e => by
    obtain ⟨⟨o, rfl, c⟩, _⟩ := A.nopass e
    cases z : passOf (q, .out o) with
    | none => rfl
    | some m => obtain ⟨_, _, _, _, _, z⟩ := passOf_some.1 z; cases z; exact absurd ⟨_, _, _, rfl⟩ c
  have p1 : ∀ cs, pc = some cs → ∃ i y o f, x = .reply i y ∧ q = .reply n i y ∧ a = .out (.pass Vec.nil.sec cs f) ∧
      g'.s.v.out = upd2 g.s.v.out n i o ∧ ∀ cs', ¬ h.Passed n i cs' := fun cs e => by
    obtain ⟨i, y, rfl, _, _, c, _⟩ := A.trans.pass cs e
    obtain ⟨⟨o, f, c1, c2⟩, _⟩ := A.pass cs e
    refine ⟨i, y, o, f, rfl, ?_, c1, c2, fun cs' z => ?_⟩
    · rcases hq with ⟨_, _, e, z⟩ | ⟨_, _, z⟩ | ⟨_, _, _, _, z⟩ <;> cases z; exact e
    · have := ((B.pass n R ω t fx hr i cs').1 z).2.2.1; omega
  have PP : ∀ m i cs, VH.Passed ((q, a) :: h) m i cs ↔ h.Passed m i cs ∨ (m = n ∧ pc = some cs ∧ i = Par.actor x) := by
    intro m i cs
    cases e : pc with
    | none => rw [passed_of (p0 e)]; simp
    | some cs0 =>
      obtain ⟨i0, y, o, f, rfl, rfl, rfl, _⟩ := p1 cs0 e
      rw [passed_cons]
      constructor
      · rintro (⟨_, _, _, z1, z2⟩ | z)
        · cases z1; cases z2; exact .inr ⟨rfl, rfl, rfl⟩
        · exact .inl z
      · rintro (z | ⟨rfl, z, rfl⟩)
        · exact .inr z
        · cases z; exact .inl ⟨_, _, _, rfl, rfl⟩
  have PN : ∀ {m}, m ≠ n → ∀ i cs, VH.Passed ((q, a) :: h) m i cs ↔ h.Passed m i cs := fun c i cs => by
    rw [PP]; exact ⟨fun z => z.elim id fun z => absurd z.1 c, .inl⟩
  have OUT : ∀ m i cs, h.Passed m i cs → g'.s.v.out m i = g.s.v.out m i := fun m i cs c => by
    cases e : pc with
    | none => rw [(A.nopass e).2.1]
    | some cs0 =>
      obtain ⟨i0, _, _, _, _, _, _, c1, c2⟩ := p1 cs0 e
      rw [c1, upd2_ne _ _ fun z : m = n ∧ i = i0 => c2 cs (by rw [← z.1, ← z.2]; exact c)]
  have first : (pc.isSome ∧ R.kind ≠ .reshare ∧ fx = none) → ¬ ∃ i cs, h.Passed n i cs := fun c z => by
    have := ((B.fix n R ω t fx hr).2.1 c.2.1).2 z; rw [c.2.2] at this; cases this
  have po : pc.isSome → passOf (q, a) = some n := fun c => by
    obtain ⟨cs, e⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨_, _, _, _, _, rfl, rfl, _⟩ := p1 cs e; rfl
  have same : ∀ kd, kd ≠ .reshare → ¬ (pc.isSome ∧ R.kind = kd ∧ fx = none) → VH.firsts ((q, a) :: h) kd = h.firsts kd :=
    fun kd hkd c => firsts_cons_same B.legal fun m e1 e2 => by
      cases e : pc with
      | none => rw [p0 e] at e1; cases e1
      | some cs =>
        rw [po (by rw [e]; rfl)] at e1; cases e1
        rw [hR] at e2
        have e3 : R.kind = kd := Option.some.inj e2
        refine mem_firsts.2 ⟨((B.fix n R ω t fx hr).2.1 (e3 ▸ hkd)).1 ?_, by rw [hR]; exact e2⟩
        cases z : fx with
        | none => exact absurd ⟨by rw [e]; rfl, e3, z⟩ c
        | some _ => rfl
  have CT : g'.s.nk = (VH.firsts ((q, a) :: h) .keygen).length ∧ True ∧
      (∀ m, m ∈ g'.s.lin ↔ ∃ n0, (VH.firsts ((q, a) :: h) .keygen)[j]? = some n0 ∧ VH.Root ((q, a) :: h) m n0) ∧
      (∀ m i cs, h.Passed m i cs → (m ∈ g'.s.lin ↔ m ∈ g.s.lin) ∧ g'.d m = g.d m ∧ g'.xk m = g.xk m ∧ g'.lt m = g.lt m) ∧
      (g.s.lin ≠ [] → g'.w = g.w) := by
    rcases A.ghost with ⟨c, c1, c2, c3, c4, c5, c6⟩ | ⟨c, kg, c1, c2, c3, c4, c5⟩ | ⟨c, kb, c1, c2, c3, c4, c5⟩
    · have F := same .keygen (by decide) fun z => c ⟨z.1, by rw [z.2.1]; decide, z.2.2⟩
      exact ⟨by rw [F, c1, B.nk], trivial, c3 ▸ B.lin_same L h2 (by rw [F]),
        fun m i cs _ => ⟨by rw [c3], by rw [c5], by rw [c6.1], by rw [c6.2]⟩, fun _ => c4⟩
    · have F := firsts_cons_new (x := (q, a)) (k := .keygen) B.legal (po c.1) (by rw [hR, Option.map_some, kg])
        fun z => first c (mem_firsts.1 z).1
      refine ⟨by rw [F, c1, B.nk]; simp, trivial, ?_⟩
      rcases c5 with ⟨d1, d2⟩ | ⟨d1, d2, d3⟩
      · have jn : j = (h.firsts .keygen).length := d1 ▸ B.nk
        have l0 : ∀ m, m ∉ g.s.lin := fun m z => by
          obtain ⟨n0, z, _⟩ := (B.lin m).1 z
          have := (List.getElem?_eq_some_iff.1 z).1; omega
        have T : (VH.firsts ((q, a) :: h) .keygen)[j]? = some n := by rw [F, jn]; simp
        refine ⟨fun m => ?_, fun m i cs z => ⟨?_, by rw [c3], by rw [c4.1], by rw [c4.2]⟩,
          fun z => absurd (List.eq_nil_iff_forall_not_mem.2 l0) z⟩
        · rw [d2, T]
          constructor
          · intro z
            rcases List.mem_cons.1 z with rfl | z
            · exact ⟨_, rfl, target_root T⟩
            · exact absurd z (l0 m)
          · rintro ⟨n0, z1, z2⟩
            cases z1
            rcases root_stored z2 with rfl | ⟨i, p, k', d, s⟩
            · exact List.mem_cons_self
            · obtain ⟨cs, s⟩ := B.stored_passed ((stored_of h3).1 s)
              exact absurd ⟨_, _, s⟩ (first c)
        · rw [d2, List.mem_cons]
          exact ⟨fun y => y.elim (fun e => absurd ⟨i, cs, e ▸ z⟩ (first c)) id, .inr⟩
      · refine ⟨d2 ▸ B.lin_same L h2 ?_, fun m i cs _ => ⟨by rw [d2], by rw [c3], by rw [c4.1], by rw [c4.2]⟩, fun _ => d3⟩
        rw [F]
        have := B.nk
        by_cases z : j < (h.firsts .keygen).length
        · rw [List.getElem?_append_left z]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · have F := same .keygen (by decide) fun z => by rw [kb] at z; exact absurd z.2.1 (by decide)
      exact ⟨by rw [F, c1, B.nk], trivial, c3 ▸ B.lin_same L h2 (by rw [F]),
        fun m i cs z => ⟨by rw [c3], c5 m fun e => first c ⟨i, cs, e ▸ z⟩⟩, fun _ => c4⟩
  refine ⟨⟨L, B.legal⟩, by rw [P, A.runs, set_map_eq (r' := (R, ω, t', fx')) _ hr rfl, B.pars], by rw [P, A.kinds, B.kinds], P ▸ B.ok, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, CT.1, CT.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro m R' ω' u fu e
    rcases run m _ e with ⟨_, z⟩ | ⟨_, z⟩
    · cases z; exact A.trans.ok
    · exact B.eng m R' ω' u fu z
  · simp only [joined_of h2, A.key]
    intro m R' ω' u fu e
    rcases run m _ e with ⟨rfl, z⟩ | ⟨_, z⟩
    · cases z; rw [J]; exact B.join _ _ _ _ _ hr
    · exact B.join m R' ω' u fu z
  · simp only [joined_of h2, A.key, A.disk]; exact B.key
  · intro m R' ω' u fu e i cs
    rcases run m _ e with ⟨rfl, z⟩ | ⟨c, z⟩
    · cases z
      rw [PP, B.pass _ _ _ _ _ hr, J]
      cases e : pc with
      | none =>
        have k1 : (t.tr i).length = R.stop i → t'.tr i = t.tr i := fun z =>
          (A.trans.tr i).elim id fun ⟨_, _, y, _⟩ => by omega
        constructor
        · rintro (z | z)
          · rw [k1 z.2.2.1]; exact z
          · cases z.2.1
        · intro z; rw [A.trans.nopass e i z.2.1 z.2.2.1] at z; exact .inl z
      | some cs0 =>
        obtain ⟨i0, y, rfl, d2, d3, d4, d5, d6⟩ := A.trans.pass cs0 e
        rw [d3]
        by_cases c : i = i0
        · subst c
          rw [upd_self]
          constructor
          · rintro (z | z)
            · have := z.2.2.1; omega
            · cases z.2.1; exact ⟨d2, d5, by simpa using d4, d6⟩
          · intro z; exact .inr ⟨rfl, by rw [d6, z.2.2.2], rfl⟩
        · rw [upd_ne _ _ c]; exact ⟨fun z => z.elim id fun z => absurd z.2.2 c, .inl⟩
    · rw [PN c]; exact B.pass m R' ω' u fu z i cs
  · intro m i cs c
    rw [P]
    rcases (PP m i cs).1 c with c | ⟨rfl, _⟩
    · exact B.passRun m i cs c
    · exact (List.getElem?_eq_some_iff.1 hR).1
  · intro m R' ω' u fu e
    rcases run m _ e with ⟨rfl, z⟩ | ⟨c, z⟩
    · cases z
      have O := B.fix _ _ _ _ _ hr
      cases e : pc with
      | none => simp only [passed_of (p0 e), (A.nopass e).2.2]; exact O
      | some cs0 =>
        rcases (A.pass cs0 e).2 with ⟨d1, d2⟩ | ⟨d1, d2, z, d3, d4⟩
        · exact ⟨fun _ => d2 ▸ O.1 d1, fun z => absurd d1 z, fun y z => by rw [d2, O.1 d1] at z; cases z⟩
        · refine ⟨fun z => absurd z d1, fun _ => ⟨fun _ => ⟨_, cs0, (PP _ _ _).2 (.inr ⟨rfl, e, rfl⟩)⟩, fun _ => by rw [d3]; rfl⟩,
            fun y z' i cs c => ?_⟩
          rw [d3] at z'; cases z'
          rcases (PP _ _ _).1 c with c | ⟨_, c, _⟩
          · rcases d2 with d2 | d2
            · exact O.2.2 z (d2 ▸ d3) i cs c
            · exact absurd ⟨i, cs, c⟩ (first ⟨by rw [e]; rfl, d1, d2⟩)
          · rw [e] at c; cases c; exact d4
    · simp only [PN c]; exact B.fix m R' ω' u fu z
  · intro m i c
    have c0 : ¬ ∃ cs, h.Passed m i cs := fun ⟨cs, z⟩ => c ⟨cs, (PP _ _ _).2 (.inl z)⟩
    cases e : pc with
    | none => rw [(A.nopass e).2.1]; exact B.out0 m i c0
    | some cs0 =>
      obtain ⟨i0, _, _, _, rfl, _, _, c1, _⟩ := p1 cs0 e
      rw [c1, upd2_ne _ _ fun z : m = n ∧ i = i0 => c ⟨cs0, (PP _ _ _).2 (.inr ⟨z.1, e, z.2⟩)⟩]; exact B.out0 m i c0
  · simp only [stored_of h3, A.disks]
    intro p
    rw [B.disks p]
    constructor <;> rintro ⟨m, i, k', d, s, l⟩ <;> obtain ⟨cs, c⟩ := B.stored_passed s
    · exact ⟨m, i, k', d, s, (CT.2.2.2.1 m i cs c).1.2 l⟩
    · exact ⟨m, i, k', d, s, (CT.2.2.2.1 m i cs c).1.1 l⟩
  · simp only [stored_of h3, P, A.own, A.disk]
    intro m i p k' d s
    obtain ⟨cs, c⟩ := B.stored_passed s
    rw [OUT m i cs c]; exact B.store m i p k' d s
  · simp only [stored_of h3, A.disk]; exact B.disk0
  · intro m i w v c
    rw [formed_of h5] at c
    obtain ⟨cs, c'⟩ := B.formed_passed c
    have d := CT.2.2.2.1 m i cs c'
    rw [B.form m i w v c]
    refine (entry_congr w (OUT m i cs c') (by rw [A.key]) ?_ d.1 (fun l => CT.2.2.2.2 (List.ne_nil_of_mem l)) d.2.1 d.2.2.1 d.2.2.2).symm
    rw [A.runs]
    by_cases z : m = n
    · subst z
      refine set_map (r' := (R, ω, t', fx')) _ hr ?_ _
      cases e : pc with
      | none => simp only [(A.nopass e).2.2, J]
      | some cs0 =>
        rcases (A.pass cs0 e).2 with ⟨_, d2⟩ | ⟨d1, d2 | d2, _⟩
        · simp only [d2, J]
        · simp only [d2, J]
        · exact absurd ⟨i, cs, c'⟩ (first ⟨by rw [e]; rfl, d1, d2⟩)
    · rw [List.getElem?_set_ne (Ne.symm z)]

end E2E.PB
