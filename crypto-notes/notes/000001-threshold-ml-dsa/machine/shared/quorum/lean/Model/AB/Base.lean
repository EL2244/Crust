import Model.AB.BaseA
/-! The invariant of the left side. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass lawK passOf passed_cons joined_cons stored_cons formed_cons upd2_self upd2_ne supp_zero)
attribute [local irreducible] LR.go unifT form stored

variable {X : Explain} {G : End} {E : Env} {nC : Nat} {cap : Caps} {h : VHA} {s s' : S1} {q : VQ} {a : VA} {N : Nat × Nat}
theorem base_init (G E nC cap) : Base G E nC cap [] {} :=
  ⟨trivial, rfl, rfl, rfl, fun _ _ e => (nomatch e), fun _ _ _ ⟨_, _, _, e⟩ => (nomatch e), fun _ _ _ _ e => nomatch e⟩
theorem Base.par (B : Base G E nC cap h s) {n : Nat} {r} (e : s.runs[n]? = some r) : (flat h).pars[n]? = some r.1.R := by
  rw [← B.pars, List.getElem?_map, e]; rfl
theorem Base.sp (B : Base G E nC cap h s) (n i p k d) (e : (flat h).Stored n i p k d) : ∃ cs, (flat h).Passed n i cs :=
  let ⟨_, cs, _, a, _⟩ := B.legal.hs.sto n i p k d e; ⟨cs, a⟩
theorem Base.formed (B : Base G E nC cap h s) {n i w v} (e : (flat h).Formed n i w v) : ∃ r cs, s.runs[n]? = some r ∧
    r.1.R.kind ≠ .reshare ∧ (flat h).Passed n i cs := by
  obtain ⟨g', R', R, cs, _, a, b, _, c, d⟩ := B.legal.hs.formed n i w v e
  rw [← B.pars, List.getElem?_map] at a
  obtain ⟨r, a', rfl⟩ := Option.map_eq_some_iff.1 a
  have k : R'.kind = .keygen ∨ R'.kind = .batch := by
    cases w <;> first | exact .inl d | exact .inl d.1 | exact .inr d.1 | exact .inr d.1.1
  have : r.1.R.kind = R'.kind := by rw [b.1]; rfl
  exact ⟨r, cs, a', by rw [this]; rcases k with k | k <;> rw [k] <;> nofun, c⟩
/-- A run that the call q does not join, pass or store. -/
theorem Base.other (B : Base G E nC cap h s) {n : Nat} {r} (e : s.runs[n]? = some r) {v' : VSt} (j : ∀ i l k u, q ≠ .join n i l k u)
    (p : passOf (q, a) ≠ some n) (key : v'.key n = s.v.key n) (out : v'.out n = s.v.out n)
    (sto : ∀ i p k d, VH.Stored ((q, a) :: flat h) n i p k d → ((flat h).Stored n i p k d ∧ v'.disk p = s.v.disk p) ∨
      r.1.md = some false ∨ v'.disk p = stored r.1.R.kind (outV r i) d) : RunOk ((q, a) :: flat h) v' n r :=
  have H := B.run n r e
  H.frame H.pre (fun _ _ x => joined_cons.2 (.inr x)) (fun _ => .inl)
    (fun i u x => key ▸ H.key i u ((joined_cons.1 x).resolve_left fun ⟨_, _, c⟩ => j _ _ _ _ c))
    (fun _ _ => passed_cons.trans (or_iff_right fun ⟨_, _, _, b, c⟩ => p (by rw [b, c]; rfl))) out (B.sp n) sto
theorem Base.same (B : Base G E nC cap h s) (L : LegalA G E nC cap h (.q q N)) (nw : ∀ R, q ≠ .new R) (j : ∀ n i l k u, q ≠ .join n i l k u)
    (p : passOf (q, a) = none) (st : ∀ n i p k d, q ≠ .store n i p k d)
    (f : ∀ n i w v, q = .form n i w → a = .vec v → v = E2E.form E (s.v.out n i) (s.v.key n i).sec w) :
    Base G E nC cap ((.q q N, .a a) :: h) s :=
  ⟨⟨L, B.legal⟩, B.pars.trans (PB.pars_cons_of nw).symm, B.kinds.trans (congrArg _ (PB.pars_cons_of nw).symm),
   B.nk.trans (congrArg _ (B.legal.hs.firsts_same fun _ e => by rw [p] at e; cases e).symm),
   fun n _ e => B.other e (j n) (by rw [p]; nofun) rfl rfl fun _ _ _ _ x => .inl ⟨(stored_cons.1 x).resolve_left (st _ _ _ _ _), rfl⟩,
   fun n i u x => B.key n i u ((joined_cons.1 x).resolve_left fun ⟨_, _, c⟩ => j _ _ _ _ _ c),
   fun n i w v x => (formed_cons.1 x).elim (fun c => f n i w v c.1 c.2) (B.form n i w v)⟩
theorem Base.new {R y} (B : Base G E nC cap h s) (L : LegalA G E nC cap h (.q (.new R) N)) (e : (new1 s R).Supp y) :
    Base G E nC cap ((.q (.new R) N, .a y.1) :: h) y.2 := by
  obtain ⟨r, e0, rfl⟩ := supp_map e
  obtain ⟨v, -, rfl⟩ := supp_map e0
  have Hs := B.legal.hs
  have jn : ∀ {n i u}, VH.Joined ((.new R, .out .quiet) :: flat h) n i u → (flat h).Joined n i u := fun x =>
    (joined_cons.1 x).resolve_left fun ⟨_, _, c⟩ => nomatch c
  refine ⟨⟨L, B.legal⟩, by rw [flat, PB.pars_cons_new, ← B.pars, List.map_append]; rfl, by rw [flat, PB.pars_cons_new, List.map_append, ← B.kinds]; rfl,
    B.nk.trans (congrArg _ (Hs.firsts_same (x := (.new R, .out .quiet)) fun _ c => by cases c).symm), fun n r e => ?_, fun n i u x => B.key n i u (jn x),
    fun n i w v x => B.form n i w v ((formed_cons.1 x).resolve_left fun c => nomatch c.1)⟩
  by_cases c : n < s.runs.length
  · exact B.other (by rw [← e]; exact (List.getElem?_append_left c).symm) nofun nofun rfl rfl
      fun _ _ _ _ x => .inl ⟨(stored_cons.1 x).resolve_left nofun, rfl⟩
  · dsimp only at e
    rw [List.getElem?_append_right (by omega)] at e
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e)
    have l : (flat h).pars.length = s.runs.length := by rw [← B.pars, List.length_map]
    have np : ∀ {i cs}, ¬ (flat h).Passed n i cs := fun x => c (l ▸ Hs.plt _ _ _ x)
    refine ⟨nofun, fun i u x => ?_, fun x => x.elim nofun nofun, ⟨fun _ => rfl, fun _ => nofun⟩, fun _ _ _ => Nat.zero_lt_two, nofun,
      fun i cs x => (np ((passed_cons.1 x).resolve_left fun ⟨_, _, _, c, _⟩ => nomatch c)).elim, fun _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      fun i p k d x => let ⟨_, z⟩ := B.sp n i p k d ((stored_cons.1 x).resolve_left nofun); (np z).elim⟩
    obtain ⟨_, z, _⟩ := Hs.src n i u (jn x)
    exact absurd (l ▸ (List.getElem?_eq_some_iff.1 z).1) c
theorem Base.store {n i p k d} (B : Base G E nC cap h s) (L : LegalA G E nC cap h (.q (.store n i p k d) N)) :
    Base G E nC cap ((.q (.store n i p k d) N, .a (.bit true)) :: h) (s.store n i p d) := by
  obtain ⟨R, cs, e1, ps, fr, -⟩ := L.1.2.2.2
  have ne : ∀ {m j p' k' d'}, (flat h).Stored m j p' k' d' → (s.store n i p d).v.disk p' = s.v.disk p' := fun x =>
    PB.upd_ne _ _ fun c => fr _ _ _ _ (c ▸ x)
  refine ⟨⟨L, B.legal⟩, B.pars.trans (PB.pars_cons_of (q := .store n i p k d) nofun).symm, B.kinds.trans (congrArg _ (PB.pars_cons_of (q := .store n i p k d) nofun).symm),
    B.nk.trans (congrArg _ (B.legal.hs.firsts_same (x := (.store n i p k d, .bit true)) fun _ c => by cases c).symm),
    fun m r e => B.other e nofun nofun rfl rfl fun j p' k' d' x => ?_,
    fun m j u x => ?_, fun m j w v x => B.form m j w v ((formed_cons.1 x).resolve_left fun c => nomatch c.1)⟩
  · rcases stored_cons.1 x with c | c
    · cases c
      refine .inr (((B.run _ r e).pass _ _ ps).2.2.imp_right fun z => (PB.upd_self ..).trans ?_)
      rw [z.1, B.kinds, List.getD_eq_getElem?_getD, List.getElem?_map, B.par e]; rfl
    · exact .inl ⟨c, ne c⟩
  · have x := (joined_cons.1 x).resolve_left fun ⟨_, _, c⟩ => nomatch c
    refine (B.key m j u x).trans ?_
    obtain ⟨_, _, _, z⟩ := B.legal.hs.src m j u x
    split at z
    · rw [z]; rfl
    · obtain ⟨_, _, _, _, _, _, rfl, z, _⟩ := z
      exact (ne z).symm
theorem Base.corruption {pl ps b} (B : Base G E nC cap h s) (L : LegalA G E nC cap h (.corruption pl ps)) :
    Base G E nC cap ((.corruption pl ps, b) :: h) { s with runs := (moves X trueT pl s.runs).2 } := by
  obtain ⟨l, get⟩ := moves_get (X := X) trueT pl s.runs
  refine ⟨⟨L, B.legal⟩, List.ext_getElem? fun n => ?_, B.kinds.trans (List.ext_getElem? fun n => ?_),
    B.nk.trans (congrArg _ (remark_firsts _).symm), fun n r' e => ?_, fun n i u x => B.key n i u (remark_joined.1 x),
    fun n i w v x => B.form n i w v (remark_formed.1 x)⟩
  · rw [flat, remark_par, ← B.pars, List.getElem?_map, List.getElem?_map]
    cases e : (moves X trueT pl s.runs).2[n]? with
    | none => rw [List.getElem?_eq_none (l ▸ List.getElem?_eq_none_iff.1 e)]; rfl
    | some r' => obtain ⟨r, a, _, c, _⟩ := get n r' e; rw [a]; exact congrArg some c
  · rw [flat, List.getElem?_map, List.getElem?_map, remark_par]; cases (flat h).pars[n]? <;> rfl
  · obtain ⟨r, a, c1, c2, c3, c4, c5⟩ := get n r' e
    have H := B.run n r a
    exact H.frame ⟨⟨pl, n, c2⟩, c3, by rw [c1]; exact ⟨rfl, rfl⟩, .inl ⟨c4, by rw [c1], fun x y i =>
      Nat.lt_of_le_of_lt (moves_tr _ _ e a i) (H.short x y i)⟩⟩ (fun _ _ => remark_joined.2) (fun i x => .inl (c5 i x))
      (fun i u x => c1 ▸ H.key i u (remark_joined.1 x)) (fun _ _ => remark_passed) rfl (B.sp n) fun _ _ _ _ x => .inl ⟨remark_stored.1 x, rfl⟩

/-- The call q moves run n by x on the state s', which is s with the loaded share. -/
inductive Moved (s : S1) (n : Nat) : VQ → RunIn → S1 → Prop
  | join (i l k u) : Moved s n (.join n i l k u) (.join i ⟨l, k, s.src u⟩) (s.join n i u)
  | reply (i y) : Moved s n (.reply n i y) (.reply i y) s
  | fin (i) : Moved s n (.fin n i) (.fin i) s
  | peek (i l k) : Moved s n (.peek n i l k) (.peek i ⟨l, k, .nil⟩) s
theorem Base.act {k j n x y} (B : Base G E nC cap h s) (L : LegalA G E nC cap h (.q q N)) (M : Moved s n q x s')
    (e : (act1 k j s' n x).Supp y) : Base G E nC cap ((.q q N, .a y.1) :: h) y.2 := by
  have Hs := B.legal.hs
  have es : s'.runs = s.runs ∧ s'.nk = s.nk ∧ s'.v.kinds = s.v.kinds ∧ s'.v.out = s.v.out ∧ s'.v.disk = s.v.disk := by
    cases M <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have nw : ∀ R, q ≠ .new R := by cases M <;> nofun
  have st : ∀ {b m i p k d}, VH.Stored ((q, b) :: flat h) m i p k d → (flat h).Stored m i p k d := fun z =>
    (stored_cons.1 z).resolve_left (by cases M <;> nofun)
  have fm : ∀ {b m i w v}, VH.Formed ((q, b) :: flat h) m i w v → (flat h).Formed m i w v := fun z =>
    (formed_cons.1 z).resolve_left fun c => by cases M <;> cases c.1
  have ko : ∀ m i u, (flat h).Joined m i u → s'.v.key m i = s.v.key m i := fun m i u z => by
    cases M with
    | join => obtain ⟨_, _, _, _, c, _⟩ := L.1.2.2.2; exact upd2_ne _ _ fun d => c u (d.1 ▸ d.2 ▸ z)
    | _ => rfl
  have kn : ∀ {b} m i u, VH.Joined ((q, b) :: flat h) m i u → s'.v.key m i = s.src u := fun m i u z =>
    (joined_cons.1 z).elim (fun ⟨_, _, c⟩ => by cases M <;> cases c; exact upd2_self ..) fun c => (ko m i u c).trans (B.key m i u c)
  have jn : ∀ c i l k u, q = .join c i l k u → n = c := by intro c i l k u f; cases M <;> cases f; rfl
  have kc : ∀ c, c ≠ n → s'.v.key c = s.v.key c := by
    intro c d; cases M <;> first | rfl | exact PB.Tr.upd2_run _ _ _ _ d
  unfold act1 at e
  rw [es.1] at e
  split at e
  · exact (supp_zero e).elim
  rename_i r er
  obtain ⟨u, e0, rfl⟩ := supp_map e
  clear e
  have H := B.run n r er
  have lt := (List.getElem?_eq_some_iff.1 er).1
  obtain ⟨o, m, P, eR, ek, ej, eo, e⟩ := act_pre e0
  clear e0
  have fin : ∀ (b : VA) (v' : VSt) (r' : VS), r'.1.R = r.1.R → v' = { s'.v with out := v'.out } → (∀ c, c ≠ n → v'.out c = s.v.out c) →
      (∀ c, passOf (q, b) = some c → c = n) → (passOf (q, b) = some n ↔ IsPass o) → RunOk ((q, b) :: flat h) v' n r' →
      (∀ i cs, r.1.R.kind ≠ .reshare → (flat h).Passed n i cs → v'.out n i = s.v.out n i) →
      Base G E nC cap ((.q q N, .a b) :: h) ⟨v', s.runs.set n r', if First r.1 x then s'.nk + 1 else s'.nk⟩ := fun b v' r' a1 a2 a3 a4 a5 a6 a7 => by
    have k1 : v'.key = s'.v.key := by rw [a2]
    have k2 : v'.disk = s.v.disk := by rw [a2]; exact es.2.2.2.2
    refine ⟨⟨L, B.legal⟩, ?_, by rw [flat, PB.pars_cons_of nw, ← B.kinds, ← es.2.2.1, a2], ?_, fun c w z => ?_, fun c i w z => ?_, fun c i w v z => ?_⟩
    · rw [flat, PB.pars_cons_of nw, ← B.pars, List.map_set, a1]
      refine List.ext_getElem? fun c => ?_
      by_cases d : n = c
      · subst d; rw [List.getElem?_set_self (by simpa using lt), List.getElem?_map, er]; rfl
      · rw [List.getElem?_set_ne d]
    · have kg : r.1.R.kind = .keygen → o = (r.1.go (fun _ => .nil) x).1 ∧ (r.1.cs = none ↔ n ∉ (flat h).firsts .keygen) := fun c => by
        have nr : r.1.R.kind ≠ .reshare := by rw [c]; nofun
        refine ⟨eo nr (H.md.1 nr), fun d z => ?_, fun d => Option.not_isSome_iff_eq_none.1 fun z =>
          d (PB.mem_firsts.2 ⟨H.cs z, by rw [B.par er]; exact congrArg some c⟩)⟩
        obtain ⟨i, cs, z⟩ := (PB.mem_firsts.1 z).1
        have := ((H.pass i cs z).2.2.resolve_left (by rw [H.md.1 nr]; nofun)).2
        rw [if_neg nr, d] at this; cases this
      show (if _ then _ else _) = (VH.firsts ((q, b) :: flat h) .keygen).length
      rw [es.2.1, B.nk]
      split
      · rename_i c
        rw [Hs.firsts_new (a5.2 ((kg c.1).1 ▸ c.2.2)) (by rw [B.par er]; exact congrArg some c.1) ((kg c.1).2.1 c.2.1), List.length_append]; rfl
      · rename_i c
        rw [Hs.firsts_same fun w z d => byContradiction fun f => ?_]
        obtain rfl := a4 w z
        rw [B.par er] at d
        have d := Option.some.inj d
        exact c ⟨d, (kg d).2.2 f, (kg d).1 ▸ a5.1 z⟩
    · by_cases d : n = c
      · subst d
        dsimp only at z
        rw [List.getElem?_set_self lt] at z; cases z; exact a6
      · refine B.other ((List.getElem?_set_ne d).symm.trans z) (fun _ _ _ _ f => d (jn _ _ _ _ _ f))
          (fun f => d (a4 c f).symm) ?_ (a3 c (Ne.symm d)) fun _ _ _ _ f => .inl ⟨st f, congrFun k2 _⟩
        show v'.key c = _
        rw [k1, kc c (Ne.symm d)]
    · show v'.key c i = S1.src _ w
      rw [k1, kn c i w z]; unfold S1.src; rw [k2]
    · have z := fm z
      obtain ⟨r0, cs, b1, b2, b3⟩ := B.formed z
      obtain ⟨w0, b4⟩ := ((B.run c r0 b1).pass i cs b3).2.1
      show v = E2E.form E (v'.out c i) (v'.key c i).sec w
      rw [k1, ko c i w0 b4, B.form c i w v z]
      by_cases d : c = n
      · subst d; rw [er] at b1; cases b1; rw [a7 i cs b2 b3]
      · rw [a3 c d]
  rcases e with ⟨np, rfl⟩ | ⟨b, cs, f, i, z, rfl, rfl, e⟩
  · have ek' : PB.kept s'.v n (Par.actor x) o = (.out o, s'.v) := by cases o <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ np
    have pn : ∀ c, passOf (q, VA.out o) ≠ some c := fun c d => by
      obtain ⟨_, _, _, _, _, d⟩ := PB.passOf_some.1 d
      cases d; exact np ⟨_, _, _, rfl⟩
    dsimp only; rw [ek']
    refine fin _ _ _ eR rfl (fun c _ => congrFun es.2.2.2.1 c) (fun c d => absurd d (pn c)) ⟨fun d => absurd d (pn n), fun d => absurd d np⟩
      (H.frame P (fun _ _ d => joined_cons.2 (.inr d)) (fun i d => (ej i d).imp_right fun d => ?_) (fun i w d => ?_)
        (fun _ _ => passed_cons.trans (or_iff_right fun ⟨_, _, _, _, c⟩ => np ⟨_, _, _, VA.out.inj c⟩)) (congrFun es.2.2.2.1 n) (B.sp n)
        fun _ _ _ _ d => .inl ⟨st d, congrFun es.2.2.2.2 _⟩) fun i _ _ _ => by rw [es.2.2.2.1]
    · obtain ⟨J, d⟩ := d
      cases M <;> cases d; exact ⟨_, joined_cons.2 (.inl ⟨_, _, rfl⟩)⟩
    · rw [ek]
      cases M with
      | join i' l k' u' =>
        obtain ⟨_, _, _, _, c, _⟩ := L.1.2.2.2
        rw [load, if_neg fun z => let ⟨w, z⟩ := H.join _ z; c w z]
        by_cases f : i = i'
        · subst f; exact (PB.upd_self ..).trans (upd2_self ..).symm
        · exact (PB.upd_ne _ _ f).trans ((H.key i w ((joined_cons.1 d).resolve_left fun ⟨_, _, z⟩ => by cases z; exact f rfl)).trans
            (upd2_ne _ _ fun z => f z.2).symm)
      | _ => exact H.key i w ((joined_cons.1 d).resolve_left fun ⟨_, _, z⟩ => nomatch z)
  · cases M
    have H1 : RunOk (flat h) s.v n m := H.frame P (fun _ _ => id) (fun i d => (ej i d).imp_right fun ⟨_, d⟩ => nomatch d)
      (fun i w d => ek ▸ H.key i w d) (fun _ _ => Iff.rfl) rfl (B.sp n) fun _ _ _ _ d => .inl ⟨d, rfl⟩
    obtain ⟨o, f', e1, e2, e3, e4⟩ := H1.pass_step (B.sp n) e z
    dsimp only; rw [e1]
    refine fin _ _ _ (e2.trans eR) rfl (fun c d => PB.Tr.upd2_run _ _ _ _ d) (fun c d => (Option.some.inj d).symm)
      ⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => rfl⟩ e4 fun j c nr p => ?_
    by_cases d : j = i
    · subst d; exact (upd2_self ..).trans (e3 (eR ▸ nr) ⟨c, p⟩)
    · exact upd2_ne _ _ fun z => d z.2
theorem base_keeps (X G E nC cap k j) : Keeps (guarded G E nC cap (core1 X G E k j)) fun a => Base G E nC cap a.1 a.2 := by
  intro ⟨h, s⟩ q τ r B e0
  obtain ⟨L, y, e1, rfl⟩ := supp_guarded e0
  clear e0
  rcases q with ⟨q, N⟩ | ⟨pl, ps⟩
  · obtain ⟨z, e, rfl⟩ := PB.supp_pmap e1
    clear e1
    cases q with
    | hash | encResp | forge => obtain ⟨_, -, rfl⟩ := PB.supp_pmap e; exact Base.same B L nofun nofun rfl nofun nofun
    | guess => rw [PB.supp_ret e]; exact Base.same B L nofun nofun rfl nofun nofun
    | form => rw [PB.supp_ret e]; exact Base.same B L nofun nofun rfl nofun fun _ _ _ _ c d => by cases c; cases d; rfl
    | store => rw [PB.supp_ret e]; exact Base.store B L
    | new => exact Base.new B L (PB.supp_ofD e).1
    | join => exact Base.act B L (.join ..) (PB.supp_ofD e).1
    | reply => exact Base.act B L (.reply ..) (PB.supp_ofD e).1
    | fin => exact Base.act B L (.fin ..) (PB.supp_ofD e).1
    | peek => exact Base.act B L (.peek ..) (PB.supp_ofD e).1
  · rw [PB.supp_ret e1]; exact Base.corruption B L

end E2E.AB
