import Model.AB.Truth
/-! The short steps. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {c : Cx} {h : VHA} {s : S1} {σ : SE} {z : c.Z} {τ : Tb}
theorem At.lin_cons (A : At c h s σ z τ) {q a} (hq : ∀ n i l k s, q ≠ .join n i l k s)
    (st : ∀ n i p k d, q = .store n i p k d → ∀ m j k' d', ¬ (flat h).Stored m j p k' d') (np : passOf (q, a) = none) (n : Nat) :
    n ∈ σ.lin ↔ ∃ n0, (VH.firsts ((q, a) :: flat h) .keygen)[c.j]? = some n0 ∧ VH.Root ((q, a) :: flat h) n n0 := by
  rw [A.r.lin, A.hs.firsts_same fun m e => by rw [np] at e; cases e]
  exact exists_congr fun n0 => and_congr_right fun e =>
    ⟨(Le.cons _ _).root, A.hs.root_cons hq st (A.hs.firsts_lt (List.mem_of_getElem? e))⟩
theorem At.plain (A : At c h s σ z τ) {q a s' σ'} (f : ¬ VQ.final q) (hx : ∀ x, q ≠ .hash x) (fm : ∀ n i w, q ≠ .form n i w)
    (nk : s'.nk = s.nk) (e : σ'.out = σ.out ∧ σ'.e = σ.e ∧ σ'.tied = σ.tied ∧ σ'.vq = σ.vq ∧ σ'.lin = σ.lin ∧ σ'.blk = σ.blk) :
    LinkF c.j ((q, a) :: flat h) s' σ' z τ :=
  A.f.frame (PB.Rf.Ext.refl _) (PB.Rr.formed_cons fm) (PB.Rr.live_cons A.f.live f) (PB.Rr.hash_cons hx) ⟨e.1, e.2.1, e.2.2.1, .inr e.2.2.2.1⟩
    ⟨rfl, rfl, rfl, rfl⟩ (nk ▸ A.f.kr) (e.2.2.2.2.1 ▸ ⟨fun _ x => x, fun _ => .inl⟩) (e.2.2.2.2.2 ▸ ⟨fun _ _ x => x, fun _ _ => .inl⟩)
/-- A run of the line that can store has a sharing. -/
theorem At.ix_some (A : At c h s σ z τ) {n i cs R} (hn : n ∈ σ.lin) (e : (flat h).pars[n]? = some R) (p : (flat h).Passed n i cs)
    (nb : R.kind ≠ .batch) : ∃ m r, σ.ix n = some m ∧ s.runs[n]? = some r := by
  obtain ⟨r, er, rfl⟩ := A.run e
  obtain ⟨a, b, -⟩ := A.r.has n hn r er
  have cs : r.1.cs.isSome := by
    obtain ⟨-, -, x | ⟨-, x⟩⟩ := (A.base.run n r er).pass i cs p
    · exact absurd x a
    · split at x
      · exact x.1
      · rw [x]; rfl
  have := b cs
  rw [if_neg nb] at this
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 this
  exact ⟨m, r, hm, er⟩

theorem step_hash (c : Cx) (x) : StepQ c (.hash x) := by
  intro h s σ z τ M f f' A _ _ C
  unfold coreQ simQ
  rw [exF_map, exF_liftS, PB.ex_map]
  refine PB.ex_mono _ _ fun r hr => C.le _ _ _ _ ?_
  have hx : look r.2 x = some r.1 := by
    obtain ⟨a, ha, hr⟩ := supp_bind hr
    rw [supp_pure hr]; exact (PL.lazy_supp ha).1
  refine ⟨A.r.frame (e := σ.e) (t := σ.tied) (y := z.1) A.hs (.inl ⟨x, rfl⟩) (.inr rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩,
    A.f.frame (PB.Rr.run_ext _ hr) (PB.Rr.formed_cons nofun) (PB.Rr.live_cons A.f.live id) (fun x' y e => ?_) ⟨rfl, rfl, rfl, .inr rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ A.f.kr ⟨fun _ x => x, fun _ => .inl⟩ ⟨fun _ _ x => x, fun _ _ => .inl⟩⟩
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr hx
  · exact .inl e

theorem step_new (c : Cx) (R) : StepQ c (.new R) := by
  intro h s σ z τ M f f' A _ _ C
  unfold coreQ simQ new1
  rw [exF_coin, PB.ex_ofD, E_map, E_map]
  refine E_mono _ fun r => ?_
  rw [exF_ret]
  have L := A.r
  have ln : σ.c.runs.length = s.runs.length := by simpa using congrArg List.length L.blind.1
  have up : ∀ (n : Nat) x, s.runs[n]? = some x → (s.runs ++ [r])[n]? = some x := fun n x e => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
  have dn : ∀ n ∈ σ.lin, (s.runs ++ [r])[n]? = s.runs[n]? := fun n hn => by
    obtain ⟨n0, -, x⟩ := (L.lin n).1 hn
    have := A.hs.root_lt x
    rw [← A.base.pars, List.length_map] at this
    exact List.getElem?_append_left this
  have sto : ∀ n i p k d, VH.Stored ((.new R, .out .quiet) :: flat h) n i p k d ↔ (flat h).Stored n i p k d := fun n i p k d =>
    PB.stored_cons.trans ⟨fun x => x.resolve_left nofun, .inr⟩
  refine C.le _ _ _ _ ⟨⟨⟨?_, L.blind.2.1, congrArg (· ++ [R.kind]) L.blind.2.2⟩, fun n hn => ⟨?_, (L.off n hn).2⟩, L.disk,
    A.lin_cons nofun nofun rfl, fun p o => (L.own p o).trans ?_, fun n hn m k d x => L.par n hn m k d (A.hs.parent_cons (q := .new R) nofun nofun x),
    fun n m e => ?_, fun n b e => ?_, fun n hn x e => L.has n hn x ((dn n hn).symm.trans e),
    fun n m x i p k d e1 e2 e3 => L.key n m x i p k d e1 ((dn n (L.ix n m e1).1).symm.trans e2) ((sto ..).1 e3), L.sd,
    ⟨L.len.1, L.len.2.1, ?_, L.len.2.2.2⟩, L.rd, Nat.le_trans L.bsum (A.hs.blocks_le _)⟩,
    A.plain id nofun nofun rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · show (σ.c.runs ++ [r]).map _ = (s.runs ++ [r]).map _
    rw [List.map_append, List.map_append, L.blind.1]
  · show (σ.c.runs ++ [r])[n]? = (s.runs ++ [r])[n]?
    rw [List.getElem?_append, List.getElem?_append, ln, (L.off n hn).1]
  · exact exists_congr fun m => exists_congr fun i => exists_congr fun k => and_congr_left fun _ => (sto ..).symm
  · obtain ⟨a, ⟨x, b, y⟩, d⟩ := L.ix n m e
    exact ⟨a, ⟨x, up n x b, y.kind, y.cs, y.fam, y.O, y.C, y.sh, y.key⟩, d⟩
  · obtain ⟨a, ⟨x, c0, B, V, e', y⟩, d⟩ := L.blk n b e
    exact ⟨a, ⟨x, c0, B, V, up n x e', y.kind, y.cs, y.bat, y.rd, y.dim, y.pub, y.out, y.fit⟩, d⟩
  · show _ ≤ (s.runs ++ [r]).countP _
    rw [List.countP_append]; exact Nat.le_trans L.len.2.2.1 (Nat.le_add_right ..)

theorem step_store (c : Cx) (n i p k d) : StepQ c (.store n i p k d) := by
  intro h s σ z τ M f f' A l _ C
  have l : Legal c.E (flat h) c.cap (.store n i p k d) := l
  obtain ⟨R, cs, eR, ps, nw, ls⟩ := l.2.2.2
  have L := A.r
  have st : ∀ n' i' p' k' d', VQ.store n i p k d = .store n' i' p' k' d' → ∀ m j k' d', ¬ (flat h).Stored m j p' k' d' :=
    fun _ _ _ _ _ e => by cases e; exact nw
  have ne : ∀ {β : Type} (g : Party → β) b p', p' ≠ p → E2E.upd g p b p' = g p' := fun g b _ e => PB.upd_ne g b e
  unfold coreQ simQ
  rw [exF_ret, PB.ex_ret]
  cases e : σ.ix n with
  | some m =>
    refine C.le _ _ _ _ ⟨⟨L.blind, L.off, fun p' x => ?_, A.lin_cons nofun st rfl, fun p' o => ?_,
      fun n' hn m k' d' x => L.par n' hn m k' d' (A.hs.parent_cons (q := .store n i p k d) nofun st x), fun n m e => ?_, fun n b e => ?_, L.has,
      fun n' m' x i' p' k' d' e1 e2 e3 => ?_, L.sd, L.len, L.rd, Nat.le_trans L.bsum (A.hs.blocks_le _)⟩,
      A.plain id nofun nofun rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have x : E2E.upd σ.own p _ p' = none := x
      have q : p' ≠ p := fun q => by rw [q, PB.Rf.upd_self] at x; cases x
      rw [ne _ _ _ q] at x
      exact (L.disk p' x).trans (ne _ _ _ q).symm
    · show E2E.upd σ.own p _ p' = some o ↔ ∃ m' i' k', VH.Stored (_ :: flat h) m' i' p' k' o.1.2 ∧ σ.ix m' = some o.1.1 ∧ _
      by_cases q : p' = p
      · subst q
        rw [PB.Rf.upd_self]
        refine ⟨fun x => by cases x; exact ⟨n, i, k, PB.stored_cons.2 (.inl rfl), e, rfl⟩, fun ⟨m', i', k', a, b, x⟩ => ?_⟩
        obtain ⟨⟨o1, o2⟩, o3⟩ := o
        cases (PB.stored_cons.1 a).resolve_right (nw _ _ _ _)
        cases e.symm.trans b
        cases x; rfl
      · rw [ne _ _ _ q, L.own]
        exact exists_congr fun m => exists_congr fun i => exists_congr fun k => and_congr_left fun _ =>
          (PB.stored_cons.trans ⟨fun x => x.resolve_left fun y => by cases y; exact q rfl, .inr⟩).symm
    · obtain ⟨a, ⟨x, b, y⟩, d⟩ := L.ix n m e
      exact ⟨a, ⟨x, b, y.kind, y.cs, y.fam, y.O, y.C, y.sh, y.key⟩, d⟩
    · obtain ⟨a, ⟨x, c0, B, V, e', y⟩, d⟩ := L.blk n b e
      exact ⟨a, ⟨x, c0, B, V, e', y.kind, y.cs, y.bat, y.rd, y.dim, y.pub, y.out, y.fit⟩, d⟩
    · rcases PB.stored_cons.1 e3 with y | y
      · cases y; exact A.store e2 e1 l
      · exact L.key n' m' x i' p' k' d' e1 e2 y
  | none =>
    have hn : n ∉ σ.lin := fun hn => by
      obtain ⟨m, _, x, -⟩ := A.ix_some hn eR ps fun b => by
        unfold LegalStore at ls
        rw [if_neg (by rw [b]; decide), b] at ls; cases ls.1
      cases e.symm.trans x
    refine C.le _ _ _ _ ⟨⟨L.blind, L.off, fun p' x => ?_, A.lin_cons nofun st rfl, fun p' o => (L.own p' o).trans ?_,
      fun n' hn m k' d' x => L.par n' hn m k' d' (A.hs.parent_cons (q := .store n i p k d) nofun st x), fun n m e => ?_, fun n b e => ?_, L.has,
      fun n' m' x i' p' k' d' e1 e2 e3 => ?_, L.sd, L.len, L.rd, Nat.le_trans L.bsum (A.hs.blocks_le _)⟩,
      A.plain id nofun nofun rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · show E2E.upd σ.c.v.disk p _ p' = E2E.upd s.v.disk p _ p'
      by_cases q : p' = p
      · rw [q, PB.Rf.upd_self, PB.Rf.upd_self, L.blind.2.2, (L.off n hn).2.1]
      · rw [ne _ _ _ q, ne _ _ _ q]; exact L.disk p' x
    · exact exists_congr fun m => exists_congr fun i => exists_congr fun k => and_congr_left fun y =>
        (PB.stored_cons.trans ⟨fun x => x.resolve_left fun w => (by cases w; cases e.symm.trans y.1), .inr⟩).symm
    · obtain ⟨a, ⟨x, b, y⟩, d⟩ := L.ix n m e
      exact ⟨a, ⟨x, b, y.kind, y.cs, y.fam, y.O, y.C, y.sh, y.key⟩, d⟩
    · obtain ⟨a, ⟨x, c0, B, V, e', y⟩, d⟩ := L.blk n b e
      exact ⟨a, ⟨x, c0, B, V, e', y.kind, y.cs, y.bat, y.rd, y.dim, y.pub, y.out, y.fit⟩, d⟩
    · rcases PB.stored_cons.1 e3 with y | y
      · cases y; cases e.symm.trans e1
      · exact L.key n' m' x i' p' k' d' e1 e2 y

/-- Each launch in funS is a request of its own on the line. -/
theorem At.count (A : At c h s σ z τ) {n M m} (e : ((flat h).firsts .keygen)[c.j]? = some n) (m0 : 0 < m) (le : m ≤ z.1.h.msgs.count M) :
    Count m ((flat h).Asked n M) := by
  have nd : z.1.h.phs.Nodup := List.pairwise_iff_getElem.2 fun u u' a b lt x =>
    Nat.ne_of_lt lt (A.f.one u u' _ _ (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b) (by rw [x]) (by rw [x]))
  have c1 : Count m fun φ => φ ∈ z.1.h.phs ∧ φ.M = M := ⟨m0, z.1.h.phs.filter (·.M == M), nd.filter _, by
    rw [A.f.msgs, List.count_reverse, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at le; exact le,
    fun φ x => ⟨(List.mem_filter.1 x).1, by simpa using (List.mem_filter.1 x).2⟩⟩
  refine c1.of (fun φ y => σ.blk y.1 = some φ.b ∧ y.2 = φ.I) (fun φ x => ?_) fun φ φ' y x x' r r' => ?_
  · obtain ⟨n', b, ⟨i, v, fm⟩, -⟩ := A.f.phs φ x.1
    obtain ⟨n0, e', rt⟩ := (A.r.lin n').1 (A.r.blk n' _ b).1
    cases e.symm.trans e'
    exact ⟨(n', φ.I), ⟨rt, i, v, x.2 ▸ fm⟩, b, rfl⟩
  · obtain ⟨u, a⟩ := List.getElem?_of_mem x.1
    obtain ⟨u', a'⟩ := List.getElem?_of_mem x'.1
    cases A.f.one u u' φ φ' a a' (Option.some.inj (r.1.symm.trans r'.1)) (r.2.symm.trans r'.2)
    exact Option.some.inj (a.symm.trans a')
theorem won_zero {j : Nat} (hw : ¬ WonA j h) : won j (h, s) = 0 := by unfold won; rw [decide_eq_false hw]; rfl
theorem stuck_end {q M a} (f : VQ.final q) : Stuck c.left ((.q q M, .a a) :: h, s) :=
  stuck_left c s fun g => g.1 (q, a) List.mem_cons_self f

theorem step_forge (c : Cx) (n k M σ) : StepP c c.Ends (.forge n k M σ) := by
  intro h s σ' z τ N f f' A l _ C
  obtain ⟨H, H0, H1, H2⟩ := C.halt
  unfold coreQ simQ
  rw [exF_ret, PB.ex_map]
  by_cases x : (VH.firsts (flat h) .keygen)[c.j]? = some n
  · obtain ⟨⟨i, p, d, hs⟩, hr, hM⟩ := l.2
    have hn : n ∈ σ'.lin := (A.r.lin n).2 ⟨n, x, hr⟩
    obtain ⟨R, cs, eR, ps, nb⟩ := A.hs.sto _ _ _ _ _ hs
    obtain ⟨m, r, ix, er⟩ := A.ix_some hn eR ps nb
    obtain ⟨e, ee, rfl, kp, -⟩ := A.r.key n m r i p k d ix er hs
    have kr := A.f.kr
    rw [if_neg (Nat.not_le.2 (A.late hn))] at kr
    obtain ⟨w, kr⟩ := kr
    rw [H2 _ _ _ (stuck_right c z rfl)]
    have ew : winF c.G c.E c.k ({ σ' with out := some (M, σ) }, z) τ = ex (c.G.ver c.E (c.k.key c.E e) M σ) τ fun b _ => ind b := by
      unfold winF finishN
      simp only [kp, if_true, kr, ee]
      rw [if_neg fun y => hM (A.count x y.1 y.2)]
    rw [ew]
    unfold ex
    rw [← E_mul_left]
    refine E_mono _ fun r => Rat.le_trans (H1 _ _ _ (stuck_end trivial)) ?_
    obtain ⟨b, τ'⟩ := r
    cases b
    · rw [won_zero (by intro w; exact w)]; simp
    · exact Rat.mul_le_mul_of_nonneg_left (ind_le_one _) (H0 _)
  · refine Rat.le_trans (b := 0) ?_ (C.nn _ _)
    refine Rat.le_trans (PB.ex_mono (f' := fun _ _ => 0) _ _ fun r _ => Rat.le_trans (H1 _ _ _ (stuck_end trivial)) ?_) (le_of_eq' (E_zero _))
    rw [won_zero (by cases r.1 <;> first | exact x | exact fun w => w)]; simp
theorem step_guess (c : Cx) (n p g) : StepP c c.Ends (.guess n p g) := by
  intro h s σ z τ N f f' _ _ _ C
  obtain ⟨H, -, H1, -⟩ := C.halt
  unfold coreQ simQ
  rw [exF_fail, PB.ex_ret]
  refine Rat.le_trans (H1 _ _ _ (stuck_end trivial)) ?_
  rw [won_zero (by intro w; exact w)]; simp

end E2E.AB
