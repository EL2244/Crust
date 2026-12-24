import Model.AB.Act
/-! A place joins. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

theorem go_key (b : LR) (u i l kn k k') : b.go u (.join i ⟨l, kn, k⟩) = b.go u (.join i ⟨l, kn, k'⟩) := rfl
theorem load_keeps (s : VS) (x) : (load s x).2.O = s.2.O ∧ (load s x).2.W = s.2.W ∧ (load s x).2.lt = s.2.lt := by
  unfold load; split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
attribute [local irreducible] Par.step unifT FitS passV SE.fix LR.go mode load
theorem join_np (b : LR) (u i J) : ¬ IsPass (b.go u (.join i J)).1 := fun ⟨_, _, _, w⟩ => by obtain ⟨_, _, e, -⟩ := pass_len w; cases e
theorem act_join {k j} {s : S1} {n : Nat} {b y i J} (e : s.runs[n]? = some (b, y)) (md : b.md = none) (t : ¬ b.Turn (.join i J)) (F) :
    (act1 k j s n (.join i J)).E F = F (.out (b.go (fun _ => .nil) (.join i J)).1,
      ⟨s.v, s.runs.set n ((b.go (fun _ => .nil) (.join i J)).2, (load (b, y) (.join i J)).2), s.nk⟩) := by
  have l : load (b, y) (.join i J) = (b, (load (b, y) (.join i J)).2) := Prod.ext load_fst rfl
  unfold act1; rw [e]; dsimp only; rw [E_map, if_neg (fun w : First b _ => join_np _ _ _ _ w.2.2)]
  unfold actV; rw [if_neg fun w => t w.1]; dsimp only
  rw [l, ((mode_cases _ _).resolve_right fun w => t w.1).2, keys_none md]; dsimp only
  have np := join_np b (fun _ => .nil) i J
  generalize b.go _ _ = r at np ⊢
  obtain ⟨o, b'⟩ := r
  cases o <;> first | exact absurd ⟨_, _, _, rfl⟩ np | exact E_pure ..
theorem sim_join {E j} {σ : SE} {n : Nat} {b y i J} (e : σ.c.runs[n]? = some (b, y)) (md : b.md = none) (t : ¬ b.Turn (.join i J)) (hn : n ∈ σ.lin) :
    σ.act E j n (.join i J) = .ret (.out (b.go (fun _ => .nil) (.join i J)).1, σ.put n ((b.go (fun _ => .nil) (.join i J)).2, y)) := by
  unfold SE.act; rw [e]; dsimp only
  rw [if_neg fun w => w (.inl hn), if_neg t, keys_none md]
  have np := join_np b (fun _ => .nil) i J
  generalize b.go _ _ = r at np ⊢
  obtain ⟨o, b'⟩ := r
  cases o <;> first | exact absurd ⟨_, _, _, rfl⟩ np | rfl
theorem At.owned {c : Cx} {h s σ τ} {z : c.Z} (A : At c h s σ z τ) {m j p k d} (st : (flat h).Stored m j p k d) (hm : m ∈ σ.lin) :
    σ.own p ≠ none := by
  obtain ⟨R, cs, e, ps, nb⟩ := A.hs.sto _ _ _ _ _ st
  obtain ⟨r, er, rfl⟩ := A.run e
  have hs := A.r.has m hm r er
  have c : r.1.cs.isSome := by
    have := (((A.base.run m r er).pass j cs ps).2.2.resolve_left hs.1).2
    split at this
    · exact this.1
    · rw [this]; rfl
  have := hs.2.1 c
  rw [if_neg nb] at this
  obtain ⟨m', w⟩ := Option.isSome_iff_exists.1 this
  rw [(A.r.own p ((m', d), _)).2 ⟨m, j, k, st, w, rfl⟩]; nofun
theorem only_join (s : S1) (n i src) : Only n s.v (s.join n i src).v := ⟨rfl, rfl, fun _ e => ⟨rfl, PB.Tr.upd2_run _ _ _ _ e⟩⟩
theorem step_join (c : Cx) (n i l kn src) : StepQ c (.join n i l kn src) := fun h s σ z τ M f f' A lg _ C => by
  obtain ⟨R, eR, pl, ci, nj, sr⟩ : ∃ R : Par, _ := lg.2.2.2
  obtain ⟨⟨b, y⟩, e, rfl⟩ := A.run eR
  obtain ⟨y', e'⟩ := A.twin e
  have ro := A.base.run n _ e
  have hi : i ∈ b.R.hon b.R.places := PB.mem_hon.2 ⟨pl, ci⟩
  have nw : ¬ (b.cs.isSome ∨ b.md.isSome) := fun w => let ⟨u, v⟩ := ro.all w i hi; nj u v
  have cs : b.cs = none := by simpa using fun w => nw (.inl w)
  have md : b.md = none := by simpa using fun w => nw (.inr w)
  have np : ∀ j u, ¬ (flat h).Passed n j u := fun j u p => by
    rcases (ro.pass j u p).2.2 with w | ⟨-, w⟩
    · rw [show b.md = _ from w] at md; cases md
    · split at w
      · exact nw (.inl w.1)
      · rw [show b.cs = _ from w] at cs; cases cs
  have nf : ∀ j w v, ¬ (flat h).Formed n j w v := fun j w v p => let ⟨_, _, _, u, _, _, _, _, x, _⟩ := A.hs.formed _ _ _ _ p; np j u x
  have ns : ∀ j p k d, ¬ (flat h).Stored n j p k d := fun j p k d x => let ⟨_, u, _, x, _⟩ := A.hs.sto _ _ _ _ _ x; np j u x
  have one : ∀ p m j k d, src = some p → (flat h).Stored m j p k d → b.R.kind ≠ .keygen ∧
      ∀ m' k' d', (flat h).Parent n m' k' d' → m' = m ∧ d' = d := fun p m j k d es st => by
    split at sr
    · rw [es] at sr; cases sr
    · rename_i w
      obtain ⟨p1, m1, j1, k1, d1, _, e1, s1, -, -, -, u⟩ := sr
      rw [es] at e1; cases e1
      obtain ⟨rfl, -, -, rfl⟩ := A.hs.sto1 _ _ _ _ _ _ _ _ _ st s1
      exact ⟨fun k => w (.inl k), fun m' k' d' x => ⟨(u m' k' d' x).1, (u m' k' d' x).2.2⟩⟩
  unfold coreQ simQ; dsimp only; rw [PB.ex_ofD]
  by_cases t : b.Turn (.join i ⟨l, kn, s.src src⟩)
  · unfold act1; rw [show (s.join n i src).runs[n]? = _ from e]; dsimp only; unfold actV
    rw [if_pos (show b.Turn _ ∧ ¬ b.All from ⟨t, fun w => let ⟨u, v⟩ := ro.join i (w i hi); nj u v⟩), E_map, E_zero_dist]
    exact exF_nonneg _ z τ fun _ _ _ => C.nn _ _
  have t' : ¬ b.Turn (.join i ⟨l, kn, σ.c.src src⟩) := by unfold LR.Turn at t ⊢; rwa [go_key b _ i l kn _ (s.src src)]
  rw [act_join (s := s.join n i src) e md t]; dsimp only
  have hq : Acts (.join n i l kn src) := ⟨id, nofun, nofun, nofun⟩
  have nk : σ.c.nk = s.nk := A.r.blind.2.1
  generalize ea : VA.out (b.go (fun _ => .nil) (.join i ⟨l, kn, s.src src⟩)).1 = a
  have fs : VH.firsts ((.join n i l kn src, a) :: flat h) .keygen = VH.firsts (flat h) .keygen := A.hs.firsts_same nofun
  have pr : ∀ m m' k' d, VH.Parent ((.join n i l kn src, a) :: flat h) m m' k' d →
      (flat h).Parent m m' k' d ∨ m = n ∧ ∃ p j, src = some p ∧ (flat h).Stored m' j p k' d := fun m m' k' d ⟨i0, p, j, c1, c2⟩ => by
    have c3 := (PB.stored_cons.1 c2).resolve_left nofun
    rcases PB.joined_cons.1 c1 with ⟨_, _, w⟩ | w
    · cases w; exact .inr ⟨rfl, p, j, rfl, c3⟩
    · exact .inl ⟨i0, p, j, w, c3⟩
  have on : ∀ P : Prop, let r : VS := ((b.go (fun _ => .nil) (.join i ⟨l, kn, s.src src⟩)).2, (load (b, y) (.join i ⟨l, kn, s.src src⟩)).2)
      r.1.R = b.R ∧ r.1.cs = b.cs ∧ r.2.O = y.O ∧ r.2.W = y.W ∧ r.2.lt = y.lt ∧ r.1.md ≠ some false ∧ (r.1.md = some true → P) := fun P => by
    have := load_keeps (b, y) (.join i ⟨l, kn, s.src src⟩)
    dsimp only; rw [go_eq]; dsimp only; rw [md]
    exact ⟨rfl, rfl, this.1, this.2.1, this.2.2, nofun, nofun⟩
  have mono : ∀ P : Prop, b.cs.isSome → P := fun _ w => (nw (.inl w)).elim
  cases eo : src.bind σ.own with
  | some o =>
    obtain ⟨p, es, ep⟩ := Option.bind_eq_some_iff.1 eo
    obtain ⟨m0, i0, k0, st, ix, -⟩ := (A.r.own p o).1 ep
    have l0 := (A.r.ix _ _ ix).1
    dsimp only
    rw [sim_join (by exact e') md t' List.mem_cons_self, exF_ret, go_key b _ i l kn (σ.c.src src) (s.src src), ea, show (s.join n i src).nk = σ.c.nk from nk.symm]
    refine C.le _ _ _ _ (link_step (r'' := (_, y')) (l := n :: σ.lin) (p := E2E.upd σ.par n o.1) A hq e (only_join ..) (Only.refl ..) rfl (by rw [nk])
      (mono _) (fun m => ?_) (fun _ => List.mem_cons_of_mem _) (fun m w => (List.mem_cons.1 w).symm.imp id fun w => ⟨w, List.ne_nil_of_mem l0, nf⟩)
      (fun _ w => PB.upd_ne _ _ w) (.inr cs) (fun m hm m' k' d x => ?_) (fun w => absurd List.mem_cons_self w) fun _ => on _)
    · rw [fs, List.mem_cons, A.r.lin]
      refine ⟨fun w => ?_, fun ⟨n0, u, w⟩ => (PB.root_cons_join ns w).symm.imp (·.1) fun w => ⟨n0, u, w⟩⟩
      rcases w with rfl | ⟨n0, u, w⟩
      · obtain ⟨n0, u, w⟩ := (A.r.lin m0).1 l0
        exact ⟨n0, u, .step ⟨i, p, i0, PB.joined_cons.2 (.inl ⟨l, kn, by rw [es]⟩), PB.stored_cons.2 (.inr st)⟩ ((Le.cons _ _).root w)⟩
      · exact ⟨n0, u, (Le.cons _ _).root w⟩
    · by_cases w : m = n
      · subst w; rw [PB.upd_self]
        rcases pr _ _ _ _ x with x | ⟨-, p', j, e1, x⟩
        · obtain ⟨rfl, rfl⟩ := (one p _ _ _ _ es st).2 _ _ _ x; exact ⟨ix, rfl⟩
        · rw [es] at e1; cases e1
          obtain ⟨rfl, -, -, rfl⟩ := A.hs.sto1 _ _ _ _ _ _ _ _ _ x st; exact ⟨ix, rfl⟩
      · rw [PB.upd_ne _ _ w]
        exact A.r.par m ((List.mem_cons.1 hm).resolve_left w) _ _ _ ((pr _ _ _ _ x).resolve_right fun u => w u.1)
  | none =>
    have no : ∀ p m j k d, src = some p → (flat h).Stored m j p k d → m ∉ σ.lin := fun p m j k d es st hm => by
      rw [es] at eo; exact A.owned st hm eo
    have lin : ∀ m, m ∈ σ.lin ↔ ∃ n0, (VH.firsts ((.join n i l kn src, a) :: flat h) .keygen)[c.j]? = some n0 ∧
        VH.Root ((.join n i l kn src, a) :: flat h) m n0 := fun m => by
      rw [fs, A.r.lin]
      exact exists_congr fun n0 => and_congr_right fun u => ⟨(Le.cons _ _).root, fun w => (PB.root_cons_join ns w).resolve_right
        fun ⟨_, p, m', j, k, d, es, st, x⟩ => no p m' j k d es st ((A.r.lin m').2 ⟨n0, u, x⟩)⟩
    have par : ∀ m ∈ σ.lin, ∀ m' k' d, VH.Parent ((.join n i l kn src, a) :: flat h) m m' k' d → σ.ix m' = some (σ.par m).1 ∧ (σ.par m).2 = d :=
      fun m hm m' k' d x => A.r.par m hm _ _ _ ((pr _ _ _ _ x).resolve_right fun ⟨w, p, j, es, st⟩ => by
        subst w
        obtain ⟨n0, u, w⟩ := (A.r.lin m).1 hm
        obtain ⟨m1, k1, d1, x1, x2⟩ := A.hs.root_has w eR (one p _ _ _ _ es st).1
        obtain ⟨rfl, -⟩ := (one p _ _ _ _ es st).2 _ _ _ x1
        exact no p _ j k' d es st ((A.r.lin _).2 ⟨n0, u, x2⟩))
    have es : σ.c.src src = s.src src := by
      cases src with
      | none => rfl
      | some p => exact A.r.disk p eo
    dsimp only
    rw [es, show (s.join n i src).nk = σ.c.nk from nk.symm]
    by_cases hn : n ∈ σ.lin
    · rw [sim_join (by exact e') md t (by exact hn), exF_ret, ea]
      exact C.le _ _ _ _ (link_step (r'' := (_, y')) A hq e (only_join ..) (only_join σ.c n i src) rfl (by rw [nk]) (mono _) lin (fun _ w => w)
        (fun _ w => .inl w) (fun _ _ => rfl) (.inr cs) par (fun w => absurd hn w) fun _ => on _)
    · have o := A.r.off n hn
      unfold SE.act; rw [show (σ.c.join n i src).runs[n]? = _ from o.1.trans e]; dsimp only
      rw [if_pos (fun w => w.elim hn fun w => join_np _ _ _ _ w.1.2.2), exF_coin, act_join (s := σ.c.join n i src) (o.1.trans e) md t, exF_ret, ea]
      exact C.le _ _ _ _ (link_step A hq e (only_join ..) (only_join σ.c n i src) rfl (by rw [nk]) (mono _) lin (fun _ w => w)
        (fun _ w => .inl w) (fun _ _ => rfl) (.inr cs) par (fun _ => ⟨rfl, o.2.1, by simp only [S1.join, upd2, PB.upd_self, es, o.2.2]⟩)
        fun w => absurd w hn)

end E2E.AB
