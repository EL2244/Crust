import Model.PM.OneA
/-! The two layers behind the wrapper are one layer of records. -/
namespace E2E.PM.One
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PF2.Lw
open Lighter (CallS AnsS Call Vq Got Ph PS Pos Played ysLaw plant Flat Rec Laws inTurn takeAll)
open Lighter.Layer (hashAll stock)
attribute [local irreducible] unifNat draws prodF unif Lighter.Layer.select Lighter.Layer.points KL Lighter.Layer.play playM copyM
variable {sb : Lighter.Ball} {M : Mat} {sd : Nat → Nat} {D : Laws} {ka : Lighter.Ans} {y : Y}

noncomputable def ckPh (sb : Lighter.Ball) : Ph → Ph
  | .fixed v o b => .fixed v o (b.map (ck sb)) | .tested o b => .tested o (b.map (ck sb)) | .done => .done
def backPh : Ph → Lighter.Pool Got | .fixed _ _ b => b | .tested _ b => b | .done => []
def Fine (s : WM) (e : (Nat × Nat) × Got) : Prop := e.1.1 < s.nb ∧ s.ws e.1.1 e.1.2 = e.2.w ∧ e.2.ys.length = 32
structure Rel (sb : Lighter.Ball) (s : WM × S2) (t : SM × Unit) : Prop where
  tbl : t.1.1.low.tbl = s.1.tbl
  stage : s.2.1.low.stage = t.1.1.low.stage
  low : s.2.2.1.stage = max 1 t.1.1.low.stage
  nb : s.1.nb = t.1.1.blocks ∧ s.2.1.blocks = t.1.1.blocks ∧ s.2.2.1.nb = t.1.1.blocks
  pool : s.2.1.pool = t.1.1.pool.map (ck sb)
  phs : s.2.1.phases = t.1.1.phases.map (ckPh sb)
  fine : ∀ e ∈ t.1.1.pool, Fine s.1 e
  back : ∀ φ ∈ t.1.1.phases, ∀ e ∈ backPh φ, Fine s.1 e
theorem look_ck (j : Nat × Nat) : ∀ p : Lighter.Pool Got, (p.map (ck sb)).lookup j = (p.lookup j).map (cook sb) ∧ ∀ g, p.lookup j = some g → (j, g) ∈ p
  | [] => ⟨rfl, nofun⟩
  | (a, b) :: p => by
    have ih := look_ck j p
    rw [List.map_cons, show ck sb (a, b) = (a, cook sb b) from rfl, List.lookup_cons, List.lookup_cons]
    cases e : j == a
    · exact ⟨ih.1, fun g h => List.mem_cons_of_mem _ (ih.2 g h)⟩
    · exact ⟨rfl, fun g h => by cases h; rw [eq_of_beq e]; exact List.mem_cons_self⟩
theorem take_ck : ∀ (l : List Pos) (p : Lighter.Pool Got), takeAll (l.map fun x => (x.1, x.2.1)) (p.map (ck sb)) =
      (takeAll (l.map fun x => (x.1, x.2.1)) p).map (fun r => (r.1.map (cook sb), r.2.map (ck sb))) ∧
    ∀ gs p', takeAll (l.map fun x => (x.1, x.2.1)) p = some (gs, p') → gs.length = l.length ∧ (∀ e ∈ p', e ∈ p) ∧ ∀ x ∈ l.zip gs, ((x.1.1, x.1.2.1), x.2) ∈ p
  | [], p => ⟨rfl, fun _ _ h => by cases h; exact ⟨rfl, fun _ m => m, nofun⟩⟩
  | x :: l, p => by
    obtain ⟨i1, i2⟩ := take_ck l (p.filter (·.1 ≠ (x.1, x.2.1)))
    obtain ⟨k1, k2⟩ := look_ck (sb := sb) (x.1, x.2.1) p
    have f : (p.map (ck sb)).filter (·.1 ≠ (x.1, x.2.1)) = (p.filter (·.1 ≠ (x.1, x.2.1))).map (ck sb) := List.filter_map
    simp only [List.map_cons, takeAll, k1, f, i1]
    cases e : p.lookup (x.1, x.2.1) with
    | none => exact ⟨rfl, nofun⟩
    | some g =>
      cases e' : takeAll (l.map fun x => (x.1, x.2.1)) (p.filter (·.1 ≠ (x.1, x.2.1))) with
      | none => exact ⟨rfl, nofun⟩
      | some r =>
        refine ⟨rfl, fun gs p' h => ?_⟩
        cases h
        obtain ⟨a, b, c⟩ := i2 r.1 r.2 e'
        exact ⟨congrArg (· + 1) a, fun z m => (List.mem_filter.1 (b z m)).1, fun z m =>
          (List.mem_cons.1 m).elim (fun u => u ▸ k2 g e) fun m => (List.mem_filter.1 (c z m)).1⟩
theorem wd_eq (ws : Nat → Nat → Vq) : ∀ (l : List Pos) (gs : List Got) (ds : List Y), gs.length = l.length → (∀ x ∈ l.zip gs, ws x.1.1 x.1.2.1 = x.2.w) →
    ((l.zip ds).map fun p => ((fun i => ws p.1.1 p.1.2.1 i + p.1.2.2 i : Vq), p.2)) = wd (l.zip gs) ds
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _ => rfl
  | x :: l, g :: gs, d :: ds, h, e => by
    have a : ws x.1 x.2.1 = g.w := e (x, g) List.mem_cons_self
    rw [List.zip_cons_cons, List.map_cons, wd_eq ws l gs ds (Nat.succ.inj h) fun z m => e z (List.mem_cons_of_mem _ m), a]; rfl
theorem up_in (s : S2) {q : CallS} (e : KL.serveS sb M ka y s.1 q = .coin (KL.inner sb M s.1 q) .ret) (g : AnsS × S2 → Rat) :
    (up sb M sd D ka y s q).E g = (KL.inner sb M s.1 q).E fun r => g (r.1, r.2, s.2) := by
  simp only [up, wrap, e, run, E_map, E_bind, E_pure]
theorem set_back {s : WM} {l : List Ph} (h : ∀ φ ∈ l, ∀ e ∈ backPh φ, Fine s e) (p : Nat) {x : Ph} (a : ∀ e ∈ backPh x, Fine s e) :
    ∀ φ ∈ l.set p x, ∀ e ∈ backPh φ, Fine s e := fun φ m => (List.mem_or_eq_of_mem_set m).elim (h φ) fun e => e ▸ a

theorem step_le (hA : KL.Apart M) (hD : ∀ R f xa b, (D.smp R f xa fun _ => false).Supp b → ∀ a, a < 32 → (rawOf (b a)).ys.length = 32)
    (s : WM × S2) (t : SM × Unit) (q : CallS) (h : Rel sb s t) (f : AnsS × WM × S2 → Rat) (f' : AnsS × SM × Unit → Rat)
    (hf : ∀ a u u', Rel sb u u' → f (a, u) ≤ f' (a, u')) (f0 : ∀ r, 0 ≤ f' r) :
    (wrap (wrapM sb M) (up sb M sd D ka y) s q).E f ≤ (wrap (srv srcK sb M false ka D) (U.fresh ysLaw []) t q).E f' := by
  obtain ⟨w, σ, L, τ⟩ := s
  obtain ⟨⟨u, pl⟩, ⟨⟩⟩ := t
  obtain ⟨h1, h2, h3, ⟨h4, h5, h6⟩, h7, h8, h9, h10⟩ := id h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [wrap, wrap, E_map, E_map]
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [wrapM, srv, h1, run, E_bind, E_pure]
      cases e : look w.tbl x with
      | some v => rw [E_lazy_some e]; simp only [run, E_pure]; exact hf _ _ _ h
      | none =>
        rw [E_lazy_none e]
        simp only [srcK, E_run_map, run, E_bind, E_pure]
        exact E_mono _ fun v => hf _ _ _ ⟨rfl, h2, h3, ⟨h4, h5, h6⟩, h7, h8, h9, h10⟩
    | key =>
      simp only [wrapM, srv, run, E_bind, E_pure, up, wrap, Lighter.Layer.serveS, E_map, h2]
      split
      · next e => exact hf _ _ _ ⟨h1, rfl, by rw [e] at h3; exact h3, ⟨h4, h5, h6⟩, h7, h8, h9, h10⟩
      · exact hf _ _ _ h
    | convert V =>
      simp only [wrapM, srv, run, E_bind, E_pure, up, wrap, Lighter.Layer.serveS, E_map, h2]
      split
      · next e =>
        have e' : L.stage = 1 := by rw [e] at h3; exact h3
        simp only [run, E_bind, E_pure]
        refine Rat.le_trans (le_of_eq' (lo_oth _ rfl _)) ?_
        simp only [Lighter.Layer.stepR, e', if_true, E_map]
        exact E_mono _ fun m => hf _ _ _ ⟨h1, rfl, rfl, ⟨h4, h5, h6⟩, h7, h8, h9, h10⟩
      · simp only [run, E_pure]; exact hf _ _ _ h
    | sample row n xa void =>
      simp only [wrapM, srv, run, E_bind]
      rw [up, wrap, E_map]
      simp only [Lighter.Layer.serveS, run, E_bind]
      refine Rat.le_trans (le_of_eq' (lo_oth _ rfl _)) ?_
      simp only [Lighter.Layer.stepR]
      cases KL.rows[row]? with
      | none => simp only [run, E_pure]; exact hf _ _ _ h
      | some R =>
        dsimp only
        split
        case isFalse => simp only [run, E_pure]; exact hf _ _ _ h
        simp only [E_map, run, E_bind, Bool.false_eq_true, false_and, if_false, srcK, E_run_map, E_pure]
        refine E_mono_supp fun b hb => turn_le hA _ b (f0 _) _ _ _ List.nodup_range (fun a m => ?_) fun s' e1 e2 => ?_
        · have m := List.mem_range.1 m
          refine ⟨?_, hD _ _ _ _ hb a m⟩
          simp [Flat.get, Flat.add, h5, h6, m]
        · have l32 : ∀ g ∈ tab 32 fun a => rawOf (b a), g.ys.length = 32 := fun g m => by
            obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
            exact hD _ _ _ _ hb a (List.mem_range.1 m')
          rw [show ((List.range 32).map fun a => cook sb (rawOf (b a))) = (tab 32 fun a => rawOf (b a)).map (cook sb) from by
            unfold tab; rw [List.map_map]; rfl]
          generalize (tab 32 fun a => rawOf (b a)) = gs at l32
          have ew : (fun a : Nat => (((gs.map (cook sb))[a]?.map (·.w)).getD fun _ => 0 : Vq)) = fun a : Nat => (gs[a]?.map (·.w)).getD fun _ => 0 :=
            funext fun a => by rw [List.getElem?_map, Option.map_map]; rfl
          simp only [stock, run, E_pure, ew]
          have old : ∀ W e, Fine w e → Fine { w with nb := w.nb + 1, ws := E2E.upd w.ws w.nb W } e := fun W e a =>
            ⟨Nat.lt_succ_of_lt a.1, (congrFun (if_neg (Nat.ne_of_lt a.1)) _).trans a.2.1, a.2.2⟩
          refine hf _ _ _ ⟨h1, h2, e1.trans h3, ⟨congrArg (· + 1) h4, congrArg (· + 1) h5, e2.trans (congrArg (· + 1) h6)⟩, ?_, h8,
            fun e m => (List.mem_append.1 m).elim (fun m => ?_) fun m => old _ e (h9 e m), fun φ m e x => old _ e (h10 φ m e x)⟩
          · dsimp only
            rw [List.map_append, h7, h5, List.zipIdx_map, List.map_map, List.map_map]; rfl
          · obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
            have k := List.mem_zipIdx_iff_getElem?.1 m'
            refine ⟨h4 ▸ Nat.lt_succ_self _, (congrFun (if_pos h4.symm) _).trans ?_, l32 _ (List.mem_of_getElem? k)⟩
            dsimp only
            rw [k]; rfl
    | _ =>
      simp only [wrapM, srv, run, E_bind, E_pure]
      rw [up_in _ rfl]
      simp only [Lighter.Layer.inner, E_pure]
      exact hf _ _ _ h
  | phase μ l =>
    simp only [wrapM, srv, run, E_bind]
    rw [up_in _ rfl]
    obtain ⟨k1, k2⟩ := take_ck (sb := sb) l u.pool
    simp only [Lighter.Layer.inner, h7, k1]
    cases e : takeAll (l.map fun x => (x.1, x.2.1)) u.pool with
    | none => simp only [Option.map_none, run, E_pure]; exact hf _ _ _ h
    | some r =>
      obtain ⟨gs, p'⟩ := r
      obtain ⟨a, b, c⟩ := k2 gs p' e
      simp only [Option.map_some]
      split
      case isFalse => simp only [run, E_pure]; exact hf _ _ _ h
      simp only [E_map, E_run_map, wd_eq w.ws l gs _ a fun x m => (h9 _ (c x m)).2.1, h1,
        show l.zip (gs.map (cook sb)) = (l.zip gs).map (ck sb) from List.zip_map_right]
      refine play_le hA μ _ true true true 0 _ _ _ _ _ (fun x m => (h9 _ (c x m)).2.2) rfl (fun _ => rfl) (fun _ => f0 _) fun r r' pl' z => ?_
      obtain ⟨z1, z2, z3⟩ := z
      obtain ⟨z2, z4⟩ := z2 rfl
      dsimp only
      rw [z1]
      refine hf _ _ _ ⟨rfl, h2, h3, ⟨h4, h5, h6⟩, rfl, ?_, fun e m => h9 e (b e m), fun φ m => (List.mem_append.1 m).elim (h10 φ) fun m e x => ?_⟩
      · dsimp only
        rw [List.map_append, h8, z2]
        cases o : r'.ok
        · rfl
        · obtain ⟨x1, x2, x3⟩ := z4 o
          rw [x1, x2, x3]; rfl
      · rw [List.mem_singleton.1 m] at x
        split at x
        · obtain ⟨v, m, rfl⟩ := z3 e x
          exact h9 _ (c v m)
        · cases x
  | test p =>
    simp only [wrapM, srv, run, E_bind, E_pure]
    rw [up_in _ rfl]
    simp only [Lighter.Layer.inner, E_pure, h8, List.getElem?_map]
    cases e : u.phases[p]? with
    | none => exact hf _ _ _ h
    | some φ =>
      cases φ with
      | fixed v o b => exact hf _ _ _ ⟨h1, h2, h3, ⟨h4, h5, h6⟩, h7, (List.map_set (f := ckPh sb) (a := .tested o b)).symm, h9,
          set_back h10 p (h10 (.fixed v o b) (List.mem_of_getElem? e))⟩
      | _ => exact hf _ _ _ h
  | release p =>
    simp only [wrapM, srv, run, E_bind, E_pure]
    rw [up_in _ rfl]
    simp only [Lighter.Layer.inner, E_pure, h8, List.getElem?_map]
    cases e : u.phases[p]? with
    | none => exact hf _ _ _ h
    | some φ =>
      cases φ with
      | tested o b => exact hf _ _ _ ⟨h1, h2, h3, ⟨h4, h5, h6⟩, (congrArg (_ ++ ·) h7).trans List.map_append.symm, (List.map_set (f := ckPh sb) (a := .done)).symm,
          fun x m => (List.mem_append.1 m).elim (h10 _ (List.mem_of_getElem? e) x) (h9 x), set_back h10 p nofun⟩
      | _ => exact hf _ _ _ h
theorem records_len {t : Vq} {X R f xa b} (h : (KL.records sb M t X R f xa fun _ => false).Supp b) (a : Nat) (ha : a < 32) :
    (rawOf (b a)).ys.length = 32 := by
  unfold Lighter.Layer.records at h
  obtain ⟨ys, h1, h⟩ := supp_bind h
  obtain ⟨o, -, h⟩ := supp_bind h
  unfold draws at h1
  have l : (ys a).length = 32 := iid_length _ _ (prodF_supp h1 a (List.mem_range.2 ha))
  have p := prodF_supp h a (List.mem_range.2 ha)
  rw [if_neg Bool.false_ne_true] at p
  generalize o a = z at p
  obtain ⟨v, _ | ⟨j, Z⟩⟩ := z <;> (obtain ⟨_, _, e⟩ := supp_map p; rw [e]; exact l)
end One

open MM Skel Skel.Prog PF2 One in
theorem stOne : StOne := fun H E ρ sd m y t hA α T g g0 => by
  unfold simM valC apartM
  rw [E_run_map]
  refine Rat.le_trans (le_of_eq' (E_run_via _ _ T _ _ fun r => g r.1)) (Rat.le_trans ?_ (le_of_eq' (E_run_via _ _ T _ _ fun r => g r.1).symm))
  exact run_sim (Rel E.sib) (step_le (D := KL.simLaws E.sib (cutA (E.xa ρ)) H.ana.toSims (vq (t.getD · 0))) hA fun R f xa b h =>
    records_len (sb := E.sib) (M := cutA (E.xa ρ)) (t := vq (t.getD · 0)) (X := fun _ => H.ana.toSims.sim R f) (R := R) (f := f) (xa := xa) h) T _ _
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, fun _ m => absurd m List.not_mem_nil, fun _ m => absurd m List.not_mem_nil⟩ _ _
    (fun _ _ _ _ => Rat.le_refl) fun _ => g0 _

end E2E.PM
