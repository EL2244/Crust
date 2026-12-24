import Model.PM.Stmt
/-! Two layers on tables of their own: a block is fetched, and a phase is played and copied. -/
namespace E2E.PM.One
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PF2.Lw
open Lighter (CallS AnsS Call Vq Got Ph PS Pos Played ysLaw plant Flat Rec Laws inTurn hashC)
open Lighter.Layer (hashAll)
open Lighter.Layer.Low (Has has_plant)
attribute [local irreducible] unifNat draws prodF unif Lighter.Layer.select Lighter.Layer.points KL
variable (sb : Lighter.Ball) (M : Mat) (sd : Nat → Nat) (D : Laws) (ka : Lighter.Ans) (y : Y)

noncomputable def lo : Step S1 Call Lighter.Ans := wrap (KL.serve sb M sd (fun _ => 0) D) (lazy (univ Y))
noncomputable def up : Step S2 CallS AnsS := wrap (KL.serveS sb M ka y) (lo sb M sd D)
/-- A record without a pair shows neither scalars nor output. -/
noncomputable def cook (g : Got) : Got :=
  { g with v := cond (KL.select sb g.ys).isSome g.v (0, 0), o := cond (KL.select sb g.ys).isSome g.o none }
variable {sb M sd D ka y}
theorem pts_ok (hA : KL.Apart M) (μ : Y) (w : Vq) : (KL.points M μ w).Nodup ∧ (KL.points M μ w).length = 32 :=
  Lighter.Layer.Sp.points_ok LF.KL_fit LF.KL_full LF.KL_ok hA μ w
theorem none_of {l : List Bytes} {τ : Table Bytes Y} (h : ¬ (l.any fun x => (look τ x).isSome) = true) : ∀ x ∈ l, look τ x = none := fun x m => by
  cases e : look τ x with
  | none => rfl
  | some v => exact absurd (List.any_eq_true.2 ⟨x, m, by rw [e]; rfl⟩) h
theorem has_ext {τ τ' : Table Bytes Y} (e : ∀ x v, look τ x = some v → look τ' x = some v) : ∀ {l ys}, Has τ l ys → Has τ' l ys
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => ⟨e _ _ h.1, has_ext e h.2⟩
theorem lo_oth (s : S1) {q : Call} (h : q.isHash = 0) (g : Lighter.Ans × S1 → Rat) :
    (lo sb M sd D s q).E g = (KL.stepR sb M sd (fun _ => 0) D s.1 q).E fun r => g (r.1, r.2, s.2) := by
  cases q <;> first | exact absurd h Nat.one_ne_zero | simp only [lo, wrap, Lighter.Layer.serve, run, E_map, E_bind, E_pure]
theorem lo_known (s : S1) : ∀ (l : List Bytes) (ys : List Y) (G : List Y × S1 → Rat), Has s.1.tbl l ys →
    ((Lighter.askAll l).run (lo sb M sd D) s).E G = G (ys, s)
  | [], [], G, _ => by simp only [Lighter.askAll, run, E_pure]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | x :: l, v :: ys, G, h => by
    rw [Lighter.askAll, E_run_bind]
    simp only [hashC, run, E_bind, lo, wrap, Lighter.Layer.serve, h.1, E_map, E_pure]
    exact (E_run_map ..).trans (lo_known s l ys (fun r => G (v :: r.1, r.2)) h.2)
theorem up_known (s : S2) : ∀ (l : List Bytes) (ys : List Y) (G : List Y × S2 → Rat), Has s.1.low.tbl l ys →
    ((upH (hashAll l)).run (up sb M sd D ka y) s).E G = G (ys, s)
  | [], [], G, _ => by simp only [hashAll, upH, run, E_pure]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | x :: l, v :: ys, G, h => by
    have m : ∀ T : Prog Bytes Y (List Y), upH (T.map (v :: ·)) = (upH T).map (v :: ·) := fun T => by
      induction T with
      | ret a => rfl
      | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
      | ask z k ih =>
        simp only [Prog.map, Prog.bind, upH] at ih ⊢
        refine congrArg (Prog.ask _) (funext fun a => ?_)
        split
        · exact ih _
        · exact congrArg (Prog.coin _) (funext fun b => b.elim)
    simp only [hashAll, upH, run, E_bind, up, wrap, Lighter.Layer.serveS, h.1, E_map, E_pure, m]
    exact (E_run_map ..).trans (up_known s l ys (fun r => G (v :: r.1, r.2)) h.2)

def Post (i a : Nat) (L L' : Flat Rec) : Prop := L'.stage = L.stage ∧ L'.nb = L.nb ∧ ∀ b, b ≠ a → L'.get .done i b = L.get .done i b
theorem Post.put {i a : Nat} {L L' : Flat Rec} (h : Post i a L L') (p : Rec) : Post i a L (L'.put i a p) :=
  ⟨h.1, h.2.1, fun b e => Eq.trans (by
    unfold Flat.get Flat.put; dsimp only; rw [setAt_ne _ _ fun z => e (Prod.mk.inj z).2]) (h.2.2 b e)⟩
theorem get_put {L : Flat Rec} {i a : Nat} (h : i < L.nb ∧ a < 32) (p : Rec) : (L.put i a p).get .done i a = p := by
  unfold Flat.get Flat.put; dsimp only; rw [if_pos h, setAt_self]
theorem fetch_le (hA : KL.Apart M) (s : S1) (i a : Nat) (hl : ∀ ys w v o, s.1.get .done i a = .fresh ys w v o → ys.length = 32)
    {G : Got × S1 → Rat} {c : Rat} (c0 : 0 ≤ c) (h : ∀ s' : S1, Post i a s.1 s'.1 → G (cook sb (rawOf (s.1.get .done i a)), s') ≤ c) :
    ((KL.fetch sb M y i a).run (lo sb M sd D) s).E G ≤ c := by
  simp only [Lighter.Layer.fetch, run, E_bind]
  refine Rat.le_trans (le_of_eq' (lo_oth _ rfl _)) ?_
  cases hg : s.1.get .done i a with
  | fresh ys w v o =>
    have hi : i < s.1.nb ∧ a < 32 := Classical.byContradiction fun z => by unfold Flat.get at hg; rw [if_neg z] at hg; cases hg
    have l32 := hl _ _ _ _ hg
    rw [hg] at h
    obtain ⟨hn, hp⟩ := pts_ok hA (Lighter.muAt y (32 * i + a)) fun i => w i + 0
    simp only [Lighter.Layer.stepR, hg, Lighter.Layer.selOf]
    generalize hq : (KL.points M (Lighter.muAt y (32 * i + a)) fun i => w i + 0) = pts at hn hp
    split
    · rw [E_zero_dist]; exact c0
    rename_i z
    simp only [E_pure, hq]
    rw [hp, List.take_of_length_le (by omega), E_run_bind, lo_known _ pts ys _ (has_plant pts ys s.1.tbl (by omega) hn (none_of z))]
    have P0 : Post i a s.1 { s.1 with tbl := plant pts ys s.1.tbl, «used» := Lighter.muAt y (32 * i + a) :: s.1.2 } := ⟨rfl, rfl, fun _ _ => rfl⟩
    simp only [rawOf, cook] at h
    cases hs : KL.select sb ys with
    | none => rw [hs] at h; simp only [run, E_pure]; exact h _ (P0.put _)
    | some u =>
      rw [hs] at h
      have P1 := P0.put (.opened (some u) v o)
      have g1 := get_put (L := { s.1 with tbl := plant pts ys s.1.tbl, «used» := Lighter.muAt y (32 * i + a) :: s.1.2 }) hi (.opened (some u) v o)
      simp only [run, E_bind, reduceCtorEq, if_false]
      generalize Flat.put _ i a (Rec.opened (some u) v o) = L1 at P1 g1
      refine Rat.le_trans (le_of_eq' (lo_oth _ rfl _)) ?_
      simp only [Lighter.Layer.stepR, g1, E_pure, if_true]
      by_cases gd : KL.Good u
      · simp only [if_pos gd, run, E_bind]
        refine Rat.le_trans (le_of_eq' (lo_oth _ rfl _)) ?_
        simp only [Lighter.Layer.stepR, get_put (L := L1) (P1.2.1 ▸ hi), E_pure, if_true, run]
        exact h (_, _) ((P1.put _).put _)
      · simp only [if_neg gd, E_run_fail]; exact c0
  | _ => simp only [Lighter.Layer.stepR, hg, E_pure, E_run_fail]; exact c0
theorem turn_le (hA : KL.Apart M) (i : Nat) (b : Nat → Rec) {c : Rat} (c0 : 0 ≤ c) : ∀ (l : List Nat) (s : S1) (G : List Got × S1 → Rat), l.Nodup →
    (∀ a ∈ l, s.1.get .done i a = b a ∧ (rawOf (b a)).ys.length = 32) →
    (∀ s' : S1, s'.1.stage = s.1.stage → s'.1.nb = s.1.nb → G (l.map fun a => cook sb (rawOf (b a)), s') ≤ c) →
    ((inTurn (KL.fetch sb M y i) l).run (lo sb M sd D) s).E G ≤ c
  | [], s, G, _, _, h => by simp only [inTurn, run, E_pure]; exact h _ rfl rfl
  | a :: l, s, G, hn, hl, h => by
    have hn' := List.nodup_cons.1 hn
    obtain ⟨a1, a2⟩ := hl a List.mem_cons_self
    rw [inTurn, E_run_bind]
    refine fetch_le hA s i a (fun ys w v o e => by rw [← a1, e] at a2; exact a2) c0 fun s' P => ?_
    rw [E_run_map, a1]
    refine turn_le hA i b c0 l s' _ hn'.2 (fun x m => ?_) fun t e1 e2 => h t (e1.trans P.1) (e2.trans P.2.1)
    have := hl x (List.mem_cons_of_mem _ m)
    exact ⟨(P.2.2 x fun e => hn'.1 (e ▸ m)).trans this.1, this.2⟩

noncomputable def ck (sb : Lighter.Ball) {β : Type} (e : β × Got) : β × Got := (e.1, cook sb e.2)
def wd (l : List (Pos × Got)) (ds : List Y) : List (Vq × Y) := (l.zip ds).map fun p => (fun i => p.1.2.w i + p.1.1.2.2 i, p.2)
def Alike (sb : Lighter.Ball) (cp : Bool) (l : List (Pos × Got)) (r r' : Played) : Prop := r.ds = r'.ds ∧
  (cp = true → r.ok = r'.ok ∧ (r'.ok = true → r.v = r'.v ∧ r.o = r'.o ∧ r.back = r'.back.map (ck sb))) ∧
  ∀ e ∈ r'.back, ∃ p ∈ l, e = ((p.1.1, p.1.2.1), p.2)
noncomputable def vLaw : Dist (Nat × Nat) := unifP.bind fun v => unifP.map (v, ·)
theorem vLaw_mass : vLaw.mass = 1 :=
  have p : unifP.mass = 1 := PF.unifNat_mass (by decide)
  PF.mass_bind p fun _ => (PF.mass_map ..).trans p
theorem E_fresh (G : List Y × Nat × Nat → Rat) : Lighter.fresh.E G = ysLaw.E fun ys => vLaw.E fun v => G (ys, v) := by
  simp only [Lighter.fresh, vLaw, E_bind, E_map]; rfl
theorem back_cons {x : Pos × Got} {l : List (Pos × Got)} {b : Lighter.Pool Got} (h : ∀ e ∈ b, ∃ p ∈ l, e = ((p.1.1, p.1.2.1), p.2)) (live : Bool) :
    ∀ e ∈ (if live then b else ((x.1.1, x.1.2.1), x.2) :: b), ∃ p ∈ x :: l, e = ((p.1.1, p.1.2.1), p.2) := fun e m => by
  have a : e ∈ b → ∃ p ∈ x :: l, e = ((p.1.1, p.1.2.1), p.2) := fun m => let ⟨p, u, v⟩ := h e m; ⟨p, List.mem_cons_of_mem _ u, v⟩
  split at m
  · exact a m
  · exact (List.mem_cons.1 m).elim (fun z => ⟨x, List.mem_cons_self, z⟩) a
theorem k_live (j ys l) : srcK.live j ys l = .ret ys := rfl
theorem k_other (l) : srcK.other l = .coin ysLaw .ret := rfl
attribute [local irreducible] ysLaw Lighter.fresh vLaw srcK in
theorem play_le (hA : KL.Apart M) (μ : Y) : ∀ (l : List (Pos × Got)) (cp live live' : Bool) (j : Nat) (σ τ : Table Bytes Y) (st : Played → S2)
    (F : Played → Table Bytes Y × S2 → Rat) (G : (Played × List Plant) × Unit → Rat), (∀ p ∈ l, p.2.ys.length = 32) → live' = (cp && live) →
    (∀ r, (st r).1.low.tbl = r.tbl) → (∀ r, 0 ≤ G r) → (∀ r r' pl, Alike sb cp l r r' → F r (r'.tbl, st r) ≤ G ((r', pl), ())) →
    (KL.play sb M μ live j (l.map (ck sb)) σ).E (fun r => ((copyM sb M μ cp (wd l r.ds) τ).run (up sb M sd D ka y) (st r)).E (F r)) ≤
      ((playM srcK sb M μ live' j l τ).run (U.fresh ysLaw []) ()).E G
  | [], cp, _, _, _, σ, τ, st, F, G, _, _, _, _, h => by
    simp only [List.map_nil, Lighter.Layer.play, playM, wd, List.zip_nil_left, copyM, run, E_pure]
    exact h _ ⟨[], τ, true, [], none, []⟩ [] ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, nofun⟩
  | (p, g) :: l, cp, live, live', j, σ, τ, st, F, G, hl, e, hm, g0, h => by
    have l32 : g.ys.length = 32 := hl _ List.mem_cons_self
    have hl' : ∀ p ∈ l, p.2.ys.length = 32 := fun x m => hl x (List.mem_cons_of_mem _ m)
    rw [List.map_cons, show ck sb (p, g) = (p, cook sb g) from rfl, Lighter.Layer.play, playM, run, E_bind, E_bind]
    refine E_mono _ fun d => ?_
    obtain ⟨hn, hp⟩ : (KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d).Nodup ∧ (KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d).length = 32 := pts_ok hA μ _
    have ew : (cook sb g).w = g.w := rfl
    have ec : ∀ ds, copyM sb M μ cp (wd ((p, g) :: l) (d :: ds)) τ = if (KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d).any fun z => (look τ z).isSome then Prog.fail
        else (if cp then upH (hashAll (KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d)) else .coin ysLaw .ret).bind fun ys =>
          copyM sb M μ (cp && (KL.select sb ys).isSome) (wd l ds) (plant (KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d) ys τ) := fun _ => rfl
    dsimp only
    rw [ew]
    generalize KL.pointsAt M μ (fun i => g.w i + p.2.2 i) d = pts at hn hp ec
    split
    · rw [E_zero_dist]; exact E_nonneg _ g0
    rename_i z
    simp only [E_bind, E_map, ec]
    by_cases z' : (pts.any fun x => (look τ x).isSome) = true
    · simp only [if_pos z', E_run_fail, E_zero]; exact Rat.le_refl
    simp only [if_neg z', show (unifP.bind fun v => unifP.map (v, ·)) = vLaw from by unfold vLaw; rfl, k_live, k_other]
    have rd : ∀ ys lv (k : Played → S2) (X : Played → List Y × S2 → Rat), ys.length = 32 → (∀ r, (k r).1.low.tbl = r.tbl) →
        (KL.play sb M μ lv (j + 1) (l.map (ck sb)) (plant pts ys σ)).E (fun r => ((upH (hashAll pts)).run (up sb M sd D ka y) (k r)).E (X r)) =
        (KL.play sb M μ lv (j + 1) (l.map (ck sb)) (plant pts ys σ)).E fun r => X r (ys, k r) := fun ys lv k X a b =>
      E_congr_supp fun r hr => up_known _ _ _ _ (by
        rw [b]
        refine has_ext (fun x v u => ?_) (has_plant pts ys σ (by omega) hn (none_of z))
        rcases Lighter.Layer.Low.play_look μ x _ _ _ _ hr with w | w
        · exact w.trans u
        · rw [u] at w; cases w.1)
    subst e
    cases cp
    · refine E_le_const _ (E_nonneg _ g0) fun u _ => ?_
      simp only [Bool.false_and, Bool.false_eq_true, if_false, Prog.bind, run, E_bind, E_run_map]
      rw [E_comm]
      refine E_mono _ fun ys => Rat.le_trans (le_of_eq' (PF.E_one vLaw_mass _).symm) (E_mono _ fun v => ?_)
      exact play_le hA μ l false _ false _ _ _ _ _ _ hl' rfl (fun _ => hm _) (fun _ => g0 _) fun r r' pl a =>
        h _ ⟨_, r'.tbl, _, _, _, _⟩ _ ⟨congrArg (d :: ·) a.1, nofun, back_cons (x := (p, g)) a.2.2 false⟩
    cases live
    · rw [if_neg Bool.false_ne_true, E_fresh]
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true, Prog.bind, run, E_bind, E_run_map]
      refine E_mono_supp fun ys hy => E_mono _ fun v => ?_
      simp only [E_run_bind]
      refine Rat.le_trans (le_of_eq' (rd ys _ _ _ (by unfold ysLaw at hy; exact iid_length _ _ hy) fun _ => hm _)) ?_
      dsimp only
      refine play_le hA μ l _ false false _ _ _ _ _ _ hl' (by simp) (fun _ => hm _) (fun _ => g0 _) fun r r' pl a =>
        h _ ⟨_, r'.tbl, _, _, _, _⟩ _ ⟨congrArg (d :: ·) a.1, fun _ => ?_, back_cons (x := (p, g)) a.2.2 false⟩
      have a' := a.2.1
      dsimp only
      generalize (KL.select sb ys).isSome = c at a'
      cases c
      · exact ⟨rfl, nofun⟩
      · obtain ⟨a1, a2⟩ := a' rfl
        exact ⟨a1, fun o => let ⟨x1, x2, x3⟩ := a2 o; ⟨congrArg (v :: ·) x1, x2, congrArg (_ :: ·) x3⟩⟩
    · simp only [Bool.true_and, if_true, ite_self, E_run_bind, run, E_bind, E_pure, E_run_map]
      refine Rat.le_trans (le_of_eq' (rd g.ys _ _ _ l32 fun _ => hm _)) ?_
      dsimp only
      refine play_le hA μ l (KL.select sb g.ys).isSome _ _ _ _ _ _ _ _ hl' ?_ (fun _ => hm _) (fun _ => g0 _) fun r r' pl a =>
        h _ ⟨_, r'.tbl, _, _, _, _⟩ _ ⟨congrArg (d :: ·) a.1, fun _ => ?_, back_cons (x := (p, g)) a.2.2 true⟩
      · unfold cook; dsimp only; cases (KL.select sb g.ys).isSome <;> simp
      · have a' := a.2.1
        unfold cook; dsimp only
        generalize (KL.select sb g.ys).isSome = c at a'
        cases c
        · exact ⟨rfl, nofun⟩
        · obtain ⟨a1, a2⟩ := a' rfl
          exact ⟨a1, fun o => let ⟨x1, x2, x3⟩ := a2 o; ⟨congrArg (g.v :: ·) x1, by rw [x2]; rfl, x3⟩⟩

end E2E.PM.One
