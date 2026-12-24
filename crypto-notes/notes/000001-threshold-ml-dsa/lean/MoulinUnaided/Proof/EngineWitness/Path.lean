import MoulinUnaided.Proof.EngineWitness.PathCells
import MoulinUnaided.Proof.EngineWitness.PathEnter
open _root_.Common Moulin.Engine MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Proof
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open MoulinUnaided.Box.Wit (block0)
open Shared.Games
open Moulin.Engine (Task World Form Scene uncell lawD Face Upper Rules around)
open MoulinUnaided.Engine.Witness (Crew Used plainTape Start Tosses relaysAt)
open MoulinUnaided.Engine.Witness.Calm (keptOf shares)
variable {G : MoulinUnaided.Box.Setup} {z : Engine.Spot → Fp} {σ : Sign → Bool} {t : Engine.Task (eng G)}

def Ones (z : Engine.Spot → Fp) : Prop := ∀ i, z ((placing .keygen).spot (.source i)) = 1
theorem live' (ht : t.Ok) (X : Crew (eng G)) (D : Scene (eng G)) (hD : Start D) (e1 : D.t = t) {r}
    (e2 : D.L = (placing (kindOf t)).layout (kindOf t) r t.to) (hv : X.val D = D.L.exact z)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Ones z) :
    (X.ran D).1 ≠ none ∧ ∀ s, s.Uses (kindOf t) → ((placing (kindOf t)).view (kindOf t) r (X.shown D) (X.g0 D)).sq s = 1 := by
  have poly ρ := Calm.one_poly X hD (ρ := ρ)
  subst e1
  have hP := placed _ ht
  set P := placing (kindOf D.t)
  have hg : D.t.to.isSome = true → X.g0 D = X.g := fun h => if_pos h
  let V₀ := P.view (kindOf D.t) r (X.shown D) (X.g0 D)
  let φ := (cellsOf z (kindOf D.t)).φ (kindOf D.t) ()
  have he (f) : onL (X.val D) (P.form (kindOf D.t) f) = φ f := by
    rw [hv, e2]; exact form_ev P hP _ f
  have hq (s) (hs : s.Uses (kindOf D.t)) : V₀.sq s = 1 := by
    have := he (prod (.sign s))
    rw [φ_sign _ hs, φ_name _ (x := .sign s) hs, prod, Placing.form, lift_atom] at this
    show X.shown D _ _ = 1
    rw [Crew.shown, if_pos (by rw [e2]; exact ⟨s, hs, rfl⟩), ← sign_mul_sign (σ s), ← hz s hs]
    simp only [if_pos (show (Pr.sign s).Uses _ from ⟨hs, hs⟩), onL_one] at this
    exact this
  refine ⟨?_, hq⟩
  obtain ⟨sh, es, -⟩ := far_re (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀
  have all (x) (hx : (V₀.re sh).Shows x) : sh x = φ ((V₀.re sh).told x) := by
    have := upto_far (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀ fun x hx h => absurd (flight_le hx).1 (not_le.2 h)
    rw [es] at this
    exact this x hx (by
      have : x.round (kindOf D.t) ≤ (kindOf D.t).last := (flight_le hx).2
      show x.round (kindOf D.t) < _; omega)
  rw [Calm.ran_eq, program, e2, run_eq,
    if_pos (show V₀.Squares from fun s hs => by rw [hq s hs]; exact ⟨IsSquare.one, one_ne_zero⟩)]
  refine steps_live (φ := φ) _ _ 4 V₀ _ le_rfl he (fun _ ρ hρ => ?_) (fun _ _ => ?_) fun _ _ => ?_ <;> rw [es]
  · have ky : (kindOf D.t).Deals := by
      unfold kindOf
      cases e : D.t.kind <;> simp [Task.to, e, Kind.Deals] at hρ ⊢
    have h0 := hg (by rw [Option.mem_def.1 hρ]; rfl)
    have := poly ρ hρ
    rw [e2, ← h0, ← funext (told_Y (V := V₀.re sh) (g := X.g0 D) ht r _ _ rfl rfl)] at this
    rw [← h0, funext fun l => (all (.Y l) ky).trans (he _).symm]
    exact this
  · have gd (c) (hc' : c.Uses (kindOf D.t)) : sh (.good c) = 1 := (all (.good c) hc').trans
      (Signs.good (Z := cellsOf z (kindOf D.t)) (V := V₀.re sh) ⟨fun m hm => all _ hm, hq, hz⟩ hc' (hc.1 c))
    refine ⟨fun c hc => .inr (gd c hc), fun hk => ?_⟩
    rw [View.goods, List.filter_eq_self.2 fun c _ => decide_eq_true (gd (.key c) hk)]
    simp
  · refine cubes_of (Z := cellsOf z (kindOf D.t)) (V := V₀.re sh) (ω := ()) (fun m hm => all _ hm) all fun hk i => ?_
    have hk : kindOf D.t = .keygen := hk
    show z ((placing (kindOf D.t)).spot _) ≠ 0
    rw [hk, hc.2 i]
    exact one_ne_zero
structure Gave (z) (σ : Sign → Bool) (t : Engine.Task (eng G)) (r : Row) (e : Entered G) (V : View) : Prop where
  task : e.t = t ∧ V.k = kindOf t ∧ V.r = r ∧ unlisted e.told = V.sh
  signs : Signs (cellsOf z V.k) V () σ
  true : () ∈ Aux (cellsOf z V.k) V ∩ Tr (cellsOf z V.k) V (Open V) ∧ (V.k ≠ .reshare → V.Goods ∧ V.Cubes)
  sources : Ones z
  sum : ∀ x, ∑ j ∈ t.old, unlisted (e.shares j) x = (cellsOf z V.k).φ V.k () (V.held x)
  wide : ∀ j ∈ t.old, e.wide j = 0
  given : ∀ j ∈ t.new, (∀ p, upPlaces (e.given j).1 p = z ((placing V.k).spot (V.k.base p))) ∧ (e.given j).2 = 0
section
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
attribute [local irreducible] Engine.cell uncell Form.on
variable {h : MoulinUnaided.Box.Party G} {D : Scene (eng G)}
theorem lone_gave {r} (ht : t.Ok) (hD : Start D) (hs : D.s = strOf z G) (e1 : D.t = t) (hh : h ∈ t.old)
    (e2 : D.L = (placing (kindOf t)).layout (kindOf t) r t.to)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Ones z)
    {out e} (ho : ((loneCrew h).ran D).1 = some out) (he : MoulinUnaided.Engine.Witness.Holds D (keptOf (loneCrew h) D out) out e) : ∃ V, Gave z σ t r e V := by
  have hv := lone_val hs (e1 ▸ hh)
  have hq := (live' ht _ D hD e1 e2 hv hz hc).2
  have hP := placed t ht
  have gv j hj := lone_given (h := h) (D := D) (j := j) hj
  have F := (lone_fair (h := h) hD).even
  have wd (j) : ((loneCrew h).τ j).x.loose.2.2 = 0 := rfl
  generalize loneCrew h = X at *
  have ran := Calm.truly_ran (X.val D) X.g (fun i => if i ∈ D.t.new then Engine.said X.g (X.given D i) else 0)
    (program D.L (X.shown D) (X.g0 D)) ⟨X.g0 D, 0, []⟩
  rw [← Calm.ran_eq, ho, program, e2] at ran
  obtain ⟨V, v1, v2, v3, -, -, v6, rfl, -, -, v9⟩ := ran_view _ hP _ _ _ _ ran
  have all := (v9 z 0).1 fun y hy => (Calm.truly_true (X.val D) _ _ _ _ y hy).trans
    ((congrArg (fun v => y.1.on v + y.1.2) (e2 ▸ hv)).trans (layout_exact _ _ _ _ _))
  subst e1
  rw [← v1] at all hq hz hP e2 v3 v6 he
  have S : Signs (cellsOf z V.k) V () σ := ⟨fun m hm => all _ hm, fun s hs => v3 ▸ hq s hs, hz⟩
  have sh (j) (hj : j ∈ D.t.old) (x) : unlisted (e.shares j) x = D.share j (Calm.shares X D j) ((placing V.k).form V.k (V.held x)) := by
    rw [(he.2.2.1 j hj).1, outs_held, listed_map, unlisted_listed, comp_apply, comp_apply,
      show (keptOf X D _ j).σ = Calm.shares X D j from congrArg (·.σ) (Calm.kept_old _ hj)]
  refine ⟨V, ⟨he.1, v1, v2, by rw [he.2.1, outs_told, unlisted_listed]⟩, S, ⟨⟨S.aux, ?_⟩, v6⟩, hc.2, fun x => ?_,
    fun j hj => by rw [(he.2.2.1 j hj).2, Calm.kept_old _ hj]; exact wd j, fun j hj => ?_⟩
  · rintro (s | y) hy
    exacts [S.holds hy, all y hy.1]
  · rw [sum_congr rfl fun j hj => sh j hj x, Calm.sum_share D ⟨h, hh⟩, F.on_shares, hv, e2]
    · exact form_ev _ hP _ _
    · rw [Calm.Fine, e2]
      exact ⟨form_inside hP _, fun p c ⟨s, hs, e'⟩ => e' ▸ held_clear hP V x hs⟩
  · rw [he.2.2.2 j hj, Calm.kept_given]
    refine ⟨fun p => ((gv j hj).1 _).trans ?_, (gv j hj).2⟩
    have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [Names.spotAt_no]
    rw [hv, Calm.exact_inl, e2]
    exact congrArg (fun p => z ((placing V.k).spot (V.k.base p))) e
end
def cells' (x : Engine.Spot) : Fp := if x = (placing .keygen).spot (.source (.inl 0, 0)) then 1 else cells x
theorem ones_cells : Ones cells' := fun i => by
  unfold cells'
  split_ifs with c
  · rfl
  · rw [cells_source i, if_neg fun e => c (by rw [e])]
theorem sign_cells {k} (hk : k ∈ [Kind.keygen, .batch 1]) (s : Sign) (hs : s.Uses k) : cells' ((placing k).spot (.sign s)) = sign (pattern s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  refine (if_neg fun c => ?_).trans (cells_sign (by rcases hk with rfl | rfl <;> simp) s hs)
  rcases hk with rfl | rfl
  · exact nomatch (Placing.placingOk .keygen trivial).apart (x₁ := .sign s) (x₂ := .source _) hs rfl c
  · exact (high_signs hs).not_gt (c ▸ low_source _)
variable {e : Entered G} {V : View} {ρ : ℕ}
def MadeZero (e : Entered G) (ρ : ℕ) : Prop := let sh := unlisted e.told; let r := (G.cls ρ).row
  ∃ (f : MoulinUnaided.Layout.Out → Fp) (x : Moving) (tk β qm β' : _), (∀ y, ∑ j ∈ G.on ρ, unlisted (e.shares j) y = f y) ∧
    moveFrom sh f = (moveFrom sh (0 : MoulinUnaided.Layout.Out → Fp)).plus (modP 0).1 x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
    teeFrom sh f = (teeFrom sh (0 : MoulinUnaided.Layout.Out → Fp)).plus r 0 qm β β' ∧
    ∀ j ∈ G.on ρ, e.wide j = 0 ∧ (e.given j).2 = 0 ∧ (fun p => upPlaces (e.given j).1 (.inl p) + sh (.Δ p)) = MoulinUnaided.Box.whole r 0 tk
theorem made_zero (hG : G.Ok) (E : Gave z pattern ⟨.make ρ⟩ (G.cls ρ).row e V) : MadeZero e ρ := by
  obtain ⟨e1, e2, e3, e4⟩ := E.task
  obtain ⟨ε, x, tk, β, qm, β', t₁, t₂, t₃, f1, f2, f3⟩ := made_form E.true.1 hG E.signs.squares (E.true.2 (e2 ▸ nofun)) e2 e3
  have Δ (p) : V.sh (.Δ p) = _ := E.true.1.2 (.inr (.Δ p)) ⟨e2, nofun⟩
  have key : keyOf ε = 0 := by
    refine modP_inj (Alg.inRange_keyOf _) ⟨by simp [Common.size], by simp [Common.size]⟩ ?_
    have a : Auth.v (fun p => (cellsOf z V.k).φ V.k () (Auth.of V.v (alpha .tag) V.tags p)) = MoulinUnaided.Box.plain (G.cls ρ).row (keyOf ε) :=
      congrArg Auth.v (funext fun p => sub_left_inj.1 (((map_sub ..).symm.trans (Δ p).symm).trans (congrFun f1 p)))
    have b := congrArg KeyVec.s a
    rw [MoulinUnaided.Box.plain, Alg.s_of] at b
    have tr (i : Trit) : (cellsOf z V.k).φ V.k () (V.trit i) = 0 := by
      have v : (cellsOf z V.k).val () (.source i) = 1 := by
        show z ((placing V.k).spot _) = _
        rw [show V.k = .keygen from e2]; exact E.sources i
      have y : V.sh (.cube i) = 1 := by
        rw [show V.sh (.cube i) = _ from E.true.1.2 (.inr (.cube i)) ⟨e2, nofun⟩, View.told, cube_eq E.signs.aux e2, v]
        exact one_pow 3
      have a := φ_name (cellsOf z V.k) (k := V.k) (x := .source i) e2 ()
      have q := φ_prod (cellsOf z V.k) (k := V.k) (p := .sq i) ⟨e2, e2⟩ ()
      simp only [Pr.sides] at q
      rw [View.trit, y, cubeRoot, one_pow, inv_one, one_pow, one_smul, one_smul, map_smul, map_sub, q, a, v, smul_eq_mul]
      rw [mul_one, sub_self, mul_zero]
    rw [← b, show modP 0 = keyOn fun i : Trit => (cellsOf z V.k).φ V.k () (V.trit i) from by
      simp only [tr]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [modP, keyOn]]
    refine Eq.trans (map_s ((cellsOf z V.k).φ V.k ()) V.v).symm ?_
    rw [show V.v = .of V.s V.gm from if_pos e2, Alg.s_of]
    simp only [View.s, keyOn, Prod.map, map_smul, map_add, comp_def]
  rw [key] at f1 f2 f3
  have m0 : moveFrom V.sh (0 : MoulinUnaided.Layout.Out → Fp) = Conversion.blank t₁ := congrArg (Conversion.map fun _ => (0 : Fp)) f2
  have t0 : teeFrom V.sh (0 : MoulinUnaided.Layout.Out → Fp) = blankTee t₂ t₃ := congrArg (Image.map fun _ => (0 : Fp)) f3
  unfold MadeZero
  rw [e4]
  refine ⟨_, x, tk, β, qm, β', E.sum, m0 ▸ f2, t0 ▸ f3, fun j hj => ⟨E.wide j hj, (E.given j hj).2, funext fun p => ?_⟩⟩
  rw [(E.given j hj).1, congrFun f1 p, Pi.sub_apply, View.base, φ_name _ (by rw [e2]; exact .inl rfl)]
  exact add_sub_cancel _ _
def TriedZero (e : Entered G) (P : Finset (MoulinUnaided.Box.Party G)) (r : Row) : Prop := let sh := unlisted e.told
  ∃ (f : MoulinUnaided.Layout.Out → Fp) (m α mw n : _), (∀ y, ∑ j ∈ P, unlisted (e.shares j) y = f y) ∧ takenBy sh (0, 0) = some 0 ∧
    entryFrom sh f = (entryFrom sh (0 : MoulinUnaided.Layout.Out → Fp)).plus m α ∧
    liveFrom sh f (0, 0) = (liveFrom sh (0 : MoulinUnaided.Layout.Out → Fp) (0, 0)).plus r (Auth.v m) 0 (2 ^ 41) 0 mw n
theorem tried_zero {P no r} (E : Gave z pattern ⟨.batch P ρ no 4⟩ r e V) : TriedZero e P r := by
  obtain ⟨-, e2, e3, e4⟩ := E.task
  have hb : V.k.Block ((0, 0) : Tn).1 := ⟨1, e2, one_pos⟩
  have tk : V.taken (0, 0) = some 0 := if_pos ((E.true.1.2 (.inr (.good (.try (0, 0) 0))) ⟨hb, nofun⟩).trans
    (E.signs.good (c := .try (0, 0) 0) hb fun _ _ => rfl))
  have tr {S : Type} (f : MoulinUnaided.Layout.Out → S) : (batchFrom V.sh f 1).attempts (0, 0) = some (liveFrom V.sh f (0, 0)) := by
    rw [batchFrom]; dsimp only; rw [if_pos (by decide), show takenBy V.sh (0, 0) = some 0 from tk]; rfl
  obtain ⟨⟨m, α, b, n⟩, f1⟩ := batch_form E.true.1 E.signs.squares e2
  set φ := (cellsOf z V.k).φ V.k ()
  have f2 := congrArg (·.attempts (0, 0)) f1
  simp only [Batch.plus, Batch.map, tr, Option.map_some, Option.some.injEq] at f2
  have val (r : RowId) (hr : r ≠ .tag) (i) (hs : V.Shows (.tie (.mask r i))) :
      φ (V.held (.mask r i)) + V.sh (.tie (.mask r i)) = φ (V.masked r i) := by
    rw [View.held, if_neg hr, add_comm]; exact (tied_eq E.true.1.1 hs).symm
  have g1 : gateOn V.r m.v (slice (b 0).1.nonce 0) ((b 0).2 0).1.gn ((b 0).2 0).2 =
      fun i => φ (V.masked (.gate (0, 0)) (gateIx i)) := funext fun i => by
    rw [← val (.gate (0, 0)) nofun _ (shows_gate hb _ fun _ => by rw [tk]; rfl)]
    exact (eq_sub_iff_add_eq.1 ((congrArg (·.test.mask i) f2).trans (mask_plus _ _ _ _))).symm
  have nx (c) : φ (V.nx 0 c) = 0 := (E.signs.nx (i := (0, 0)) hb (b := block0) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) c).trans (by simp [Block.nonce, block0, show Nonce.tv (fun k => Nat.testBit 1423 k, fun k => k.val < 3) = 0 by
      decide +kernel])
  obtain ⟨h1, h2⟩ := E.signs.hot (i := (0, 0)) hb (c := 0) fun _ _ => rfl
  have x0 : modP (slice (b 0).1.nonce 0) = modP 0 := Prod.ext
    (ntts_zero φ (fun _ => nx _) fun i => (gateOn_low ..).symm.trans ((congrFun g1 _).trans (congrArg φ (masked_low ..))))
    (ntts_zero φ (fun _ => nx _) fun i => (gateOn_high ..).symm.trans ((congrFun g1 _).trans (congrArg φ (masked_high ..))))
  have c0 : (((b 0).2 0).1.gn : Fp) + ((b 0).2 0).2 = (Wit.coin True).gn + 0 := by
    refine (congrFun g1 (.inr (.inr (.inr ())))).trans ?_
    rw [View.masked, if_neg (by decide), if_neg (by decide), if_neg (by decide), tk, map_add, Option.getD_some, h1,
      E.signs.gn (i := (0, 0)) hb (u := Wit.coin True) (fun _ _ _ => rfl) fun _ => rfl]
  have ht : hots ((b 0).2 0).2 = hots 0 := funext fun i => by
    rw [← h2, comp_apply, ← nth_fin (V.hot (0, 0) 0) i, ← Option.getD_some (a := (0 : Fin 2)) (b := 0), ← tk]
    refine Eq.trans ?_ (val (.cell (0, 0)) nofun i (shows_mask (r := .cell (0, 0)) hb nofun fun t e => by
      rcases e with ⟨e, -⟩ | e <;> cases e; rw [tk]; rfl))
    exact (eq_sub_iff_add_eq.1 ((congrArg (·.cell.mask i) f2).trans (mask_plus _ _ _ _))).symm
  rw [Attempt.plus, gateOn, x0, c0, ht, e3] at f2
  have gn : (Wit.coin True).gn = 2 ^ 41 := by simp only [Wit.coin, true_and]; decide +kernel
  rw [gn] at f2
  unfold TriedZero
  rw [e4]
  exact ⟨_, m, α, (n (0, 0)).1, (n (0, 0)).2, E.sum, tk, (congrArg (·.entry) f1).trans (congrArg (Loading.plus · m α) (entryFrom_map ..)), f2⟩
def pathString (G : MoulinUnaided.Box.Setup) : Crs (eng G) := strOf cells' G
attribute [local irreducible] crs in
theorem pathString_mem : pathString G ∈ (distM 0 (crs (G := eng G))).support :=
  by
  rw [lawM_string]
  exact Small.lone_mem _
theorem pathRun (hG : G.Ok) (hE : (eng G).Ok) (hC : G.C = ∅) (ht : t.Ok) (hk : kindOf t ∈ [Kind.keygen, .batch 1]) {F : Face (eng G)} {U : Upper F} {base coins}
    (hU : Tosses 0 U base coins) {ρ : Rules (eng G)} {r} (hρ : ρ.lay t = (placing (kindOf t)).layout (kindOf t) r t.to) {w₀ ts κ}
    (u : Used w₀ ts κ) (new : t ∉ ts) (hR : t.to.isSome → κ < G.coins) (hn : w₀.runs.length + #(t.old ∪ t.new) ≤ ρ.nb) :
    ∃ e l w, e.t = t ∧ (∀ j, t = ⟨.make j⟩ → r = (G.cls j).row → MadeZero e j) ∧ (∀ P j no, t = ⟨.batch P j no 4⟩ → TriedZero e P r) ∧
      List.length l ≤ (if t.to.isSome then 1 else 0) ∧ Used w (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧
      w.runs.length = w₀.runs.length + #(t.old ∪ t.new) ∧ ∀ v y a y', (base y).length < G.coins → (some a, y') ∈ (distM 0 (U.enter v e y)).support →
        ((some a, w), coins y' (l ++ base y)) ∈ (distM 0 (((relaysAt w₀.runs.length t (ρ.lay t) ((kindOf t).last + 4) v).serve
          (Engine.answer ρ (pathString G) (real ρ (pathString G))) w₀).serve (around U) y)).support := by
  obtain ⟨h, hh⟩ := Small.old_nonempty hE ht
  have hF : (ρ.lay t).Fits t := hρ ▸ Names.fits _ ht (placed t ht) r
  have pl : MoulinUnaided.Engine.Witness.Plain t (ρ.lay t) ((kindOf t).last - 3) := hρ ▸ plain ht (placed t ht) r
  let D := scene ρ (pathString G) t
  have hD : Start D := ⟨hE, ht, ⟨hF, _, pl⟩, rfl, fun _ _ => In_zero (by norm_num),
    fun _ _ _ => In_zero (by norm_num)⟩
  have hc : (∀ c i a, pattern (.bit (.cand c) i a) = false) ∧ Ones cells' := ⟨fun _ _ _ => rfl, ones_cells⟩
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live' ht (loneCrew h) D hD rfl hρ (lone_val rfl hh) (sign_cells hk) hc).1
  obtain ⟨e, l, w, he, hl, u', hw, go⟩ := Enter.At.entersAt (eng G) _ 0 U _ _ ρ (pathString G) t _ 0
    _ (keptOf (loneCrew h) D out) out w₀ ts κ hE ht u new hR hn
    (by rw [show (eng G).C = ∅ from hC]; exact disjoint_empty_right _) hU hF pl (lone_calm hD ho)
    (fun j hj => if_pos hj) fun j hj => by rw [Calm.kept_old out hj]
  obtain ⟨V, E⟩ := lone_gave ht hD rfl rfl hh hρ (sign_cells hk) hc ho he
  refine ⟨e, l, w, he.1, fun j e1 e2 => ?_, fun P j no e1 => ?_, hl, u', hw, fun v y a y' h1 h2 => ?_⟩
  · subst e1 e2; exact made_zero hG E
  · subst e1; exact tried_zero E
  · rw [show (kindOf t).last + 4 = (kindOf t).last - 3 + 7 by cases kindOf t <;> rfl]
    exact go v y a y' h1 h2
end Moulin.Proof.Wit
