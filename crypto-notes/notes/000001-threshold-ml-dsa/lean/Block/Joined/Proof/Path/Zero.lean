import Block.Joined.Proof.Path.Live
import Block.Joined.Proof.Path.Forms
import Block.Joined.Proof.Path.Crew
import Block.Joined.Proof.Path.Streams
import Block.Joined.Proof.Placing.Ok
import Block.Witness.Vanish
import MoulinUnaided.Proof.EngineWitness.PathForm
/-! # Honest runs of key generation and of a block on which the key and the nonce are 0 -/
open _root_.Common Moulin.Proof MoulinBlock.Engine MoulinBlock.Engine.Witness
noncomputable section
namespace Block.Joined.Path
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Block.Joined.Names Shared.Games
open MoulinUnaided.Join (eng upPlaces)
open MoulinUnaided.Proof.Names (listed_map spotAt_no)
open Moulin.Proof.Wit (modP_inj mask_plus gateOn_low gateOn_high)
open MoulinBlock.Engine.Witness.Calm (keptOf shares)
open MoulinTracked.Signer (lines18)
open Block.Witness (level)
variable {G : MoulinUnaided.Box.Setup} {z : MoulinBlock.Engine.Spot → Fp} {σ : Sign → Bool} {t : Task (eng G)}

theorem placed (k : Layout.Kind) : (placing k).Ok k := Placing.placingOk k
theorem held_clear {P : Placing} {k} (hP : P.Ok k) (V : View) (x : Layout.Out) {s : Sign} (hs : s.Uses k) :
    (P.form k (V.held x)).1 (.inr (P.at k (.sign s))) = 0 := by
  let φ := weightAt (.inr (P.at k (.sign s))) ∘ₗ P.form k
  have hc (y) : φ (atom (.cell y)) = 0 := by
    rw [LinearMap.comp_apply, Placing.form, lift_atom]; dsimp only
    split_ifs
    exacts [weight_one nofun, map_zero _]
  have hp (r l i) : φ (prod (.row r l i)) = 0 := by
    rw [LinearMap.comp_apply, Placing.form, prod, lift_atom]; dsimp only
    split_ifs with hu
    exacts [weight_one fun e => Pr.noConfusion (at_sign hP hs hu (Sum.inr.inj e).symm), map_zero _]
  show φ (V.held x) = 0
  cases x <;> simp only [View.held, alpha, Layout.cell, Layout.plain, View.rowProd, apply_ite φ, map_zero, map_add, map_smul, hc, hp,
    smul_zero, add_zero, ite_self]
theorem outs_held (V : View) (P : Placing) : (V.outs P).held = listed (P.form V.k ∘ V.held) := by rw [View.outs]
def Ones (z : MoulinBlock.Engine.Spot → Fp) : Prop := ∀ i, z ((placing .keygen).spot (.source i)) = 1
structure Gave (z) (σ : Sign → Bool) (y : MoulinBlock.Engine.Signs) (t : Task (eng G)) (r : Moulin.Proof.Row) (e : Outputs (eng G)) (V : View) : Prop where
  task : e.t = t ∧ V.k = kindOf t ∧ V.r = r ∧ opened e.told = V.sh
  pub : coinOf e.told = signsOf y ∧ V.pub = signsOf y
  signs : Signs (cellsOf (placing V.k) z) V () σ
  true : () ∈ Aux (cellsOf (placing V.k) z) V ∩ Tr (cellsOf (placing V.k) z) V (Open V) ∧ (V.k ≠ .reshare → V.Goods ∧ V.Cubes)
  sources : Ones z
  sum : ∀ x, ∑ j ∈ t.old, unlisted (e.shares j) x = (cellsOf (placing V.k) z).φ V.k () (V.held x)
  wide : ∀ j ∈ t.old, e.wide j = 0
  given : ∀ j ∈ t.new, (∀ p, upPlaces (e.given j).1 p = z ((placing V.k).spot (V.k.base p))) ∧ (e.given j).2 = 0
section
attribute [local irreducible] Moulin.Engine.cell uncell Form.on
variable {h : Moulin.Engine.Party (eng G)} {D : Scene (eng G)} {y : MoulinBlock.Engine.Signs}
theorem lone_gave {r} (ht : t.Ok) (hD : Start D) (hs : D.s = strOf z) (e1 : D.t = t) (hh : h ∈ t.old)
    (e2 : D.L = (placing (kindOf t)).layout (kindOf t) r t.to)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = Moulin.Proof.sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Ones z)
    {out e} (ho : ((loneCrew h y).ran D).1 = some out) (he : MoulinBlock.Engine.Witness.Holds D (keptOf (loneCrew h y) D out) out e) : ∃ V, Gave z σ y t r e V := by
  subst e1
  have hv := lone_val (y := y) hs hh
  have hP := placed (kindOf D.t)
  have hq := (live _ D hD hP e2 hv hz hc.1 fun hk i => by rw [hk, hc.2 i]; exact one_ne_zero).2
  have gv j hj := lone_given (h := h) (y := y) (D := D) (j := j) hj
  have F := (lone_fair (h := h) (y := y) hD).even
  have hy := lone_signs (y := y) hh
  have wd (j) : ((loneCrew h y).τ j).x.loose.2.2 = 0 := rfl
  generalize loneCrew h y = X at *
  have ran := Calm.truly_ran (X.val D) X.g (fun i => if i ∈ D.t.new then Moulin.Engine.said X.g (X.given D i) else 0)
    (program D.L (X.shown D) (X.g0 D) (X.coins D).1.2) ⟨X.g0 D, 0, []⟩
  rw [← Calm.ran_eq, ho, program, e2] at ran
  obtain ⟨V, v1, v2, v3, -, vp, -, v6, rfl, -, -, v9⟩ := ran_view _ hP _ _ _ _ _ ran
  have all := (v9 z 0).1 fun y hy => (Calm.truly_true (X.val D) _ _ _ _ y hy).trans
    ((congrArg (fun v => y.1.on v + y.1.2) (e2 ▸ hv)).trans (layout_exact _ _ _ _ _))
  rw [← v1] at all hq hz hP e2 v3 v6 he
  have S : Signs (cellsOf (placing V.k) z) V () σ := ⟨fun m hm => all _ hm, fun s hs => v3 ▸ hq s hs, hz⟩
  have sh (j) (hj : j ∈ D.t.old) (x) : unlisted (e.shares j) x = D.share j (Calm.shares X D j) ((placing V.k).form V.k (V.held x)) := by
    rw [(he.2.2.1 j hj).1, outs_held, listed_map, unlisted_listed, comp_apply, comp_apply,
      show (keptOf X D _ j).σ = Calm.shares X D j from congrArg (·.σ) (Calm.kept_old _ hj)]
  refine ⟨V, ⟨he.1, v1, v2, by rw [he.2.1, opened_outs]⟩, ⟨by rw [he.2.1, coinOf_outs, vp, hy], hy ▸ vp⟩, S, ⟨⟨S.aux, ?_⟩, v6⟩, hc.2, fun x => ?_,
    fun j hj => by rw [(he.2.2.1 j hj).2, Calm.kept_old _ hj]; exact wd j, fun j hj => ?_⟩
  · rintro (s | y) hy
    exacts [S.holds hy, all y hy.1]
  · rw [sum_congr rfl fun j hj => sh j hj x, Calm.sum_share D ⟨h, hh⟩, F.on_shares, hv, e2]
    · exact form_ev _ hP _ _
    · rw [Calm.Fine, e2]
      exact ⟨form_inside hP _, fun p c ⟨s, hs, e'⟩ => e' ▸ held_clear hP V x hs⟩
  · rw [he.2.2.2 j hj, Calm.kept_given]
    refine ⟨fun p => ((gv j hj).1 _).trans ?_, (gv j hj).2⟩
    have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [spotAt_no]
    rw [hv, Calm.exact_inl, e2]
    exact congrArg (fun p => z ((placing V.k).spot (V.k.base p))) e
end

/-! ## The cells of the path -/
def pattern : Sign → Bool
  | .bit (.U _ j) p a => ((Wit.coin True).1 j).val.testBit (2 * p.val + a.val)
  | .pt _ | .own .. | .sg _ => true
  | _ => false
def cells (x : MoulinBlock.Engine.Spot) : Fp :=
  if ∃ k ≠ Kind.reshare, ∃ s : Sign, s.Uses k ∧ (placing k).spot (.sign s) = x ∧ pattern s = false then -1 else 1
theorem high_signs {s : Sign} (h : s.Uses .block) : 6 ≤ ((placing .block).spot (.sign s)).1.val := by
  obtain ⟨p, hp, e⟩ := List.mem_map.1 (List.mem_of_getElem? ((placed .block).paired (.sign s) ⟨h, h⟩).2)
  have a : p.1 % 656 = ((placing .block).spot (.sign s)).1.val := congrArg (·.1.val) e
  have b : p.2 % 656 = ((placing .block).spot (.sign s)).1.val := congrArg (·.2.val) e
  exact a ▸ (by decide +kernel : ∀ p ∈ Kind.block.pairs, p.1 % 656 = p.2 % 656 → 6 ≤ p.1 % 656) p hp (a.trans b.symm)
theorem low_name {x : Name} (h : x.Uses .keygen) : ((placing .keygen).spot x).1.val < 6 :=
  ((placed .keygen).inside x h).trans_eq (by decide +kernel)
attribute [local irreducible] placing
theorem ones_cells : Ones cells := fun i => if_neg fun ⟨k, hk, s, h, e, _⟩ => by
  cases k
  · exact nomatch (placed .keygen).apart (x₁ := .sign s) (x₂ := .source i) h rfl e
  · exact (e ▸ high_signs h).not_gt (low_name (x := .source i) rfl)
  · exact hk rfl
theorem sign_cells {k} (hk : k ≠ .reshare) (s : Sign) (hs : s.Uses k) : cells ((placing k).spot (.sign s)) = Moulin.Proof.sign (pattern s) := by
  cases e : pattern s
  · exact (if_pos ⟨k, hk, s, hs, rfl, e⟩).trans (by simp [Moulin.Proof.sign])
  refine (if_neg fun ⟨k', hk', s', h', e', p⟩ => ?_).trans (by simp [Moulin.Proof.sign])
  have same (c : k' = k) : False := by
    subst c
    cases (placed k').apart (x₁ := .sign s') (x₂ := .sign s) h' hs e'
    exact nomatch e.symm.trans p
  cases k <;> cases k' <;> first | exact same rfl | exact hk rfl | exact hk' rfl | skip
  · exact (e' ▸ high_signs h').not_gt (low_name (x := .sign s) hs)
  · exact (high_signs hs).not_gt (e' ▸ low_name (x := .sign s') h')
theorem long_zero (l) : Box.long level (fun _ => (Moulin.Proof.sign true : Fp)) (fun _ => (Moulin.Proof.sign true : Fp)) l = 0 := by
  have : (22 + ∑ k : Fin 97 with 4 ≤ k.val, MoulinTracked.Lines.p18.weight l k * Moulin.sign (level l k) : ℤ) = 0 := by
    simp only [MoulinTracked.Lines.Profile.weight, level, Witness.runs]
    by_cases a : l.val < 422512
    · simp only [if_pos a]; decide +kernel
    · by_cases b : l.val < 445897
      · simp only [if_neg a, if_pos b]; decide +kernel
      · simp only [if_neg a, if_neg b]; decide +kernel
  have := congrArg (Int.cast : ℤ → Fp) this
  push_cast at this
  simpa [Box.long, Box.read, Moulin.Proof.sign] using this

/-! ## What the runs give -/
variable {e : Outputs (eng G)} {y : MoulinBlock.Engine.Signs} {V : View} {ρ : ℕ}
def MadeZero (e : Outputs (eng G)) (ρ : ℕ) : Prop := let sh := opened e.told; let r := (G.cls ρ).row
  ∃ (f : Layout.Out → Fp) (x : Moving) (tk β qm β' : _), (∀ y, ∑ j ∈ G.on ρ, unlisted (e.shares j) y = f y) ∧
    moveFrom sh f = (moveFrom sh (0 : Layout.Out → Fp)).plus (modP 0).1 x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
    teeFrom sh f = (teeFrom sh (0 : Layout.Out → Fp)).plus r 0 qm β β' ∧
    ∀ j ∈ G.on ρ, e.wide j = 0 ∧ (e.given j).2 = 0 ∧ (fun p => upPlaces (e.given j).1 (.inl p) + sh (.Δ p)) = MoulinUnaided.Box.whole r 0 tk
theorem made_zero (hG : G.Ok) (E : Gave z pattern y ⟨.make ρ⟩ (G.cls ρ).row e V) : MadeZero e ρ := by
  obtain ⟨e1, e2, e3, e4⟩ := E.task
  obtain ⟨ε, x, tk, β, qm, β', t₁, t₂, t₃, f1, f2, f3⟩ := made_form E.true.1 hG E.signs.squares (E.true.2 (e2 ▸ nofun)) e2 e3
  have Δ (p) : V.sh (.Δ p) = _ := E.true.1.2 (.inr (.Δ p)) ⟨e2, nofun⟩
  have key : keyOf ε = 0 := by
    refine modP_inj (Alg.inRange_keyOf _) ⟨by simp [Common.size], by simp [Common.size]⟩ ?_
    have a : Auth.v (fun p => (cellsOf (placing V.k) z).φ V.k () (Auth.of V.v (alpha .tag) V.tags p)) = MoulinUnaided.Box.plain (G.cls ρ).row (keyOf ε) :=
      congrArg Auth.v (funext fun p => sub_left_inj.1 (((map_sub ..).symm.trans (Δ p).symm).trans (congrFun f1 p)))
    have b := congrArg KeyVec.s a
    rw [MoulinUnaided.Box.plain, Alg.s_of] at b
    have tr (i : Trit) : (cellsOf (placing V.k) z).φ V.k () (V.trit i) = 0 := by
      have v : (cellsOf (placing V.k) z).val () (.source i) = 1 := by
        show z ((placing V.k).spot _) = _
        rw [show V.k = .keygen from e2]; exact E.sources i
      have y : V.sh (.cube i) = 1 := by
        rw [show V.sh (.cube i) = _ from E.true.1.2 (.inr (.cube i)) ⟨e2, nofun⟩, View.told, cube_eq E.signs.aux e2, v]
        exact one_pow 3
      have a := φ_name (cellsOf (placing V.k) z) (k := V.k) (x := .source i) e2 ()
      have q := φ_prod (cellsOf (placing V.k) z) (k := V.k) (p := .sq i) ⟨e2, e2⟩ ()
      simp only [Pr.sides] at q
      rw [View.trit, y, cubeRoot, one_pow, inv_one, one_pow, one_smul, one_smul, map_smul, map_sub, q, a, v, smul_eq_mul]
      rw [mul_one, sub_self, mul_zero]
    rw [← b, show modP 0 = keyOn fun i : Trit => (cellsOf (placing V.k) z).φ V.k () (V.trit i) from by
      simp only [tr]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [modP, keyOn]]
    refine Eq.trans (map_s ((cellsOf (placing V.k) z).φ V.k ()) V.v).symm ?_
    rw [show V.v = .of V.s V.gm from if_pos e2, Alg.s_of]
    simp only [View.s, keyOn, Prod.map, map_smul, map_add, comp_def]
  rw [key] at f1 f2 f3
  have m0 : moveFrom V.sh (0 : Layout.Out → Fp) = Conversion.blank t₁ := congrArg (Conversion.map fun _ => (0 : Fp)) f2
  have t0 : teeFrom V.sh (0 : Layout.Out → Fp) = blankTee t₂ t₃ := congrArg (Image.map fun _ => (0 : Fp)) f3
  unfold MadeZero
  rw [e4]
  refine ⟨_, x, tk, β, qm, β', E.sum, m0 ▸ f2, t0 ▸ f3, fun j hj => ⟨E.wide j hj, (E.given j hj).2, funext fun p => ?_⟩⟩
  rw [(E.given j hj).1, congrFun f1 p, Pi.sub_apply, View.base, φ_name _ (by rw [e2]; exact .inl rfl)]
  exact add_sub_cancel _ _
theorem ntts_zero (φ : Lin →ₗ[Fp] Fp) {n} {v : Vec n Fp} {u : Vec n Lin} (h0 : ∀ i, φ (u i) = 0)
    (e : ∀ i, ntts v i = φ (ntts u i)) : v = fun _ => ((0 : ℤ) : Fp) := by
  rw [← Alg.intts_ntts v, funext e, show (fun i => φ (ntts u i)) = ntts 0 from funext fun i => by simp [ntts, ntt, Moulin.Proof.poly, h0],
    Alg.intts_ntts, Int.cast_zero]
  rfl
theorem masked_low (V : View) (t : Tn) (i) : V.masked (.gate t) (gateIx (.inl (.inl i))) = ntts (Box.slice V.nx t).1 i := by
  rw [View.masked, if_pos (by show i.val < 2816; omega)]; exact whole_low _ i
theorem masked_high (V : View) (t : Tn) (i) : V.masked (.gate t) (gateIx (.inl (.inr i))) = ntts (Box.slice V.nx t).2 i := by
  rw [View.masked, if_pos (by show 1280 + i.val < 2816; omega)]; exact whole_high _ i
def TriedZero (e : Outputs (eng G)) (P : Finset (MoulinUnaided.Box.Party G)) (r : Moulin.Proof.Row) : Prop := let sh := opened e.told
  coinOf e.told = level ∧ ∃ (f : Layout.Out → Fp) (m α mw n : _), (∀ y, ∑ j ∈ P, unlisted (e.shares j) y = f y) ∧ takenBy sh 0 = some 0 ∧
    entryFrom sh f = (entryFrom sh (0 : Layout.Out → Fp)).plus m α ∧
    liveFrom sh f 0 = (liveFrom sh (0 : Layout.Out → Fp) 0).plus r (Auth.v m) 0 (2 ^ 41) 0 mw n
theorem tried_zero {P no K r} (hy : signsOf y = level) (E : Gave z pattern y ⟨.batch P ρ no K⟩ r e V) : TriedZero e P r := by
  obtain ⟨-, e2, e3, e4⟩ := E.task
  have hb : V.k = .block := e2
  have tk : V.taken 0 = some 0 := if_pos ((E.true.1.2 (.inr (.good (.try 0 0))) ⟨hb, nofun⟩).trans
    (E.signs.good (c := .try 0 0) hb fun _ _ => rfl))
  have tr {S : Type} (f : Layout.Out → S) : (blockFrom V.sh f).attempts 0 = some (liveFrom V.sh f 0) := by
    rw [blockFrom]; dsimp only; rw [show takenBy V.sh 0 = some 0 from tk]; rfl
  obtain ⟨⟨m, α, b, n⟩, f1⟩ := block_form E.true.1 E.signs.squares e2
  set φ := (cellsOf (placing V.k) z).φ V.k ()
  have f2 := congrArg (·.attempts 0) f1
  simp only [Box.Block.plus, Box.Block.map, tr, Option.map_some, Option.some.injEq] at f2
  have val (r : RowId) (hr : r ≠ .tag) (i) (hs : V.Shows (.tie (.mask r i))) :
      φ (V.held (.mask r i)) + V.sh (.tie (.mask r i)) = φ (V.masked r i) := by
    rw [View.held, if_neg hr, add_comm]; exact (tied_eq E.true.1.1 hs).symm
  have g1 : gateOn V.r m.v (MoulinTracked.Lines.Profile.nonce V.pub b 0) (MoulinTracked.Signer.noise (K := lines18) (n 0).1.1) (n 0).1.2 =
      fun i => φ (V.masked (.gate 0) (gateIx i)) := funext fun i => by
    rw [← val (.gate 0) nofun _ (shows_gate hb _ fun _ => by rw [tk]; rfl)]
    exact (eq_sub_iff_add_eq.1 ((congrArg (·.test.mask i) f2).trans (mask_plus _ _ _ _))).symm
  have nx (c) : φ (V.nx c) = 0 := E.signs.nx hb (fun l => by
    rw [← long_zero l, View.long, E.pub.2, hy]
    simp only [Box.long, Box.read, map_add, map_smul, map_sum, E.signs.sign (s := .pt _) hb, E.signs.sign (s := .own ..) hb]
    rfl) c
  obtain ⟨h1, h2⟩ := E.signs.hot (i := 0) hb (c := 0) fun _ _ => rfl
  have x0 : modP (MoulinTracked.Lines.Profile.nonce V.pub b 0) = modP 0 := Prod.ext
    (ntts_zero φ (fun _ => nx _) fun i => (gateOn_low ..).symm.trans ((congrFun g1 _).trans (congrArg φ (masked_low ..))))
    (ntts_zero φ (fun _ => nx _) fun i => (gateOn_high ..).symm.trans ((congrFun g1 _).trans (congrArg φ (masked_high ..))))
  have c0 : (MoulinTracked.Signer.noise (K := lines18) (n 0).1.1 : Fp) + (n 0).1.2 = MoulinTracked.Signer.noise (K := lines18) (Wit.coin True) + 0 := by
    refine (congrFun g1 (.inr (.inr (.inr ())))).trans ?_
    rw [View.masked, if_neg (by decide), if_neg (by decide), if_neg (by decide), tk, map_add, Option.getD_some, h1,
      E.signs.gn (i := 0) hb (u := Wit.coin True) (fun _ _ _ => rfl) fun _ => rfl]
  have ht : hots (n 0).1.2 = hots 0 := funext fun i => by
    rw [← h2, comp_apply, ← nth_fin (V.hot 0 0) i, ← Option.getD_some (a := (0 : Fin 2)) (b := 0), ← tk]
    refine Eq.trans ?_ (val (.cell 0) nofun i (shows_mask (r := .cell 0) hb nofun fun t e => by
      rcases e with ⟨e, -⟩ | e <;> cases e; rw [tk]; rfl))
    exact (eq_sub_iff_add_eq.1 ((congrArg (·.cell.mask i) f2).trans (mask_plus _ _ _ _))).symm
  rw [Attempt.plus, gateOn, x0, c0, ht, e3] at f2
  have gn : MoulinTracked.Signer.noise (K := lines18) (Wit.coin True) = 2 ^ 41 := by simp only [Wit.coin, true_and]; decide +kernel
  rw [gn] at f2
  unfold TriedZero
  rw [e4]
  exact ⟨E.pub.1.trans hy, _, m, α, (n 0).2.1, (n 0).2.2, E.sum, tk, (congrArg (·.entry) f1).trans (congrArg (Loading.plus · m α) (entryFrom_map ..)), f2⟩
def pathString (G : MoulinUnaided.Box.Setup) : Crs (eng G) := strOf cells
attribute [local irreducible] crs in
theorem pathString_mem : pathString G ∈ (distM 0 (crs (G := eng G))).support := by
  rw [lawM_string]
  exact Small.lone_mem _
theorem path_run (hG : G.Ok) (hE : (eng G).Ok) (ht : t.Ok) (hk : kindOf t ≠ .reshare) {ρ : Rules (eng G)} {r}
    (hρ : ρ.lay t = (placing (kindOf t)).layout (kindOf t) r t.to) : let D := scene ρ (pathString G) t
    (ρ.lay t).Fits t ∧ Plain t (ρ.lay t) ((kindOf t).last - 3) ∧ ∃ k a out,
      k ∈ (honestRun D 0 fun j => do D.party j (← drawn j D.L.block)).support ∧ (∀ j ∈ t.old ∪ t.new, k j = some (a j)) ∧
      (∀ j ∈ t.old, (a j).out = some out) ∧ ∀ e, MoulinBlock.Engine.Witness.Holds D a out e →
        (∀ j, t = ⟨.make j⟩ → r = (G.cls j).row → MadeZero e j) ∧ ∀ P j no K, t = ⟨.batch P j no K⟩ → TriedZero e P r := by
  intro D
  obtain ⟨h, hh⟩ := Small.old_nonempty hE ht
  obtain ⟨y, hy⟩ := streams level
  have hF : (ρ.lay t).Fits t := hρ ▸ Names.fits _ t (placed _) r
  have pl : Plain t (ρ.lay t) ((kindOf t).last - 3) := hρ ▸ plain (placed _) r
  have hD : Start D := ⟨hE, ht, ⟨hF, _, pl⟩, rfl, fun _ _ => Moulin.Engine.In_zero (by norm_num),
    fun _ _ _ => Moulin.Engine.In_zero (by norm_num)⟩
  have hc : (∀ c i a, pattern (.bit (.cand c) i a) = false) ∧ Ones cells := ⟨fun _ _ _ => rfl, ones_cells⟩
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live (loneCrew h y) D hD (placed _) hρ (lone_val rfl hh) (sign_cells hk) hc.1
    fun e i => by rw [e, hc.2 i]; exact one_ne_zero).1
  refine ⟨hF, pl, _, keptOf (loneCrew h y) D out, out, lone_calm hD hh ho, fun j hj => if_pos hj,
    fun j hj => by rw [Calm.kept_old out hj], fun e he => ?_⟩
  obtain ⟨V, E⟩ := lone_gave ht hD rfl rfl hh hρ (sign_cells hk) hc ho he
  refine ⟨fun j e1 e2 => ?_, fun P j no K e1 => ?_⟩
  · subst e1 e2; exact made_zero hG E
  · subst e1; exact tried_zero hy E
end Block.Joined.Path
