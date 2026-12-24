import MoulinUnaided.Proof.Played.ValuesRun
/-! # The run of the path on a string that gives a key other than 0 -/
open _root_.Common Moulin.Engine MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Proof
set_option maxRecDepth 8000
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open MoulinUnaided.Box.Wit (key1 block0)
open Shared.Games
open Moulin.Engine (Task Form Scene uncell lawD Rules)
open MoulinUnaided.Engine.Witness (Crew Start)
open MoulinUnaided.Engine.Witness.Calm (keptOf shares)
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
variable {G : MoulinUnaided.Box.Setup} {z : Engine.Spot → Fp} {σ : Sign → Bool} {t : Engine.Task (eng G)} {D : Scene (eng G)}

/-- What the parties hold after a key generation that gives the key `s`, with wide masks 0 and constant dealings. -/
def MadeAt (e : Entered G) (ρ : ℕ) (s : Pair) : Prop := let sh := unlisted e.told; let r := (G.cls ρ).row
  ∃ (f : MoulinUnaided.Layout.Out → Fp) (x : Moving) (tk β qm β' : _), (∀ y, ∑ j ∈ G.on ρ, unlisted (e.shares j) y = f y) ∧
    moveFrom sh f = (moveFrom sh (0 : MoulinUnaided.Layout.Out → Fp)).plus (modP s).1 x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
    teeFrom sh f = (teeFrom sh (0 : MoulinUnaided.Layout.Out → Fp)).plus r s qm β β' ∧
    ∀ j ∈ G.on ρ, e.wide j = 0 ∧ (e.given j).2 = 0 ∧ (fun p => upPlaces (e.given j).1 (.inl p) + sh (.Δ p)) = MoulinUnaided.Box.whole r s tk
theorem madeZero_iff {e : Entered G} {ρ} : MadeZero e ρ ↔ MadeAt e ρ 0 := Iff.rfl
/-- The outputs on cells in which one source is a cube root of unity other than 1. -/
structure Sourced (z) (σ : Sign → Bool) (t : Engine.Task (eng G)) (r : Row) (e : Entered G) (V : View) : Prop where
  task : e.t = t ∧ V.k = kindOf t ∧ V.r = r ∧ unlisted e.told = V.sh
  signs : Signs (cellsOf z V.k) V () σ
  true : () ∈ Aux (cellsOf z V.k) V ∩ Tr (cellsOf z V.k) V (Open V) ∧ (V.k ≠ .reshare → V.Goods ∧ V.Cubes)
  sources : Sources z
  sum : ∀ x, ∑ j ∈ t.old, unlisted (e.shares j) x = (cellsOf z V.k).φ V.k () (V.held x)
  wide : ∀ j ∈ t.old, e.wide j = 0
  given : ∀ j ∈ t.new, (∀ p, upPlaces (e.given j).1 p = z ((placing V.k).spot (V.k.base p))) ∧ (e.given j).2 = 0
section
attribute [local irreducible] Engine.cell uncell Form.on
theorem crew_keyed {r} {X : Crew (eng G)} (ht : t.Ok) (hD : Start D) (e1 : D.t = t) (e2 : D.L = (placing (kindOf t)).layout (kindOf t) r t.to)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Sources z)
    (hv : X.val D = D.L.exact z) (F : Calm.Even X D) (wd : ∀ j, (X.τ j).x.loose.2.2 = 0)
    (gv : ∀ j ∈ D.t.new, (∀ p, (X.given D j).1 p = X.val D (.inl (D.L.base p))) ∧ (X.given D j).2 = 0)
    {out e} (ho : (X.ran D).1 = some out) (he : MoulinUnaided.Engine.Witness.Holds D (keptOf X D out) out e) : ∃ V, Sourced z σ t r e V := by
  have hq := (live ht _ D hD e1 e2 hv hz hc).2
  have hP := placed t ht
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
  · rw [sum_congr rfl fun j hj => sh j hj x, Calm.sum_share D F.old, F.on_shares, hv, e2]
    · exact form_ev _ hP _ _
    · rw [Calm.Fine, e2]
      exact ⟨form_inside hP _, fun p c ⟨s, hs, e'⟩ => e' ▸ held_clear hP V x hs⟩
  · rw [he.2.2.2 j hj, Calm.kept_given]
    refine ⟨fun p => ((gv j hj).1 _).trans ?_, (gv j hj).2⟩
    have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [Names.spotAt_no]
    rw [hv, Calm.exact_inl, e2]
    exact congrArg (fun p => z ((placing V.k).spot (V.k.base p))) e
end
section
variable {e : Entered G} {V : View} {ρ : ℕ}
theorem made_keyed (hG : G.Ok) (E : Sourced z pattern ⟨.make ρ⟩ (G.cls ρ).row e V) : MadeAt e ρ key1 := by
  obtain ⟨e1, e2, e3, e4⟩ := E.task
  obtain ⟨ε, x, tk, β, qm, β', t₁, t₂, t₃, f1, f2, f3⟩ := made_form E.true.1 hG E.signs.squares (E.true.2 (e2 ▸ nofun)) e2 e3
  have Δ (p) : V.sh (.Δ p) = _ := E.true.1.2 (.inr (.Δ p)) ⟨e2, nofun⟩
  have key : keyOf ε = key1 := by
    rw [← Wit.key_one']
    refine modP_inj (Alg.inRange_keyOf _) (Alg.inRange_keyOf _) ?_
    have a : Auth.v (fun p => (cellsOf z V.k).φ V.k () (Auth.of V.v (alpha .tag) V.tags p)) = MoulinUnaided.Box.plain (G.cls ρ).row (keyOf ε) :=
      congrArg Auth.v (funext fun p => sub_left_inj.1 (((map_sub ..).symm.trans (Δ p).symm).trans (congrFun f1 p)))
    have b := congrArg KeyVec.s a
    rw [MoulinUnaided.Box.plain, Alg.s_of] at b
    have tr (i : Trit) : (cellsOf z V.k).φ V.k () (V.trit i) = if i = (.inl 0, 0) then 1 else 0 := by
      have v : (cellsOf z V.k).val () (.source i) = if i = (.inl 0, 0) then unity else 1 := by
        show z ((placing V.k).spot _) = _
        rw [show V.k = .keygen from e2]; exact E.sources i
      have o3 : unity ^ 3 = 1 := by unfold unity; decide +kernel
      have og : unity - unity ^ 2 ≠ 0 := by unfold unity; decide +kernel
      have y : V.sh (.cube i) = 1 := by
        rw [show V.sh (.cube i) = _ from E.true.1.2 (.inr (.cube i)) ⟨e2, nofun⟩, View.told, cube_eq E.signs.aux e2, v]
        split_ifs; exacts [o3, one_pow 3]
      have a := φ_name (cellsOf z V.k) (k := V.k) (x := .source i) e2 ()
      have q := φ_prod (cellsOf z V.k) (k := V.k) (p := .sq i) ⟨e2, e2⟩ ()
      simp only [Pr.sides] at q
      rw [View.trit, y, cubeRoot, one_pow, inv_one, one_pow, one_smul, one_smul, map_smul, map_sub, q, a, v, smul_eq_mul]
      split_ifs
      exacts [by rw [← sq, inv_mul_cancel₀ og], by rw [mul_one, sub_self, mul_zero]]
    rw [← b, Wit.key_one', show modP key1 = keyOn fun i : Trit => (cellsOf z V.k).φ V.k () (V.trit i) from by
      simp only [tr]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [modP, key1, keyOn]]
    refine Eq.trans (map_s ((cellsOf z V.k).φ V.k ()) V.v).symm ?_
    rw [show V.v = .of V.s V.gm from if_pos e2, Alg.s_of]
    simp only [View.s, keyOn, Prod.map, map_smul, map_add, comp_def]
  rw [key] at f1 f2 f3
  have m0 : moveFrom V.sh (0 : MoulinUnaided.Layout.Out → Fp) = Conversion.blank t₁ := congrArg (Conversion.map fun _ => (0 : Fp)) f2
  have t0 : teeFrom V.sh (0 : MoulinUnaided.Layout.Out → Fp) = blankTee t₂ t₃ := congrArg (Image.map fun _ => (0 : Fp)) f3
  unfold MadeAt
  rw [e4]
  refine ⟨_, x, tk, β, qm, β', E.sum, m0 ▸ f2, t0 ▸ f3, fun j hj => ⟨E.wide j hj, (E.given j hj).2, funext fun p => ?_⟩⟩
  rw [(E.given j hj).1, congrFun f1 p, Pi.sub_apply, View.base, φ_name _ (by rw [e2]; exact .inl rfl)]
  exact add_sub_cancel _ _
theorem tried_keyed {P no r} (E : Sourced z pattern ⟨.batch P ρ no 4⟩ r e V) : TriedZero e P r := by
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
end
/-- The common string on which the parties' random cells give the key with one coefficient 1. -/
def keyedString (G : MoulinUnaided.Box.Setup) : Crs (eng G) := strOf cells G
theorem keyedString_W : (keyedString G).W = 0 := rfl
attribute [local irreducible] crs in
theorem keyedString_mem : keyedString G ∈ (distM 0 (crs (G := eng G))).support := by
  rw [lawM_string]
  exact Small.lone_mem _
theorem padded_run_keyed (hG : G.Ok) (hE : (eng G).Ok) (ht : t.Ok) (hk : kindOf t ∈ [Kind.keygen, .batch 1]) {ρ : Rules (eng G)} {r}
    (hρ : ρ.lay t = (placing (kindOf t)).layout (kindOf t) r t.to) : let D := scene ρ (keyedString G) t
    MoulinUnaided.EngineWire.Played.Ends D fun a out => (∀ j, t = ⟨.make j⟩ → r = (G.cls j).row → MadeAt (entryOf D a out) j key1) ∧
      ∀ P j no, t = ⟨.batch P j no 4⟩ → TriedZero (entryOf D a out) P r := by
  intro D v hv
  obtain ⟨h, hh⟩ := Small.old_nonempty hE ht
  have hF : (ρ.lay t).Fits t := hρ ▸ Names.fits _ ht (placed t ht) r
  have pl : MoulinUnaided.Engine.Witness.Plain t (ρ.lay t) ((kindOf t).last - 3) := hρ ▸ plain ht (placed t ht) r
  have hD : Start D := ⟨hE, ht, ⟨hF, _, pl⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩
  have hc : (∀ c i a, pattern (.bit (.cand c) i a) = false) ∧ Sources cells := ⟨fun _ _ _ => rfl, cells_source⟩
  have hz := cells_sign (k := kindOf t) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  obtain ⟨P, h0, cg⟩ : ∃ P : MoulinUnaided.Box.Party G → Engine.O, ∑ j ∈ D.t.old, P j = 0 ∧
      ∀ j, Cong QK (padOf (v j (Calm.opened D fun i => ((loneCrew h).τ i).x))) (P j) :=
    ⟨_, sum_evened ⟨h, hh⟩ _, cong_evened (hv _)⟩
  have val := pad_val (P := P) (D := D) (z := cells) rfl hh
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live ht _ D hD rfl hρ val hz hc).1
  obtain ⟨V, E⟩ := crew_keyed (e := entryOf D (keptOf (padCrew h P) D out) out) ht hD rfl hρ hz hc val (pad_even hD h0) (fun _ => rfl)
    (fun j hj => pad_given hj) ho ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  refine ⟨_, out, pad_calm hD h0 cg ho, fun j hj => by rw [Calm.kept_old out hj], fun j e1 e2 => ?_, fun P j no e1 => ?_⟩
  · subst e1 e2; exact made_keyed hG E
  · subst e1; exact tried_keyed E
end Moulin.Proof.Wit
