import ByRun.Sim
import Moulin.QClash
/-! The same join for calls in superposition. -/
namespace Threshold.Moulin.ByRun
open Threshold.Moulin.Two
open Skel Skel.Prog Skel.Dist Skel.Q E2E E2E.RO Fields MM Classical Orc
noncomputable section
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (E : Env) (pad : Orc.Pad)
  {G : Reg XQ Y}
def modelQ (L : Lim) (A : QAdv G) : PP (Bool × BK) := (onto (askE E pad) (readAll G.y0 G.pts)).bind fun h =>
  (model code room W U L (A.born h G.v0) E pad).via (boxP codec L.k L.r) ({}, {})
def twoVal (L : Lim) (A : QAdv G) (φ : Bool × Table RCall Big → Rat) : Rat :=
  S2.around (reg2 G) fun E h τ => (((S2.shut (kemSys K.toKem L.k 0 true).step
    (((S2.gameT (Borne U) U L.cap ⟨L.n, L.k, L.r⟩ false (advQ code room W U A) (rforged (SG.Spent U L.g)) E h).via
      (S2.realE (fun _ => True) codec L.r) (fun s => s.ro) { τ := τ }).map fun r => (r.1, r.2.ro)) {}).den id).run (lazy (univ Big)) []).E
    fun r => φ r.1
end
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Spec.Ops → Option Spec.SP → Lang.Store → Prop} {W : Num → Com} {G : Reg XQ Y}

attribute [local irreducible] Orc.padLaw Orc.goodPads
namespace Two
variable (U : Setup) (L : Lim) (A : QAdv G) (E : Env)
/-- The game of the model on the table h of H. -/
noncomputable def game (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (h : Bytes → Y) :=
  S2.gameT (Borne U) U L.cap ⟨L.n, L.k, L.r⟩ false (advQ code room W U A) (rforged (SG.Spent U L.g)) E h
/-- Both tables are read from the oracle on Pt, and the game runs on them. -/
noncomputable def both (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) : PP (Bool × BK) :=
  (onto (askBy .h Big.y) (readAll (reg2 G).y0 (reg2 G).toReg.pts)).bind fun h =>
    (onto (askBy .ro id) (readAll (reg2 G).snd.y0 (reg2 G).snd.pts)).bind fun g =>
      ((game U L A E code room W h).born g (reg2 G).snd.v0).via (boxP codec L.k L.r) ({}, {})
theorem game_born (h : Bytes → Y) (g : RCall → Big) (v : (reg2 G).snd.V) : (game U L A E code room W h).born g v = .coin Orc.padLaw fun pad =>
    ((((redQ code room W U E pad A .init).fixFst h).born g v).via (rctrl U L.cap E L.n false) {}).bind fun r =>
      if Borne U r.2 then rforged (SG.Spent U L.g) E r.1 r.2 else .ret false := by
  unfold game S2.gameT
  rw [QP.born_bind_ofProg, QP.born_via]
  rfl
theorem to_both (hA : Plain A) (φ : Bool × BK → Rat) :
    (Orc.padLaw.E fun pad => runP (modelQ code room W U E pad L A) φ) ≤ runP (both U L A E code room W) φ := by
  refine Rat.le_trans (le_of_eq' (show _ = runP (.coin Orc.padLaw fun pad => modelQ code room W U E pad L A) φ from (E_bind ..).symm))
    (runP_le _ _ _ _ fun Ω => le_of_eq' ?_)
  have g1 : Gives Ω (onto (askBy .h Big.y) (readAll (reg2 G).y0 (reg2 G).toReg.pts)) _ :=
    gives_onto (O := fun x => (Ω (.h x)).y) (f := askBy .h Big.y) (O' := Ω) (fun _ => rfl) (gives_readAll ..)
  have g2 : Gives Ω (onto (askBy .ro id) (readAll (reg2 G).snd.y0 (reg2 G).snd.pts)) _ :=
    gives_onto (O := fun c => Ω (.ro c)) (f := askBy .ro id) (O' := Ω) (fun _ => rfl) (gives_readAll ..)
  rw [both, under_bind, gives_under g1, under_bind, gives_under g2, game_born, under_coin]
  refine Eq.trans (E_congr _ fun pad => ?_) (under_coin ..).symm
  rw [modelQ, under_bind, gives_under (gives_onto (gives_askE Ω E pad) (gives_readAll ..))]
  refine close_eq _ _ _ _ _ _ fun st x Φ => ?_
  have a := born_red (code := code) (room := room) (W := W) (U := U) (fits (E := E) (pad := pad) (G := G) Ω) st Φ A hA .init x G.v0
  rw [Reg.nrm_v0, Rat.one_mul, Rat.one_mul] at a
  exact a.symm
theorem both_eq (φ : Bool × CT → Rat) : runP (both U L A E code room W) (fun r => φ (r.1, r.2.1.ro)) =
    ((readAll (reg2 G).y0 (reg2 G).toReg.pts).run (lazy (univ Y)) []).E fun u =>
      (((stored' (kstep L.k) codec L.r (game U L A E code room W u.1) u.2).den id).run (lazy (univ Big)) []).E fun r => φ (r.1.1, r.1.2.ro) := by
  unfold runP both
  rw [E_run_bind]
  refine read_sm (t₀ := []) (fun _ _ => Pt.h.inj) E_bigY (fun h t τ a => ?_) _ [] [] ⟨fun _ => rfl, fun _ _ => rfl⟩
  rw [den_run (Φ := fun r => φ (r.1, r.2.ro)), E_run_bind, E_run_bind]
  refine read_sm (t₀ := t) (fun _ _ => Pt.ro.inj) (fun _ => rfl) (fun g t' M b => ?_) _ t []
    ⟨fun c => by rw [a.2 _ (fun _ e => Pt.noConfusion e)]; rfl, fun _ _ => rfl⟩
  exact via2 codec L.k L.r _ _ (fun _ _ _ _ _ _ => rfl) _ ({}, {}) t' τ M ⟨fun x => by rw [b.2 _ (fun _ e => Pt.noConfusion e)]; exact a.1 x,
    fun c => (b.1 c).trans (Option.map_id_apply ..), nofun, fun p => by rw [b.2 _ (fun _ e => Pt.noConfusion e), a.2 _ (fun _ e => Pt.noConfusion e)]; rfl,
    fun p => by rw [b.2 _ (fun _ e => Pt.noConfusion e), a.2 _ (fun _ e => Pt.noConfusion e)]; rfl, rfl⟩
theorem twoVal_eq (φ : Bool × CT → Rat) : twoVal code room W U L A φ = S2.around (reg2 G) fun E h τ =>
    (((stored' (kstep L.k) codec L.r (game U L A E code room W h) τ).den id).run (lazy (univ Big)) []).E fun r => φ (r.1.1, r.1.2.ro) := by
  unfold twoVal
  refine congrArg (S2.around (reg2 G)) (funext fun E => funext fun h => funext fun τ => ?_)
  exact (congrArg (fun T : QP _ _ _ _ => ((T.den id).run (lazy (univ Big)) []).E fun r => φ r.1) (shut_map (st := kstep L.k) _ _ _)).trans
    (by rw [den_map, E_run_map]; rfl)
end Two

theorem two_le (U : Setup) (L : Lim) (A : QAdv G) (hA : Plain A) :
    (envLaw.E fun E => Orc.goodPads.E fun pad => runP (modelQ code room W U E pad L A) fun r => ind r.1 + ind (decide (Coll r.2.1.ro))) ≤
      twoVal code room W U L A fun r => ind r.1 + ind (decide (Coll r.2)) := by
  rw [Two.twoVal_eq]
  exact E_mono _ fun E => Rat.le_trans (Rat.le_trans (good_le fun _ => E_nonneg _ fun _ => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _))
      (Two.to_both U L A E hA _))
    (le_of_eq' (Two.both_eq U L A E fun r => ind r.1 + ind (decide (Coll r.2))))
theorem game_leQ {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad} {L : Lim} (hR : Refines code room Rep) (hE : envLaw.Supp E)
    (hp : Orc.goodPads.Supp pad) (A : QAdv G) (h1 : A.Budget Cmd.isCall 0 L.n) (h2 : A.Budget Cmd.isMake 0 L.k)
    (h3 : A.Budget Cmd.isKeyRun 0 L.r) (h4 : A.Budget Cmd.isKeygen 0 L.g) :
    runP (gameP code W E pad (A.den asXof)) ind ≤
      runP (modelQ code room W (setup W hW) E pad L A) fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  have g := Two.gives_readAll (oracleOf Ω E pad) G.y0 G.pts
  rw [modelQ, under_bind, gives_under (gives_onto (gives_askE Ω E pad) g), gameP, QP.den, via_bind, bind_bind, under_bind,
    gives_under (Two.lift_gives g _)]
  exact game_under hR hE hp _ (Two.born_budget _ h1 _) (Two.born_budget _ h2 _) (Two.born_budget _ h3 _) (Two.born_budget _ h4 _) Ω
theorem two_split (U : Setup) (L : Lim) (A : QAdv G) {qH q qR qM qA : Nat} (h : S2.Within2 (advQ code room W U A) qH q qR qM qA) :
    twoVal code room W U L A (fun r => ind r.1 + ind (decide (Coll r.2))) ≤
      S2.qsucc (Borne U) codec U L.cap ⟨L.n, L.k, L.r⟩ false (advQ code room W U A) (rforged (SG.Spent U L.g)) +
        4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 := by
  have one : ∀ E t τ, (((Two.stored' (kstep L.k) codec L.r (Two.game U L A E code room W t) τ).den id).run (lazy (univ Big)) []).E
      (fun r => ind r.1.1 + ind (decide (Coll r.1.2.ro))) ≤
      Q.val (univ Big) [] (S2.realU codec L.k L.r (Two.game U L A E code room W t) { τ := τ }) +
        4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 := fun E t τ => by
    have c := S2.hopCountQ K (reg2 G) (Borne U) U L.cap ⟨L.n, L.k, L.r⟩ false _ _ (rforged (SG.Spent U L.g)) (SK.onlyH_forged _) _ _ _ _ _ h E t
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (Two.coll_leQ _ _ _ c.1 c.2.2.1 τ)) (Rat.add_le_add_right.2 (le_of_eq' ?_))
    refine Eq.trans ?_ (congrArg (Q.val (univ Big) []) (Two.shut_map (st := kstep L.k) _ Prod.fst _)).symm
    unfold Q.val Dist.Pr
    rw [Two.den_map, E_run_map]
    rfl
  generalize hc : 4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 = c at one
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)) (by decide +kernel))
  rw [Two.twoVal_eq]
  unfold S2.qsucc S2.around
  refine Rat.le_trans (E_mono _ fun E => Rat.le_trans (E_mono _ fun u => one E u.1 u.2) (Rat.le_trans (le_of_eq' (E_add ..))
    (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)))) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
end Threshold.Moulin.ByRun
