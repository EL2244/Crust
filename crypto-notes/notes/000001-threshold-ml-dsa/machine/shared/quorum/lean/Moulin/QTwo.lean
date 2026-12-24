import Moulin.QTwoC
import Moulin.JBudget
import Moulin.JUnbox
/-! The model on the meaning of the adversary is the game with two oracles in superposition. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist Skel.Q E2E E2E.RO Fields MM Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {W : Num → Com} {G : Reg XQ Y}

attribute [local irreducible] Orc.padLaw Orc.goodPads
namespace Two
variable (U : Setup) (L : Lim) (A : QAdv G) (E : Env)
/-- The game of the model on the table h of H. -/
noncomputable def game (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (h : Bytes → Y) :=
  S2.gameT (Borne U) U L.cap ⟨L.n, L.k, L.r⟩ false (advQ code room W U A) (rforged (RSigned U)) E h
/-- Both tables are read from the oracle on Pt, and the game runs on them. -/
noncomputable def both (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) : PP (Bool × BK) :=
  (onto (askBy .h Big.y) (readAll (reg2 G).y0 (reg2 G).toReg.pts)).bind fun h =>
    (onto (askBy .ro id) (readAll (reg2 G).snd.y0 (reg2 G).snd.pts)).bind fun g =>
      ((game U L A E code room W h).born g (reg2 G).snd.v0).via (boxP codec L.k L.r) ({}, {})
theorem game_born (h : Bytes → Y) (g : RCall → Big) (v : (reg2 G).snd.V) : (game U L A E code room W h).born g v = .coin Orc.padLaw fun pad =>
    ((((redQ code room W U E pad A .init).fixFst h).born g v).via (rctrl U L.cap E L.n false) {}).bind fun r =>
      if Borne U r.2 then rforged (RSigned U) E r.1 r.2 else .ret false := by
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
theorem advQ_within (U : Setup) (C : Nat) (hC : ∀ e, ∃ n, n < C ∧ (code e).cost = some n) (A : QAdv G) (q n : Nat)
    (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isCall 0 n) :
    S2.Within2 (advQ code room W U A) (q + C * n) q (q + C * n) (2 * n) n := fun E => by
  have key : ∀ {c : RCmd K → Nat} {a m x y : Nat}, Costs c a m → x + y ≤ a →
      (advQ code room W U A E).Budget c x y (a * q + (a * C + m) * n) := fun {_ a m _ _} h hx pad _ =>
    Two.redQ_budget (by omega) (red_budget h code room W U C hC E pad) ((hq.scale a).add (hn.scale (a * C + m))) _
  have z := Nat.le_refl 0
  have o := Nat.le_refl 1
  have zo := Nat.zero_le 1
  refine ⟨Two.mono2 (key (a := 1) (m := 0) ⟨fun _ => o, fun _ => zo, fun _ => z, fun _ _ => z, fun _ _ _ _ _ _ _ => z, fun _ => z,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).1, fun _ _ _ => z⟩ o) (by simp),
    fun pad _ => Two.redQ_budget o (fun _ _ => (S2.Emb.zero_bud _).mono (Nat.zero_le _)) hq _,
    Two.mono2 (key (a := 1) (m := 0) ⟨fun _ => zo, fun _ => o, fun _ => z, fun _ _ => z, fun _ _ _ _ _ _ _ => z, fun _ => z,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).2.1, fun _ _ _ => z⟩ zo) (by simp),
    Two.mono2 (key (a := 0) (m := 2) ⟨fun _ => z, fun _ => z, fun _ => Nat.le_succ 1, fun _ _ => Nat.le_succ 1,
      fun _ _ _ _ _ _ _ => Nat.le_refl 2, fun _ => Nat.le_succ 1, fun _ _ _ _ _ _ _ => (cmds_cost ..).2.2.1, fun _ _ _ => Nat.le_succ 1⟩ z) (by simp),
    Two.mono2 (key (a := 0) (m := 1) ⟨fun _ => z, fun _ => z, fun _ => zo, fun _ _ => zo, fun _ _ _ _ _ _ _ => o, fun _ => o,
      fun _ _ _ _ _ _ _ => (cmds_cost ..).2.2.2, fun _ _ _ => zo⟩ z) (by simp)⟩
end Threshold.Moulin
