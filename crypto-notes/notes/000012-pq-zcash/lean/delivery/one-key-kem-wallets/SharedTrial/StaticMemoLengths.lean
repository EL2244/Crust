import WalletProgram.StandardPrimitives
namespace LedgerRules.ChainCircuits.DefaultFormat
/-- entries and addresses of the one-key memo (vsDv) have the lengths of the eight-key memo (vsDf) -/
theorem wideOneKey (Ks) (Kd : PD W4) : (vsDv Kd).s.wide = 57 ∧ (vsDf Ks).s.wide = 57 ∧ (vsDv Kd).s.g = 49 ∧ (vsDv Kd).s.len = (vsDf Ks).s.len := ⟨rfl, rfl, rfl, rfl⟩
end LedgerRules.ChainCircuits.DefaultFormat
section
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable (h : Nat × Nat × Nat) (pin : W) (as : List String)
def rowOneKey : Branch W4 := { rowB (psN 8 2) pin with memo := [(vsN 3, true)] }
def dOneKey : Dial := { dialQuad (fun _ => .stdEight) (fun _ => h) 0 0 ⟨[(1, [(vsN 3, true)])], psN 8 2, 8⟩ with up := none, lim := { two := true, ev := 2 ^ 21 } }
def cfOneKey : Conf := { confOf (dOneKey h) as 0 with tb := ⟨[rowOneKey pin], ps1 (psN 8 2), 8⟩, dq := 4, fin := 100, au := auB }
abbrev xOneKey := xOf (cfOneKey h pin as) (rowOneKey pin)
theorem okBase : Table.ok ⟨[rowOneKey pin], ps1 (psN 8 2), 8⟩ = true := by
  simp [Table.ok, Branch.ok, tabOk, Table.dev, Branch.row, Table.tab, DefaultFormat.all, rowOneKey, rowB, vsN, vsDv, Vs.s, pdB, PD.s, psB]; decide
variable (ek : ∀ s j g, (dkM 0 [s, j, g] []).length = 48)
attribute [local irreducible] psN Par.chid opsQuadK FixedLane.start
theorem builtOneKey : Built (cfOneKey h pin as) (xOneKey h pin as) (Par.stdEight.chid 1) fun _ => h := by
  have b n : br (setup (cfOneKey h pin as) (xOneKey h pin as)) n = rowOneKey pin := rfl
  have s c : ((cfOneKey h pin as).d.sel c).P = .stdEight := rfl
  have o : (cfOneKey h pin as).d.o = opsQuadK 1 _ _ p12C := rfl
  have u : (cfOneKey h pin as).d.up = none := rfl
  refine ⟨⟨rfl, ?_, fun c => ?_, fun n => ?_, ?_⟩, o, ⟨rfl, (by decide : 32 - 12 ≤ 24)⟩, ?_, fun c => ?_, fun n => ?_⟩
  · rw [o]; exact opsQuad_num _ _ _ _
  · rw [s]; exact stdEight_ok
  · rw [b, s]; rfl
  · rw [s]; rfl
  · exact fun _ m => absurd (u.symm.trans m) (Option.some_ne_none _).symm
  · rw [s]; rfl
  · rw [b]; exact ⟨(by decide : 16 < 2 ^ 32), rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
theorem allOneKey : DefaultFormat.all (cfOneKey h pin as).tb.tab = [vsN 3] := rfl
theorem readyOneKey : Ready (cfOneKey h pin as) (xOneKey h pin as) (Par.stdEight.chid 1) fun _ => h :=
  ⟨builtOneKey h pin as, okBase pin, rfl, rfl, rfl, (by decide : 4 ≤ 6), rfl, fun _ => rfl, by rw [allOneKey]; exact fun _ m => mem_singleton.1 m ▸ .tail _ (.head _), key_lt⟩
include ek
theorem setOneKey : Set (cfOneKey h pin as) (xOneKey h pin as) (Par.stdEight.chid 1) fun _ => h :=
  ⟨readyOneKey h pin as, rfl, rfl, fun _ _ e => bne_iff_ne.1 (Bool.and_eq_true_iff.1 e).1, by
    rw [allOneKey]; exact forall_mem_singleton.2 ⟨(by decide : 0 < 49), fun _ _ => congrArg (· + 1) (ek _ _ _)⟩⟩
/-- six wallet games on this memo, for any history dials -/
theorem ends_oneKey (st) : ∀ g ∈ [Game.loss, .show, .keys, .consent, .once, .told], Meets (linkK (cfOneKey h pin as) (xOneKey h pin as) st).prog ((setOneKey h pin as ek).calls st) g := by
  simp only [forall_mem_cons]; exact ⟨loss_end _ st, show_end _ st, keys_end _ st, consent_end _ st, once_end _ st, told_end _ st, nofun⟩
omit ek in
theorem oneOneKey (z : h.1 ≠ 0 ∧ 0 < h.2.1 ∧ 1024 ≤ h.2.2) (m : 0 < kn as "feem" 1 ∧ kn as "feem" 1 ≤ 10 ^ 4) : OneRow (cfOneKey h pin as) (rowOneKey pin) h :=
  ⟨⟨_, rfl⟩, rfl, okBase pin, by simp [cfOneKey, Table.live, rowOneKey, rowB, vsN, vsDv, Vs.s, pdB, PD.s, psN, psB, PS.wide]; decide, rfl, rfl, (by decide : 4 ≤ 6), m, rfl, z, by decide⟩
/-- as std_games: at history dials (13, 8, R) with 1024 ≤ R, 0 < feem ≤ 10^4 and branch 1 on every lane, the net is Ok and Real, and the games are met -/
theorem games_oneKey {R} (r : 1024 ≤ R) (m : 0 < kn as "feem" 1 ∧ kn as "feem" 1 ≤ 10 ^ 4) (b : ∀ y, FixedLane.br y = 1) (st) : let cf := cfOneKey (13, 8, R) pin as; let X := xOneKey (13, 8, R) pin as
    (setup cf X).Ok ∧ (setup cf X).Real 1 (fun r => b3 ⟨r.toArray⟩) hh X.KG X.ask X.RX ∧ ∀ g ∈ [Game.loss, .show, .keys, .consent, .once, .told], Meets (linkK cf X st).prog ((setOneKey _ pin as ek).calls st) g :=
  have o := oneOneKey (13, 8, R) pin as ⟨nofun, Nat.succ_pos _, r⟩ m; ⟨setup_ok o b codH, setup_real' o b, ends_oneKey _ pin as ek st⟩
end WalletNet.PlanLaws
end
namespace WalletNet.Standard
open LedgerRules.HushGames PlanLaws
attribute [local instance] prims
/-- With BLAKE3 and the stand-in KEM, the premises of games_oneKey hold on the row of the scanning wallet, and no decapsulation fails. -/
theorem run_oneKey (pin st) : type_of% (games_oneKey pin rowB (fun _ _ _ => dk0 ..) (R := 16384) (by decide) (by decide +kernel) (fun _ => rfl) st) ∧
    ∀ v ik j m ad, (OnceLinks.Call.kemD v ik j m ad).fails (setup (cfOneKey (13, 8, 16384) pin rowB) (xOneKey (13, 8, 16384) pin rowB)) = false := by
  refine ⟨games_oneKey pin rowB (fun _ _ _ => dk0 ..) (by decide) (by decide +kernel) (fun _ => rfl) st, fun v ik j m ad => ?_⟩
  have a : LedgerRules.ChainCircuits.DefaultFormat.all (setup (cfOneKey (13, 8, 16384) pin rowB) (xOneKey (13, 8, 16384) pin rowB)).T.tab = [vsN 3] :=
    allOneKey (13, 8, 16384) pin rowB
  rw [OnceLinks.Call.fails, a, Bool.and_eq_false_imp, decide_eq_true_eq]
  intro h
  match v with
  | 0 => exact bne_eq_false_iff_eq.2 (dkem_ok _ _ _ _ h).1
  | _ + 1 => rfl
end WalletNet.Standard
#print axioms WalletNet.Standard.run_oneKey
#print axioms WalletNet.PlanLaws.games_oneKey
#print axioms WalletNet.PlanLaws.ends_oneKey
#print axioms LedgerRules.ChainCircuits.DefaultFormat.wideOneKey
