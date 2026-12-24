import Frm.ArrRows
import Frm.EvLat
namespace Frm.Arr
open Skel Comp Lean.Grind Frm.Ev
variable {K S O Ct M Pr Pb HX HY : Type} [CommRing K] [Mod K O] [Mod K S]

/-- **Lattice decryption with flooding in several coordinates and a sound guard**, depth one. -/
theorem lat_pick {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a) (n : Nat)
    (L : Lat S O Ct M Pr Pb HX HY) (hL : L.Linear K) (hs : (L.gev K).Sound) (who : Pb → Option (List (Fin a.N)))
    (mk : List (Fin a.N) → Pb) (E : Env a K (S × O) O) {uY : List HY} (hU : uY ≠ []) : let N := L.gev K
    Gives a hf w E (N.prg who 0) uY (N.src mk n) (n * (L.bs.length * (L.b / L.B)))
      (Std.simStd (N.prg who 0) (target a w) mk some n N.sim) (N.alg.res (target a w) true uY) :=
  gives hv ⟨ho.symm, fun _ _ _ _ _ _ => rfl, fun s p m vs => all_std (L.lin K who hL s p m vs), rfl⟩
    (L.realizes K who (target a w) mk n hs hU 0 0)
/-- **Any guard, on the dealer**: the probability that an input with a large error passes the guard in the single-party game is added. -/
theorem lat_guarded {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a) (n : Nat)
    (L : Lat S O Ct M Pr Pb HX HY) (hL : L.Linear K) (who : Pb → Option (List (Fin a.N))) (mk : List (Fin a.N) → Pb)
    (E : Env a K (S × O) O) {uY : List HY} (hU : uY ≠ []) {u : List (S × O)} (hn : u.Nodup) (hm : ∀ x, x ∈ u)
    (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam) {α : Type} : let N := L.gev K
    let p := Dl.onDealer w E (N.src mk n) (Dl.stdBorn ..) (N.prg who 0) uY u (fun e => (hf e).elim) fun e => (hf e).elim
    ∀ T : Prog _ _ α, let T' := (Std.simStd (N.prg who 0) (target a w) mk some n N.sim).absorb (p.σ.absorb T)
    Close (err a E 0 + n * L.err + Std.unsound N.alg uY (Std.Passes N.good) (Std.toAsk T')) (T.out p.R.sys)
      (T'.out (N.alg.res (target a w) true uY).sys) := fun T =>
  ((((Dl.arrangement_dealt (Γ := (L.gev K).prg who 0) w E _ _ hv
    ⟨ho.symm, fun _ _ _ _ _ _ => rfl, fun s p m vs => all_std (L.lin K who hL s p m vs), rfl⟩
    hn hm hV _ (fun e => (hf e).elim) (fun e => (hf e).elim) α T).congr (fun _ => rfl) (out_absorb _ _ T)).trans
    (Std.sim_but (F := (L.gev K).alg) _ 0 n hU L.err_nn ((L.gev K).shape who 0)
      ((L.gev K).outSimBut L.err_nn (L.flood K) (fun _ _ z => ⟨rfl, z⟩) who 0 mk uY) _)).mono Std.ar_e).mono
    (Rat.add_le_add_left.2 (Std.strays_le_unsound _ _ _ uY _ _))

end Frm.Arr
