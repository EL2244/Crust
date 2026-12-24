import Frm.SigInst
import Frm.PreMain
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- The signer reveals R = φ k first, and answers k + c x on a message that is chosen later. -/
def Sigma.shown : Pre.Two X (Pub Pt Y) Y In X HX HY where
  gen := S.gen
  pub x := .key (S.φ x)
  pre _ := (unif S.uX).map fun k => (S.φ k, k)
  fin x r k m := .ask (S.enc (S.φ x) r m) fun h => .ret (k + smul (S.chal h) x)
def simOne {Pb O : Type} (f : X → O) (_ : Nat) (_ : List Pb) (_ : In) (z : X) : Prog HX HY (List O) := .ret [f z]

theorem early_shape : Pre.Shape (early (Pt := Pt) S) 1 where
  once := rfl
  groups _ := rfl
  depth a p m vs h := by
    match vs, h with
    | _ :: _, _ => simp only [early]
  reads a p m vs := by
    simp only [early]
    split
    · intro y φ h v v' e; cases h; show (_, _) = (_, _); rw [e (a + 1) (by simp), e 0 (by simp)]
    · intro φ h; cases h
theorem early_sim (uY : List HY) : Pre.FinSim (early (Pt := Pt) S) S.shown (fun W r => .slot W (some r)) 1 uY
    (simOne fun z => (0, z)) 0 := fun k z g W m τ _ _ G _ => by
  simp only [Std.trace, early, Std.hbind, Sigma.shown, HP.prog, Std.two, simOne, Prog.bind, List.nil_append, Rat.add_zero]
  exact Rat.le_refl
/-- **No seed**: the ideal execution is the signer that reveals its commitments before the messages are chosen. -/
theorem early_realizes (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) :
    Realizes 0 (ideal (early S) P 0 uY (Pre.preSrc S.shown (fun W r => .slot W (some r)) n))
      (Pre.simPre (early S) P (fun W r => .slot W (some r)) n (simOne fun z => (0, z))) (Pre.preRes S.shown P uY) :=
  (Pre.pre_realizes P 0 n hY Rat.le_refl (early_shape S) (early_sim S uY)).mono (le_of_eq' (Rat.mul_zero _))

abbrev Pub2 (Pt Y : Type) := Y ⊕ (List Pt × Y × Y)
variable (enc₂ : Y → Y → Y → In → HX)
/-- D = φ d and E = φ e are public, ρ = H(y, D, E, m), c = H(y, D + ρ E, m). One opening: d + ρ e + c x. -/
def pair : Prg Pt (Pub2 Pt Y) In Nat (X × X) X HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [_, .inr w] => some w.1 | _ => none
  next a p m vs := match p, vs with
    | [.inl y, .inr w], [] => .ask (enc₂ y w.2.1 w.2.2 m) fun ρ => .ask (S.enc y (w.2.1 + smul (S.chal ρ) w.2.2) m) fun h =>
        .ret (some fun v => (v (a + 1)).1 + smul (S.chal ρ) (v (a + 1)).2 + smul (S.chal h) (v 0).1)
    | _, _ => .ret none
  o0 := 0
/-- The single-party signer with two nonces. -/
def Sigma.two : Pre.Two (X × X) (Pub2 Pt Y) (Y × Y) In X HX HY where
  gen := S.gen.map fun x => (x, 0)
  pub x := .inl (S.φ x.1)
  pre _ := (unif S.uX).bind fun d => (unif S.uX).map fun e => ((S.φ d, S.φ e), (d, e))
  fin x r k m := .ask (enc₂ (S.φ x.1) r.1 r.2 m) fun ρ => .ask (S.enc (S.φ x.1) (r.1 + smul (S.chal ρ) r.2) m) fun h =>
    .ret (k.1 + smul (S.chal ρ) k.2 + smul (S.chal h) x.1)
theorem pair_shape : Pre.Shape (pair (Pt := Pt) S enc₂) 1 where
  once := rfl
  groups _ := rfl
  depth a p m vs h := by
    match vs, h with
    | _ :: _, _ => simp only [pair]
  reads a p m vs := by
    simp only [pair]
    split
    · intro _ _ φ h v v' e; cases h; show _ + _ + _ = _ + _ + _; rw [e (a + 1) (by simp), e 0 (by simp)]
    · intro φ h; cases h
theorem pair_sim (uY : List HY) : Pre.FinSim (pair (Pt := Pt) S enc₂) (S.two enc₂) (fun W r => .inr (W, r)) 1 uY (simOne id) 0 :=
  fun k z g W m τ _ _ G _ => by
  simp only [Std.trace, pair, Std.hbind, Sigma.two, HP.prog, Std.two, simOne, Prog.bind, List.nil_append, Rat.add_zero, id]
  exact Rat.le_refl
/-- **Two joint nonces**: one opening realizes the single-party signer with two nonces, with no error. -/
theorem pair_realizes (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) :
    Realizes 0 (ideal (pair S enc₂) P (0, 0) uY (Pre.preSrc (S.two enc₂) (fun W r => .inr (W, r)) n))
      (Pre.simPre (pair S enc₂) P (fun W r => .inr (W, r)) n (simOne id)) (Pre.preRes (S.two enc₂) P uY) :=
  (Pre.pre_realizes P (0, 0) n hY Rat.le_refl (pair_shape S enc₂) (pair_sim S enc₂ uY)).mono
    (le_of_eq' (Rat.mul_zero _))

theorem toKo_budget (P : Pol Pt) (uY : List HY) (n : Nat) {T : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X)} {q : Nat}
    (h : Budget cH T q) (y : Y) : Budget (fun _ => 1) (toKo S P uY n T y) q := by
  have hb : ∀ (s : BSt Pt X Y In HX HY) x (w : HY × BSt Pt X Y In HX HY → An Pt X Y In HY × BSt Pt X Y In HX HY),
      Budget (fun _ => 1) ((hashB s x).map w) 1 := fun s x w => by
    unfold hashB; split
    · trivial
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  refine Nat.add_zero q ▸ Budget.bind (Budget.via (fun s c => ?_) h _) fun _ => trivial
  rcases c with (x | a | i) | (_ | ⟨i, g⟩ | ⟨a, m⟩ | ⟨a, m⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) | x
  · exact hb s x _
  · trivial
  · trivial
  · trivial
  · simp only [implB]; split <;> trivial
  · simp only [implB]; split <;> trivial
  · simp only [implB]; split
    · intro d _; dsimp only; split
      · trivial
      · exact budget_fail _ _
    · trivial
    · trivial
  · trivial
  · trivial
  · simp only [implB]; split
    · split
      · intro _ _ _ _; trivial
      · trivial
    · trivial
  · simp only [implB]; split <;> trivial
  · exact hb s x _

end Frm.Sig
