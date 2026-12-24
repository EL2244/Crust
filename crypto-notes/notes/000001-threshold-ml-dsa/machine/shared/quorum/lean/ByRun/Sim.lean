import ByRun.Join
import Model.SG.Spent
/-! The join, with the count of places at the end. -/
namespace Threshold.Moulin.ByRun
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical Orc

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim}
section
variable (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
include hR hE hp
theorem sim_run {α : Type} (f : α × World Lang.Store → Rat) (f' : ((α × Shadow) × RWorld K) × BK → Rat)
    (hf : ∀ a w s t b gs fs u, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u → u.g ≤ L.g →
      f (a, w) ≤ f' (((a, s), t), b))
    (A : Prog (Cmd XQ) Threshold.Ans α) : ∀ w s t b gs fs u, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u →
    ∀ n k r g, A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    u.n + n ≤ L.n → u.k + k ≤ L.k → u.r + r ≤ L.r → u.g + g ≤ L.g →
    (under Ω (A.via (stepP code W E pad) w)).E f ≤
      (under Ω (playR codec L (setup W hW) E (A.via (red code room W (setup W hW) E pad) s) t b)).E f' := by
  induction A with
  | ret a =>
    intro w s t b gs fs u h _ _ _ _ _ _ _ _ _ _ _ l
    exact Rat.le_trans (le_of_eq' (under_ret ..)) (Rat.le_trans (hf a w s t b gs fs u h (by omega)) (le_of_eq' (under_ret Ω (((a, s), t), b) f').symm))
  | ask c F ih =>
    intro w s t b gs fs u h n k r g h1 h2 h3 h4 l1 l2 l3 l4
    have a1 := h1.1; have a2 := h2.1; have a3 := h3.1; have a4 := h4.1
    obtain ⟨a, w', s', t', b', gs', fs', g1, g2, h'⟩ := follows (L := L) hR hE hp h c (by simp only [Lim.add, Lim.le]; omega)
    simp only [via]
    rw [playR_bind, under_bind, under_bind, gives_under g1, gives_under g2]
    exact ih a w' s' t' b' gs' fs' _ h' _ _ _ _ (h1.2 a) (h2.2 a) (h3.2 a) (h4.2 a) (by simp only [Lim.add]; omega)
      (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega) (by simp only [Lim.add]; omega)
  | coin d F ih =>
    intro w s t b gs fs u h n k r g h1 h2 h3 h4 l1 l2 l3 l4
    simp only [via, playR]
    rw [under_coin, under_coin]
    exact E_mono_supp fun x hx => ih x w s t b gs fs u h n k r g (h1 x hx) (h2 x hx) (h3 x hx) (h4 x hx) l1 l2 l3 l4
end

noncomputable def model (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (L : Lim)
    (A : Adv XQ) (E : Env) (pad : Orc.Pad) : BP K Bool :=
  rprog U L.cap L.n false (Borne U) (fun E => (A.via (red code room W U E pad) .init).map fun r => forgery r.1 r.2) (rforged (SG.Spent U L.g)) E

theorem model_eq (U : Setup) (A : Adv XQ) : (model code room W U L A E pad).via (boxP codec L.k L.r) ({}, {}) =
    (playR codec L U E ((A.via (red code room W U E pad) .init).bind fun r => .ret (forgery r.1 r.2)) {} ({}, {})).bind
      fun r => (if Borne U r.1.2 then rforged (SG.Spent U L.g) E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2 := by
  unfold model rprog playR Prog.map
  rw [via_bind]
theorem game_under (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A : Adv XQ) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) (Ω : Pt → Big) :
    (under Ω (gameP code W E pad A)).E ind ≤ (under Ω ((model code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))).E
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  rw [model_eq, gameP, under_bind, under_bind, playR_bind, under_bind]
  simp only [playR_ret, under_ret]
  refine sim_run (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w s t b gs fs u h l => ?_) A (start _) .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩
    rel_init L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _))
  exact SG.spent_pos (h.few (Nat.le_trans h.counts.2.2.2.2.2.2 l)) ▸ end_le hE hp h o
theorem game_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A : Adv XQ) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP (gameP code W E pad A) ind ≤ runP ((model code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := runP_le _ _ _ _ (game_under hR hE hp A h1 h2 h3 h4)
end Threshold.Moulin.ByRun
