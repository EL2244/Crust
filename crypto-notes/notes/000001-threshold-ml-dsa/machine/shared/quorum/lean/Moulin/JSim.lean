import Moulin.JStep
import Moulin.JBorne
/-! The game on the code is covered by the model, up to collisions. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical Orc

theorem via_bind {C B Q A α β τ : Type} (st : τ → C → Prog Q A (B × τ)) (T : Prog C B α) (k : α → Prog C B β) (t : τ) :
    (T.bind k).via st t = (T.via st t).bind fun r => (k r.1).via st r.2 := by
  induction T generalizing t with
  | ret a => rfl
  | ask q f ih => simp only [Prog.bind, via, ih, bind_bind]
  | coin d f ih => simp only [Prog.bind, via, ih]
theorem playR_bind {α β : Type} (cd : Codec) (L : Lim) (U : Setup) (E : Env) (T : RC α) (f : α → RC β) (t : RWorld K) (b : BK) :
    playR cd L U E (T.bind f) t b = (playR cd L U E T t b).bind fun r => playR cd L U E (f r.1.1) r.1.2 r.2 := by
  unfold playR; rw [via_bind, via_bind]
theorem runP_le {α β : Type} (T : PP α) (T' : PP β) (g : α → Rat) (g' : β → Rat) (h : ∀ Ω, (under Ω T).E g ≤ (under Ω T').E g') :
    runP T g ≤ runP T' g' :=
  lazy_le_of_under (uY := univ Big) (E2E.PF.univ_ne (α := Big) (h := ⟨(fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)⟩)) T T' [] g g'
    fun Ω _ => h Ω
theorem liftB_gives {α : Type} {Ω : Pt → Big} (cd : Codec) (nk cm : Nat) {T : Prog Bytes Y α} {a : α} (h : Gives (fun x => (Ω (.h x)).y) T a)
    (b : BK) : ∃ b', Gives Ω ((liftB (K := K) T).via (boxP cd nk cm) b) (a, b') := by
  induction T generalizing b with
  | ret x => cases h; exact ⟨b, rfl⟩
  | ask x k ih => exact ih _ h _
  | coin d k ih => exact h.elim

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad}
  {Ω : Pt → Big} {L : Lim}
section
variable (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
include hR hE hp
theorem follows {w s t b gs fs u} (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (c : Cmd XQ)
    (hu : (u.add c).le L) : Follows code room Rep W hW E pad Ω w s t b u L c := by
  cases c with
  | xof p => exact step_xof hR hE hp h p
  | make p => exact step_make hR hE hp h p hu
  | claim p ek => exact step_claim hR hE hp h p ek
  | start p e other x y inp coins => exact step_start hR hE hp h p e other x y inp coins hu
  | call n e inp msg => exact step_call hR hE hp h n e inp msg hu
  | copy n kg => exact step_copy hR hE hp h n kg hu
  | hear p inp => exact follows_hear hR hE hp h p inp

theorem sim_run {α : Type} (f : α × World Lang.Store → Rat) (f' : ((α × Shadow) × RWorld K) × BK → Rat)
    (hf : ∀ a w s t b gs fs u, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u → f (a, w) ≤ f' (((a, s), t), b))
    (A : Prog (Cmd XQ) Threshold.Ans α) : ∀ w s t b gs fs u, Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u →
    ∀ n k r g, A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    u.n + n ≤ L.n → u.k + k ≤ L.k → u.r + r ≤ L.r → u.g + g ≤ L.g →
    (under Ω (A.via (stepP code W E pad) w)).E f ≤
      (under Ω (playR codec L (setup W hW) E (A.via (red code room W (setup W hW) E pad) s) t b)).E f' := by
  induction A with
  | ret a =>
    intro w s t b gs fs u h _ _ _ _ _ _ _ _ _ _ _ _
    exact Rat.le_trans (le_of_eq' (under_ret ..)) (Rat.le_trans (hf a w s t b gs fs u h) (le_of_eq' (under_ret Ω (((a, s), t), b) f').symm))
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

theorem rel_init : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) (start _) .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩ where
  shadow := ⟨rfl, fun _ => rfl, rfl, rfl⟩
  flag := rfl
  good := ⟨nofun, nofun⟩
  made := nofun
  claimed := fun _ _ => ⟨nofun, fun _ => rfl⟩
  files := ⟨rfl, nofun⟩
  disk := fun _ _ => ⟨rfl, nofun⟩
  size := ⟨rfl, rfl, rfl⟩
  procs := nofun
  inj := nofun
  keys := nofun
  log := nofun
  counts := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- The game of the model for one pad. -/
noncomputable def model (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (U : Setup) (L : Lim)
    (A : Adv XQ) (E : Env) (pad : Orc.Pad) : BP K Bool :=
  rprog U L.cap L.n false (Borne U) (fun E => (A.via (red code room W U E pad) .init).map fun r => forgery r.1 r.2) (rforged (RSigned U)) E

theorem end_le (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) {w s t b gs fs u}
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (o : Forgery) :
    (under Ω (onto (askE E pad) (won (codeMachine code) W w Orc.strict o))).E ind ≤
      (under Ω ((if Borne (setup W hW) t then rforged (RSigned (setup W hW)) E (forgery o s) t else .ret false).via (boxP codec L.k L.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have z : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  simp only [won, h.flag, Bool.false_eq_true, if_false]
  split
  · next c =>
    obtain ⟨v, hv⟩ := (show NoCoin (Orc.strict o.1.nat o.2.1.nat o.2.2.nat) from
      (verify_noCoin ..).bind fun _ => trivial).gives (oracleOf Ω E pad)
    rw [gives_under (gives_onto (gives_askE Ω E pad) (hv.map _))]
    by_cases e : v = some false
    · subst e; exact Rat.le_trans (le_of_eq' rfl) (E_nonneg _ z)
    obtain ⟨k1, k2⟩ := born h c.2.1
    have one : ∀ x, ind x ≤ (1 : Rat) := fun x => (test_ind id x).2
    have lose : Coll b.1.ro → ind (v != some false) ≤ (under Ω ((Prog.ret false : BP K Bool).via (boxP codec L.k L.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := fun hc => by
      rw [show (Prog.ret false : BP K Bool).via (boxP codec L.k L.r) b = .ret (false, b) from rfl, under_ret, decide_eq_true hc]
      exact Rat.le_trans (one _) (by simp [ind])
    split
    · unfold rforged
      rw [if_pos ⟨k1, fun hs => c.2.2 (k2 ▸ signed h hs)⟩]
      rw [← k2] at hv
      obtain ⟨b', g⟩ := liftB_gives codec L.k L.r (strict_gives Ω hE hp _ _ _ hv e) b
      rw [show (forgery o s).2.1 = o.2.1.nat from rfl, show (forgery o s).2.2 = o.2.2.nat from rfl, gives_under g]
      have := ind_nonneg (decide (Coll b'.1.ro))
      have := one (v != some false)
      simp only [ind, if_true] at *
      grind
    · next hb => exact lose (Classical.byContradiction fun hc => hb (borne h hc c.1))
  · exact Rat.le_trans (le_of_eq' (under_ret Ω false ind)) (E_nonneg _ z)

theorem playR_ret {α : Type} (cd : Codec) (U : Setup) (a : α) (t : RWorld K) (b : BK) : playR cd L U E (.ret a) t b = .ret ((a, t), b) := rfl
theorem model_eq (U : Setup) (A : Adv XQ) : (model code room W U L A E pad).via (boxP codec L.k L.r) ({}, {}) =
    (playR codec L U E ((A.via (red code room W U E pad) .init).bind fun r => .ret (forgery r.1 r.2)) {} ({}, {})).bind
      fun r => (if Borne U r.1.2 then rforged (RSigned U) E r.1.1 r.1.2 else .ret false).via (boxP codec L.k L.r) r.2 := by
  unfold model rprog playR Prog.map
  rw [via_bind]
theorem game_under (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A : Adv XQ) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) (Ω : Pt → Big) :
    (under Ω (gameP code W E pad A)).E ind ≤ (under Ω ((model code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))).E
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  rw [model_eq, gameP, under_bind, under_bind, playR_bind, under_bind]
  simp only [playR_ret, under_ret]
  refine sim_run (hW := hW) (Ω := Ω) (L := L) hR hE hp _ _ (fun o w s t b gs fs u h => ?_) A (start _) .init {} ({}, {}) [] [] ⟨0, 0, 0, 0⟩
    rel_init L.n L.k L.r L.g h1 h2 h3 h4 (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _))
  exact end_le hE hp h o
theorem game_le (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (A : Adv XQ) (h1 : A.Budget Cmd.isCall L.n)
    (h2 : A.Budget Cmd.isMake L.k) (h3 : A.Budget Cmd.isKeyRun L.r) (h4 : A.Budget Cmd.isKeygen L.g) :
    runP (gameP code W E pad A) ind ≤ runP ((model code room W (setup W hW) L A E pad).via (boxP codec L.k L.r) ({}, {}))
      fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := runP_le _ _ _ _ (game_under hR hE hp A h1 h2 h3 h4)
end Threshold.Moulin
