import Moulin.JSim
import SpongeJoin.JStep
import SpongeJoin.JBorne
/-! What depends on ML-KEM or on the pad in Moulin/JSim, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical Orc
variable [Kit]

theorem playR_bind {α β : Type} (cd : Codec) (L : Lim) (U : Setup) (E : Env) (T : RC α) (f : α → RC β) (t : RWorld K) (b : BK) :
    playR cd L U E (T.bind f) t b = (playR cd L U E T t b).bind fun r => playR cd L U E (f r.1.1) r.1.2 r.2 := by
  unfold playR; rw [via_bind, via_bind]
theorem liftB_gives {α : Type} {Ω : Pt → Big} (cd : Codec) (nk cm : Nat) {T : Prog Bytes Y α} {a : α} (h : Gives (fun x => (Ω (.h x)).y) T a)
    (b : BK) : ∃ b', Gives Ω ((liftB (K := K) T).via (boxP cd nk cm) b) (a, b') := by
  induction T generalizing b with
  | ret x => cases h; exact ⟨b, rfl⟩
  | ask x k ih => exact ih _ h _
  | coin d k ih => exact h.elim

variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Tbl}
  {Ω : Pt → Big} {L : Lim}
section
variable (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Tuned Ω E pad)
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

theorem end_le (hE : envLaw.Supp E) (hp : Tuned Ω E pad) {w s t b gs fs u}
    (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u) (o : Forgery) :
    (under Ω (onto (askE E pad) (won (codeMachine code) W w Orc.strict o))).E ind ≤
      (under Ω ((if Borne (setup W hW) t then rforged (RSigned (setup W hW)) E (forgery o s) t else .ret false).via (boxP codec L.k L.r) b)).E
        hit := by
  have z : ∀ r : Bool × BK, 0 ≤ hit r := fun r => ind_nonneg _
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
        hit := fun hc => by
      rw [show (Prog.ret false : BP K Bool).via (boxP codec L.k L.r) b = .ret (false, b) from rfl, under_ret, hit, decide_eq_true hc]
      exact one _
    split
    · unfold rforged
      rw [if_pos ⟨k1, fun hs => c.2.2 (k2 ▸ signed h hs)⟩]
      rw [← k2] at hv
      obtain ⟨b', g⟩ := liftB_gives codec L.k L.r (strict_gives Ω hE hp _ _ _ hv e) b
      rw [show (forgery o s).2.1 = o.2.1.nat from rfl, show (forgery o s).2.2 = o.2.2.nat from rfl, gives_under g]
      exact one _
    · next hb => exact lose (Classical.byContradiction fun hc => hb (borne h hc c.1))
  · exact Rat.le_trans (le_of_eq' (under_ret Ω false ind)) (E_nonneg _ z)

theorem playR_ret {α : Type} (cd : Codec) (U : Setup) (a : α) (t : RWorld K) (b : BK) : playR cd L U E (.ret a) t b = .ret ((a, t), b) := rfl
end Threshold.Moulin.Ora
