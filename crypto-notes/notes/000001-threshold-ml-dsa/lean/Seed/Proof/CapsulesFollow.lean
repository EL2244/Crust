import Seed.Proof.CapsulesIdeal
/-! # The two worlds with real capsules follow one ideal game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Hide
variable {F S U V P K Y Sd Cn EK DK C : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)

/-- The draws of the ideal game with real capsules: the ideal game's, and the key seeds and coins. -/
abbrev Om (p : Setup F S U V P) (K Y Sd Cn : Type) := More p K Y × Seeds F S P Sd Cn

/-- The answers of the game with real capsules. -/
def rrep (b : Bool) : Tree.Rep (Om p K Y Sd Cn) (p.RCall K C) (RCall.Reply Y Sd Cn EK) :=
  fun zt xs x => rReply (kem := kem) b (zt.1.ω, zt.2) (rafter (x :: xs)) x

/-- The answers of the ideal game with real capsules. -/
def idealR : Tree.Rep (Om p K Y Sd Cn) (p.RCall K C) (RCall.Reply Y Sd Cn EK) := fun zt xs x =>
  match x with
  | .game (.fix ..) => none
  | .game (.secret n) =>
      if Known (rafter (.game (.secret n) :: xs)).1 n then some (fullSec kem zt.2 zt.1 n) else none
  | .game y => ideal false (lift kem zt.2 zt.1) (trs kem zt.2 xs) y
  | .fix s X => ideal false (lift kem zt.2 zt.1) (trs kem zt.2 xs) (.fix s (trFix kem zt.2 s X))
  | .capsule s j h => (cap p kem zt.2 s j h).1
  | .kemSeed a => if a ∈ (rafter (.kemSeed a :: xs)).1.corrupt then some (zt.2.1 a) else none
  | .publicKey a => (kem.keygen (zt.2.1 a)).1
  | .coins s j h => if h ∈ (rafter (.coins s j h :: xs)).1.exposed s then some (zt.2.2 s j h) else none

def GoodR (b : Bool) (zt : Om p K Y Sd Cn) (xs : List (p.RCall K C)) : Prop :=
  NoFail p kem zt.2 ∧ NoEarlyB (lift kem zt.2 zt.1) (trs kem zt.2 xs) ∧
    (b = true → NoHead (lift kem zt.2 zt.1) (trs kem zt.2 xs))

/-- The map of the draws on the path bs of the ideal game. -/
def Psi (b : Bool) (bs : List (p.Call K)) (w : More p K Y) : More p K Y :=
  if b then swap (trade (after bs) w) else swap w

theorem secret_Psi (b : Bool) (bs : List (p.Call K)) (w : More p K Y) : (Psi b bs w).ω.secret = w.ω.secret := by
  unfold Psi; split_ifs <;> rfl

theorem Psi_injective (h0 : ∀ s, 0 ∉ p.committee s) (b : Bool) (bs : List (p.Call K)) :
    Function.Injective (Psi (p := p) (K := K) (Y := Y) b bs) := by
  unfold Psi
  cases b
  · exact swap_injective
  · exact swap_injective.comp (Function.LeftInverse.injective fun z => trade_trade z h0 bs)

theorem lift_secret (t : Seeds F S P Sd Cn) (z : More p K Y) : (lift kem t z).ω.secret = liftSec kem t z := rfl

def Phi (b : Bool) (xs : List (p.RCall K C)) (zt : Om p K Y Sd Cn) : Om p K Y Sd Cn :=
  (keep zt.1 (Psi b (trs kem zt.2 xs) (lift kem zt.2 zt.1)), zt.2)

theorem Phi_injective (h0 : ∀ s, 0 ∉ p.committee s) (b : Bool) (xs : List (p.RCall K C)) :
    Function.Injective (Phi (K := K) (Y := Y) kem b xs) := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  simp only [Phi, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hs : z.ω.secret = z'.ω.secret := by
    have := congrArg (fun w : More p K Y => w.ω.secret) h1
    exact this
  have hl : liftSec kem t z = liftSec kem t z' := by
    funext n; cases n <;> simp [liftSec, hs]
  have hW : Psi b (trs kem t xs) (lift kem t z) = Psi b (trs kem t xs) (lift kem t z') := by
    have a : ∀ w : More p K Y, w = { keep z w with ω := { (keep z w).ω with secret := w.ω.secret } } := fun _ => rfl
    have b' : ∀ w : More p K Y, w = { keep z' w with ω := { (keep z' w).ω with secret := w.ω.secret } } := fun _ => rfl
    rw [a (Psi b _ (lift kem t z)), b' (Psi b _ (lift kem t z')), h1, secret_Psi, secret_Psi, lift_secret, lift_secret, hl]
  have hz : lift kem t z = lift kem t z' := Psi_injective h0 b _ hW
  have e : ∀ w : More p K Y, w = { lift kem t w with ω := { (lift kem t w).ω with secret := w.ω.secret } } := fun _ => rfl
  rw [e z, e z', hz, hs]

theorem rep_after {t : Seeds F S P Sd Cn} {x : p.RCall K C} {y : p.Call K} (hx : tr kem t x = some y) (b : Bool)
    (ω : p.Draws K Y) (ys : List (p.RCall K C)) :
    rep b ω (trs kem t ys) y = reply (lower kem t (rafter (x :: ys))) b ω y := by
  unfold rep
  rw [← (after_trs kem t (x :: ys)).1, show trs kem t (x :: ys) = y :: trs kem t ys by simp [trs, hx]]

theorem Phi_follows (h0 : ∀ s, 0 ∉ p.committee s) (b : Bool) (xs : List (p.RCall K C)) (zt : Om p K Y Sd Cn)
    (hg : GoodR kem b zt xs) (x : p.RCall K C) (ys : List (p.RCall K C)) (hs : x :: ys <:+ xs) :
    rrep kem b (Phi kem b xs zt) ys x = idealR kem zt ys x := by
  obtain ⟨z, t⟩ := zt
  obtain ⟨hf, he, hh⟩ := hg
  set w := lift kem t z
  set W := Psi b (trs kem t xs) w
  have hWs : W.ω.secret = liftSec kem t z := by rw [secret_Psi]; rfl
  -- the base step
  have base : ∀ y, tr kem t x = some y → rep b W.ω (trs kem t ys) y = ideal false w (trs kem t ys) y := by
    intro y hy
    have hsuf : y :: trs kem t ys <:+ trs kem t xs := by
      have := trs_suffix kem t hs; rwa [trs, List.filterMap_cons_some hy] at this
    have ne : ¬ EarlyV w (after (y :: trs kem t ys)) y := he y _ hsuf
    cases b with
    | false => exact rep_swapV false w ne
    | true =>
      show rep true (swap (trade (after (trs kem t xs)) w)).ω _ y = _
      rw [rep_swapV true _ ((earlyV_trade _ _ w y).not.2 ne)]
      exact ideal_trade w h0 (trs kem t xs) (hh rfl) hsuf
  have hp := (after_trs kem t (x :: ys)).2
  have real : realize p kem ((keep z W).ω, t) = { W.ω with secret := (realize p kem ((keep z W).ω, t)).secret } := rfl
  have near : Near W.ω (realize p kem ((keep z W).ω, t)) := by
    rw [real]
    refine near_of h0 (fun a => ?_) (fun s j k hin => ?_)
    · simp [realize, keep, hWs, liftSec]
    · simp [realize, capsuleOf, hWs, liftSec, hin, cap]
  have quiet : ∀ y, Quiet y → tr kem t x = some y →
      reply (rafter (x :: ys)).1 b (realize p kem ((keep z W).ω, t)) y = ideal false w (trs kem t ys) y := by
    intro y hq hy
    rw [reply_lower kem t hp b _ hq, near.reply _ b hq, ← rep_after kem hy]
    exact base y hy
  show rReply b ((keep z W).ω, t) (rafter (x :: ys)) x = idealR kem (z, t) ys x
  cases x with
  | game y =>
    cases y with
    | fix s X => rfl
    | secret n =>
      show (if Known (rafter _).1 n then some ((realize p kem ((keep z W).ω, t)).secret n) else none) = _
      simp only [idealR]
      congr 2
    | vote s v j =>
      show rVote _ _ _ s v j = _
      rw [vote_faithful kem ((keep z W).ω, t) hf (rinv kem t _), vote_real kem t h0 hf b ((after_trs kem t _).1 ▸ inv _) W z hWs, ← rep_after kem rfl]
      exact base _ rfl
    | hashKey s v j k κ =>
      show (realize p kem ((keep z W).ω, t)).key s v j k κ = _
      rw [show (realize p kem ((keep z W).ω, t)).key s v j k κ = rep b W.ω (trs kem t ys) (.hashKey s v j k κ) from rfl]
      exact base _ rfl
    | hashPad s v j k kk =>
      show (realize p kem ((keep z W).ω, t)).pad s v j k kk = _
      rw [show (realize p kem ((keep z W).ω, t)).pad s v j k kk = rep b W.ω (trs kem t ys) (.hashPad s v j k kk) from rfl]
      exact base _ rfl
    | hashSeed => exact quiet _ (by trivial) rfl
    | corrupt => exact quiet _ (by trivial) rfl
    | inspect => exact quiet _ (by trivial) rfl
    | deal => exact quiet _ (by trivial) rfl
    | erase => exact quiet _ (by trivial) rfl
    | tail => exact quiet _ (by trivial) rfl
    | testSeed => exact quiet _ (by trivial) rfl
    | testTail => exact quiet _ (by trivial) rfl
  | fix s X =>
    show reply (rafter _).1 b (realize p kem ((keep z W).ω, t)) (.fix s (shape X)) = _
    rw [reply_fix_arg _ b _ s (shape X) (trFix kem t s X)]
    exact quiet _ (by trivial) rfl
  | _ => rfl

theorem follows_R (h0 : ∀ s, 0 ∉ p.committee s) (b : Bool) :
    Tree.Follows (rrep (p := p) (Y := Y) (C := C) kem b) (idealR kem) (GoodR kem true) := fun xs =>
  ⟨Phi kem b xs, Phi_injective kem h0 b xs, fun zt hg => Phi_follows kem h0 b xs zt ⟨hg.1, hg.2.1, fun _ => hg.2.2 rfl⟩⟩
end Seed.Setup.Caps
