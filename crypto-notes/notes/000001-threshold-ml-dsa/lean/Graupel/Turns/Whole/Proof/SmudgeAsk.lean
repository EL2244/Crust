import Graupel.Turns.Whole.Proof.SmudgeBase
import Graupel.Turns.Whole.Proof.SmudgeLaw
/-! The steps of the game whose sums with tokens come from the box of smudging. -/
open Common Common.Hop
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Fix Part avg_under fin_on first_on first_under fix_comp multOf val_via val_yields yields_mult)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_pure val_sample)
open Graupel.Proof.Sign (Top Caps Name Public Yields)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (more armed plainX plainLock plainZ places_mono)
open Graupel.Turns (Token lockLength)
open Graupel.Turns.Whole (weight)
open scoped ENNReal
variable {α Y : Type} {E : Engine} {C : Caps} {S : Setup E} (R : Rosters S) (H : ℕ)

variable (law : (x : SumRequest tableSampler) → PMF x.Value) (κ : Keys E)
def answer (r : ℕ) (off : Party → S.Share) (P : Finset Party) (m : ℕ) (k : SmudgeStep) {n : ℕ}
    (v : (Party → S.Share) → Party → Fin n → ZQ) (y : Fin n → ℝ) : PMF (Fin n → ℤ) :=
  (law (ask (R.at r) R.most P m k (v (R.share (S.whole κ) r off)) (missing (R.at r) P v off) y)).map fun y i => (y i).2
def Fitting (r : ℕ) (off : Party → S.Share) (P : Finset Party) (m : ℕ) (k : SmudgeStep) {n : ℕ}
    (v : (Party → S.Share) → Party → Fin n → ZQ) (y : Fin n → ℝ) : Prop :=
  Fit (R.at r) R.most P m k (v (R.share (S.whole κ) r off)) (missing (R.at r) P v off) y
abbrev plain (h : Kept (With S Y)) : Kept Y := ⟨h.x, h.α, h.name, h.c, h.tk, h.y.1⟩
/-- The sum of the locks: the summed values, and the tokens of the parties in B. -/
def shut (P B : Finset Party) (tk : Party → Token #P) (f : Fin (lockLength #P) → ℤ) : LockShare :=
  spread (f ·) + ∑ j ∈ B, carried P j (tk j)
variable {R κ} (g : (z : Sign.Top) → z.Ans E) {T : Table E} {t : Tries (With S (Vec 5 Fq))} {c : SmudgeStep → ℕ} {τ : Name}
  {h : Kept (With S (Vec 5 Fq))} {r : ℕ} {off : Party → S.Share} (fits : Fits R)
theorem fitting_cut {P m k n n'} {v : (Party → S.Share) → Party → Fin n → ZQ} {y} (l : n' ≤ n) (hm : m ≤ modulus k)
    (f : Up.Held.Fit (R.at r) R.most P k (v (R.share (S.whole κ) r off)) (missing (R.at r) P v off) y) :
    Fitting R κ r off P m k (fun f j i => v f j (i.castLE l)) fun i => y (i.castLE l) := by
  have e : missing (R.at r) P (fun f j i => v f j (i.castLE l)) off = fun i => missing (R.at r) P v off (i.castLE l) :=
    funext fun i => by simp only [missing, Pi.sub_apply, Finset.sum_apply]
  unfold Fitting; rw [e]; exact Fit.cut l hm f
theorem fitting_lock {P m c o l'} (l : lockLength #P ≤ lockPlaces #P) (f : Up.Held.Fit (R.at r) R.most P .lock
    ((R.at r).ofLock P (R.share (S.whole κ) r off) m c) (missing (R.at r) P ((R.at r).ofLock P · m c) off) (plainLock κ o m l')) :
    Fitting R κ r off P (2 ^ 11) .lock (ofLock (R.at r) P · m c) (plainLock κ o m l') := by
  have e : (ofLock (R.at r) P · m c) = fun f j i => (R.at r).ofLock P f m c j (i.castLE l) := by
    funext f j i; simp only [ofLock, Setup.ofLock, Fin.val_castLE]
  have e' : plainLock κ o m l' = fun i : Fin (lockLength #P) => plainLock κ o m l' (i.castLE l) := by
    funext i; simp only [plainLock, Fin.val_castLE]
  have := fitting_cut (R := R) (m := 2 ^ 11) (v := ((R.at r).ofLock P · m c)) l le_rfl f
  rw [e, e']; exact this
include fits
theorem crew_size {P} (t : (R.at r).Takes P) : 2 ≤ #P ∧ #P ≤ 128 :=
  ⟨(fits.two r).trans t.2, t.card_le.trans (fits.base.each r).room.2⟩
theorem answer_ideal {P m k n} {v : (Party → S.Share) → Party → Fin n → ZQ} {y} (m0 : m ≠ 0) (f : Fitting R κ r off P m k v y)
    (N : ℕ) [NeZero N] : Ideal N #(P \ (R.at r).bad) m k (answer R (SumRequest.ideal N) κ r off P m k v y) (known (R.at r) P m k v off) y :=
  ideal_law (S := R.at r) (fun d x => fits.aims d m x m0) m0 f N
theorem val_answer {P m k n} {v : (Party → S.Share) → Party → Fin n → ZQ} {y} (m0 : m ≠ 0) (t : (R.at r).Takes P)
    (f : Fitting R κ r off P m k v y) (z : n ≤ k.size R.most) (l : c k < k.count H) (fin) :
    Hop.val (flooding R.most g H law) fin (seeks R (S.whole κ) r off P m k v y) c =
      avg (answer R law κ r off P m k v y) fun y => fin y (more c k) :=
  (val_sought g H law (ask_fits (fits.base.each r) (fun d x => fits.aims d m x m0) m0 t (fits.base.most.1 r) f z) l fin).trans
    (Hyb.avg_map _ _ fun y => fin y (more c k)).symm
variable (ex : S.Exact { κ with table := T })
include ex
theorem fits_x {x : Moment} {b} (a : (R.at r).Takes x.set) (ok : S.passes (S.eval T b)) :
    Fitting R κ r off x.set q .nonce ((R.at r).ofX x.set · (S.eval T b) x.k) (plainX κ b x.k) :=
  ((Up.Held.fitted E S R _ r off _ fits.base ex a).1 b x.k ok).1
theorem fits_rest (ok : Passed R T h) : let r := h.y.2.1; let off := h.y.2.2; let O := armed κ h.α h.x.k h.c
    Fitting R κ r off h.x.set (2 ^ 8 * P4) .value ((R.at r).ofL h.x.set · ((plain h).ctL (R.at r) T)) (fun _ => O.v.val / P4) ∧
    (∀ m l', Fitting R κ r off h.x.set (2 ^ 11) .lock (lockOf (R.at r) T (plain h) · m l') (plainLock κ O m l')) ∧
    Fitting R κ r off h.x.set (q * 2 ^ h.x.g.val) .response ((R.at r).ofZ h.x.set · (S.ctZ T h.c)) (plainZ κ h.c) := by
  have f := Up.Held.fitted E S R _ h.y.2.1 h.y.2.2 _ fits.base ex ok.1
  have u := (f.1 h.α h.x.k ok.2.1).2 _ ok.2.2 ((R.at h.y.2.1).lead h.x.set)
  have size := crew_size fits ok.1
  refine ⟨u.1, fun m l' => ?_, Fit.cut le_rfl ?_ (f.2 _ ok.2.2)⟩
  · exact fitting_lock (Turns.length_holds _ size.1 size.2).2 (u.2 m l')
  · rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ h.x.g.2))
variable (cap : C.tries ≤ 2 ^ 60) (s : Sound C (Passed R T) t c)
include cap s
theorem asks_moment {x b} (a : Ready C (R.at r) T x t b) (fin) :
    Hop.val (flooding R.most g H law) fin ((keeping (asking R κ T) r off).serve C (R.at r) T (.moment x) t) c =
      avg (answer R law κ r off x.set q .nonce ((R.at r).ofX x.set · (S.eval T b) x.k) (plainX κ b x.k)) fun y =>
        avg (lot #x.set (x.set \ R.bad r)) fun tk => fin (some (Common.image T.A (halves y)),
          t.after g (R.at r) T x b (Common.image T.A (halves y), modq (halves y).1, r, off) tk) (more c .nonce) :=
  (val_moment (reads_up _ g H law) c a fin).trans ((val_map ..).trans ((val_map ..).trans ((val_answer H law g fits (NeZero.ne _)
    a.2.2.2.2.1 (fits_x fits ex a.2.2.2.2.1 a.2.2.2.2.2) le_rfl ((s.after (g := g) a (0, 0, r, off) 0 fun _ c =>
      ⟨a.2.2.2.2.1, a.2.2.2.2.2, c⟩).1.trans_le cap) _).trans (congrArg _ (funext fun _ => val_sample ..)))))
theorem asks_tell (e : t.stage τ = .picked h) (fin) :
    Hop.val (flooding R.most g H law) fin ((keeping (asking R κ T) r off).serve C (R.at r) T (.tell τ) t) c =
      avg (answer R law κ h.y.2.1 h.y.2.2 h.x.set (2 ^ 8 * P4) .value ((R.at h.y.2.1).ofL h.x.set · ((plain h).ctL (R.at h.y.2.1) T))
        fun _ => (armed κ h.α h.x.k h.c).v.val / P4) fun y => fin (some (y 0), t.set τ (.told h)) (more c .value) :=
  have ok := (s.kept τ h (.inl e)).2
  (val_tell c e fin).trans ((val_map ..).trans (val_answer H law g fits (by norm_num) ok.1 (fits_rest fits ex ok).1 le_rfl
    ((s.told e).1.trans_le cap) _))
theorem asks_close (l') (e : t.stage τ = .told h) (fin) : let m := multOf g h.x.τ h.name l'; let S' := R.at h.y.2.1
    Hop.val (flooding R.most g H law) fin ((keeping (asking R κ T) r off).serve C (R.at r) T (.close τ l') t) c =
      avg (answer R law κ h.y.2.1 h.y.2.2 h.x.set (2 ^ 11) .lock (lockOf S' T (plain h) · m l')
        (plainLock κ (armed κ h.α h.x.k h.c) m l')) fun f =>
        fin (some (shut h.x.set (h.x.set \ S'.bad) h.tk f), t.set τ (.locked h)) (more c .lock) := by
  have ok := (s.kept τ h (.inr (.inl e))).2
  have size := crew_size fits ok.1
  refine (val_close c l' e fin).trans ((yields_mult ((reads_up R.most g H law).yields _ _) _ _ _ _).trans ((val_bind ..).trans ?_))
  exact (val_answer H law g fits (by norm_num) ok.1 ((fits_rest fits ex ok).2.1 _ _) ((Turns.length_holds _ size.1 size.2).2.trans
    (places_mono (ok.1.card_le.trans (fits.base.most.1 _)))) ((s.closed e).1.trans_le cap) _).trans
    (congrArg _ (funext fun f => val_pure ..))
theorem asks_respond {z} (e : t.Responds τ h z) (n : ¬ h.x.exact) (fin) :
    Hop.val (flooding R.most g H law) fin ((keeping (asking R κ T) r off).serve C (R.at r) T (.respond τ) t) c =
      avg (answer R law κ h.y.2.1 h.y.2.2 h.x.set (q * 2 ^ h.x.g.val) .response ((R.at h.y.2.1).ofZ h.x.set · (S.ctZ T h.c))
        (plainZ κ h.c)) fun y => fin (some (raisedAt h.x.g h.y.1 + fineAt h.x.g y), t.set τ .over) (more c .response) :=
  have ok := (s.kept τ h e.1).2
  (val_respond c e fin).trans ((congrArg (Hop.val _ _ · _) (if_neg n)).trans ((val_map ..).trans (val_answer H law g fits (NeZero.ne _)
    ok.1 (fits_rest fits ex ok).2.2 le_rfl ((s.responded e.1).1.trans_le cap) _)))
omit fits ex cap s

variable (R C) (v : Ends E α)
def flooded : Fix (Public E) (Call.Reply (S := S)) α :=
  ((floods (Top.dist E) R.most H law).fix g).under (asks R C H v) fun e => e.elim
def floodedPart : Part ((asks R C H v).comp (floods (Top.dist E) R.most H law)) (Top.dist E) :=
  have : IsEmpty (asks R C H v).Z := inferInstanceAs (IsEmpty Empty)
  (Up.Part.self (floods (Top.dist E) R.most H law)).bare (asks R C H v)
theorem flooded_eq : Game.fix ((asks R C H v).comp (floods (Top.dist E) R.most H law)) ((floodedPart C R H law v).pull g) =
    flooded C R H law g v := (fix_comp ..).trans (congrArg _ (funext fun e => e.elim))
theorem flooded_host (x κ s c F) : avg ((flooded C R H law g v).host x ((κ, s), c)) F = Hop.val (flooding R.most g H law)
    (fun r c => F (r.1, (κ, r.2), c))
    (serve R C H κ.table (asking R κ) (fun T ρ => listing ((R.weights T ρ).at (S.whole κ))) x s) c := (avg_under ..).trans (val_map ..)
theorem flooded_first (F) : avg (flooded C R H law g v).first F =
    avg (fixed g (start E)) fun κ => F (κ.table.toPublic, (κ, State.start), (0 : SmudgeStep → ℕ)) :=
  (first_under ..).trans ((congrArg (avg · _) (first_on ..)).trans ((avg_pure ..).trans ((val_map ..).trans
    (val_via (reads_up _ g H law) ..))))
theorem flooded_fin (a κ s c) : (flooded C R H law g v).fin a ((κ, s), c) = avg (fixed g (v a κ.table.pk s.t.mus)) fun b =>
    PMF.pure (b && decide (R.Short κ (added κ.table s.e) ∧ R.Exact κ)) true :=
  (val_map ..).trans ((val_via (reads_up _ g H law) ..).trans (congrArg _ (funext fun _ => fin_on ..)))
end Graupel.Proof.Two.Up.Tokens.Held
