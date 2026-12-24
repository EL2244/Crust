import Graupel.Proof.TwoUpHeldLaw
import Graupel.Proof.TwoUpHeldMoreBase
import Graupel.Proof.TwoUpMoreSign
import Graupel.Proof.UpHeldMoreBase
import Graupel.Proof.UpHeldMoreLaw
open Common Common.Hop
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Fix Keys Moment Part Ready Table Tries avg_under fin_on first_on first_under fix_comp halves multOf val_close val_moment val_tell val_via val_yields yields_mask yields_mult)
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends Ideal Sound added swap)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel (Key)
open Common (Game)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_pure)
open Graupel.Proof.Sign (Top Caps Name Public Yields)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (more shut armed plainX plainLock plainZ val_draws places_mono)
open scoped ENNReal
variable {α Y : Type} {E : Engine} {C : Caps} {S : Setup E} (R : Rosters S) (H : ℕ)

def Passed (T : Table E) (h : Kept (With S Y)) : Prop := (R.at h.y.2.1).Takes h.x.set ∧ S.passes (S.eval T h.α) ∧ GoodChallenge h.c
def Long (κ : Keys E) (s : State S Y) : Prop := s.fixed ∧ ¬ R.Short κ (added κ.table s.e)
variable (C) in
structure Good (κ : Keys E) (s : State S Y) (c : SmudgeStep → ℕ) : Prop where
  spare : s.e = 0 ∨ R.spare s.e
  early : ¬ s.fixed → s.t = .start
  lists : c .reshare = s.lists
  sound : Sound C (Passed R (added κ.table s.e)) s.t c
section
variable {R} {κ : Keys E} {s : State S Y} {c c' : SmudgeStep → ℕ}
theorem Good.start : Good C R κ (State.start : State S Y) 0 := ⟨.inl rfl, fun _ => rfl, rfl, .start⟩
theorem Good.add (h : Good C R κ s c) (e) : Good C R κ (s.add R e).2 c := by
  unfold State.add; split_ifs with u
  exacts [⟨.inr u.2, nofun, h.lists, h.early u.1 ▸ (h.early u.1 ▸ h.sound).fresh⟩, h]
theorem Good.same (h : Good C R κ s c) : Good C R κ { s with fixed := s.fixed || false } c :=
  ⟨h.spare, fun u => h.early (by simpa using u), h.lists, h.sound⟩
theorem Good.next (h : Good C R κ s c) {t : Tries (With S Y)} (u : Sound C (Passed R (added κ.table s.e)) t c') (e : c' .reshare = c .reshare) :
    Good C R κ { s with t := t, fixed := s.fixed || true } c' := ⟨h.spare, by simp, e.trans h.lists, u⟩
theorem Good.listed (h : Good C R κ s c) : Good C R κ { s with lists := s.lists + 1, fixed := true } (more c .reshare) :=
  ⟨h.spare, nofun, by simp [more, h.lists], h.sound.listed⟩
end

variable (law : (x : SumRequest tableSampler) → PMF x.Value) (κ : Keys E)
def answer (r : ℕ) (off : Party → S.Share) (P : Finset Party) (k : SmudgeStep) {n : ℕ} (v : (Party → S.Share) → Party → Fin n → ZQ)
    (y : Fin n → ℝ) : PMF (Fin n → ℤ) :=
  (law (ask (R.at r) R.most P k (v (R.share (S.whole κ) r off)) (missing (R.at r) P v off) y)).map fun y i => (y i).2
def Fits (r : ℕ) (off : Party → S.Share) (P : Finset Party) (k : SmudgeStep) {n : ℕ} (v : (Party → S.Share) → Party → Fin n → ZQ)
    (y : Fin n → ℝ) : Prop := Fit (R.at r) R.most P k (v (R.share (S.whole κ) r off)) (missing (R.at r) P v off) y
abbrev plain (h : Kept (With S Y)) : Kept Y := swap (·.y.1) h
variable {R κ} (g : (z : Sign.Top) → z.Ans E) {T : Table E} {t : Tries (With S (Vec 5 Fq))} {c : SmudgeStep → ℕ} {τ : Name}
  {h : Kept (With S (Vec 5 Fq))} {r : ℕ} {off : Party → S.Share} (fits : R.Fits)
include fits
theorem answer_ideal {P k n} {v : (Party → S.Share) → Party → Fin n → ZQ} {y} (f : Fits R κ r off P k v y) (N : ℕ) [NeZero N] :
    Ideal N #(P \ (R.at r).bad) k (answer R (SumRequest.ideal N) κ r off P k v y) (known (R.at r) P k v off) y :=
  (ideal_law (fits.each r) f N).imp fun _ h G => (Hyb.avg_map ..).trans (h G)
theorem val_answer {P k n} {v : (Party → S.Share) → Party → Fin n → ZQ} {y} (t : (R.at r).Takes P) (f : Fits R κ r off P k v y)
    (z : n ≤ k.size R.most) (l : c k < k.count H) (fin) : Hop.val (flooding R.most g H law) fin (R.sought (S.whole κ) r off P k v y) c =
      avg (answer R law κ r off P k v y) fun y => fin y (more c k) :=
  (val_sought g H law (ask_fits (fits.each r) t (fits.most.1 r) f z) l fin).trans (Hyb.avg_map _ _ fun y => fin y (more c k)).symm
variable (fit : Fitted) (ex : S.Exact { κ with table := T })
include fit ex
theorem fits_x {x : Moment} {b} (a : (R.at r).Takes x.set) (ok : S.passes (S.eval T b)) :
    Fits R κ r off x.set .nonce ((R.at r).ofX x.set · (S.eval T b) x.k) (plainX κ b x.k) := ((fit E S R _ r off _ fits ex a).1 b x.k ok).1
theorem fits_rest (ok : Passed R T h) : let r := h.y.2.1; let off := h.y.2.2; let O := armed κ h.α h.x.k h.c
    Fits R κ r off h.x.set .value ((R.at r).ofL h.x.set · ((plain h).ctL (R.at r) T)) (fun _ => O.v.val / P4) ∧
    (∀ m l', Fits R κ r off h.x.set .lock ((plain h).lock (R.at r) T · m l') (plainLock κ O m l')) ∧
    Fits R κ r off h.x.set .response ((R.at r).ofZ h.x.set · (S.ctZ T h.c)) (plainZ κ h.c) :=
  have f := fit E S R _ h.y.2.1 h.y.2.2 _ fits ex ok.1
  have u := (f.1 h.α h.x.k ok.2.1).2 _ ok.2.2 ((R.at h.y.2.1).lead h.x.set)
  ⟨u.1, u.2, f.2 _ ok.2.2⟩
variable (cap : C.tries ≤ 2 ^ 60) (s : Sound C (Passed R T) t c)
include cap s
theorem asks_moment {x b} (a : Ready C (R.at r) T x t b) (fin) :
    Hop.val (flooding R.most g H law) fin ((keeping (asking R κ T) r off).serve C (R.at r) T (.moment x) t) c =
      avg (answer R law κ r off x.set .nonce ((R.at r).ofX x.set · (S.eval T b) x.k) (plainX κ b x.k)) fun y => fin
        (some (Common.image T.A (halves y)), t.after g T x b (Common.image T.A (halves y), modq (halves y).1, r, off)) (more c .nonce) :=
  (val_moment (reads_up _ g H law) c a fin).trans ((val_map ..).trans ((val_map ..).trans (val_answer H law g fits a.2.2.2.2.1
    (fits_x fits fit ex a.2.2.2.2.1 a.2.2.2.2.2) le_rfl ((s.after (g := g) a (0, 0, r, off) fun _ c =>
      ⟨a.2.2.2.2.1, a.2.2.2.2.2, c⟩).1.trans_le cap) _)))
theorem asks_tell (e : t.stage τ = .picked h) (fin) :
    Hop.val (flooding R.most g H law) fin ((keeping (asking R κ T) r off).serve C (R.at r) T (.tell τ) t) c =
      avg (answer R law κ h.y.2.1 h.y.2.2 h.x.set .value ((R.at h.y.2.1).ofL h.x.set · ((plain h).ctL (R.at h.y.2.1) T))
        fun _ => (armed κ h.α h.x.k h.c).v.val / P4) fun y => fin (some (y 0), t.set τ (.told h)) (more c .value) :=
  have ok := (s.kept τ h (.inl e)).2
  (val_tell c e fin).trans ((val_map ..).trans (val_answer H law g fits ok.1 (fits_rest fits fit ex ok).1 le_rfl
    ((s.told e).1.trans_le cap) _))
theorem asks_close (l') (e : t.stage τ = .picked h ∨ t.stage τ = .told h) (fin) : let m := multOf g h.x.τ h.name l'; let S' := R.at h.y.2.1
    Hop.val (flooding R.most g H law) fin ((keeping (asking R κ T) r off).serve C (R.at r) T (.close τ l') t) c =
      avg (each _ fun _ => unif Key) fun sd =>
      avg (answer R law κ h.y.2.1 h.y.2.2 h.x.set .lock ((plain h).lock S' T · m l') (plainLock κ (armed κ h.α h.x.k h.c) m l')) fun f =>
      avg (answer R law κ h.y.2.1 h.y.2.2 h.x.set .response (S'.ofZ h.x.set · (S.ctZ T h.c)) (plainZ κ h.c)) fun z =>
        fin (some (shut g S' (plain h) sd f z), t.set τ .over) (more (more c .lock) .response) := by
  have ok := (s.kept τ h e).2
  obtain ⟨c1, c2, -⟩ := s.closed e
  obtain ⟨-, f, f'⟩ := fits_rest fits fit ex ok
  have rd := reads_up R.most g H law
  refine (val_close c l' e fin).trans ((yields_mult (rd.yields _ _) _ _ _ _).trans ((val_bind ..).trans ((val_draws ..).trans ?_)))
  refine congrArg _ (funext fun sd => (val_bind ..).trans ((val_answer H law g fits ok.1 (f _ _)
    (places_mono (ok.1.card_le.trans (fits.most.1 _))) (c1.trans_le cap) _).trans (congrArg _ (funext fun f => ?_))))
  refine (val_bind ..).trans ((val_answer H law g fits ok.1 f' le_rfl (c2.trans_le cap) _).trans (congrArg _ (funext fun z => ?_)))
  exact val_yields ((Yields.each fun i => yields_mask (rd.yields _ _) _ _ _).bind (.pure _))
omit fits fit ex cap s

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
end Graupel.Proof.Two.Up.Held
