import Faest.Proof.SepDefs
import Faest.Proof.OwPrpInst
/-! One-wayness of the function built from the cipher of the oracle. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal OwPrp

namespace Ow
variable {C : Ctx} {X : Sig} (β : Nat)

abbrev PX (C : Ctx) (X : Sig) := (PrpSig.plus X).cipher C.P.lam 128

def built (C : Ctx) (β : Nat) (E : C.Ciph) : Ctx :=
  { C with E := E.enc, owf := fun x k => ofBits _ (bitsL ((C.owPoints β 0 x).map (E.enc k))) }

def emb : (q : ((Sig.empty.plus X).cipher C.P.lam 128).Q) → Prog (PX C X) (((Sig.empty.plus X).cipher C.P.lam 128).R q)
  | .inl (.inl e) => nomatch e
  | .inl (.inr q) => ask (S := PX C X) (.inl (.inr q))
  | .inr c => ask (S := PX C X) (.inr c)

def chal (l : List Block) : Prog (PX C X) (List Block) := mapList (fun b => ask (S := PX C X) (.inl (.inl b))) l
def encs (k : C.Key) (l : List Block) : Prog (PX C X) (List Block) :=
  mapList (fun b => ask (S := PX C X) (.inr ⟨true, k, b⟩)) l

variable (I : PK C.P → C.RAdv X Sig.empty C.Key)

def runO : Prog (PX C X) (PK C.P × C.Key) :=
  (bits C.P.nx).bind fun x => (chal (C.owPoints β 0 x)).bind fun ys =>
    ((I ⟨x, ofBits _ (bitsL ys)⟩).lift emb).bind fun k => .pure (⟨x, ofBits _ (bitsL ys)⟩, k)

def validO (r : PK C.P × C.Key) : Prog (PX C X) Bool :=
  (encs r.2 (C.owPoints β 0 r.1.x)).bind fun es =>
    .pure (!(r.2.getLsbD 0 && r.2.getLsbD 1) && ofBits _ (bitsL es) == r.1.y)

def d1 : C.RAdv X PrpSig Bool := (runO β I).bind (validO β)
def d2 : C.RAdv X PrpSig Bool := (runO β I).bind fun r => (chal (C.owPoints β β r.1.x)).bind fun zs =>
  (validO β r).bind fun v => (encs r.2 (C.owPoints β β r.1.x)).bind fun es => .pure (v && zs == es)

section
variable (E : C.Ciph) (x : X.Fn)

theorem w_bind {S α γ} (p : C.RAdv X S α) (f : α → C.RAdv X S γ) :
    (p.bind f).inWorld E x = (p.inWorld E x).bind fun a => (f a).inWorld E x := by
  simp only [inWorld, answer, given, lift_bind]

theorem w_chal (l) : (chal (C := C) (X := X) l).inWorld E x = mapList (ask (S := PrpSig)) l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show Prog.query (S := PrpSig) b (fun y => inWorld ((chal l).bind _) E x) = Prog.query (S := PrpSig) b _
    simp only [w_bind, ih]; rfl

theorem w_encs (k l) : (encs (C := C) (X := X) k l).inWorld E x = .pure (l.map (E.enc k)) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show inWorld ((encs k l).bind _) E x = _
    rw [w_bind, ih]; rfl

theorem w_emb {α} (p : C.RAdv X Sig.empty α) : (p.lift emb).inWorld E x = (p.inWorld E x).noOracle := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih =>
    match q with
    | .inl (.inl e) => exact nomatch e
    | .inl (.inr q) => exact ih _
    | .inr c => exact ih _

theorem w_run : (runO β I).inWorld E x = (built C β E).owRun β fun pk => (I pk).inWorld E x := by
  simp only [runO, w_bind, w_chal, w_emb]; rfl

theorem w_valid (r) : (validO (X := X) β r).inWorld E x = .pure ((built C β E).validKey r.1 r.2) := by
  rw [validO, w_bind, w_encs]; rfl

theorem w_d1 : (d1 β I).inWorld E x = (built C β E).owPrp1 β fun pk => (I pk).inWorld E x := by
  simp only [d1, w_bind, w_run, w_valid]; rfl

theorem w_d2 : (d2 β I).inWorld E x = (built C β E).owPrp2 β fun pk => (I pk).inWorld E x := by
  simp only [d2, w_bind, w_run, w_valid, w_chal, w_encs]; rfl
end

theorem u_chal (l) : (chal (C := C) (X := X) l).Uses 0 := by
  simpa [Uses, chal] using atMost_mapList (S := PX C X) (p := Sum.elim Sum.isRight fun _ => true) (l := l) (n := 0)
    fun b _ => atMost_ask (S := PX C X) (.inl (.inl b))

theorem u_encs (k o y) : (encs (C := C) (X := X) k (C.owPoints β o y)).Uses β := by
  simpa [Uses, encs, owPoints] using atMost_mapList (S := PX C X) (p := Sum.elim Sum.isRight fun _ => true)
    (l := C.owPoints β o y) (n := 1) fun b _ => atMost_ask (S := PX C X) (.inr ⟨true, k, b⟩)

variable {I} {T : Nat} (hI : ∀ pk, (I pk).Uses T)
include hI

theorem u_run : (runO β I).Uses T :=
  AtMost.mono ((atMost_bits _ 0).bind fun _ => AtMost.bind (u_chal _) fun _ => AtMost.map (AtMost.lift (fun q => by
    match q with
    | .inl (.inl e) => exact nomatch e
    | .inl (.inr q) => exact atMost_ask (S := PX C X) (.inl (.inr q))
    | .inr c => exact atMost_ask (S := PX C X) (.inr c)) (hI _)) _) (by omega)

theorem u_d1 : (d1 β I).Uses (T + β) := AtMost.bind (u_run β hI) fun _ => AtMost.map (u_encs ..) _

theorem u_d2 : (d2 β I).Uses (T + 2 * β) :=
  AtMost.mono (AtMost.bind (u_run β hI) fun _ => AtMost.bind (u_chal _) fun _ =>
    AtMost.bind (AtMost.map (u_encs ..) _) fun _ => AtMost.map (u_encs ..) _) (by omega)

omit hI

theorem kappa_nonneg (C : Ctx) (β) : 0 ≤ C.owKappa β := by
  have : (0 : Rat) ≤ 2 ^ C.P.lam := Rat.le_of_lt (Rat.pow_pos (by decide))
  unfold Ctx.owKappa; split <;> rw [Rat.div_def] <;> exact Rat.mul_nonneg this (by decide +kernel)

/-- The argument of `lem:owprp` for one cipher, with signed advantages. -/
theorem point {C : Ctx} {β : Nat} (hβ : β = 1 ∨ β = 2) (hl : 2 ≤ C.P.lam) (h : C.OwfIsE β)
    (I : PK C.P → Prog Sig.empty C.Key) :
    3 / 4 * C.advOW I + (prpIdeal (C.owPrp1 β I) + C.owKappa β * prpIdeal (C.owPrp2 β I)) ≤
      C.prpReal (C.owPrp1 β I) + C.owKappa β * C.prpReal (C.owPrp2 β I) + C.owKappa β * owEps0 β := by
  have h0 : C.advOW I ≤ 4 / 3 * C.prpReal (C.owPrp1 β I) := by
    rw [real1 I h]
    simp only [Ctx.advOW, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure]
    exact keyGen_le C hl (g := fun a => succ C I a.2.x a.2.y) fun _ => succ_nonneg ..
  have h1 := ideal1_le I hβ h
  have h2 := Rat.mul_le_mul_of_nonneg_left (ideal2_le (C := C) I hβ) (kappa_nonneg C β)
  have h3 := Rat.mul_le_mul_of_nonneg_left (real2 I h) (kappa_nonneg C β)
  grind

theorem averaged (D : C.Law X) {β} (hβ : β = 1 ∨ β = 2) (hl : 2 ≤ C.P.lam) (hy : C.P.ny = 128 * β)
    (I : PK C.P → C.RAdv X Sig.empty C.Key) :
    3 / 4 * D.mean (fun E x => (built C β E).advOW fun pk => (I pk).inWorld E x) +
        (D.prpIdeal (d1 β I) + C.owKappa β * D.prpIdeal (d2 β I)) ≤
      D.prpReal (d1 β I) + C.owKappa β * D.prpReal (d2 β I) + C.owKappa β * owEps0 β := by
  have := expect_mono (idealCipher _ _) fun E => expect_mono (D E) fun x =>
    point (C := built C β E) hβ hl ⟨hy, fun _ _ => rfl⟩ fun pk => (I pk).inWorld E x
  simp only [expect_add, expect_mul_left, expect_const, show ∀ E, (built C β E).owKappa β = C.owKappa β from fun _ => rfl,
    ← w_d1, ← w_d2] at this
  exact this

theorem owf_eq {β} (hβ : β = 1 ∨ β = 2) (hem : C.P.em = false) (hx : C.P.nx = 128) (E : C.Ciph) :
    (C.owfOf β fun k y => (E.enc k (y.setWidth _)).setWidth _) = (built C β E).owf := by
  funext x k
  obtain ⟨⟨lam, em, ell, tau, w, Topen, nmult, nx, ny⟩, T, E0, owf, ext, cons, sk⟩ := C
  dsimp only at hem hx; subst hem hx
  rcases hβ with rfl | rfl <;> simp [owfOf, built, owPoints, List.range_succ]

end Ow
open Ow

theorem oneWay {C : Ctx} {a β t : Nat} (hP : Forward C a) (hβ : β = 1 ∨ β = 2) (hem : C.P.em = false) (hx : C.P.nx = 128)
    (hy : C.P.ny = 128 * β) (hl : 2 ≤ C.P.lam) {I : PK C.P → C.RAdv (C.BrkSig a) Sig.empty C.Key} (hI : ∀ pk, (I pk).Uses t) :
    (C.brkLaw a).mean (fun E x => { C with owf := C.owfOf β fun k y => (E.enc k (y.setWidth _)).setWidth _ }.advOW
      fun pk => (I pk).inWorld E x) ≤
    4 / 3 * (C.prpBrk a (t + β) + C.owKappa β * (C.prpBrk a (t + 2 * β) + Ctx.owEps0 β)) := by
  have h := averaged (C.brkLaw a) hβ hl hy I
  have h1 := (hP (d1 β I)).1 _ (u_d1 β hI)
  have h2 := Rat.mul_le_mul_of_nonneg_left ((hP (d2 β I)).1 _ (u_d2 β hI)) (kappa_nonneg C β)
  have e : (fun (E : C.Ciph) x => { C with owf := C.owfOf β fun k y => (E.enc k (y.setWidth _)).setWidth _ }.advOW
      fun pk => (I pk).inWorld E x) = fun E x => (built C β E).advOW fun pk => (I pk).inWorld E x :=
    funext fun E => funext fun x => congrArg (fun o => { C with owf := o }.advOW fun pk => (I pk).inWorld E x)
      (owf_eq hβ hem hx E)
  rw [e]
  generalize (C.brkLaw a).mean _ = m at *
  generalize (C.brkLaw a).prpReal (d1 β I) = r1, (C.brkLaw a).prpReal (d2 β I) = r2,
    (C.brkLaw a).prpIdeal (d1 β I) = i1, (C.brkLaw a).prpIdeal (d2 β I) = i2 at *
  grind

theorem brkOneWay_of (hP : ∀ C a, a < C.P.lam → Forward C a) : BrkOneWay := fun s T b _ _ _ a _ a2 hem _ _ hI =>
  oneWay (hP _ a a2) (by cases s <;> decide) hem
    ((by cases s <;> decide : s.params.em = false → s.params.nx = 128) hem) (faest_owfIsE s hem T b).1
    (Nat.le_trans (by decide) (good s T b).params.lam_ge) hI

end Faest.Sep
