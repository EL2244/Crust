import Sylvanite.Spec.Math.Uc.QMixFaith
import Sylvanite.Proof.Math.Uc.QMixWorld
import Sylvanite.Proof.Math.Uc.QFWhole
import Sylvanite.Proof.Math.Uc.QMixPassCopy
import Sylvanite.Spec.Uc.QMixDummy
import Sylvanite.Proof.Math.Quantum.ZkDefs
/-! What the bounds on the flags of the middle game ask of an open engine. -/
open ENNReal
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} (T : Final.Setting C (Nz C c k)) {α : Type}

variable (C c k) in
abbrev CK := (C.suite (Nz C c k)).ClientKey
variable (C c k QR) in
abbrev EC := Z C c k QR ⊕ Foreign.FQ Digest Bytes
variable (C c k RR) in
abbrev ER : EC C c k QR → Type := SumR (RZ C c k QR RR) (Foreign.FR (CK C c k))
variable (C c k RR) in
abbrev Eng (M : Reg Bytes) := Open (RB Bytes Block) Digest (RZ C c k QR RR) (ER C c k RR) M ℕ

/-- The typed reading of the outer function. -/
noncomputable def rd (H : ∀ z, RZ C c k QR RR z) : ∀ q, (C.seeding (Nz C c k)).R q :=
  QPrf.reading C _ fun q => H (.inl q)

/-- The hashes of keys, and those that name a key that is not listed. -/
def Seen (refs : List Bytes) (q : (C.seeding (Nz C c k)).Q) : Prop :=
  QPrf.passed C _ q ∨ ∃ kid, kidOf q = some kid ∧ kref C kid ∉ refs

/-- A program on such strings that computes the typed program `p'`. -/
structure Reads (refs : List Bytes) (p : Comp Bytes (RB Bytes Block) α)
    (p' : (C.seeding (Nz C c k)).M α) : Prop where
  only : p.Cost (wKept T.β (Seen refs)) 0
  eval : ∀ O, p.eval O = (p'.subst T.β.read).eval O

/-- Under `H`, the public key is accepted as `ck`. -/
def Valid (H : ∀ z, RZ C c k QR RR z) (pk : Bytes) (ck : CK C c k) : Prop :=
  some ck ∈ (((C.seeding _).wValidate T.W (cut pk)).eval (rd H)).support

variable {M : Reg Bytes} (V : Eng C c k RR M)

abbrev VProg := Prog (Wide (RZ C c k QR RR) (RB Bytes Block) Digest) V.reg (EC C c k QR ⊕ YQ Bytes)
  (SumR (ER C c k RR) (YR (RB Bytes Block) Digest))

/-- Classical calls of the outer oracle are answered by `H`. -/
def okV (H : ∀ z, RZ C c k QR RR z) :
    ∀ x : Op (Wide (RZ C c k QR RR) (RB Bytes Block) Digest) V.reg ⊕ (EC C c k QR ⊕ YQ Bytes),
      SumR OpR (SumR (ER C c k RR) (YR (RB Bytes Block) Digest)) x → Prop
  | .inr (.inl (.inl z)), r => r = H z
  | _, _ => True

/-- Counts the calls `pin` and `load`. -/
def wFix : Op (Wide (RZ C c k QR RR) (RB Bytes Block) Digest) V.reg ⊕ (EC C c k QR ⊕ YQ Bytes) → ℕ
  | .inr (.inl (.inr _)) => 1
  | _ => 0

def askE (x : EC C c k QR) : VProg V (ER C c k RR x) :=
  ask (Q := Op _ V.reg ⊕ _) (R := SumR OpR (SumR (ER C c k RR) (YR (RB Bytes Block) Digest))) (.inr (.inl x))

/-- `Inv H refs val s`: the names `refs` are set, and clients of the engine have validated at most the
references `val`. `Pre` holds before the names are set. -/
structure Faithful where
  Pre : (∀ z, RZ C c k QR RR z) → V.σ → Prop
  Inv : (∀ z, RZ C c k QR RR z) → List Bytes → List Bytes → V.σ → Prop
  side : (∀ z, RZ C c k QR RR z) → ∀ q, T.β.SideR q
  init : ∀ H, Pre H V.init
  key : ∀ H s, Pre H s → (V.call (.inl (.inr (.key none))) s).EndsOn (okV V H) fun o => Pre H o.2 ∧
    ∀ g ∈ o.1.2, ∀ ck, Valid T H g.1 ck → kref C ck.kid = g.2
  names : ∀ H refs s, Pre H s → (V.call (.inr (.names refs)) s).EndsOn (okV V H) fun o => Inv H refs [] o.2
  mono : ∀ H refs val val' s, val ⊆ val' → Inv H refs val s → Inv H refs val' s
  wake : ∀ H refs val s, Inv H refs val s → (V.wake s).EndsOn (okV V H) (Inv H refs val)
  query : ∀ H refs val q s, Inv H refs val s → (V.query q s).EndsOn (okV V H) (Inv H refs val)
  call : ∀ H refs val x s, (∀ l, x ≠ .inr (.load l)) → Inv H refs val s →
    (V.call (.inl x) s).EndsOn (okV V H) fun o => Inv H refs val o.2
  full : ∀ H refs val pk r s, Inv H refs val s →
    (V.call (.inl (.inr (.load (.full pk (some r))))) s).EndsOn (okV V H) fun o => Inv H refs (r :: val) o.2
  short : ∀ H refs val sh r s, Inv H refs val s →
    (V.call (.inl (.inr (.load (.short sh r)))) s).EndsOn (okV V H) fun o =>
      Inv H refs val o.2 ∧ (o.1.2.isSome → r ∈ val)
  accepted : ∀ pk s, V.call (.inr (.accepted pk)) s = (fun _ => ((), s)) <$> askE V (.inr (.load (cut pk)))
  quiet : (∀ s, (V.wake s).Cost (wFix V) 0) ∧ (∀ q s, (V.query q s).Cost (wFix V) 0) ∧
    (∀ x s, (V.call (.inl x) s).Cost (wFix V) 0) ∧ ∀ l s, (V.call (.inr (.names l)) s).Cost (wFix V) 0
  prog : ∀ H refs val {β : Type} (p : Comp Bytes (RB Bytes Block) β) p' s, Reads T refs p p' →
    Inv H refs val s → (p.sim (fun b => V.call (.inl (.inl b))) s).EndsOn (okV V H) fun o =>
      o.1 ∈ (p'.eval (rd H)).support
  /-- A string that names another key is read from the outer oracle, and nothing else happens. -/
  foreign : ∀ b, ∃ lk : Comp (Z C c k QR) (RZ C c k QR RR) Block,
    (∀ H, lk.eval H = PMF.pure (T.β.toLocal.Φ (rd H) (side H) b)) ∧
    ∀ H refs val s, Inv H refs val s → fgn T.β refs b →
      V.call (.inl (.inl b)) s = (·, s) <$> lk.subst fun z => askE V (.inl z)

/-- The names of outputs. -/
def Naming (nameOf : Site → Option (Name C)) : Prop :=
  ∀ kid δ t x, nameOf (kref C kid, labelOf δ, T.W.tag t, T.W.input x) = some (kid, δ, t, x)

/-! ### The game in world 1 -/

variable (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C (Nz C c k) q)) {X : (C.suite (Nz C c k)).cl.Sim}
  (code : X.Code)

noncomputable abbrev Sch := lowered T.W T.Good ι
/-- How `ι` reads the programs of the clients. -/
structure Lowers : Prop where
  validate : ∀ refs pk r, Reads T refs ((Sch T ι).validate pk r)
    (expect r <$> ((0, ·) <$> (C.seeding _).wValidate T.W (cut pk)))
  stored : ∀ refs sh r, Reads T refs ((Sch T ι).stored sh r) (expect (some r) <$> ((0, ·) <$> loadShort C _ sh))
  keyed : ∀ refs q kid, kidOf q = some kid → kref C kid ∉ refs →
    (ι (.inr q)).Cost (fun b => if fgn T.β refs b then 0 else 1) 0 ∧
    ∀ O, (ι (.inr q)).eval O = (T.β.read q).eval O

variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] (blank : Digest)

instance (x : EC C c k QR) : Nonempty (ER C c k RR x) := by
  rcases x with z | _ | _ <;> infer_instance

noncomputable abbrev Wd := wideWorld (RB Bytes Block) (RZ C c k QR RR) (ROut (ER C c k RR) (Name C) Digest)
  V.reg encD blank
noncomputable abbrev Yd := V.engine encD blank (Name C)
abbrev Fix (P : Params) := Ren.Fixed Digest (Key P)
abbrev ΩProg := Prog (Wide (RZ C c k QR RR) (RB Bytes Block) Digest) V.reg (Z C c k QR ⊕ (Bytes ⊕ Point))
  (Wide (RZ C c k QR RR) (RB Bytes Block) Digest)

/-- A program of the world, with loads and outputs carried out as in world 1. -/
noncomputable def compiled (p : (Wd V blank).M.Prog α) (τ : Fix P) : ΩProg V (α × Fix P) :=
  (toProg p).sim (onCalls (oneP (one₀ T.W T.Good))) τ

def okΩ (H : ∀ z, RZ C c k QR RR z) :
    ∀ x : Op (Wide (RZ C c k QR RR) (RB Bytes Block) Digest) V.reg ⊕ (Z C c k QR ⊕ (Bytes ⊕ Point)),
      SumR OpR (Wide (RZ C c k QR RR) (RB Bytes Block) Digest) x → Prop
  | .inr (.inl z), r => r = H z
  | _, _ => True

/-- Under `H`, every run from `τ` ends in `Q`. -/
def Runs (H : ∀ z, RZ C c k QR RR z) (p : (Wd V blank).M.Prog α) (τ : Fix P) (Q : α × Fix P → Prop) : Prop :=
  (compiled T V blank p τ).EndsOn (okΩ V H) Q

variable (nameOf : Site → Option (Name C))

noncomputable abbrev outd : (Yd V blank).σ → Site → (Wd V blank).M.Prog (Option Digest) :=
  fun _ => outWide (ER C c k RR) encD blank nameOf

/-- The middle game followed by `j`. -/
noncomputable def judgedGame {β} (v : Bool) (u : ℕ) (lim : ℕ∞)
    (Z : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α)
    (j : List (CK C c k × Bytes × List Bytes) → Comp Bytes (RB Bytes Block) β) :
    (Wd V blank).M.Prog ((α × Mid (Dum T ι code)) × β) :=
  midJ (Dum T ι code) (Yd V blank) v (outd V blank nameOf) u lim Z j

attribute [local instance] sumFin sumNe in
/-- Its law in world 1. -/
noncomputable def law₁ (p : (Wd V blank).M.Prog α) : PMF α := wOneP (one₀ T.W T.Good) [] (toProg p)

variable {T V}
/-- What holds of the game's state under `H`. -/
structure Base (F : Faithful T V) (H : ∀ z, RZ C c k QR RR z) (made : List (Scheme.Given ℕ))
    (s : Mid (Dum T ι code)) (t : Low (Yd V blank)) (τ : Fix P) : Prop where
  inv : ∃ val, F.Inv H (Inside.refs made) val t.1 ∧ ∀ r ∈ val, s.live.any (·.any (·.2 = r))
  patch : ∀ e ∈ s.patch, ∃ q i, T.β.dec e.1 = some ⟨.inl (.inr (.inl q)), i⟩
  loaded : ∀ l ck, (l, ck) ∈ s.loaded → kref C ck.kid ∉ Inside.refs made ∧ match l with
    | .full pk _ => Valid T H pk ck
    | .short sh r => some ck ∈ ((loadShort C _ sh).eval (rd H)).support ∧ kref C ck.kid = r ∧ r ∈ s.valid
  valid : ∀ r ∈ s.valid, ∃ pk r' ck, (.full pk r', ck) ∈ s.loaded ∧ kref C ck.kid = r
  held : ∀ ck, some (.inr ck) ∈ s.held ↔ ∃ l, (l, ck) ∈ s.loaded
  bind : s.flags.bind ↔ ∃ a ∈ s.loaded, ∃ b ∈ s.loaded, a.2.kid = b.2.kid ∧ a.2 ≠ b.2
  asked : ∀ a ∈ s.asked, ∃ l, (l, a.1) ∈ s.loaded
  fixed : ∀ kid key, (τ.lookup kid).join = some key → ∃ pk r ck, (.full pk r, ck) ∈ s.loaded ∧ ck.kid = kid ∧
    key = (C.suite _).keyOf T.Good ck.K
  fixes : ∀ pk r ck, (.full pk r, ck) ∈ s.loaded → (τ.lookup ck.kid).join ≠ none
  someKey : ∀ a ∈ τ, a.2 ≠ none
  sessions : ∀ e st, some (.inr (e, st)) ∈ s.sessions → ∃ ck tg, (ck, e.tag, e.inputs) ∈ s.asked ∧
    e.ref = kref C ck.kid ∧ T.W.tag tg = e.tag ∧ C.hashes.toH (rd H (.inl (.inl (.ht ck.kid tg)))) ≠ none ∧
    e.inputs.length = P.nMain ∧ (∀ x ∈ e.inputs, x.length < 65535) ∧
    ∀ d ∈ (show Option (Final.Dummy P) from st), d.1 = ck.kid ∧ d.2.1 = tg ∧ ∀ j, d.2.2.2 j ≠ 0

end Sylvanite.Final.Uc.Mix
