import Sylvanite.Proof.Math.Uc.QFGoodBase
import Sylvanite.Proof.Math.Uc.QFSound
import Sylvanite.Spec.Math.Uc.QFInst
import Sylvanite.Proof.Math.Quantum.PrfTrans
import Sylvanite.Proof.Math.Uc.KeyUnique
import Sylvanite.Proof.Math.Quantum.ChainSound
/-! On views without collisions and bad chains, the extractor of a load finds the key. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.QF
open Function
open Quantum Nizk Suite
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type}

abbrev Mg (k : KeyCfg P) := TailB.Msg (ZMod P.q) (k.k + k.l) k.η (k.J + 0) k.ρ k.dq

def zPk (q : (Nz C c k).pk.Q) : Z C c k QR := .inl (.inr (.inl q))
def zA (s : C.hashes.Seed) : Z C c k QR := .inl (.inl (.expA s))

/-- The key proof's oracle in a partial function. -/
def pkOracle (h : Part (SumR (RK C c k) (RZ C c k QR RR))) :
    Oracle Option (Pk C) (Mg k) (Lf k) Digest (Raw k.B) where
  hash
    | .leaf i v => h (.inl (.leaf i v))
    | .node i a b => h (.inl (.node i a b))
    | .init st => h (.inr (zPk (.inl (.init st))))
    | .root a b => h (.inr (zPk (.inl (.root a b))))
    | .absorb i a m => h (.inr (zPk (.inl (.absorb i a m))))
  xof q := h (.inr (zPk (.inr q)))

variable (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop) (pc : Picks C c k)

open Classical in
noncomputable def extractor (kid : Digest) (pk : Pk C) (π : Pf C c k) (x : Raw k.B)
    (p : Part (RK C c k)) : Option (Key P) :=
  if chain pc p kid = some (pk, π) then some (keyAt pc p π x) else none

theorem runO_kz {α} (h : Part (SumR (RK C c k) (RZ C c k QR RR))) (p : (C.seeding (Nz C c k)).M α) :
    runO h (kz (QR := QR) (RR := RR) p) = runO (fun q => runO h (kz (ask q))) p := by
  simp only [kz, liftR, subst_subst, runO_subst, subst_ask]

theorem load_run {h : Part (SumR (RK C c k) (RZ C c k QR RR))} {b x}
    (e : runO h ((foreign (QR := QR) (RR := RR) W Good pc).load b) = some (some x)) :
    ∃ pk π r A d d' h₀ h₁ x₀, partialInv W.pk b = some (pk, π) ∧ h (.inr (zA pk.seed)) = some r ∧
      C.hashes.toA r = some A ∧ π.msgs.length = 3 ∧
      ((k.tail C.hashes).iop.comap (·, A)).verify (m := Option) (pkOracle h) pk π = some true ∧
      h (.inl (.kid1 pk)) = some d ∧ h (.inl (.kid2 π)) = some d' ∧
      h (.inl (.kid0 d d')) = some x.1.kid ∧ x.1.K = ⟨pk.mat, A⟩ ∧
      (pkOracle h).hash (.init pk) = some h₀ ∧ (pkOracle h).hash (.root h₀ π.rt) = some h₁ ∧
      (pkOracle h).xof (.chal 0 h₁) = some x₀ ∧ x.2 = extractor pc x.1.kid pk π x₀ := by
  simp only [foreign] at e
  split at e
  · cases e
  rename_i pk π hb
  rw [runO_bind] at e
  obtain ⟨o, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rcases o with _ | ck
  · cases e
  simp only [runO_bind] at e
  obtain ⟨x₀, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  simp only [first, liftR, askPk] at e2
  obtain ⟨h₀, a0, e2⟩ := Option.bind_eq_some_iff.1 e2
  obtain ⟨h₁, a1, a2⟩ := Option.bind_eq_some_iff.1 e2
  rw [runO_kz, Seeding.lift, runO_subst, checkKey, runO_bind] at e1
  obtain ⟨r, b1, e1⟩ := Option.bind_eq_some_iff.1 e1
  split at e1
  swap; · cases e1
  rename_i A hA
  rw [checkKeyWith, runO_bind] at e1
  obtain ⟨v, b2, e1⟩ := Option.bind_eq_some_iff.1 e1
  split at e1
  swap; · cases e1
  rename_i hv
  subst hv
  rw [runO_bind] at e1
  obtain ⟨kid, b3, e1⟩ := Option.bind_eq_some_iff.1 e1
  cases e1
  simp only [Suite.hash, runO_ask, Seeding.base, runO_bind, Seeding.extra] at b1 b3
  obtain ⟨d, c1, b3⟩ := Option.bind_eq_some_iff.1 b3
  obtain ⟨d', c2, c3⟩ := Option.bind_eq_some_iff.1 b3
  rw [liftPk, runO_subst] at b2
  have iv : ∀ {Q : Type} {R : Q → Type} (g : ∀ q : Q, Option (R q)) (p : Prop) [Decidable p] (x : Comp Q R Bool),
      runO g (if p then x else Pure.pure false) = some true → p ∧ runO g x = some true := by
    intro Q R g p _ x e
    split at e
    exacts [⟨‹_›, e⟩, by cases e]
  obtain ⟨hm, b2⟩ := iv _ _ _ b2
  have ob : ∀ {α} {o : Option α}, o = o.bind some := (Option.bind_fun_some _).symm
  refine ⟨pk, π, r, A, d, d', h₀, h₁, x₀, hb, ob.trans b1, hA, hm, ?_, ob.trans c1, ob.trans c2,
    ob.trans c3, rfl, a0, a1, ob.trans a2, funext fun p => by
      by_cases e : chain pc p kid = some (pk, π)
      exacts [(if_pos e).trans (if_pos e).symm, (if_neg e).trans (if_neg e).symm]⟩
  refine Eq.trans ?_ b2
  refine (Oracle.Rel.verify (S := simO _) (O := romOracle) ⟨fun q => ?_, fun q => ?_⟩ _ _ _).symm
  · cases q <;> repeat first | rfl | refine ob.symm.trans ?_
  · repeat first | rfl | refine ob.symm.trans ?_

section Comap
variable {St St' Tab Coins Msg Pt Leaf X D Lk : Type} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
  [DecidableEq D] [Fintype Lk] [Nonempty Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  {I : Iop St' Tab Coins Msg Pt Leaf X} {Rel : St' → Tab → Prop} {ε : ℕ → ℝ≥0∞} {a l g : ℕ}
  (r : Rbr I Rel ε a) (f : St → St') (hp : PosOk I.grind I.pos I.logN l g)
include hp

theorem cap_comap {εm} (hε : ∀ i < I.n, ε i ≤ εm) (hq : epsQuery (2 ^ I.logN) l a g ≤ εm) (s x) :
    Cap (Nizk.Good (D := D) (Lk := Lk) (r.comap f) fun _ => True) (fun _ => True) s x
      (mH D s + mC Lk εm s) := by
  rcases x with x | x
  · exact (cap_hash _ s x).mono le_self_add
  · exact (cap_stream (P := I.comap f) hp hε hq _ s x).mono le_add_self

theorem lemmaE_comap {p : PL St Msg Leaf D X Lk} (hg : Nizk.Good (r.comap f) (fun _ => True) p) {st π}
    (hv : (I.comap f).verify (m := Option) (Oracle.link ⟨p.H, p.S⟩) st π = some true) :
    Rel (f st) (r.ext (f st) (committedIn p.H I.logN π.rt) π.msgs (chals (Oracle.link ⟨p.H, p.S⟩) st π)) :=
  lemmaE (P := I.comap f) hp hg (fun _ _ h => h) trivial hv
end Comap

/-! ### The linked view -/

variable (C c k QR) in
/-- An absorption of the key proof is keyed by its challenge class; seed expansions are fixed. -/
def links : Links (T C ⊕ Z C c k QR) where
  needs
    | .inr (.inl (.inr (.inl (.inl (.absorb i h _))))) => some (.inr (zPk (.inr (.chal i h))))
    | _ => none
  top y c h := by split at h <;> cases h; rfl
  fixed
    | .inr (.inl (.inl (.expA _))) => true
    | _ => false
  free y c h := by split at h <;> cases h; exact ⟨rfl, rfl⟩

abbrev FQ (C : Consts P) (c : ClientCfg P E) (k : KeyCfg P) (QR : Type) :=
  KQ C c k ⊕ VY (T C ⊕ Z C c k QR) Digest
abbrev FR (C : Consts P) (c : ClientCfg P E) (k : KeyCfg P) (QR : Type) (RR : QR → Type) :
    FQ C c k QR → Type :=
  SumR (RK C c k) (VR (Foreign.RY (T := T C) Digest (RZ C c k QR RR)) Digest)

def enc : QL (Pk C) (Mg k) (Lf k) Digest Digest → FQ C c k QR
  | .inl (.leaf i v) => .inl (.leaf i v)
  | .inl (.node i a b) => .inl (.node i a b)
  | .inl (.init st) => .inr (.inr (zPk (.inl (.init st))), none)
  | .inl (.root a b) => .inr (.inr (zPk (.inl (.root a b))), none)
  | .inl (.absorb i a m) => .inr (.inr (zPk (.inl (.absorb i a m.2))), some m.1)
  | .inr q => .inr (.inr (zPk (.inr q)), none)

def cut : ∀ x, FR C c k QR RR (enc x) → AL (Pk C) (Mg k) (Lf k) Digest (Raw k.B) Digest x
  | .inl (.leaf ..) => id
  | .inl (.node ..) => id
  | .inl (.init _) => Prod.fst
  | .inl (.root ..) => Prod.fst
  | .inl (.absorb ..) => Prod.fst
  | .inr _ => id

theorem enc_inj : Injective (enc (C := C) (c := c) (k := k) (QR := QR)) := by
  rintro ((_ | _ | ⟨_, _, _, _⟩ | _ | _) | _) ((_ | _ | ⟨_, _, _, _⟩ | _ | _) | _) h <;>
    cases h <;> rfl

/-- The digests of key ids. -/
def kidVal : ∀ q, FR C c k QR RR q → Option Digest
  | .inl (.kid0 ..), r => some r
  | .inl (.kid1 _), r => some r
  | .inl (.kid2 _), r => some r
  | _, _ => none

abbrev Eta (C : Consts P) (c : ClientCfg P E) (k : KeyCfg P) (QR : Type) (RR : QR → Type) :=
  ∀ y : T C ⊕ Z C c k QR, Foreign.RY Digest (RZ C c k QR RR) y

noncomputable def ctx (η : Eta C c k QR RR) (pk : Pk C) : P.MatA :=
  (C.hashes.toA (η (.inr (zA pk.seed)))).getD 0

variable {a : ℕ} (ok : k.Ok num(level) a)

noncomputable def rbr (η : Eta C c k QR RR) :=
  (TailB.rbr (ok.wf C.hashes) (ok.front_sound C.hashes) ok.num.thr).comap fun s : Pk C => (s, ctx η s)

def good (η : Eta C c k QR RR) (p : Part (FR C c k QR RR)) : Prop :=
  Nizk.Good (rbr ok η) (fun _ => True) (pull enc cut p) ∧ ¬ Coll kidVal p

/-- The chance that a new entry changes goodness, in a view of `s` entries. -/
noncomputable def capM (s : ℕ) : ℝ≥0∞ :=
  (mH Digest s + mC Digest (2 ^ num(level))⁻¹ s) + s * (Fintype.card Digest : ℝ≥0∞)⁻¹

variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] [DecidableEq (T C)]

theorem cap_good (η : Eta C c k QR RR) (s q) : Cap (good ok η) (fun _ => True) s q (capM s) := by
  let _ : DecidableEq (QL (Pk C) (Mg k) (Lf k) Digest Digest) := Classical.decEq _
  refine Cap.and (cap_pull enc_inj (fun x => ?_) (fun x => ?_) q)
    (cap_coll (fun _ _ _ => trivial) fun v => ?_)
  · rcases x with (_ | _ | _ | _ | _) | _
    iterate 3 exact Sample.uniform_map_fst
    all_goals exact PMF.map_id _
  · exact cap_comap (TailB.rbr (ok.wf C.hashes) (ok.front_sound C.hashes) ok.num.thr) _
      (ok.wf C.hashes).pos (fun i _ => ok.num.eps_le _ _ _ _ le_rfl i) ok.num.epsQuery_le s x
  · have z : ∀ {α} (p : PMF α), Pr p (fun _ => (none : Option Digest) = some v) ≤
        (Fintype.card Digest : ℝ≥0∞)⁻¹ := fun p => (pr_eq_zero (by simp)).trans_le zero_le
    have o : Pr (PMF.uniformOfFintype Digest) (fun r => some r = some v) ≤
        (Fintype.card Digest : ℝ≥0∞)⁻¹ := Hidden.pr_unif_unique fun _ _ a b => Option.some.inj (a.trans b.symm)
    rcases q with (_ | _ | _ | _ | _) | _
    exacts [o, o, o, z _, z _, z _]

/-- The partial function that a load sees on the linked view. -/
noncomputable def seen (η : Eta C c k QR RR) (p : Part (FR C c k QR RR)) :
    Part (SumR (RK C c k) (RZ C c k QR RR))
  | .inl q => p (.inl q)
  | .inr z => runO p (liftR ((links C c k QR).link η (.inr z)))

theorem runO_linked {α} (η : Eta C c k QR RR) (p : Part (FR C c k QR RR)) (x : KZ C c k QR RR α) :
    runO p (Foreign.linked (links C c k QR) η (Foreign.onKZ x)) = runO (seen η p) x := by
  rw [Foreign.linked, Foreign.onKZ, subst_subst, runO_subst]
  congr 1; funext q
  rcases q with q | q <;> simp [seen]

theorem oracle_seen (η : Eta C c k QR RR) (p : Part (FR C c k QR RR)) :
    pkOracle (seen η p) = Oracle.link ⟨PL.H (pull enc cut p), PL.S (pull enc cut p)⟩ := by
  unfold pkOracle Oracle.link
  congr 1 <;> funext q
  · cases q <;>
      simp [seen, links, zPk, Links.link, liftR, pull, enc, cut, PL.H, PL.S, subst_map, Comp.subst_bind]
    all_goals first | rfl | exact Option.map_id_apply.symm | exact congrArg (Option.bind · _) Option.map_id_apply.symm
  · simp [seen, links, zPk, Links.link, liftR, pull, enc, cut, PL.S, subst_map]
    exact congrArg _ Option.map_id_apply.symm

theorem pick_eq {α} (pk : Pick α) {s : Set α} {x} (hx : x ∈ s) (hu : ∀ y ∈ s, y = x) :
    pk.pick s = some x := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (pk.some s x hx)
  rw [e, hu y (pk.mem _ _ e)]

theorem expect_tree {St Msg St' Msg' : Type} {H : HTab St Msg (Lf k) Digest} {H' : HTab St' Msg' (Lf k) Digest}
    (h : ∀ i a b, H (.node i a b) = H' (.node i a b)) (pn rt i) : Nizk.expect pn H rt i = Nizk.expect pn H' rt i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [Nizk.expect, Nizk.expect.eq_1 pn H']
    split
    · rfl
    · rw [ih _ (by omega)]; simp only [h]

theorem verify_comap {St St' Tab Coins Msg Pt Leaf X D} [DecidableEq D] {m} [Monad m]
    (I : Iop St' Tab Coins Msg Pt Leaf X) (O : Oracle m St Msg Leaf D X) {f g : St → St'} {st}
    (h : f st = g st) (π) : (I.comap f).verify O st π = (I.comap g).verify O st π := by
  show (I.comap fun _ => f st).verify O st π = (I.comap fun _ => g st).verify O st π
  rw [h]

theorem replay_head {St Msg Leaf X D} {O : Oracle Option St Msg Leaf D X} {ms : List Msg} {h xs o}
    (e : Iop.replay O h xs ms = some o) : xs <+: o.2 := by
  induction ms generalizing h xs with
  | nil => cases e; exact List.prefix_rfl
  | cons m ms ih =>
    simp only [Iop.replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, -, _, -, e⟩ := e
    exact (List.prefix_append _ _).trans (ih e)

theorem chals_head {St Tab Coins Msg Pt Leaf X D} [DecidableEq D] [Inhabited X]
    {I : Iop St Tab Coins Msg Pt Leaf X} {O : Oracle Option St Msg Leaf D X} {st}
    {π : Proof Msg Pt D} {h₀ h₁ x b} (hv : I.verify O st π = some b) (hm : π.msgs ≠ [])
    (a0 : O.hash (.init st) = some h₀) (a1 : O.hash (.root h₀ π.rt) = some h₁)
    (a2 : O.xof (.chal 0 h₁) = some x) :
    (chals O st π).getD 0 default = x := by
  simp only [Iop.verify, a0, a1, Option.bind_eq_bind, Option.bind_some] at hv
  obtain ⟨o, e, -⟩ := Option.bind_eq_some_iff.1 hv
  simp only [chals, a0, a1, Option.bind_eq_bind, Option.bind_some, e, Option.map_some, Option.getD_some]
  obtain ⟨m, ms, hms⟩ := List.exists_cons_of_ne_nil hm
  simp only [hms, Iop.replay, List.length_nil, a2, Option.bind_eq_bind, Option.bind_some] at e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨t, ht⟩ := replay_head e
  rw [← ht]; rfl

open KeyLayout in
include ok in
theorem rel_first {pk : Pk C} {A f ms xs x₀} (h0 : xs.getD 0 default = x₀)
    (h : Math.Projection.normSq (k.guard.s (pk, A) ((k.tail C.hashes).extW f ms xs)) < k.C.B2.toNat ∧
      (k.tail C.hashes).quad.Holds (pk, A) ((k.tail C.hashes).extW f ms xs)) :
    k.Rel C.hashes pk A (k.wit ((k.tail C.hashes).extW f ms [x₀])) := by
  rw [show (k.tail C.hashes).extW f ms [x₀] = (k.tail C.hashes).extW f ms xs by
    unfold TailB.extW TailB.extP TailB.chalΓ; rw [h0]; rfl]
  generalize (k.tail C.hashes).extW f ms xs = V at h
  obtain ⟨_, _, -, hB, -⟩ := ok.guard
  exact (rel_of_holds ok.layout h.2).good ok.fits
    (normSq_guard (st := (pk, A)) V ▸ by have := h.1; omega)

theorem ok_good {Nice ε} (hG : k.C.Good (P := P) = Good)
    (hK : (C.suite (Nz C c k)).KeyBound Good Nice ε) (η : Eta C c k QR RR) {b x}
    {p : Part (FR C c k QR RR)}
    (e : runO p (Foreign.linked (links C c k QR) η
      (Foreign.onKZ ((foreign (QR := QR) (RR := RR) W Good pc).load b))) = some (some x))
    (hn : Nice x.1.K.A) (hg : good ok η p) :
    x.2 p.left = some ((C.suite (Nz C c k)).keyOf Good x.1.K) := by
  rw [runO_linked] at e
  obtain ⟨pk, π, r, A, d, d', h₀, h₁, x₀, -, e1, hA, hm, hv, k1, k2, k0, hck, a0, a1, a2, hx⟩ :=
    load_run W Good pc e
  have col : ∀ {q q' r r' v}, p q = some r → p q' = some r' → kidVal q r = some v →
      kidVal q' r' = some v → q = q' := fun h1 h2 h3 h4 =>
    by_contra fun n => hg.2 ⟨_, _, _, _, _, n, h1, h2, h3, h4⟩
  have hc : chain pc p.left x.1.kid = some (pk, π) := by
    have t0 : digests pc p.left x.1.kid = some (d, d') := pick_eq _ k0 fun y hy => by
      cases col (q := .inl (.kid0 y.1 y.2)) (q' := .inl (.kid0 d d')) hy k0 rfl rfl; rfl
    have t1 := pick_eq pc.pk (s := {pk | p.left (.kid1 pk) = some d}) k1 fun y hy => by
      cases col (q := .inl (.kid1 y)) (q' := .inl (.kid1 pk)) hy k1 rfl rfl; rfl
    have t2 := pick_eq pc.proof (s := {π | p.left (.kid2 π) = some d'}) k2 fun y hy => by
      cases col (q := .inl (.kid2 y)) (q' := .inl (.kid2 π)) hy k2 rfl rfl; rfl
    simp only [chain, t0, Option.bind_eq_bind, Option.bind_some]
    erw [t1, Option.bind_some, t2]; rfl
  have hctx : ctx η pk = A := by
    obtain rfl : η (.inr (zA pk.seed)) = r := Option.some.inj e1
    exact congrArg (·.getD 0) hA
  rw [oracle_seen] at hv a0 a1 a2
  have hv' : (((k.tail C.hashes).iop.comap fun s : Pk C => (s, ctx η s)).verify (m := Option)
      (Oracle.link ⟨PL.H (pull enc cut p), PL.S (pull enc cut p)⟩) pk π) = some true := by
    exact (verify_comap (f := fun s : Pk C => (s, ctx η s)) (g := (·, A)) (st := pk) _ _
      (congrArg (pk, ·) hctx) π).trans hv
  let _ : DecidableEq (QL (Pk C) (Mg k) (Lf k) Digest Digest) := Classical.decEq _
  have := lemmaE_comap (TailB.rbr (ok.wf C.hashes) (ok.front_sound C.hashes) ok.num.thr) _
    (ok.wf C.hashes).pos hg.1 hv'
  have h0 := chals_head hv (by rintro e; simp [e] at hm) a0 a1 a2
  have hr := rel_first ok h0 this
  have hres : resolve pc.pair pc.leaf (tree (St := Unit) (Msg := Unit) p.left) k.logD π.rt =
      committedIn (PL.H (pull enc cut p)) k.logD π.rt := by
    rw [← resolve_eq pc.pair pc.leaf hg.1.1]
    funext i
    rw [resolve, resolve, expect_tree (H' := PL.H (pull enc cut p)) fun _ _ _ => (Option.map_id_apply).symm]
    congr; funext d; congr; funext v
    exact congrArg (· = some d) Option.map_id_apply.symm
  refine (congrFun hx _).trans ((if_pos hc).trans ?_)
  unfold keyAt
  rw [hres]
  rw [hctx] at hr
  exact congrArg some (hK.keyOf hn (hck ▸ hr.1) (hG ▸ hr.2)).symm

/-- A seed expansion whose matrix is not nice. -/
def badA (Nice : P.MatA → Prop) : ∀ z, RZ C c k QR RR z → Prop
  | .inl (.inl (.expA _)), r => ∃ A, C.hashes.toA r = some A ∧ ¬ Nice A
  | _, _ => False

theorem runO_onKZ {α} (H : ∀ q : Q3 (KQ C c k) (T C) (Z C c k QR), R3 (RK C c k) Digest (RZ C c k QR RR) q)
    (x : KZ C c k QR RR α) : runO (fun q => some (H q)) (Foreign.onKZ x) =
      runO (fun | .inl q => some (H (.inl q)) | .inr z => some (H (.inr (.inr z)))) x := by
  rw [Foreign.onKZ, runO_subst]
  congr 1; funext q
  rcases q with q | q <;> rfl

noncomputable def sound {Nice ε cl co e} {rel : KQ C c k → Prop} (hG : k.C.Good (P := P) = Good)
    (hK : (C.suite (Nz C c k)).KeyBound Good Nice ε)
    (det : ∀ b, ((foreign (QR := QR) (RR := RR) W Good pc).load b).Det)
    (cost : ∀ b, ((foreign (QR := QR) (RR := RR) W Good pc).load b).QBound cl)
    (costP : ∀ key n, ((foreign (QR := QR) (RR := RR) W Good pc).point key n).QBound co)
    (ins : ∀ kid pk π x, Insens rel e (extractor pc kid pk π x)) :
    (foreign (QR := QR) (RR := RR) W Good pc).Sound Digest Digest (links C c k QR) cl co capM e ε where
  det := det
  cost := cost
  costP := costP
  rel := rel
  nice x := Nice x.1.K.A ∧ Insens rel e x.2
  insens _ h := h.2
  bad := badA Nice
  rare z := by
    by_cases h : ∃ s, z = zA s
    · obtain ⟨s, rfl⟩ := h; exact hK.rare
    · refine (pr_eq_zero fun r _ hb => h ?_).trans_le zero_le
      unfold badA at hb
      split at hb
      exacts [⟨_, rfl⟩, hb.elim]
  src b := zA ((partialInv W.pk b).elim (Classical.arbitrary _) (·.1.seed))
  z₀ := zA (Classical.arbitrary _)
  src_bad H b x hx hn := by
    have hd : (Foreign.onKZ (T := T C) (A := Digest) ((foreign W Good pc).load b)).Det :=
      (det b).subst fun q => by cases q <;> exact .query _ _ fun _ => .pure _
    have e := (runO_onKZ H _).symm.trans (hd.runO_eval H hx)
    obtain ⟨pk, π, r, A, -, -, -, -, x₀, hb, e1, hA, -, -, -, -, -, hck, -, -, -, hx⟩ :=
      load_run W Good pc e
    rw [hb]
    refine ⟨A, (congrArg _ (Option.some.inj e1)).trans hA, fun h => hn ⟨by rw [hck]; exact h, ?_⟩⟩
    rw [hx]; exact ins _ _ _ _
  Good := good ok
  empty η := ⟨by classical exact good_empty _, fun ⟨_, _, _, _, _, _, h, _⟩ => by cases h⟩
  cap := cap_good ok
  ok η b L x e hn p hp hg :=
    ok_good W Good pc ok hG hK η (runO_mono hp (evalLog_eq_runO L _ ▸ e)) hn.1 hg

end Sylvanite.Final.Uc.QF
