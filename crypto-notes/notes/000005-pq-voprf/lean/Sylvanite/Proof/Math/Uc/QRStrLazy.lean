import Sylvanite.Proof.Math.Uc.QRStrPaced
import Sylvanite.Proof.Math.Uc.QRStrWrap
import Sylvanite.Proof.Math.Uc.QMixFitted
import Sylvanite.Proof.Math.Uc.QMixFront
import Sylvanite.Spec.Math.Uc.QHonestMain
import Sylvanite.Proof.Math.Quantum.PrfClaims
import Sylvanite.Proof.Math.Uc.QFreeIdeal
import Sylvanite.Proof.Math.Uc.QInst
import Sylvanite.Proof.Math.Uc.QNumbers
import Sylvanite.Proof.Math.Uc.QAlt
import Sylvanite.Proof.Math.Uc.TieLazy
import Sylvanite.Proof.Math.Uc.Collide
import Sylvanite.Proof.Math.Uc.LeakCosts
import Sylvanite.Proof.Math.Uc.LeakNear
import Sylvanite.Proof.Math.Leak.LawsLast
/-! The parties that read lazily, under the three tariffs on strings. -/
namespace Sylvanite.Final.Uc
open Sylvanite.Comp hiding pure
open Suite Seeding Nizk Bridge Hash Consts Quantum

theorem within_subst {X X' Kl α : Type} {RX : X → Type} {RX' : X' → Type} {t : Tariff X' Kl} {s}
    {g : ∀ x, Comp X' RX' (RX x)} (h : ∀ x, Comp.Within t s (g x)) (c : Comp X RX α) : Comp.Within t s (c.subst g) := by
  induction c with
  | pure a => exact .pure _
  | sample p k ih => exact .sample _ _ ih
  | query x k ih => exact (h x).bind ih

section
variable {Kl : Type} {t : Tariff Bytes Kl} {s : Option Kl}

theorem within_used {b} (h : t.idle b ∨ (s ≠ none ∧ t.cls b = s)) : Comp.Within t s (askUsed b) := by
  unfold askUsed; split
  exacts [.ask h, .pure _]

theorem within_nonce {B dom g h n} (e : ∀ j, t.idle (nonceStr dom h n j)) : Comp.Within t s (askNonce B dom g h n) := by
  have b : ∀ m, Comp.Within t s (askBlocks (nonceStr dom h n) m) := fun m => by
    induction m with
    | zero => exact .pure _
    | succ m ih => exact ih.bind fun _ => (within_used (.inl (e m))).map _
  refine (within_used (.inl (e 0))).bind fun _ => ?_
  dsimp only
  split
  exacts [(b _).bind fun _ => .pure _, .pure _]

theorem within_readList {Q : Type} {R : Q → Type} (β : Bridge Bytes Block Q R) (q : Q)
    {g : ∀ b : Bytes, Comp Bytes (RB Bytes Block) Block} (h : ∀ i, Comp.Within t s (g (β.enc ⟨q, i⟩))) (is) :
    Comp.Within t s ((β.readList q is).subst g) := by
  induction is with
  | nil => exact .pure _
  | cons i is ih => rw [readList, subst_query]; exact (h i).bind fun _ => by rw [subst_map]; exact ih.map _
end

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {α : Type}

section
variable {β : Bridge Bytes Block (C.seeding (proofs C.hashes c k)).Q (C.seeding (proofs C.hashes c k)).R}
  {p : (C.seeding (proofs C.hashes c k)).Q → Prop} {lite : Bool}

theorem runs_plain {d : Comp Bytes (RB Bytes Block) α} {n} (h : d.QBound n) : Runs (strTariff β p lite) none d n :=
  .of_cost h

theorem read_stream {q} (h : Stream β q) (hp : p q) :
    Runs (strTariff β p lite) none ((β.read q).subst askUsed) 1 := by
  refine Runs.of_within (t := strTariff β p lite) (k := q) ?_
  rw [Bridge.read, subst_map]
  exact (within_readList β q (fun i => within_used (.inr ⟨Option.some_ne_none q, by simp [strTariff, β.dec_enc, h, hp]⟩)) _).map _

theorem idle_enc {q} (h : IsCl q) (i) : (strTariff β p true).idle (β.enc ⟨q, i⟩) :=
  ⟨rfl, fun x e => by rw [β.dec_enc] at e; cases e; exact h⟩

theorem lowerLog_idle (E : (C.suite (proofs C.hashes c k)).cl.L) :
    Comp.Within (strTariff β p true) none (lowerLog β (clLog E)) := by
  induction E with
  | nil => exact .pure _
  | cons e E ih =>
    refine Comp.Within.bind ?_ fun _ => ih.map _
    unfold restOf; split_ifs
    · exact .pure _
    refine Comp.Within.map ?_ _
    rw [← subst_ask_id (β.readList ..)]
    exact within_readList β _ (fun i => .ask (.inl (idle_enc (q := .inl (.inr (.inl e.1))) trivial i))) _
end

variable (h : C.Fits) (f : ProofFits c k) {p : (C.seeding (proofs C.hashes c k)).Q → Prop} {lite : Bool}

theorem cl_idle (q) :
    Comp.Within (strTariff (bridge h (proofBytes h f)) p true) none (lazyRead (bridge h (proofBytes h f)) (.inr (.inl
        (.inr (.inl q))))) := by
  have r : Comp.Within (strTariff (bridge h (proofBytes h f)) p true) none ((Bridge.read (bridge h (proofBytes h f))
        (.inl (.inr (.inl q)))).subst askUsed) := by
    rw [Bridge.read, subst_map]
    exact (within_readList _ _ (fun i => within_used (.inl (idle_enc (q := .inl (.inr (.inl q))) trivial i))) _).map _
  rcases q with q | _ | ⟨d, n⟩
  exacts [r, r, within_nonce fun j => ⟨rfl, by
    have e : kindOf (nonceStr (domOf C 0x40) d n j) = 0x40 + 6 := kindOf_eq (i := 0) h.id (by omega) (by decide)
      ((wordAt_zero ..).trans (C.tag_dom 0x40 6 0))
    generalize nonceStr .. = b at e
    rintro ⟨(q | q | q) | q, i⟩ x <;> have e' := Bridge.dec_eq_some _ x
    · have := kindOf_hEnc (w := (proofBytes h f).w) _ h ⟨q, i⟩
      rw [show C.hEnc _ (proofBytes h f).w ⟨q, i⟩ = b from e', e] at this; simp at this
    · trivial
    · have := (proofBytes h f).kpk ⟨q, i⟩
      rw [show (proofBytes h f).pk.enc ⟨q, i⟩ = b from e', e] at this; omega
    · have := kindOf_xEnc (w := (proofBytes h f).w) _ h ⟨q, i⟩
      rw [show C.xEnc _ (proofBytes h f).w ⟨q, i⟩ = b from e', e] at this; simp at this⟩]

theorem paced_idle (d : Comp (C.suite (proofs C.hashes c k)).cl.Q (C.suite (proofs C.hashes c k)).cl.R α) :
    Paced (strTariff (bridge h (proofBytes h f)) p true) (onCl (Z := C.seeded c k) fun q => lazyRead (bridge h
        (proofBytes h f)) (.inr q)) d 0 :=
  .of_idle (within_subst (cl_idle h f) d)

theorem paced_verify {St Wit Coins Msg Part Leaf Kl : Type} {τ : Tariff Bytes Kl} {B l : ℕ}
    (T : Iop St Wit Coins Msg Part Leaf (Raw B)) (hl : ∀ x S, T.pos x = some S → S.length ≤ l)
    {ι : ∀ q, Comp Bytes (RB Bytes Block) (Ans St Msg Leaf Digest (Raw B) q)}
    (h1 : ∀ q, Runs τ none (ι (.inl q)) 1) (h2 : ∀ i d, Runs τ none (ι (.inr (.chal i d))) 1)
    (h3 : ∀ h n, Runs τ none (ι (.inr (.query h n))) num(nonceBlocks + 1)) (st π) :
    Paced τ ι (if π.msgs.length = T.n then T.verify romOracle st π else pure false)
      (T.n * 2 + l * (T.logN + 1) + num(nonceBlocks + 3)) := by
  split
  · rename_i e
    refine Paced.mono (weighted_verify (G := gradedPaced τ ι) (O := romOracle) (b := num(nonceBlocks + 1)) (fun q => Paced.ask (h1 q))
      (fun i d => Paced.ask (h2 i d)) T (fun d n => Paced.ask (h3 d n)) hl st π) (by rw [e])
  · exact .pure ..

open Classical in
theorem lazy_rates {cp cv} (hA : ∀ s, p (.inl (.inl (.expA s)))) (hB : ∀ s, p (.inr (.btape s)))
    (hk : ∀ q, p (.inl (.inr (.inr q))))
    (h₁ : ∀ st key w m r, Paced (strTariff (bridge h (proofBytes h f)) p lite) (onCl (Z := C.seeded c k) fun q =>
        lazyRead (bridge h (proofBytes h f)) (.inr q))
      ((C.seeded c k).proveCl st key w m r) cp)
    (h₂ : ∀ st key π, Paced (strTariff (bridge h (proofBytes h f)) p lite) (onCl (Z := C.seeded c k) fun q => lazyRead
        (bridge h (proofBytes h f)) (.inr q))
      ((C.full c k).cl.verify st key π) cv) :
    Rates (Z := C.seeded c k) (strTariff (bridge h (proofBytes h f)) p lite) (fun q => lazyRead (bridge h (proofBytes h
        f)) (.inr q))
      1 (P.e * 64 + 1) (1 + (8 + P.e) * C.B) 1 cp cv (provePrice k.logD 3 k.B) (3 * 2 + k.l * (k.logD + 1) + num(nonceBlocks + 3)) :=
  have a := lazy_prices h f
  { expA := fun s => read_stream (inferInstanceAs (Subsingleton Unit)) (hA s)
    ht := fun _ _ => runs_plain (a.ht ..)
    h1 := fun _ _ _ => runs_plain (a.h1 ..)
    hc := fun _ _ _ _ _ => runs_plain (a.hc ..)
    h2 := fun _ _ _ _ => runs_plain (a.h2 ..)
    kid0 := fun _ _ => runs_plain (a.kid0 ..)
    kid1 := fun _ => runs_plain (a.kid1 ..)
    kid2 := fun _ => runs_plain (a.kid2 ..)
    kseed := fun _ _ => runs_plain (a.kseed ..)
    hedge := fun _ _ _ _ => runs_plain (a.hedge ..)
    bseed := fun _ _ => runs_plain (a.bseed ..)
    ktape := fun _ => runs_plain (a.ktape ..)
    btape := fun s => read_stream (inferInstanceAs (Subsingleton Unit)) (hB s)
    proveCl := h₁
    prove := fun st key w y => (Paced.coin _).bind (h₁ st key w y) (zero_add _).le
    verifyCl := h₂
    provePk := fun _ _ _ _ _ => runs_plain (a.provePk ..)
    verifyPk := fun st A π => paced_verify ((k.tail C.hashes).iop.comap (·, A))
      (fun _ _ e => (Sampler.run_queries e).2.2.le)
      (fun q => runs_plain (lazy_count h f (.inl (.inr (.inr (.inl q)))) rfl rfl card_unit))
      (fun i d => read_stream (q := .inl (.inr (.inr (.inr (.chal i d))))) (inferInstanceAs (Subsingleton Unit)) (hk _))
      (fun _ _ => runs_plain (askNonce_cost (a := 1) fun _ _ => le_rfl)) st π }

open Classical in
theorem verify_all (st key π) : Paced (tAll (bridge h (proofBytes h f))) (onCl (Z := C.seeded c k) fun q => lazyRead
        (bridge h (proofBytes h f)) (.inr q))
    ((C.full c k).cl.verify st key π) ((c.μ + 3) * 2 + c.l * (c.logN + 1) + num(nonceBlocks + 3)) :=
  paced_verify ((c.tail C.hashes).iop.comap (·, key)) (fun _ _ e => (Sampler.run_queries e).2.2.le)
    (fun q => runs_plain (lazy_count h f (.inl (.inr (.inl (.inl q)))) rfl rfl card_unit))
    (fun i d => read_stream (q := .inl (.inr (.inl (.inr (.chal i d))))) (inferInstanceAs (Subsingleton Unit)) trivial)
    (fun _ _ => runs_plain (askNonce_cost (a := 1) fun _ _ => le_rfl)) st π

set_option maxRecDepth 4000 in
/-- The parties and the replay. -/
theorem paces_of {cp cv cB cE} (z : LazySizes C c k) (W Good)
    (r : Rates (Z := C.seeded c k) (strTariff (bridge h (proofBytes h f)) p lite) (fun q => lazyRead (bridge h
        (proofBytes h f)) (.inr q))
      1 (P.e * 64 + 1) (1 + (8 + P.e) * C.B) 1 cp cv (provePrice k.logD 3 k.B) (3 * 2 + k.l * (k.logD + 1) + num(nonceBlocks + 3)))
    (hB : (∀ a b d, Runs (strTariff (bridge h (proofBytes h f)) p lite) none ((lazy (bridge h (proofBytes h f)) W
        (attempts W) Good).blind a b d) cB) ∧
      ∀ a b d, Runs (strTariff (bridge h (proofBytes h f)) p lite) none (((clientSim W Good).lower (lazyRead (bridge h
        (proofBytes h f)))).start a b d) cB)
    (hE : num(nonceBlocks + 578) + cv ≤ cE) :
    (lazy (bridge h (proofBytes h f)) W (attempts W) Good).Paces ((clientSim W Good).lower (lazyRead (bridge h
        (proofBytes h f)))) (strTariff (bridge h (proofBytes h f)) p lite)
      (2 ^ 41) (2 ^ 10) cB cE 32 67 ∧
    ∀ pk t q a, Runs (strTariff (bridge h (proofBytes h f)) p lite) none (((echo W Good).again pk t q a).subst (lazyRead
        (bridge h (proofBytes h f)))) cE := by
  have a := lazy_costs_le z (h := h) (f := f) W Good
  have b := paces_of_rates r (fun _ => runs_plain (Cost.ask _)) W Good
  have e := h.e
  have := z.pk.2
  exact ⟨⟨b.derive, fun _ => runs_plain (a.keyGen _), fun _ => runs_plain (a.upkeep _),
    fun _ _ => (b.validate ..).mono (by omega), fun _ => (b.shorten _).mono (by omega),
    fun _ _ => (b.stored ..).mono (by omega), hB.1, hB.2, fun _ _ _ => (b.blindEval ..).mono (by omega),
    fun _ _ => runs_plain (a.finalize ..), fun _ _ => runs_plain (a.finish ..), fun _ _ _ => runs_plain (a.evaluate ..),
    fun _ _ _ _ => runs_plain (a.verify ..), fun _ _ _ _ => runs_plain (a.xfn ..),
    fun _ _ _ _ => (b.fn ..).mono (by omega)⟩, fun _ _ _ _ => (paced_again r W Good ..).mono (by omega)⟩

theorem onStrings_idle {γ} (d : Comp (AP (C.suite (proofs C.hashes c k)).cl.R) APR (Option γ)) :
    Runs (strTariff (bridge h (proofBytes h f)) p true) none (onStrings (bridge h (proofBytes h f)) (lazyRead (bridge h
        (proofBytes h f))) (attemptsOf d)) 0 := by
  refine .of_idle (Comp.Within.bind ?_ fun _ => (lowerLog_idle _).map _)
  simp only [attemptsOf, liftR, Seeding.lift, liftCl, subst_subst]
  refine within_subst (fun q => ?_) _
  erw [subst_ask, subst_ask, subst_ask]
  exact cl_idle h f q

variable (ok : c.Ok) (z : LazySizes C c k) (W : (C.suite (proofs C.hashes c k)).Codec) (Good : P.PkWit → Prop)
include z

theorem one_start_lite (fg ck t xs) : Runs (strTariff (bridge h (proofBytes h f)) p true) none
    ((one W Good (bridge h (proofBytes h f)) (lazyRead (bridge h (proofBytes h f))) (twoCode ok C.hashes) fg).start ck t
        xs) (2 ^ 7) := by
  have a := lazy_prices h f
  have e := h.e
  have := z.main
  simp only [one]; split
  swap; · exact .pure ..
  refine Runs.map ?_ _
  unfold oneBlind
  rw [onStrings_bind]
  refine (runs_plain (asks_liftR (asks_lift (a.hHt ..)))).bind' (m := P.nMain * 1 + 0) (fun r => ?_) (by omega)
  split
  swap; · exact .pure ..
  rw [onStrings_bind]
  refine (runs_plain (asks_liftR (asks_lift (.forFin fun _ => (a.hH1 ..).map _)))).bind fun x => ?_
  split_ifs
  exacts [.pure .., onStrings_idle h f _]

omit z in
theorem dummyStart_lite (ck t lens) : Runs (strTariff (bridge h (proofBytes h f)) p true) none
    (dummyStart W (bridge h (proofBytes h f)) (lazyRead (bridge h (proofBytes h f))) (twoCode ok C.hashes) ck t lens) (2
        ^ 7) := by
  have a := lazy_prices h f
  have e := h.e
  unfold dummyStart; split
  swap; · exact .pure ..
  split_ifs
  · exact .pure ..
  refine Runs.map ?_ _
  unfold blankBlind
  rw [onStrings_bind]
  refine (runs_plain (asks_liftR (asks_lift (a.hHt ..)))).bind' (m := 0) (fun r => ?_) (by omega)
  split
  exacts [onStrings_idle h f _, .pure ..]

omit z
variable {T : Final.Setting C (proofs C.hashes c k)} (s : Std T)
include s

/-- All costs under one tariff: Blind, a request or its replay, and a start inside. -/
structure Tariffed (T : Final.Setting C (proofs C.hashes c k)) (ok : c.Ok) {Kl} (t : Tariff Bytes Kl)
    (cB cE cS : ℕ) : Prop where
  w : ∀ b, t.w b ≤ 1
  paces : (zS T).Paces (T.sim.lower (lazyRead T.β)) t (2 ^ 41) (2 ^ 10) cB cE 32 67
  again : ∀ pk a r x, Runs t none ((lazyKit T).again pk a r x) cE
  inside : (zOne T ok).Paces t (2 ^ 10) cS 32
  dummy : ∀ ck a l, Runs t none ((Mix.Dum T (lazyRead T.β) (twoCode ok C.hashes)).start ck a l) cS

theorem Std.tariffAll : Tariffed T ok (tAll T.β) (2 ^ 38) (2 ^ 11) (2 ^ 38) := by
  have a := lazy_costs_le s.sizes (h := T.fits) (f := s.fits) T.W T.Good
  have := s.sizes.cl
  have b := paces_of T.fits s.fits (cB := 2 ^ 38) (cE := 2 ^ 11) s.sizes T.W T.Good
    (lazy_rates _ _ (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ _ _ _ _ => runs_plain ((lazy_prices _ _).proveCl ..)) (verify_all _ _))
    ⟨fun _ _ _ => runs_plain (a.blind ..), fun _ _ _ => runs_plain (a.start ..)⟩ (by omega)
  rw [← s.β] at b
  exact ⟨fun _ => le_rfl, b.1, b.2,
    ⟨b.1.validate, b.1.stored, fun _ _ _ => runs_plain ((s.one_costs ok).start ..), b.1.finalize⟩,
    fun _ _ _ => runs_plain ((s.front ok).start ..)⟩

theorem Std.tariffLite : Tariffed T ok (tLite T.β) (2 ^ 8) (2 ^ 10) (2 ^ 7) := by
  have r := lazy_rates T.fits s.fits (p := fun q => ¬ IsCl q ∧ QPrf.passed C _ q) (lite := true)
    (fun _ => ⟨id, rfl⟩) (fun _ => ⟨id, trivial⟩) (fun _ => ⟨id, trivial⟩)
    (fun _ _ _ _ _ => paced_idle ..) fun _ _ _ => paced_idle ..
  have a := paces_of_rates r (fun _ => runs_plain (Cost.ask _)) T.W T.Good
  have e : 1 + (P.e * 64 + 1) + P.nMain + P.blindTries * (1 + 1 + 0) ≤ 2 ^ 8 := by
    have := T.fits.e; have := s.sizes.main; have := s.sizes.tries.1; omega
  have b := paces_of T.fits s.fits (cB := 2 ^ 8) (cE := 2 ^ 10) s.sizes T.W T.Good r
    ⟨fun _ _ _ => (a.blind ..).mono e, fun _ _ _ => (a.start ..).mono e⟩ (by omega)
  have d := one_start_lite T.fits s.fits (p := fun q => ¬ IsCl q ∧ QPrf.passed C _ q) ok s.sizes T.W T.Good (fgn T.β)
  have d' := dummyStart_lite T.fits s.fits (p := fun q => ¬ IsCl q ∧ QPrf.passed C _ q) ok T.W
  rw [← s.β] at b d d'
  exact ⟨fun _ => le_rfl, b.1, b.2, ⟨b.1.validate, b.1.stored, d, b.1.finalize⟩, d'⟩

end Sylvanite.Final.Uc
