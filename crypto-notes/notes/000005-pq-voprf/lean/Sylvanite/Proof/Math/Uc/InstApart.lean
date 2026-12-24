import Sylvanite.Proof.Math.Uc.Inst
import Sylvanite.Proof.Math.Uc.CtEntropySuites
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.Sylvanite
/-! Which strings the programs of the instance ask, and the facts that need no hash function. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Bridge Hash Consts Weigh
open Sylvanite.Comp hiding pure

theorem cost_subst_zero {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {v : Q' → ℕ}
    {g : ∀ q, Comp Q' R' (R q)} (hg : ∀ q, w q = 0 → (g q).Cost v 0) {α} {c : Comp Q R α}
    (h : c.Cost w 0) : (c.subst g).Cost v 0 := by
  induction c with
  | pure a => exact .pure ..
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)
  | query q k ih =>
    obtain ⟨h0, hk⟩ := h.of_query
    exact Cost.bind (n := 0) (m := 0) (hg q (by omega)) fun r => ih r ((hk r).mono (by omega))

theorem read_zero {Q : Type} {R : Q → Type} (β : Bridge Bytes Block Q R) {v : Bytes → ℕ} (q : Q)
    (h : ∀ i, v (β.enc ⟨q, i⟩) = 0) : (β.read q).Cost v 0 := by
  refine Cost.map ?_ _
  generalize (Finset.univ : Finset (β.I q)).toList = is
  induction is with
  | nil => exact .pure ..
  | cons i is ih => exact Cost.query' (fun _ => ih.map _) (by rw [h i])

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)
  (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q))

/-- `ι` asks only strings of the query's class, or, for the proofs, strings of their kinds. -/
structure Follows : Prop where
  str : ∀ b (v : Bytes → ℕ), v b = 0 → (ι (.inl b)).Cost v 0
  hash : ∀ q (v : Bytes → ℕ), (∀ i, v (β.enc ⟨.inl (.inl q), i⟩) = 0) →
    (ι (.inr (.inl (.inl q)))).Cost v 0
  typed : ∀ q (v : Bytes → ℕ), (∀ i, v (β.enc ⟨q, i⟩) = 0) → (∀ b, 0x40 ≤ kindOf b → v b = 0) →
    (ι (.inr q)).Cost v 0

/-- Weight one on calls of H2, as strings or typed. -/
noncomputable def wH2 : TQ C N → ℕ
  | .inl b => if kindOf b = 2 then 1 else 0
  | .inr q => wz (C.seeding N) 0 1 q

theorem under_wH2 : Under (wH2 (C := C) (N := N)) 0 1 := fun _ => le_rfl

/-- What the laws need of a finder. -/
structure Finder.Ok (E : Finder C N) : Prop where
  keep : ∀ b, E.keep b → ¬ free C b ∧ kindOf b ≠ 2
  hash : ∀ q i, E.keep (β.enc ⟨.inl (.inl q), i⟩) = false
  extract : ∀ L pk ck, (E.extract L pk ck).Cost wH2 0

variable {Leak : Type} {W : (C.suite N).Codec} {Y : Parties C N Leak} {Good : P.PkWit → Prop}
  {X : (typed W Y Good).ClientSim} (L : (typed W Y Good).Last) (Ec : (typed W Y Good).Echo X)

/-- The parties ask H2 in last steps only. -/
structure PartsApart : Prop where
  keyGen : ∀ s, ((typed W Y Good).keyGen s).Cost wH2 0
  upkeep : ∀ k, ((typed W Y Good).upkeep k).Cost wH2 0
  blindEval : ∀ k t r, ((typed W Y Good).blindEval k t r).Cost wH2 0
  validate : ∀ pk r, ((typed W Y Good).validate pk r).Cost wH2 0
  stored : ∀ sh r, ((typed W Y Good).stored sh r).Cost wH2 0
  blind : ∀ k t xs, ((typed W Y Good).blind k t xs).Cost wH2 0
  start : ∀ k t l, (X.start k t l).Cost wH2 0
  finish : ∀ st r, (X.finish st r).Cost wH2 0
  permit : ∀ r t n, (L.permit r t n).Cost wH2 0
  verdict : ∀ r t n m b, (L.verdict r t n m b).Cost wH2 0
  again : ∀ pk t r a, (Ec.again pk t r a).Cost wH2 0

theorem partsApart (T : Final.Setting C N) : PartsApart T.lst (echo T.W T.Good) where
  keyGen s := by simpa using T.w_keyGen under_wH2 s
  upkeep _ := .pure _ _
  blindEval k t r := by simpa using T.w_blindEval under_wH2 k t r
  validate pk r := by simpa using T.w_validate under_wH2 pk r
  stored sh _ := (under_wH2.up ((w_loadShort sh).map _)).map _
  blind k t xs := .bind' (.coin _ 0) (fun _ => (under_wH2.up
    (blind_cost T.W T.faithful T.costCl ..)).map _) (by simp)
  start k t l := by simpa using T.w_start under_wH2 k t l
  finish := T.w_finish under_wH2
  permit := T.w_permit under_wH2
  verdict _ _ _ _ _ := .pure _ _
  again pk t r a := by simpa using T.w_again under_wH2 pk t r a

theorem tag_h2Of (a) : wordAt (h2Of W a) 0 = tg C.id 2 0 := wordAt_zero ..

theorem kind_h2Of (h : C.Fits) (a) : kindOf (h2Of W a) = 2 :=
  kindOf_eq h.id (by decide) (by decide) (tag_h2Of a)

theorem not_free (h : C.Fits) {b k i} (hk : k < 256) (hi : i < 2 ^ 32)
    (e : wordAt b 0 = tg C.id k i) : ¬ free C b := by
  have := h.id
  rw [free, e, toNat_tg h.id hk hi]; omega

theorem kind_enc (h : C.Fits) (E : ProofBytes N) (q i) (e : wz (C.seeding N) 0 1 q = 0) :
    kindOf ((bridge h E).enc ⟨q, i⟩) ≠ 2 := by
  rcases q with (q | q | q) | q
  · have hx := C.hTag_mem N ⟨q, i⟩
    have := kindOf_eq h.id (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_hEnc N E.w ⟨q, i⟩)
    refine (this ▸ ?_ : kindOf (C.hEnc N E.w ⟨q, i⟩) ≠ 2)
    rcases q with _ | _ | _ | _ | _ | _
    case ht => cases i <;> simp [hTag]
    case h2 => exact absurd e (by simp [wz])
    all_goals simp [hTag]
  · have := E.kcl ⟨q, i⟩; change kindOf (E.cl.enc _) ≠ 2; omega
  · have := E.kpk ⟨q, i⟩; change kindOf (E.pk.enc _) ≠ 2; omega
  · have := kindOf_xEnc (w := E.w) N h ⟨q, i⟩
    change kindOf (C.xEnc N E.w _) ≠ 2
    intro e'; exact absurd (Eq.mp (congrArg (· ∈ _) e') this) (by decide)

variable {β ι L Ec} {dev : X.Dev → P.F} {E : Finder C N}

theorem read_some {b a} (e : (shape W X dev L E ι).read b = some a) :
    ∃ x, h2Of W x = b ∧ a = (kref C x.1, W.tag x.2.1, W.input x.2.2.1, x.2.2.2) := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨x, partialInv_some hx, rfl⟩

theorem kind_of_read (h : C.Fits) {b} (e : (shape W X dev L E ι).read b ≠ none) : kindOf b = 2 := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨x, rfl, -⟩ := read_some ha
  exact kind_h2Of h x

theorem kref_inj : Function.Injective (kref C) := fun _ _ e => encD_injective (List.cons.inj e).2

theorem static (h : C.Fits) (hE : E.Ok β) (hd : ∀ d, dev d = 1 ↔ d = X.one)
    (ho : ∀ b r, L.out (.inl b) r = encD (digest r)) :
    Static (aux W dev L E Ec ι) encD (free C) where
  bytes_inj := encD_injective
  enc_inj := Params.encF_injective h.p
  dev_one := hd
  last_read q a e := by
    obtain ⟨x, rfl, rfl⟩ := read_some e
    show h2In C ((partialInv (kref C) (kref C x.1)).getD 0, _) = _
    rw [Function.partialInv_left kref_inj]; rfl
  out := ho
  free q hq := by
    refine ⟨by_contra fun e => ?_, by_contra fun e => (hE.keep q (Bool.not_eq_false _ ▸ e)).1 hq⟩
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨x, rfl, -⟩ := read_some ha
    exact not_free h (by decide) (by decide) (tag_h2Of x) hq
  keep q hq := by_contra fun e => (hE.keep q hq).2 (kind_of_read h e)
  nonce ys hy := by
    simp only [aux, decide_eq_true_eq, List.length_map, List.mem_map]
    exact ⟨hy, by rintro _ ⟨y, -, rfl⟩; simp⟩

theorem avoids (h : C.Fits) {B : ProofBytes N} (hι : Follows (bridge h B) ι) {α}
    {c : Comp (TQ C N) (TR C N) α} (hc : c.Cost wH2 0) :
    Avoids (c.subst ι) ((shape W X dev L E ι).read · ≠ none) := by
  refine cost_subst_zero (fun q e => ?_) hc
  rcases q with b | q
  · refine hι.str b _ (if_neg fun e' => ?_)
    simp [wH2, kind_of_read h e'] at e
  · refine hι.typed q _ (fun i => if_neg fun e' => kind_enc h B q i e (kind_of_read h e'))
      fun b hb => if_neg fun e' => ?_
    have := kind_of_read h e'; omega

/-- Weight zero on the two hashes that a symbol needs. -/
def wSym : TQ C N → ℕ
  | .inr (.inl (.inl (.ht ..))) | .inr (.inl (.inl (.h1 ..))) => 0
  | _ => 1

theorem symbol_cost (k r t x) :
    (liftR (symbol W k r t x) : Comp (TQ C N) (TR C N) _).Cost wSym 0 := by
  refine Cost.liftR ?_
  unfold symbol; split
  swap; · exact .pure _ _
  rw [Seeding.lift, subst_bind]
  refine .bind (n := 0) (m := 0) (Cost.ask _) fun r => ?_
  split
  swap; · exact .pure _ _
  rw [subst_bind]
  exact .bind (n := 0) (m := 0) (Cost.ask _) fun _ => .pure _ _

theorem apart (h : C.Fits) {B : ProofBytes N} (hι : Follows (bridge h B) ι)
    (hE : E.Ok (bridge h B)) (p : PartsApart L Ec) : Apart (aux W dev L E Ec ι) where
  derive m l := by
    refine avoids h hι (c := (typed W Y Good).derive m l) 
      ((((Cost.ask (w := wH2) (R := TR C N) (.inl _)).mono (le_of_eq (if_neg ?_))).map _).map _)
    have : wordAt (deriveIn C m l) 0 =
      wordAt ("Sylvanit".toList.map (BitVec.ofNat 8 ·.toNat)) 0 := rfl
    rw [kindOf, this]; decide +kernel
  keyGen _ := avoids h hι (p.keyGen _)
  upkeep _ := avoids h hι (p.upkeep _)
  blindEval _ _ _ := avoids h hι (p.blindEval ..)
  again _ _ _ _ := avoids h hι (p.again ..)
  validate _ _ := avoids h hι (p.validate ..)
  stored _ _ := avoids h hι (p.stored ..)
  blind _ _ _ := avoids h hι (p.blind ..)
  start _ _ _ := avoids h hι (p.start ..)
  finish _ _ := avoids h hι (p.finish ..)
  permit _ _ _ := avoids h hι (p.permit ..)
  verdict _ _ _ _ _ := avoids h hι (p.verdict ..)
  extract _ _ _ := avoids h hι (hE.extract ..)
  symbol k r t x := by
    refine cost_subst_zero (fun q e => ?_) (symbol_cost k r t x)
    rcases q with b | ((q | q) | q)
    case inl | inr.inl.inr | inr.inr => cases e
    refine hι.hash q _ fun i => if_neg ?_
    rintro (e' | e')
    · refine kind_enc h B _ i ?_ (kind_of_read h e')
      cases q <;> first | rfl | cases e
    · exact absurd (hE.hash q i) (Bool.not_eq_false _ ▸ e')

theorem extract_steps {St Msg Leaf D X α : Type} (st : St) (rt : D) (f : X → α) :
    Comp.QBound (do
      let h₀ ← (Nizk.romOracle (Msg := Msg) (Leaf := Leaf)).hash (.init st)
      let h₁ ← Nizk.romOracle.hash (.root h₀ rt)
      let x ← Nizk.romOracle.xof (.chal 0 h₁)
      pure (f x)) 3 :=
  .bind (m := 2) (Cost.ask _) fun _ => .bind (m := 1) (Cost.ask _) fun _ =>
    .bind (m := 0) (Cost.ask _) fun _ => .pure _ _

theorem finder_ok {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K}
    {k : Nizk.KeyCfg P} (h : C.Fits) (f : ProofFits c k) (W) :
    (finder W (bridge h (proofBytes h f))).Ok (bridge h (proofBytes h f)) where
  keep b hb := by
    obtain ⟨⟨q, i⟩, hx, hk⟩ := Option.any_eq_true _ _ |>.1 hb
    obtain rfl := Bridge.dec_eq_some _ hx
    refine ⟨?_, kind_enc h _ q i ?_⟩
    · rcases q with (q | q | q) | q
      · cases hk
      · cases hk
      · obtain ⟨j, n, hj, hn, e⟩ := (C.pkCodec k).toWire.enc_tag (B := k.B) ⟨q, i⟩
        exact not_free h (by omega) hn (e.trans (C.tag_dom 0x80 j n))
      · have hx := xTag_mem _ h ⟨q, i⟩
        exact not_free h (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_xEnc _ _ ⟨q, i⟩)
    · rcases q with (q | q) | q
      · cases hk
      all_goals rfl
  hash q i := by
    show Option.any _ (Bridge.dec _ _) = false
    rw [Bridge.dec_enc]; rfl
  extract L pk _ := by
    refine under_wH2.up ?_
    unfold Entries.extract; split
    · exact .pure _ _
    refine lift_cost ((pk_cost (a := 0) (n := 3) ?_).mono (zero_mul _).le)
    exact extract_steps ..

theorem entropy (T : Final.Setting C N) (h : C.Spreads) (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)) :
    EntropyCore (T.sch.lower ι) (T.sim.lower ι) (P.blindTries * (2 ^ num(digestBits))⁻¹)
      (P.blindTries * (2 ^ 131)⁻¹) := fun H ck t lens ps => by
  have := ((clientSim_prefix h T.wcl T.E.w T.Good ck t lens ps.toList).subst ι).eval H
  simp only [Finset.mem_toList, Finset.length_toList] at this
  refine le_trans this (le_of_eq (by ring))

/-- `EntropyCore` with numbers, for at most 32 attempts. -/
theorem entropy_closed (T : Final.Setting C N) (h : C.Spreads) (hb : P.blindTries ≤ 32)
    (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)) :
    EntropyCore (T.sch.lower ι) (T.sim.lower ι) (2 ^ num(digestBits - 5))⁻¹ (2 ^ 126)⁻¹ := fun H ck t lens ps => by
  have e : ∀ n : ℕ, (P.blindTries : ℝ≥0∞) * (2 ^ (n + 5))⁻¹ ≤ (2 ^ n)⁻¹ := fun n => by
    calc _ ≤ (2 ^ 5 : ℝ≥0∞) * (2 ^ (n + 5))⁻¹ := by gcongr; exact_mod_cast hb
      _ = _ := by
        rw [pow_add, ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
          ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  refine (entropy T h ι H ck t lens ps).trans ?_
  gcongr
  exacts [e num(digestBits - 5), e 126]

end Sylvanite.Final.Uc
