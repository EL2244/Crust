import Sylvanite.Proof.Math.Final.KeyClaim
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-! Key soundness and binding reduce to one typed claim, under every function for which the digest of a key
proof is the hash of its words. -/
open ENNReal
namespace Sylvanite.Final
open Function (partialInv)
open Model Scheme Suite Seeding Hash
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  {Leak : Type} (Y : Parties C N Leak) (G₀ Good : P.PkWit → Prop)

/-- The claim that a key accepted under the reference `r` makes against the first one. -/
noncomputable def claimOf (valid : List (Bytes × Bytes)) (l : Load) (r : Bytes) :
    (C.seeding N).M (Option (C.seeding N).Claim) :=
  match (valid.lookup r).bind fun b => partialInv W.pk (cut b), l with
  | some k, .full pk _ => (partialInv W.pk (cut pk)).elim (.pure none) fun k' =>
      (fun d => some (k, (k'.1, d), k'.2)) <$> extra (Z := C.seeding N) (.kid2 k'.2)
  | some k, .short sh _ => .pure ((partialInv
      (fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2)) sh).map (k, ·, k.2))
  | none, _ => .pure none

/-- Keeps the first claim that wins. -/
noncomputable def keep (c : Option (C.seeding N).Claim) (valid : List (Bytes × Bytes)) (l : Load)
    (r : Option Bytes) : (C.seeding N).M (Option (C.seeding N).Claim) :=
  match c, r with
  | none, some r => claimOf W valid l r >>= fun o => o.elim (.pure none) fun k =>
      (fun b => if b then some k else none) <$> (C.seeding N).claimJudge Good k
  | _, _ => .pure c

noncomputable def claimClients : ∀ q : Cli (List Bytes),
    (typed W Y G₀).Clients × Option (C.seeding N).Claim → Comp (TQ C N) (TR C N)
      (q.Ans Leak × (typed W Y G₀).Clients × Option (C.seeding N).Claim)
  | .load l, s => (typed W Y G₀).clients ⊤ (.load l) s.1 >>= fun o =>
      (fun c => (o.1, o.2, c)) <$> liftR (keep W Good s.2 o.2.valid l o.1.2)
  | q, s => (fun o => (o.1, o.2, s.2)) <$> (typed W Y G₀).clients ⊤ q s.1

variable {M : Model (TQ C N) (TR C N)} {α : Type}

/-- Plays the clients for `A` and names a claim; `k₀` if none wins. -/
noncomputable def claimant (k₀ : (C.seeding N).Claim) (A : Env M Leak α) :
    M.Prog (C.seeding N).Claim :=
  (fun o => o.2.2.getD k₀) <$> serve (claimClients W Y G₀ Good) A ({}, none)

/-- The probability that `B` names a winning claim. -/
noncomputable def claimAdv (B : M.Prog (C.seeding N).Claim) : ℝ≥0∞ :=
  M.run (B >>= fun k => hon (liftR ((C.seeding N).claimJudge Good k))) true

/-- The loaders of `Y` return only what those of `attempts` can return, in at most `c` queries. -/
structure Loads (c : ℕ) : Prop where
  validate : ∀ H b, ∀ o ∈ ((Y.validate b).eval H).support,
    o.2 ∈ (((C.seeding N).wValidate W (cut b)).eval H).support
  load : ∀ H b, ∀ o ∈ ((Y.load b).eval H).support, o.2 ∈ ((loadShort C N b).eval H).support
  qv : ∀ b, (Y.validate b).QBound c
  ql : ∀ b, (Y.load b).QBound c

/-- Keys are written as in SPEC 9.1, with `w` for the words of the proof; this encoding is injective, and the
verifier of key proofs is deterministic. -/
structure KeyEnc (w : N.pk.Proof → List Word) : Prop where
  pk : ∀ k, W.pk k = C.encPk k.1 (w k.2)
  inj : Function.Injective fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2
  det : ∀ st A π, (N.pk.verify st A π).Det

def Kid2Ok (w : N.pk.Proof → List Word) (H : ∀ q, TR C N q) : Prop :=
  ∀ π, digest (H (.inl (hashIn (tg C.id 0 2) (w π)))) = H (.inr (.inr (.kid2 π)))

section fixed
variable {W Y G₀ Good} {w : N.pk.Proof → List Word} {H : ∀ q, TR C N q}
  {good : Bytes → Bytes → Comp (TQ C N) (TR C N) Bool}

/-- The typed part of `H`. -/
abbrev tp (H : ∀ q, TR C N q) : ∀ q, (C.seeding N).R q := fun q => H (.inr q)

theorem eval_liftR_tp {β} (c : (C.seeding N).M β) :
    (liftR c : Comp (TQ C N) (TR C N) β).eval H = c.eval (tp H) :=
  eval_subst_ask (R := TR C N) H Sum.inr c

theorem kref_eq {a b} (h : kref C a = kref C b) : a = b := encD_injective (List.cons.inj h).2

variable (W) in
/-- `b` encodes `k`, which is accepted as `ck`. -/
def Accepts (H : ∀ q, TR C N q) (b : Bytes) (k : PubKey C.hashes × N.pk.Proof)
    (ck : (C.suite N).ClientKey) : Prop :=
  partialInv W.pk (cut b) = some k ∧
    Gives (tp H) ((C.seeding N).lift ((C.suite N).checkKey k.1 k.2)) (some ck)

theorem accepts_of (E : KeyEnc W w) {b ck}
    (h : some ck ∈ (((C.seeding N).wValidate W (cut b)).eval (tp H)).support) :
    ∃ k, Accepts W H b k ck := by
  unfold wValidate at h
  split at h
  · next k hk =>
    obtain ⟨o, ho, -⟩ := gives_checkKey (Z := C.seeding N) E.det (tp H) k.1 k.2
    rw [ho] at h
    exact ⟨k, hk, ho.trans (congrArg _ ((PMF.mem_support_pure_iff _ _).1 h).symm)⟩
  · simp at h

theorem Accepts.facts (E : KeyEnc W w) {b k ck} (h : Accepts W H b k ck) :
    b = C.encPk k.1 (w k.2) ∧ cut b = b ∧ C.toA (tp H (.inl (.inl (.expA k.1.seed)))) = some ck.K.A ∧
      ck.kid = tp H (.inr (.kid0 (tp H (.inr (.kid1 k.1))) (tp H (.inr (.kid2 k.2))))) := by
  obtain ⟨o, ho, h2⟩ := gives_checkKey (Z := C.seeding N) E.det (tp H) k.1 k.2
  have e : o = some ck := by
    have := ho.symm.trans h.2
    exact Eq.symm (by simpa using congrArg (· (some ck)) this)
  have h1 := (E.pk k).symm.trans (partialInv_some h.1)
  have hc : cut b = b := by
    unfold cut at h1 ⊢
    split_ifs at h1 ⊢
    · rfl
    · simp [Consts.encPk, Consts.header] at h1
  exact ⟨(h1.trans hc).symm, hc, h2 ck e⟩

open Classical in
theorem gives_judge {k : (C.seeding N).Claim} {b ck} (h : Accepts W H b k.1 ck) :
    Gives (tp H) ((C.seeding N).claimJudge Good k) (decide
      ((¬ ∃ x : P.PkWit, x.Encrypts ck.K ∧ Good x) ∨
        tp H (.inr (.kid0 (tp H (.inr (.kid1 k.2.1.1))) k.2.1.2)) = ck.kid ∧
          k.2.1 ≠ (k.1.1, tp H (.inr (.kid2 k.1.2))) ∨
        tp H (.inr (.kid2 k.2.2)) = tp H (.inr (.kid2 k.1.2)) ∧ k.2.2 ≠ k.1.2)) := by
  have := h.2
  simp only [Gives] at this ⊢
  simp only [claimJudge, eval_bind, this, PMF.pure_bind, kidFrom, extra, eval_ask, eval_pure]
  congr 1
  simp
  rfl

abbrev Pairs := List (Bytes × Bytes)

variable (W Y G₀ good H) in
/-- No check of `keyAdv` fails. -/
structure AllGood (valid short : Pairs) : Prop where
  valid' : ∀ v ∈ valid, Gives H (good v.2 v.1) true ∧ valid.lookup v.1 = some v.2
  short' : ∀ v ∈ short, ∃ pk, valid.lookup v.1 = some pk ∧
    Gives H ((typed W Y G₀).shorten pk) (some v.2)

variable (W Y G₀ Good good H) in
structure Inv (valid short pinned : Pairs) (c : Option (C.seeding N).Claim) : Prop where
  pinned : ∀ v ∈ pinned, v.1 = v.2
  shape : ∀ v ∈ valid, ∃ k ck, Accepts W H v.2 k ck ∧ v.1 = kref C ck.kid
  wins : ∀ k, c = some k → Gives (tp H) ((C.seeding N).claimJudge Good k) true
  good : c = none → AllGood W Y G₀ H good valid short

theorem lookup_append_of {l l' : List (Bytes × Bytes)} {a b} (h : l.lookup a = some b) :
    (l ++ l').lookup a = some b := by simp [List.lookup_append, h]

theorem lookup_of_mem {l : List (Bytes × Bytes)} {a} (h : a ∈ l.map Prod.fst) :
    ∃ b, l.lookup a = some b ∧ (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases e : a = x.1
    · exact ⟨x.2, by simp [List.lookup, e], by simp [e]⟩
    · obtain ⟨b, h1, h2⟩ := ih (by simpa [e] using h)
      exact ⟨b, by rw [List.lookup, beq_false_of_ne e]; exact h1, by simp [h2]⟩

/-- What `keep` returns when the claim is `k`. -/
theorem mem_keep {valid l r k b} (h1 : Gives (tp H) (claimOf W valid l r) (some k))
    (h2 : Gives (tp H) ((C.seeding N).claimJudge Good k) b) :
    Gives (tp H) (keep W Good none valid l (some r)) (if b then some k else none) := by
  simp only [Gives] at *
  simp [keep, h1, h2, PMF.pure_map]

theorem keep_old {c valid l r} (h : c ≠ none ∨ r = none) :
    keep W Good c valid l r = .pure c := by
  unfold keep; split
  · simp at h
  · rfl

variable (W Good good) in
/-- An accepted key with a witness passes the test `good`. -/
def PassesKey : Prop := ∀ H b k ck r, Accepts W H b k ck →
  (∃ x : P.PkWit, x.Encrypts ck.K ∧ Good x) → Gives H (good b r) true

theorem passes_true : PassesKey W Good fun _ _ => pure true := fun _ _ _ _ _ _ _ => rfl

theorem passes_goodKey : PassesKey W Good (goodKey W Good) := by
  intro H b k ck r h hw
  have := h.2
  simp only [Gives] at this ⊢
  simp [goodKey, eval_liftR_tp, wValidate, h.1, this, hw]

theorem Accepts.shorten (E : KeyEnc W w) (hH : Kid2Ok w H) {b k ck} (h : Accepts W H b k ck) :
    Gives H ((typed W Y G₀).shorten b)
      (some (C.encPk k.1 (List.ofFn (show Digest from tp H (.inr (.kid2 k.2)))))) := by
  obtain ⟨h1, h2, h3, -⟩ := h.facts E
  have e : partialInv (fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2) (cut b) =
      some (k.1, w k.2) := by rw [h2, h1]; exact Function.partialInv_left E.inj (k.1, w k.2)
  simp only [Gives, typed, e, eval_bind, eval_liftR_tp, lift, Suite.hash, subst_ask, base, eval_ask,
    PMF.pure_bind, h3, hashStr, eval_map, PMF.pure_map]
  exact congrArg (fun d : Digest => PMF.pure (some (C.encPk k.1 (List.ofFn d)))) (hH k.2)

theorem inv_full (E : KeyEnc W w) (hg : PassesKey W Good good) {valid short pinned c} (h : Inv W Y G₀ Good H good valid short pinned c)
    {pk k ck} (ha : Accepts W H pk k ck) (ref : Option Bytes) {pinned'}
    (hp : ∀ v ∈ pinned', v.1 = v.2) :
    ∀ c' ∈ ((keep W Good c (valid ++ [(kref C ck.kid, pk)]) (.full pk ref)
      (some (kref C ck.kid))).eval (tp H)).support,
      Inv W Y G₀ Good H good (valid ++ [(kref C ck.kid, pk)]) short pinned' c' := by
  have sh : ∀ v ∈ valid ++ [(kref C ck.kid, pk)], ∃ k ck, Accepts W H v.2 k ck ∧ v.1 = kref C ck.kid := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact h.shape v hv
    · obtain rfl := List.mem_singleton.1 hv; exact ⟨k, ck, ha, rfl⟩
  intro c' hc
  cases c with
  | some c =>
    rw [keep_old (.inl (by simp))] at hc
    obtain rfl : c' = some c := by simpa using hc
    exact ⟨hp, sh, h.wins, nofun⟩
  | none =>
    obtain ⟨b, hb, hm⟩ := lookup_of_mem (l := valid ++ [(kref C ck.kid, pk)]) (a := kref C ck.kid)
      (by simp)
    obtain ⟨k₁, ck₁, a₁, e₁⟩ := sh _ hm
    have hj := gives_judge (Good := Good) (k := (k₁, (k.1, tp H (.inr (.kid2 k.2))), k.2)) a₁
    rw [mem_keep (by simp [Gives, claimOf, hb, a₁.1, ha.1, extra]; rfl) hj] at hc
    have hc := (PMF.mem_support_pure_iff _ _).1 hc
    refine ⟨hp, sh, fun x hx => ?_, fun hx => ?_⟩
    · split_ifs at hc with hw
      · rw [hc] at hx; cases hx; rwa [hw] at hj
      · rw [hc] at hx; cases hx
    · split_ifs at hc with hw
      · rw [hc] at hx; cases hx
      have g := h.good rfl
      simp only [decide_eq_true_eq, not_or, not_not, not_and] at hw
      obtain ⟨w1, w2, w3⟩ := hw
      have e := w2 ((ha.facts E).2.2.2.symm.trans (kref_eq e₁))
      have e' : k = k₁ := Prod.ext (Prod.mk.inj e).1 (w3 (Prod.mk.inj e).2)
      subst e'
      obtain rfl : b = pk := (a₁.facts E).1.trans (ha.facts E).1.symm
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rcases List.mem_append.1 hv with hv | hv
        · exact ⟨(g.valid' v hv).1, lookup_append_of (g.valid' v hv).2⟩
        · obtain rfl := List.mem_singleton.1 hv; exact ⟨hg _ _ _ _ _ a₁ w1, hb⟩
      · obtain ⟨p, h1, h2⟩ := g.short' v hv
        exact ⟨p, lookup_append_of h1, h2⟩

theorem inv_short (E : KeyEnc W w) (hH : Kid2Ok w H) {valid short pinned c}
    (h : Inv W Y G₀ Good H good valid short pinned c) {sh ck}
    (ha : some ck ∈ ((loadShort C N sh).eval (tp H)).support) (hr : kref C ck.kid ∈ valid.map Prod.fst)
    (ref : Bytes) {pinned'} (hp : ∀ v ∈ pinned', v.1 = v.2) :
    ∀ c' ∈ ((keep W Good c valid (.short sh ref) (some (kref C ck.kid))).eval (tp H)).support,
      Inv W Y G₀ Good H good valid (short ++ [(kref C ck.kid, sh)]) pinned' c' := by
  intro c' hc
  cases c with
  | some c =>
    rw [keep_old (.inl (by simp))] at hc
    obtain rfl : c' = some c := by simpa using hc
    exact ⟨hp, h.shape, h.wins, nofun⟩
  | none =>
    obtain ⟨b, hb, hm⟩ := lookup_of_mem hr
    obtain ⟨k₁, ck₁, a₁, e₁⟩ := h.shape _ hm
    unfold loadShort at ha
    split at ha
    · simp at ha
    next pk d hk =>
    have hkid : ck.kid = tp H (.inr (.kid0 (tp H (.inr (.kid1 pk))) d)) := by
      simp only [eval_bind, lift, Suite.hash, subst_ask, base, eval_ask, PMF.pure_bind] at ha
      split at ha
      · simp only [kidFrom, extra, eval_bind, eval_ask, PMF.pure_bind] at ha
        obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff _ _).1 ha)
        rfl
      · simp at ha
    have hj := gives_judge (Good := Good) (k := (k₁, (pk, d), k₁.2)) a₁
    rw [mem_keep (by simp only [Gives, claimOf, hb, a₁.1, hk, Option.bind_some]; rfl) hj] at hc
    have hc := (PMF.mem_support_pure_iff _ _).1 hc
    refine ⟨hp, h.shape, fun x hx => ?_, fun hx => ?_⟩
    · split_ifs at hc with hw
      · rw [hc] at hx; cases hx; rwa [hw] at hj
      · rw [hc] at hx; cases hx
    · split_ifs at hc with hw
      · rw [hc] at hx; cases hx
      have g := h.good rfl
      simp only [decide_eq_true_eq, not_or, not_not, not_and] at hw
      have e := hw.2.1 (hkid.symm.trans (kref_eq e₁))
      refine ⟨g.valid', fun v hv => ?_⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact g.short' v hv
      · obtain rfl := List.mem_singleton.1 hv
        refine ⟨b, hb, ?_⟩
        have := a₁.shorten (Y := Y) (G₀ := G₀) E hH
        cases e
        exact partialInv_some hk ▸ this

theorem mem_expect {ref} {c : (C.seeding N).M (Leak × Option (C.suite N).ClientKey)} {o}
    (h : o ∈ ((expect ref <$> (liftR c : Comp (TQ C N) (TR C N) _)).eval H).support) {ck}
    (e : o.2 = some ck) : (∀ r, ref = some r → r = kref C ck.kid) ∧
      ∃ o' ∈ (c.eval (tp H)).support, o'.2 = some ck := by
  rw [eval_map, eval_liftR_tp] at h
  obtain ⟨o', ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 e
  exact ⟨by rintro r rfl; simpa using h2, o', ho, h1⟩

theorem inv_step (E : KeyEnc W w) (hg : PassesKey W Good good) {n} (hY : Loads W Y n) (hH : Kid2Ok w H) (q s)
    (h : Inv W Y G₀ Good H good s.1.valid s.1.short s.1.pinned s.2) :
    ∀ o ∈ ((claimClients W Y G₀ Good q s).eval H).support,
      Inv W Y G₀ Good H good o.2.1.valid o.2.1.short o.2.1.pinned o.2.2 := by
  obtain ⟨s, c⟩ := s
  intro o ho
  rcases q with (⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · simp only [claimClients, clients, eval_bind, eval_map, eval_liftR_tp, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
    obtain ⟨_, ⟨⟨l, k⟩, hk, rfl⟩, c', hc, rfl⟩ := ho
    cases k with
    | none =>
      erw [keep_old (.inr rfl)] at hc
      obtain rfl : c' = c := by simpa using hc
      simpa using h
    | some ck =>
      obtain ⟨h1, o', h2, h3⟩ := mem_expect hk rfl
      obtain ⟨k, ha⟩ := accepts_of E (h3 ▸ hY.validate _ _ _ h2)
      refine inv_full E hg h ha ref (fun v hv => ?_) c' hc
      rcases List.mem_append.1 hv with hv | hv
      · exact h.pinned v hv
      · cases ref with
        | none => simp at hv
        | some r => obtain rfl := List.mem_singleton.1 (show v ∈ [(r, kref C ck.kid)] from hv)
                    exact h1 r rfl
  · simp only [claimClients, clients] at ho
    split_ifs at ho with hr
    · simp only [eval_bind, eval_map, eval_liftR_tp, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
      obtain ⟨_, ⟨⟨l, k⟩, hk, rfl⟩, c', hc, rfl⟩ := ho
      cases k with
      | none =>
        erw [keep_old (.inr rfl)] at hc
        obtain rfl : c' = c := by simpa using hc
        simpa using h
      | some ck =>
        obtain ⟨h1, o', h2, h3⟩ := mem_expect hk rfl
        obtain rfl := h1 ref rfl
        refine inv_short E hH h (h3 ▸ hY.load _ _ _ h2) hr _ (fun v hv => ?_) c' hc
        rcases List.mem_append.1 hv with hv | hv
        · exact h.pinned v hv
        · obtain rfl := List.mem_singleton.1 hv; rfl
    · simp only [pure_def, pure_bind', keep_old (.inr rfl), eval_map, eval_liftR_tp, eval_pure,
        PMF.pure_map, PMF.mem_support_pure_iff] at ho
      subst ho; exact h
  · simp only [claimClients, clients, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    split at ho
    · simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure,
        PMF.mem_support_pure_iff] at ho
      obtain ⟨_, -, rfl⟩ := ho; exact h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact h
  · simp only [claimClients, clients, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    split at ho
    · split_ifs at ho
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact h
      · simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure,
          PMF.mem_support_pure_iff] at ho
        obtain ⟨_, -, rfl⟩ := ho; exact h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact h

theorem forget_step (q s) :
    ((claimClients W Y G₀ Good q s).eval H).map (fun o => (o.1, o.2.1)) =
      ((typed W Y G₀).clients ⊤ q s.1).eval H := by
  rcases q with l | _ | _
  · simp only [claimClients, eval_bind, eval_map, PMF.map_bind, PMF.map_comp]
    refine (congrArg _ (funext fun o => PMF.map_const _ o)).trans (PMF.bind_pure _)
  all_goals simp only [claimClients, eval_map, PMF.map_comp]; exact PMF.map_id _

theorem gives_every {Q : Type} {R : Q → Type} {H : ∀ q : Q, R q} {l : List (Comp Q R Bool)}
    (h : ∀ c ∈ l, Gives H c true) : Gives H (every l) true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have h1 : c.eval H = _ := h c (by simp)
    have h2 : (every l).eval H = _ := ih fun i hi => h i (by simp [hi])
    simp [Gives, every_cons, h1, h2]

end fixed

variable {W Y G₀ Good} {w : N.pk.Proof → List Word}
  {good : Bytes → Bytes → Comp (TQ C N) (TR C N) Bool}

theorem judge_le {Q : Type} {R : Q → Type} {M : Model Q R} {H τ e} {t : τ} {α β : Type}
    {c : M.Prog α} {c' : M.Prog β} {f : α → Comp Q R Bool} {g : β → Comp Q R Bool} {Φ}
    (L : Lift Φ 0 ((M.at H e t).run c) ((M.at H e t).run c'))
    (h : ∀ a b, Φ a b → Gives H (f a) true ∨ Gives H (g b) true) :
    Pr ((M.at H e t).run (c >>= fun a => (Model.hon (f a) : M.Prog Bool))) (· = false) ≤
      Pr ((M.at H e t).run (c' >>= fun b => (Model.hon (g b) : M.Prog Bool))) (· = true) + 0 := by
  rw [at_run_bind_hon, at_run_bind_hon]
  refine le_of_le_of_eq ((L.bind (Ψ := fun a b => a = false → b = true) (δ := 0) fun a _ b _ p =>
    Lift.of_forall fun x hx y hy e => ?_).pr_le fun _ _ h => h) (by rw [add_zero (0 : ℝ≥0∞)])
  rcases h a b p with k | k
  · rw [k, PMF.mem_support_pure_iff] at hx; rw [hx] at e; cases e
  · rwa [k, PMF.mem_support_pure_iff] at hy

theorem gives_checks {Q : Type} {R : Q → Type} {H : ∀ q : Q, R q} {valid short pinned : Pairs}
    {good : Bytes → Bytes → Comp Q R Bool} {shorten : Bytes → Comp Q R (Option Bytes)}
    (h₁ : ∀ v ∈ pinned, v.1 = v.2)
    (h₂ : ∀ v ∈ valid, Gives H (good v.2 v.1) true ∧ valid.lookup v.1 = some v.2)
    (h₃ : ∀ v ∈ short, ∃ pk, valid.lookup v.1 = some pk ∧ Gives H (shorten pk) (some v.2)) :
    Gives H (every (pinned.map (fun v => pure (v.1 == v.2)) ++ valid.map (fun v =>
        (· && valid.lookup v.1 == some v.2) <$> good v.2 v.1) ++
      short.map fun v => (valid.lookup v.1).elim (pure false) fun pk =>
        (· == some v.2) <$> shorten pk)) true := by
  refine gives_every fun c hc => ?_
  simp only [List.mem_append, List.mem_map] at hc
  rcases hc with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · simp [Gives, h₁ v hv]
  · have := (h₂ v hv).1
    simp only [Gives] at this
    simp [Gives, this, (h₂ v hv).2]
  · obtain ⟨pk, h1, h2⟩ := h₃ v hv
    simp only [Gives] at h2
    simp [Gives, h1, h2, PMF.pure_map]

theorem lift_claim (E : KeyEnc W w) (hg : PassesKey W Good good) {n} (hY : Loads W Y n) {H} (hH : Kid2Ok w H) {τ} (e) (t : τ)
    (A : Env M Leak α) : Lift (fun o o' => o.1 = o'.1 ∧ o.2 = o'.2.1 ∧
      Inv W Y G₀ Good H good o'.2.1.valid o'.2.1.short o'.2.1.pinned o'.2.2) 0
      ((M.at H e t).run (serve (M := M) ((typed W Y G₀).clients ⊤) A {}))
      ((M.at H e t).run (serve (M := M) (claimClients W Y G₀ Good) A ({}, none))) := by
  have sa {σ} (h : ∀ q, σ → Comp (TQ C N) (TR C N) (Cli.Ans Leak q × σ)) (s : σ) :
      serve (M := M) h A s = serve (M := M.at H e t) h A s := by
    unfold serve; congr 1; funext q s; cases q <;> rfl
  rw [sa, sa]
  refine serve_lift (M := M) (H := H) (h := (typed W Y G₀).clients ⊤) (h' := claimClients W Y G₀ Good) e t
    (fun s s' => s = s'.1 ∧ Inv W Y G₀ Good H good s'.1.valid s'.1.short s'.1.pinned s'.2) ?_ A
    (s := {}) (s' := ({}, none)) ⟨rfl, by simp, by simp, nofun, fun _ => ⟨by simp, by simp⟩⟩
  rintro q _ s ⟨rfl, h⟩
  rw [← forget_step]
  exact Lift.map_left (Lift.refl _ fun o ho => ⟨rfl, rfl, inv_step E hg hY hH q s h o ho⟩)

/-- **From the key game to one claim**, in every model that averages over functions under which the digest of a
key proof is the hash of its words (`Kid2Ok`). -/
theorem keyAdv_le_claim (E : KeyEnc W w) (hg : PassesKey W Good good) {n} (hY : Loads W Y n)
    (hM : M.Pointwise (Kid2Ok w))
    (k₀) (A : Env M Leak α) :
    (typed W Y G₀).keyAdv good A ≤ claimAdv Good (claimant W Y G₀ Good k₀ A) := by
  have pf (p : PMF Bool) : p false = Pr p (· = false) := by
    rw [Pr, show {a | a = false} = {false} from rfl, PMF.toOuterMeasure_apply_singleton]
  rw [Scheme.keyAdv, claimAdv, pf, ← pr_true_eq, claimant, bind_map_left]
  refine (hM.pr_le (ε := 0) fun H hH τ e t => ?_).trans_eq (add_zero _)
  refine judge_le (lift_claim (G₀ := G₀) E hg hY hH e t A) ?_
  rintro ⟨_, _⟩ ⟨_, s, _ | k⟩ ⟨-, rfl, h⟩
  · exact .inl (gives_checks h.pinned (h.good rfl).valid' (h.good rfl).short')
  · exact .inr ((eval_liftR_tp _).trans (h.wins k rfl))

/-! ### Queries -/

theorem Cost.sim_on {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {v w : Q → ℕ} {w' : Q' → ℕ}
    {h : ∀ q, σ → Comp Q' R' (R q × σ)} (hh : ∀ q s, v q = 0 → (h q s).Cost w' (w q))
    {c : Comp Q R α} {n : ℕ} (hc : c.Cost w n) (h0 : c.Cost v 0) (s : σ) :
    (c.sim h s).Cost w' n := by
  induction hc generalizing s with
  | pure a n => exact Cost.pure _ _
  | query q k n _ ih =>
    have := h0.of_query
    exact (hh q s (by omega)).bind fun o => ih o.1 ((this.2 _).mono (by omega)) o.2
  | sample p k n _ ih => exact Cost.sample _ _ _ fun b => ih b (h0.of_sample b) s

theorem qb_keep {cv} (hv : ∀ st A π, (N.pk.verify st A π).QBound cv) (c valid l r) :
    (keep W Good c valid l r).QBound (cv + 9) := by
  unfold keep; split
  · refine Cost.bind' (n := 1) (m := cv + 8) ?_ ?_ (by omega)
    · unfold claimOf; split
      · cases partialInv W.pk (cut _)
        · exact .pure _ _
        · exact Cost.map (Cost.ask (w := fun _ => 1) _) _
      all_goals exact .pure _ _
    · rintro (_ | k)
      · exact .pure _ _
      · exact (qb_claimJudge (Z := C.seeding N) hv k).map _
  · exact .pure _ _

theorem qb_load {n} (hY : Loads W Y n) (l s) :
    ((typed W Y G₀).clients ⊤ (.load l) s).QBound n := by
  rcases l with ⟨pk, r⟩ | ⟨sh, r⟩
  · exact Cost.bind (m := 0) (Cost.map (Cost.liftR (hY.qv pk)) _) fun _ => .pure _ _
  · simp only [clients]
    split_ifs
    · exact Cost.bind (m := 0) (Cost.map (Cost.liftR (hY.ql sh)) _) fun _ => .pure _ _
    · exact .pure _ _

theorem cost_claimant {n cv} (hY : Loads W Y n) (hv : ∀ st A π, (N.pk.verify st A π).QBound cv)
    (k₀) {A : Env M Leak α} {qH qL} (h : EnvBound A qH qL 0 0) :
    (claimant W Y G₀ Good k₀ A).Cost (Sum.elim M.cost fun _ => 1) (qH + (n + cv + 9) * qL) := by
  refine Cost.map (Cost.sim_on ?_ (Cost.add h.hash (h.load.smul (n + cv + 9)))
    (h.start.add h.finish) _) _
  rintro (q | l | _ | _) s e
  · exact Cost.map (Cost.ask ..) _
  · refine (cost_hon (n := n + (cv + 9)) ?_).mono (by simp [Cli.wLoad]; omega)
    exact (qb_load hY l _).bind fun o => Cost.map (Cost.liftR (qb_keep hv ..)) _
  all_goals simp [Cli.wStart, Cli.wFinish] at e

theorem loads_attempts {cv} (hv : ∀ st A π, (N.pk.verify st A π).QBound cv) :
    Loads W (attempts W) (cv + 4) where
  validate H b o ho := by
    simp only [attempts, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, h, rfl⟩ := ho; exact h
  load H b o ho := by
    simp only [attempts, eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨_, h, rfl⟩ := ho; exact h
  qv b := by
    refine Cost.map ?_ _
    unfold wValidate; split
    · exact qb_checkKey (Z := C.seeding N) hv ..
    · exact .pure _ _
  ql b := by
    refine Cost.map ?_ _
    unfold loadShort; split
    · exact .pure _ _
    · refine Cost.bind' (n := 1) (m := 2) (Cost.ask (w := fun _ => 1) _) (fun r => ?_) (by omega)
      split
      · exact Cost.bind (m := 0) ((Cost.ask (w := fun _ => 1) _).bind (m := 1) fun _ =>
          Cost.ask (w := fun _ => 1) _) fun _ => .pure _ _
      · exact .pure _ _

end Sylvanite.Final
