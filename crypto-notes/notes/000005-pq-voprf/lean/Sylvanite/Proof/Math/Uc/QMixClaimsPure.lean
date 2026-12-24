import Sylvanite.Proof.Math.Uc.QMixFaith
import Sylvanite.Proof.Math.Uc.QMixUnfit
import Sylvanite.Proof.Math.Quantum.ClaimSuites
/-! Loaded keys and asked inputs as claims, and the claim bound on the oracle of world 1. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model Bridge Nizk QF Claim Suite Seeding Privacy
open Function (partialInv)
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} (T : Final.Setting C (Nz C c k)) {α : Type}


/-- The body of a loaded key, and its proof or the digest of its proof. -/
noncomputable def body : Load → Option (Pk C × (Pf C c k ⊕ Digest))
  | .full b _ => (partialInv T.W.pk (cut b)).map fun y => (y.1, .inl y.2)
  | .short b _ => (partialInv (fun y : Pk C × Digest => C.encPk y.1 (List.ofFn y.2)) b).map fun y => (y.1, .inr y.2)

noncomputable def second (H : ∀ q, TR C (Nz C c k) q) : Pf C c k ⊕ Digest → Digest := Sum.elim (fun π => H (k2 (Z := (C.seeding (Nz C c k))) π)) id

/-- The inputs that tie a key to its id. -/
noncomputable def ties (H : ∀ q, TR C (Nz C c k) q) (l : Load) : List (TQ C (Nz C c k)) :=
  (body T l).elim [] fun b => [k1 (Z := (C.seeding (Nz C c k))) b.1, k0 (Z := (C.seeding (Nz C c k))) (H (k1 (Z := (C.seeding (Nz C c k))) b.1)) (second H b.2)]

noncomputable def readTies (l : Load) : Comp (TQ C (Nz C c k)) (TR C (Nz C c k)) (List (TQ C (Nz C c k))) :=
  (body T l).elim (.pure []) fun b => .query (k1 (Z := (C.seeding (Nz C c k))) b.1) fun d => match b.2 with
    | .inl π => .query (k2 (Z := (C.seeding (Nz C c k))) π) fun e => .pure [k1 (Z := (C.seeding (Nz C c k))) b.1, k0 (Z := (C.seeding (Nz C c k))) d e]
    | .inr e => .pure [k1 (Z := (C.seeding (Nz C c k))) b.1, k0 (Z := (C.seeding (Nz C c k))) d e]

noncomputable def points (a : CK C c k × Bytes × List Bytes) : List (TQ C (Nz C c k)) :=
  (partialInv T.W.tag a.2.1).elim [] fun t => qt (Z := (C.seeding (Nz C c k))) a.1.kid t ::
    ((a.2.2.take P.nMain).filterMap (partialInv T.W.input)).map (q1 (Z := (C.seeding (Nz C c k))) a.1.kid t)

abbrev Loaded := List (Load × CK C c k)
abbrev Asked := List (CK C c k × Bytes × List Bytes)

noncomputable def listed (H : ∀ q, TR C (Nz C c k) q) (L : Loaded (C := C) (c := c) (k := k)) (A : Asked (C := C) (c := c) (k := k)) :
    List (TQ C (Nz C c k)) := (L.flatMap fun l => ties T H l.1) ++ A.flatMap (points T)

noncomputable def readListed : Loaded (C := C) (c := c) (k := k) → Asked (C := C) (c := c) (k := k) →
    Comp (TQ C (Nz C c k)) (TR C (Nz C c k)) (List (TQ C (Nz C c k)))
  | [], A => .pure (A.flatMap (points T))
  | l :: L, A => readTies T l.1 >>= fun a => (a ++ ·) <$> readListed L A

theorem eval_readListed (H L A) : (readListed T L A).eval H = PMF.pure (listed T H L A) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have : (readTies T l.1).eval H = PMF.pure (ties T H l.1) := by
      unfold readTies ties
      rcases body T l.1 with _ | ⟨pk, π | e⟩ <;> rfl
    rw [readListed, Comp.eval_bind, this, PMF.pure_bind, eval_map, ih, PMF.pure_map]
    simp [listed]

theorem cost_readListed (L A) : (readListed T L A).QBound (2 * L.length) := by
  induction L with
  | nil => exact .pure _ _
  | cons l L ih =>
    have : (readTies T l.1).QBound 2 := by
      unfold readTies
      rcases body T l.1 with _ | ⟨pk, π | e⟩
      exacts [.pure _ _, .query _ _ 1 fun _ => .query _ _ 0 fun _ => .pure _ _,
        .query _ _ 1 fun _ => .pure _ _]
    exact (this.bind fun _ => ih.map _).mono (by simp; omega)

theorem length_listed (H L A) : (listed T H L A).length ≤ 2 * L.length + A.length * (P.nMain + 1) := by
  rw [listed, List.length_append]
  refine add_le_add ?_ ?_
  · induction L with
    | nil => simp
    | cons l L ih =>
      have : (ties T H l.1).length ≤ 2 := by unfold ties; cases body T l.1 <;> simp
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  · induction A with
    | nil => simp
    | cons a A ih =>
      have : (points T a).length ≤ P.nMain + 1 := by
        unfold points
        cases partialInv T.W.tag a.2.1
        · simp
        · simpa using (List.length_filterMap_le ..).trans (List.length_take_le ..)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, add_mul]; omega

/-- The load gave this key under `H`. -/
def Gave (H : ∀ q, TR C (Nz C c k) q) (l : Load) (ck : CK C c k) : Prop := match l with
  | .full pk _ => some ck ∈ ((((C.seeding (Nz C c k))).wValidate T.W (cut pk)).eval (ty H)).support
  | .short sh _ => some ck ∈ ((loadShort C _ sh).eval (ty H)).support

variable {T} {H : ∀ q, TR C (Nz C c k) q}

theorem Gave.full (hd : ∀ st ctx π, ((C.suite (Nz C c k)).pk.verify st ctx π).Det) {b r ck}
    (h : Gave T H (.full b r) ck) : ∃ pk π a, partialInv T.W.pk (cut b) = some (pk, π) ∧
      matOf (Z := (C.seeding (Nz C c k))) H pk = some a ∧ ((C.suite (Nz C c k)).pk.verify pk a π).eval (pkPart (Z := (C.seeding (Nz C c k))) H) = PMF.pure true ∧
      ck = ⟨induced (ty (Z := (C.seeding (Nz C c k))) H) (.inl (.kid pk π)), ⟨pk.mat, a⟩⟩ := by
  simp only [Gave, wValidate] at h
  split at h
  · rename_i kk e
    obtain ⟨o, ho, hk⟩ := val_checkKey (Z := (C.seeding (Nz C c k))) hd H kk.1 kk.2
    rw [eval_of_val ((val_lift ..).trans ho)] at h
    obtain ⟨a, h⟩ := hk ck ((PMF.mem_support_pure_iff _ _).1 h).symm
    exact ⟨kk.1, kk.2, a, e, h⟩
  · simp at h

theorem Gave.shape (hd : ∀ st ctx π, ((C.suite (Nz C c k)).pk.verify st ctx π).Det) {l ck} (h : Gave T H l ck) :
    ∃ pk e a, ties T H l = [k1 (Z := (C.seeding (Nz C c k))) pk, k0 (Z := (C.seeding (Nz C c k))) (H (k1 (Z := (C.seeding (Nz C c k))) pk)) e] ∧
      matOf (Z := (C.seeding (Nz C c k))) H pk = some a ∧ ck = ⟨H (k0 (Z := (C.seeding (Nz C c k))) (H (k1 (Z := (C.seeding (Nz C c k))) pk)) e), ⟨pk.mat, a⟩⟩ := by
  rcases l with ⟨b, r⟩ | ⟨b, r⟩
  · obtain ⟨pk, π, a, e, h1, -, h2⟩ := h.full hd
    exact ⟨pk, _, a, by simp only [ties, body, e]; rfl, h1, h2⟩
  · simp only [Gave, loadShort] at h
    split at h
    · simp at h
    rename_i pk d e
    refine ⟨pk, d, ?_⟩
    change some ck ∈ (Comp.eval _ (match C.toA (H (qa (Z := (C.seeding (Nz C c k))) pk.seed)) with
      | some A => _ | _ => _)).support at h
    split at h
    · rename_i a ha
      exact ⟨a, by simp only [ties, body, e]; rfl, ha, Option.some.inj ((PMF.mem_support_pure_iff _ _).1 h)⟩
    · simp at h

open Classical in
variable (T) in
/-- A key that was validated and has no good witness. -/
noncomputable def suspect (L : Loaded (C := C) (c := c) (k := k)) : 
    Option (PubKey (C.suite (Nz C c k)).H × (C.suite (Nz C c k)).pk.Proof) :=
  if h : ∃ b r ck, (Load.full b r, ck) ∈ L ∧ ¬ ∃ w : P.PkWit, w.Encrypts ck.K ∧ T.Good w then
    partialInv T.W.pk (cut h.choose) else none

variable (hd : ∀ st ctx π, ((C.suite (Nz C c k)).pk.verify st ctx π).Det)
  {L : Loaded (C := C) (c := c) (k := k)} {A : Asked (C := C) (c := c) (k := k)}
  (hL : ∀ l ck, (l, ck) ∈ L → Gave T H l ck)
include hd hL

theorem unsound_suspect
    (h : ∃ b r ck, (Load.full b r, ck) ∈ L ∧ ¬ ∃ w : P.PkWit, w.Encrypts ck.K ∧ T.Good w) :
    Unsound (Z := (C.seeding (Nz C c k))) T.Good H (suspect (P := P) T L) := by
  rw [suspect, dif_pos h]
  obtain ⟨r, ck, hm, hw⟩ := h.choose_spec
  obtain ⟨pk, π, a, e, h1, h2, rfl⟩ := (hL _ _ hm).full hd
  exact ⟨pk, π, a, e, h1, h2, hw⟩

theorem bad_of_two {a b} (ha : a ∈ L) (hb : b ∈ L) (e : a.2.kid = b.2.kid) (ne : a.2 ≠ b.2) :
    Bad (Claim.keyAt (Z := (C.seeding (Nz C c k))) T.Good H) (hasOn (Z := (C.seeding (Nz C c k))) H (listed T H L A)) := by
  obtain ⟨pk, d, m, t, hm, ea⟩ := (hL _ _ ha).shape hd
  obtain ⟨pk', d', m', t', hm', eb⟩ := (hL _ _ hb).shape hd
  have s : ∀ q ∈ ties T H a.1, q ∈ listed T H L A := fun q h =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, h⟩)
  have s' : ∀ q ∈ ties T H b.1, q ∈ listed T H L A := fun q h =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, h⟩)
  rw [t] at s; rw [t'] at s'
  rw [ea, eb] at e ne
  have np : pk ≠ pk' := by
    rintro rfl
    obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
    exact ne (congrArg (Suite.ClientKey.mk · _) e)
  by_cases hc : ((H (k1 (Z := (C.seeding (Nz C c k))) pk) : Digest), d) = (H (k1 (Z := (C.seeding (Nz C c k))) pk'), d')
  · exact .inl (.inl ⟨pk, pk', H (k1 (Z := (C.seeding (Nz C c k))) pk'), ⟨_, s _ (.head _), congrArg (Ent.B pk) (Prod.mk.inj hc).1⟩,
      ⟨_, s' _ (.head _), rfl⟩, np⟩)
  · exact .inl (.inr (.inr ⟨_, _, _, _, _, ⟨_, s _ (.tail _ (.head _)), congrArg (Ent.K _ _) e⟩,
      ⟨_, s' _ (.tail _ (.head _)), rfl⟩, hc⟩))

theorem bad_of_point {l ck₀ ck t xs x} (h₀ : (l, ck₀) ∈ L) (e : ck₀.kid = ck.kid)
    (ha : (ck, T.W.tag t, xs) ∈ A) (hx : T.W.input x ∈ xs) (hn : xs.length ≤ P.nMain)
    (hz : (C.suite (Nz C c k)).IsZero ((C.suite (Nz C c k)).keyOf T.Good ck₀.K) (H (qt (Z := (C.seeding (Nz C c k))) ck.kid t))
      (H (q1 (Z := (C.seeding (Nz C c k))) ck.kid t x))) :
    Bad (Claim.keyAt (Z := (C.seeding (Nz C c k))) T.Good H) (hasOn (Z := (C.seeding (Nz C c k))) H (listed T H L A)) := by
  obtain ⟨pk, d, m, e₁, hm, rfl⟩ := (hL _ _ h₀).shape hd
  have s : ∀ q ∈ ties T H l, q ∈ listed T H L A := fun q h =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨_, h₀, h⟩)
  have s' : ∀ q ∈ points T (ck, T.W.tag t, xs), q ∈ listed T H L A := fun q h =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨_, ha, h⟩)
  rw [e₁] at s
  simp only [points, Function.partialInv_left T.W_ok.tag, Option.elim, List.take_of_length_le hn] at s'
  have m₁ := s' _ (.tail _ (List.mem_map_of_mem (List.mem_filterMap.2
    ⟨_, hx, Function.partialInv_left T.W_ok.input x⟩)))
  obtain ⟨v, hv, h | h⟩ := hz
  · exact .inr (.inl ⟨_, _, _, _, ⟨_, m₁, rfl⟩, h⟩)
  · refine .inr (.inr (.inr ⟨pk, _, _, _, _, _, _, _, v, ⟨_, s _ (.head _), rfl⟩,
      ⟨_, s _ (.tail _ (.head _)), congrArg (Ent.K _ _) e⟩, ⟨_, s' _ (.head _), rfl⟩, hv, ⟨_, m₁, rfl⟩, ?_⟩))
    simpa only [Claim.keyAt, hm, Option.getD_some] using h

omit hd hL

/-! ### From the oracle of world 1 to typed queries -/

variable (C c k QR) in
abbrev ΩQ := Z C c k QR ⊕ (Bytes ⊕ Point)
variable (C c k RR) in
abbrev ΩR : ΩQ C c k QR → Type := Wide (RZ C c k QR RR) (RB Bytes Block) Digest

variable (RR) in
def embT : Emb (TR C (Nz C c k)) (ΩR C c k RR) where
  dec
    | .inl (.inl (.inl q)) => some ⟨.inr (.inl (.inl q)), .refl _⟩
    | .inl (.inl (.inr (.inl q))) => some ⟨.inr (.inl (.inr (.inr q))), .refl _⟩
    | .inl (.inl (.inr (.inr q))) => some ⟨.inr (.inr q), .refl _⟩
    | _ => none
  inj := by
    rintro (((q | q | q) | q) | q) (((q' | q' | q') | q') | q') _ _ ⟨⟩ ⟨⟩ e <;> cases e <;> rfl

/-- The function on typed queries that an outer function defines. -/
noncomputable def upH (H : ∀ z, RZ C c k QR RR z) : ∀ q, TR C (Nz C c k) q
  | .inl _ => (0 : Block)
  | .inr q => rd H q

theorem claims_wide {_ : DecidableEq (ΩQ C c k QR)} {_ : ∀ q, Fintype (ΩR C c k RR q)}
    {_ : ∀ q, Nonempty (ΩR C c k RR q)} {εpk κ εx εT} (hy : Hyp (C.seeding (Nz C c k)) T.Good εpk κ εx εT) {M : Reg (ΩQ C c k QR)}
    {p : Prog (ΩR C c k RR) M _ (ΩR C c k RR) α} {Tq qL qS : ℕ} 
    (hp : p.Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) Tq)
    (L : α → Loaded (C := C) (c := c) (k := k)) (A : α → Asked (C := C) (c := c) (k := k)) (Ev : α → Prop)
    (h : ∀ H, ∀ a ∈ (evalAt p H).support, Ev a → (L a).length ≤ qL ∧ (A a).length ≤ qS ∧
      (Unsound (Z := (C.seeding (Nz C c k))) T.Good (upH fun z => H (.inl z)) (suspect (P := P) T (L a)) ∨
      Bad (Claim.keyAt (Z := (C.seeding (Nz C c k))) T.Good (upH fun z => H (.inl z)))
        (hasOn (Z := (C.seeding (Nz C c k))) (upH fun z => H (.inl z)) (listed T (upH fun z => H (.inl z)) (L a) (A a))))) :
    Pr ((qrom _ M).run p) Ev ≤ εpk Tq + badErr κ εx εT (Tq + 2 * qL + (2 * qL + qS * (P.nMain + 1))) := by
  refine Local.fix_le (embT RR).keep (Emb.keep_law _) p Ev fun H₂ => ?_
  have hB : ((embT RR).keep.fixed H₂ p).Cost (weight 1 fun _ => 1) Tq := by
    refine Cost.subst ?_ hp
    rintro ((I | q) | q | q)
    · exact Cost.ask _
    · exact Cost.ask _
    · refine Cost.liftR (Cost.subst ?_ ((embT RR).keep.link_cost (.inl q)))
      rintro (q | q)
      exacts [Cost.ask _, .pure _ _]
    · exact .pure _ _
  refine Claim.claims_le (Z := (C.seeding (Nz C c k))) hy _ _
    (B₁ := (embT RR).keep.fixed H₂ p >>= fun a => liftR (.pure (suspect (P := P) T (L a))))
    (B₂ := (embT RR).keep.fixed H₂ p >>= fun a => liftR (readListed T ((L a).take qL) (A a)))
    (cost_wKey (hB.bind (m := 0) fun a => .pure _ _))
    (hB.bind fun a => ((cost_readListed T _ _).mono
      (Nat.mul_le_mul_left 2 (List.length_take_le ..))).liftR) fun H₁ => ?_
  rw [pr_pick (Z := (C.seeding (Nz C c k))) _ (p := fun a => .pure (suspect (P := P) T (L a))) (fun _ => rfl),
    pr_pick (Z := (C.seeding (Nz C c k))) _ (fun a => eval_readListed T H₁ _ _), Local.evalAt_fixed]
  refine (Pr_mono _ fun a ha e => ?_).trans (Pr_or ..)
  obtain ⟨h1, h2, h3⟩ := h _ a ha e
  refine h3.imp id fun hb => ⟨(length_listed ..).trans ?_, ?_⟩
  · exact add_le_add (Nat.mul_le_mul_left 2 (List.length_take_le ..)) (Nat.mul_le_mul_right _ h2)
  · rw [List.take_of_length_le h1]
    have el : listed T (upH fun z => (embT RR).keep.Φ H₁ H₂ (.inl z)) (L a) (A a) = listed T H₁ (L a) (A a) := by
      unfold listed ties
      congr 2
    rw [el] at hb
    refine hasOn_congr (fun q _ hq => ?_) hb
    rcases q with q | (((_ | _ | _ | _ | _ | _) | q) | q) <;> first | rfl | exact hq.elim

end Sylvanite.Final.Uc.Mix
