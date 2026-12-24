import GyreHelped.Proof.Blame.Ends
import GyreHelped.Witness.Play
/-! # Public blame: the game can be played to a signature, and won

**An honest run signs** (`honest_plays`). With one holder, threshold one and no corrupt party, an adversary that makes one
batch with an honest coordinator, prepares one attempt, lets the coordinator request a binding and the holder sign it,
starts the attempt and delivers every message and every sum in the order of the rounds, ends with a positive chance with a
signature on its message that the stock verifier accepts. This holds for every hash, ExpandA, opened value `D` and message,
in the game of `GyreHelped.Blame` itself, so the tests of tags, the public test and the signer's own forming of the
signature in round 4 do not stop every run.

The path (`honest_path`) holds for any coins of the checkers: keys, pads and dealt masks. On it the attempt draws the nonce
of `y = 0`, zero masks and a zero dither, the draw of `GyreHelped.Witness.attempt_zero_accepted`, whose view passes the
public test under every challenge. Every test of a tag passes by the algebra of tags (`GyreHelped.Blame.shareTag_message`
and `sumTag_messages`), and the signature verifies by `GyreHelped.Blame.verifies_true`.

**The game can be won** (`winnable`). A forger with no bound on its work finds a signature on the empty message that the
stock verifier accepts, and wins with chance 1 with no batch and no attempt. So the bounds of `GyreHelped.Blame` speak
of an event that can occur.

The steps of the parties are stated one by one (`batch_step` to `fourth_ref`), for use in other witnesses. -/
noncomputable section
namespace GyreHelped.Witness.BlameRun
open Classical Function Common
open Finset hiding image
open GyreHelped.Blame
open GyreHelped.Witness (Can can_bind can_support can_mono can_ask)
open LowerBounds.Exact (law fixedHash)

variable {N r : ℕ}

/-! ## Draws -/

theorem mem_signerBatch (x : Fin N → SignerBatch N r) : x ∈ (SignerBatch.draw N r).support := by
  simp only [SignerBatch.draw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨fun j => (x j).rho, PMF.mem_support_uniformOfFintype _, fun j => (x j).keyTags, PMF.mem_support_uniformOfFintype _,
    fun j => (x j).key, PMF.mem_support_uniformOfFintype _, fun j => (x j).keyPads, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem mem_coordBatch (x : CoordBatch N r) : x ∈ (CoordBatch.draw N r).support := by
  simp only [CoordBatch.draw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨x.key, PMF.mem_support_uniformOfFintype _, x.tagKey, PMF.mem_support_uniformOfFintype _,
    x.keyPads, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem mem_signerAtt (x : Fin N → SignerAtt N r) : x ∈ (SignerAtt.draw N r).support := by
  simp only [SignerAtt.draw, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨fun j => (x j).dealt, PMF.mem_support_uniformOfFintype _, fun j => (x j).pads, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem zero_mem_maskKey : ((0, 0) : Pair) ∈ maskKey.support := by
  simp only [maskKey, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨0, Gyre.Online.mem_boxInt fun i => by simp, 0, Gyre.Online.mem_boxInt fun k => by simp, rfl⟩

/-! ## The steps of the parties -/

section
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq)
/-- The parties with the true preprocessing, for runs that call no oracle. -/
abbrev host := parties (Q₀ := Empty) (R₀ := fun _ => Unit) (Q := Empty) (R := fun _ => Unit) (fun y => call y) Γ
  (trueEngine (r := r) A sh)

theorem batch_step (st : State N r) (X : Hidden) (S : Finset (Fin N)) (hS : S.card = Γ.T) (honest : Bool)
    (sgA : Fin N → SignerBatch N r) (coA : CoordBatch N r) (sg₀ : Fin N → SignerBatch N r) (co₀ : CoordBatch N r) :
    let sg := fun j => if j ∈ Γ.C then sgA j else sg₀ j
    let co := if honest then co₀ else coA
    Can (· = (some (loadPub S sg co sh), st ++ [⟨S, honest, sg, co, loadPub S sg co sh, [], [], fun _ => [], 0, fun _ => none⟩], X))
      (host Γ A sh (.inr (.batch S honest sgA coA)) (st, X)) := by
  intro sg co
  simp only [host, parties, hS, ne_eq, not_true_eq_false, if_false]
  refine ⟨sg₀, mem_signerBatch _, co₀, mem_coordBatch _, ?_⟩
  rfl

theorem prepare_step (st : State N r) (X : Hidden) (b : ℕ) (B : Batch N r) (hb : st[b]? = some B)
    (hn : ∀ j, B.bindings j = []) (d : Vec 6 Fq) (sgA : Fin N → SignerAtt N r) (coA : CoordAtt N r)
    (sg₀ : Fin N → SignerAtt N r) (co₀ : CoordAtt N r) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16)) (e : Pair)
    (he : e ∈ maskKey.support) :
    let sg := fun j => if j ∈ Γ.C then sgA j else sg₀ j
    let co := if B.honest then co₀ else coA
    let rows := drawnRows A d xi u e
    Can (· = (some (attPub B sg co rows), st.set b { B with attempts := B.attempts ++ [⟨d, sg, co, attPub B sg co rows, none,
        fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩] }, update X (b, B.attempts.length) rows))
      (host Γ A sh (.inr (.prepare b d sgA coA)) (st, X)) := by
  intro sg co rows
  simp only [host, parties, hb, hn, implies_true, if_true]
  refine ⟨sg₀, mem_signerAtt _, co₀, PMF.mem_support_uniformOfFintype _, xi, PMF.mem_support_uniformOfFintype _,
    u, PMF.mem_support_uniformOfFintype _, e, he, ?_⟩
  change (_, _) = (_, _)
  congr <;> funext row <;> cases row <;> rfl

theorem request_step (st : State N r) (X : Hidden) (b : ℕ) (B : Batch N r) (hb : st[b]? = some B) (β : Binding)
    (hh : B.honest = true) (hc : B.cert none = none) (hq : ∀ β' ∈ B.requests, β'.counter < β.counter)
    (hf : ∀ a t, B.attempts[a]? = some t → t.started.isSome → a < β.first) :
    Can (· = (.taken, st.set b { B with requests := β :: B.requests }, X)) (host Γ A sh (.inr (.request b β)) (st, X)) := by
  simp only [host, parties, hb]
  rw [if_pos ⟨hh, hc, hq, hf⟩]
  rfl

theorem bind_step (st : State N r) (X : Hidden) (b : ℕ) (B : Batch N r) (hb : st[b]? = some B) (j : Fin N) (β : Binding)
    (hj : j ∈ B.S \ Γ.C) (hc : B.cert (some j) = none) (hq : B.honest = true → β ∈ B.requests)
    (hl : ∀ β' ∈ B.bindings j, β'.counter < β.counter) (ht : B.top j ≤ β.first) :
    Can (· = (.taken, st.set b { B with bindings := update B.bindings j (β :: B.bindings j) }, X))
      (host Γ A sh (.inr (.bind b j β)) (st, X)) := by
  simp only [host, parties, hb]
  rw [if_pos ⟨hj, hc, hq, hl, ht⟩]
  rfl

theorem start_step (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t))
    (β : Binding) (hh : B.honest = true) (hc : B.cert none = none) (hs : t.started = none) (hq : B.requests.head? = some β)
    (hbd : B.Bound Γ β) (ha : β.first ≤ a) :
    Can (· = (.taken, st.set b (B.put a { t with started := some β }), X)) (host Γ A sh (.inr (.start b a β)) (st, X)) := by
  simp only [host, parties, hf]
  rw [if_pos ⟨hh, hc, hs, hq, hbd, ha⟩]
  rfl

theorem first_step (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t))
    (j : Fin N) (β : Binding) (hβ : (B.bindings j).head? = some β) (hj : j ∈ B.S \ Γ.C) (hc : B.cert (some j) = none)
    (hu : t.under j = none) (ha : β.first ≤ a) (hbd : B.Bound Γ β) (hs : B.honest = true → t.started = some β) :
    Can (· = (.sends [message B t j .digits 0], st.set b { B.put a { t.send j .digits (message B t j .digits 0) with
        under := update t.under j (some β) } with top := update B.top j (max (B.top j) (a + 1)) }, X))
      (host Γ A sh (.inr (.first b a j)) (st, X)) := by
  simp only [host, parties, hf, hβ]
  rw [if_pos ⟨hj, hc, hu, ha, hbd, hs⟩]
  rfl

theorem deliver_step (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t))
    (row : Row) (j : Fin N) (m₀ m : Msg N r) (hj : j ∉ Γ.C) (hsent : t.sent j row = some m)
    (hch : rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S)) (hh : B.honest = true) (hc : B.cert none = none)
    (hjS : j ∈ B.S) (hd : t.Due Γ B.S row) (hg : t.got j row = none)
    (htag : m.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m.1 m.2.1) :
    Can (· = (.taken, st.set b (B.put a { t with got := update t.got j (update (t.got j) row (some m)) }), X))
      (host Γ A sh (.inr (.deliver b a row j m₀)) (st, X)) := by
  simp only [host, parties, hf, hj, if_false, hch, if_true, hsent]
  rw [if_pos ⟨hh, hc, hjS, hd, hg⟩, if_pos htag]
  rfl

theorem second_step (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t))
    (i : Fin N) (s₀ : Vec 6 Fq × Tag r) (β : Binding) (hu : t.under i = some β) (hh : B.honest = true) (M : Vec 6 Fq)
    (tags : Fin N → Tag r) (hsum : t.sum B.S .digits = some (M, tags)) (hc : B.cert (some i) = none)
    (htk : t.took i .digits = none) (htag : tags i = sumTag B t i .digits 0 M) :
    let t₁ := t.take i .digits M
    let c := t₁.chalOf Γ i
    let m₂ := message B t₁ i .nonce c
    let m₃ := message B (t₁.send i .nonce m₂) i .rounding c
    Can (· = (.sends [m₂, m₃], st.set b (B.put a ((t₁.send i .nonce m₂).send i .rounding m₃)), X))
      (host Γ A sh (.inr (.second b a i s₀)) (st, X)) := by
  intro t₁ c m₂ m₃
  simp only [host, parties, hf, hu, received, hh, if_true, hsum, Option.map_some]
  rw [if_pos ⟨hc, htk⟩, if_pos ⟨htag, trivial⟩]
  rfl

theorem third_step (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t))
    (i : Fin N) (n₀ r₀ : Vec 6 Fq × Tag r) (β : Binding) (hu : t.under i = some β) (E₁ : Vec 6 Fq)
    (hE : t.took i .digits = some E₁) (hh : B.honest = true) (M₂ M₃ : Vec 6 Fq) (tags₂ tags₃ : Fin N → Tag r)
    (h₂ : t.sum B.S .nonce = some (M₂, tags₂)) (h₃ : t.sum B.S .rounding = some (M₃, tags₃)) (hc : B.cert (some i) = none)
    (htk : t.took i .nonce = none) (ht₂ : tags₂ i = sumTag B t i .nonce (t.chalOf Γ i) M₂)
    (ht₃ : tags₃ i = sumTag B t i .rounding (t.chalOf Γ i) M₃)
    (hp : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E₁ M₂ M₃)) :
    let t₁ := (t.take i .nonce M₂).take i .rounding M₃
    let m₄ := message B t₁ i .mask (t.chalOf Γ i)
    Can (· = (.sends [m₄], st.set b (B.put a (t₁.send i .mask m₄)), X))
      (host Γ A sh (.inr (.third b a i n₀ r₀)) (st, X)) := by
  intro t₁ m₄
  simp only [host, parties, hf, hu, hE, received, hh, if_true, h₂, h₃, Option.map_some]
  rw [if_pos ⟨hc, htk⟩, if_pos ⟨ht₂, ht₃, trivial, trivial⟩]
  rw [if_pos (show Passes t₁.d Γ.t (t.chalOf Γ i) (Γ.view t₁.d (t.chalOf Γ i) E₁ M₂ M₃) from hp)]
  rfl

theorem fourth_step (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t))
    (i : Fin N) (s₀ : Vec 6 Fq × Tag r) (β : Binding) (hu : t.under i = some β) (m₄ : Msg N r)
    (hs : t.sent i .mask = some m₄) (v : Gyre.Online.View) (hv : t.viewOf Γ i = some v) (hh : B.honest = true)
    (M : Vec 6 Fq) (tags : Fin N → Tag r) (hsum : t.sum B.S .mask = some (M, tags)) (hc : B.cert (some i) = none)
    (htk : t.took i .mask = none) (htag : tags i = sumTag B t i .mask 0 M) :
    Can (· = (.outputs (Γ.sign β.msg (t.chalOf Γ i) v M), st.set b (B.put a (t.take i .mask M)), X))
      (host Γ A sh (.inr (.fourth b a i s₀)) (st, X)) := by
  simp only [host, parties, hf, hu, hs, hv, received, hh, if_true, hsum, Option.map_some]
  rw [if_pos ⟨hc, htk⟩, if_pos ⟨htag, trivial⟩]
  rfl

/-- The draw with the nonce of `y = 0`, zero masks and a zero dither passes the public test on the true sums, under the
challenge of any binding. -/
theorem zero_passes {s : Pair} (hs : s ∈ Stock.key.support) (ht : Γ.t = image Γ.a.2 s) (d : Vec 6 Fq) (β : Binding) :
    let rows := drawnRows Γ.a.2 d (Gyre.Online.wide 0) 0 (0, 0)
    let c := Γ.chal d (some β) (some (rows .digits))
    Passes d Γ.t c (Γ.view d c (trueSum rows (modq s.1) .digits c) (trueSum rows (modq s.1) .nonce c)
      (trueSum rows (modq s.1) .rounding c)) := by
  intro rows c
  rw [view_true Γ ht]
  obtain ⟨x, σ, h⟩ := attempt_zero_accepted Γ.H Γ.a.2 (Stock.key_short hs) d
    (Gyre.Online.muOf Γ.H (.of Γ.a (image Γ.a.2 s)) β.msg)
  unfold tryOut at h
  dsimp only at h
  split_ifs at h with ok
  · have hc : c = Gyre.Online.cOf Γ.H (Gyre.Online.muOf Γ.H (.of Γ.a (image Γ.a.2 s)) β.msg)
        (rounded d (scaled Γ.a.2 (Gyre.Online.wide 0) (image Γ.a.2 (0, 0)) 0) 0) := by
      simp only [c, rows, drawnRows, Setting.chal, Layer.highOf_digits, ← ht]
      rfl
    rw [hc, ht]
    exact ok
  · cases h
end

/-! ## An honest run -/

/-- Coins that the adversary names for the corrupt signers of a batch, where there are none: all zero. -/
def noBatch : Fin N → SignerBatch N r := fun _ => ⟨0, 0, 0, 0⟩
/-- Coins that the adversary names for a corrupt coordinator, where it is honest: all zero. -/
def noCoord : CoordBatch N r := ⟨0, 0, 0⟩
/-- Coins that the adversary names for the corrupt signers of an attempt, where there are none: all zero. -/
def noAtt : Fin N → SignerAtt N r := fun _ => ⟨0, 0⟩

/-- The adversary's part of an honest run with one holder: it makes a batch for the holder with an honest coordinator,
prepares one attempt after `D`, lets the coordinator request the binding `β` and the holder sign it, starts the attempt,
and then delivers every message and every sum in the order of the rounds. It outputs what the holder outputs. -/
def honestNet (d : Vec 6 Fq) (β : Binding) : Prog (Empty ⊕ Ask 1 r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig) :=
  .ask (.inr (.batch univ true noBatch noCoord)) fun _ =>
  .ask (.inr (.prepare 0 d noAtt 0)) fun _ =>
  .ask (.inr (.request 0 β)) fun _ =>
  .ask (.inr (.bind 0 0 β)) fun _ =>
  .ask (.inr (.start 0 0 β)) fun _ =>
  .ask (.inr (.first 0 0 0)) fun _ =>
  .ask (.inr (.deliver 0 0 .digits 0 0)) fun _ =>
  .ask (.inr (.second 0 0 0 0)) fun _ =>
  .ask (.inr (.deliver 0 0 .nonce 0 0)) fun _ =>
  .ask (.inr (.deliver 0 0 .rounding 0 0)) fun _ =>
  .ask (.inr (.third 0 0 0 0 0)) fun _ =>
  .ask (.inr (.deliver 0 0 .mask 0 0)) fun _ =>
  .ask (.inr (.fourth 0 0 0 0)) fun (o : Step 1 r) =>
  .ret (match o with | .outputs x => x | _ => ([], ⟨[], 0, 0⟩))


theorem rowChal_idem (row : Row) (c : Fin 256 → ℤ) : rowChal row (rowChal row c) = rowChal row c := by
  unfold rowChal; split_ifs <;> rfl

theorem shareTag_rowChal (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq)
    (tags : Fin N → Tag r) : shareTag B t j row (rowChal row c) M tags = shareTag B t j row c M tags := by
  simp only [shareTag, rowChal_idem]

/-- The sum of a row once the coordinator has taken every signer's true message. -/
theorem sum_true {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X) {sec : Vec 5 Fq}
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (row : Row) (c : Fin 256 → ℤ)
    (hg : ∀ j ∈ B.S, t.got j row = some (message B t j row c)) :
    t.sum B.S row = some (trueSum X sec row c, ∑ j ∈ B.S, (message B t j row c).2.1) := by
  unfold Attempt.sum
  rw [if_pos fun j hj => by rw [hg j hj]; rfl]
  have e1 : ∑ j ∈ B.S, ((t.got j row).getD 0).1 = ∑ j ∈ B.S, (message B t j row c).1 :=
    Finset.sum_congr rfl fun j hj => by rw [hg j hj]; rfl
  have e2 : ∑ j ∈ B.S, ((t.got j row).getD 0).2.1 = ∑ j ∈ B.S, (message B t j row c).2.1 :=
    Finset.sum_congr rfl fun j hj => by rw [hg j hj]; rfl
  rw [e1, e2, sum_messages hpub hatt, hsec]
  rfl

/-- The sum of the true tag shares for signer `i` passes its test on the true sum. -/
theorem tag_true {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X) {sec : Vec 5 Fq}
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) {i : Fin N} (hi : i ∈ B.S) (row : Row) (c : Fin 256 → ℤ) :
    (∑ j ∈ B.S, (message B t j row c).2.1) i = sumTag B t i row c (trueSum X sec row c) := by
  have h := sumTag_messages hpub hatt hi row c
  rw [sum_messages hpub hatt, hsec] at h
  rw [Finset.sum_apply]
  exact h.symm

section
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq)
/-- Round 1 to 4 of an honest signer under an honest coordinator: the coordinator takes the true message. -/
theorem deliver_true (st : State N r) (X : Hidden) (b a : ℕ) (B : Batch N r) (t : Attempt N r)
    (hf : find st b a = some (B, t)) (row : Row) (j : Fin N) (m₀ : Msg N r) (c : Fin 256 → ℤ) {X' : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X') (hj : j ∉ Γ.C)
    (hsent : t.sent j row = some (message B t j row c))
    (hch : rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S)) (hc0 : rowChal row c = rowChal row (t.chal0 Γ B.S))
    (hh : B.honest = true) (hc : B.cert none = none) (hjS : j ∈ B.S) (hd : t.Due Γ B.S row) (hg : t.got j row = none) :
    Can (· = (.taken, st.set b (B.put a { t with got := update t.got j (update (t.got j) row (some (message B t j row c))) }), X))
      (host Γ A sh (.inr (.deliver b a row j m₀)) (st, X)) := by
  refine deliver_step Γ A sh st X b a B t hf row j m₀ _ hj hsent hch hh hc hjS hd hg ?_
  rw [← hc0, shareTag_rowChal]
  exact (shareTag_message hpub hatt hjS row c).symm
end

section
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq)
variable {st : State N r} {X : Hidden} {b a : ℕ} {B : Batch N r} {t : Attempt N r} {X' : Row → Vec 6 Fq} {sec : Vec 5 Fq}

theorem sum_row (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (row : Row) (c : Fin 256 → ℤ)
    (hg : ∀ j ∈ B.S, t.got j row = some (message B t j row c)) (hrow : row ≠ .nonce) :
    t.sum B.S row = some (X' row, ∑ j ∈ B.S, (message B t j row c).2.1) := by
  rw [sum_true hpub hatt hsec row c hg, trueSum_ne _ _ hrow]

theorem chal0_eq (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) {β : Binding} (hs : t.started = some β)
    (hg : ∀ j ∈ B.S, t.got j .digits = some (message B t j .digits 0)) :
    t.chal0 Γ B.S = Γ.chal t.d (some β) (some (X' .digits)) := by
  rw [Attempt.chal0, hs, sum_row sh hpub hatt hsec .digits 0 hg (by decide)]
  rfl

theorem chalOf_eq {i : Fin N} {β : Binding} (hu : t.under i = some β) {E : Vec 6 Fq} (ht : t.took i .digits = some E) :
    t.chalOf Γ i = Γ.chal t.d (some β) (some E) := by
  rw [Attempt.chalOf, hu, ht]

/-- Round 2 of an honest signer under an honest coordinator that has taken every true message of the digits. -/
theorem second_true (hf : find st b a = some (B, t)) (i : Fin N) (s₀ : Vec 6 Fq × Tag r) (β : Binding)
    (hu : t.under i = some β) (hh : B.honest = true) (hpub : B.pub = loadPub B.S B.sg B.co sh)
    (hatt : t.pub = attPub B t.sg t.co X') (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec)
    (hg : ∀ j ∈ B.S, t.got j .digits = some (message B t j .digits 0)) (hi : i ∈ B.S) (hc : B.cert (some i) = none)
    (htk : t.took i .digits = none) :
    let t₁ := t.take i .digits (X' .digits)
    let c := t₁.chalOf Γ i
    let m₂ := message B t₁ i .nonce c
    let m₃ := message B (t₁.send i .nonce m₂) i .rounding c
    Can (· = (.sends [m₂, m₃], st.set b (B.put a ((t₁.send i .nonce m₂).send i .rounding m₃)), X))
      (host Γ A sh (.inr (.second b a i s₀)) (st, X)) :=
  second_step Γ A sh st X b a B t hf i s₀ β hu hh (X' .digits) _ (sum_row sh hpub hatt hsec .digits 0 hg (by decide)) hc htk
    ((tag_true hpub hatt hsec hi .digits 0).trans (by rw [trueSum_ne _ _ (by decide)]))

/-- A later message of an honest signer under an honest coordinator: it is taken. -/
theorem deliver_later (hf : find st b a = some (B, t)) (row : Row) (j : Fin N) (m₀ : Msg N r) (β : Binding)
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (hj : j ∉ Γ.C)
    (hgd : ∀ k ∈ B.S, t.got k .digits = some (message B t k .digits 0)) (hs : t.started = some β)
    (hu : t.under j = some β) (htook : t.took j .digits = some (X' .digits))
    (hsent : t.sent j row = some (message B t j row (Γ.chal t.d (some β) (some (X' .digits)))))
    (hh : B.honest = true) (hc : B.cert none = none) (hjS : j ∈ B.S) (hd : t.Due Γ B.S row) (hg : t.got j row = none) :
    Can (· = (.taken, st.set b (B.put a { t with got := update t.got j (update (t.got j) row
        (some (message B t j row (Γ.chal t.d (some β) (some (X' .digits)))))) }), X))
      (host Γ A sh (.inr (.deliver b a row j m₀)) (st, X)) :=
  deliver_true Γ A sh st X b a B t hf row j m₀ _ hpub hatt hj hsent
    (by rw [chalOf_eq Γ hu htook, chal0_eq Γ sh hpub hatt hsec hs hgd]) (by rw [chal0_eq Γ sh hpub hatt hsec hs hgd])
    hh hc hjS hd hg

theorem due_digits (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (hgd : ∀ k ∈ B.S, t.got k .digits = some (message B t k .digits 0))
    {row : Row} (hrow : row = .nonce ∨ row = .rounding) : t.Due Γ B.S row := by
  rcases hrow with rfl | rfl <;>
  · show (t.sum B.S .digits).isSome
    rw [sum_row sh hpub hatt hsec .digits 0 hgd (by decide)]
    rfl

theorem view0_eq (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) {β : Binding} (hs : t.started = some β)
    (hgd : ∀ k ∈ B.S, t.got k .digits = some (message B t k .digits 0))
    (hg₂ : ∀ k ∈ B.S, t.got k .nonce = some (message B t k .nonce (Γ.chal t.d (some β) (some (X' .digits)))))
    (hg₃ : ∀ k ∈ B.S, t.got k .rounding = some (message B t k .rounding (Γ.chal t.d (some β) (some (X' .digits))))) :
    t.view0 Γ B.S = some (Γ.view t.d (Γ.chal t.d (some β) (some (X' .digits))) (X' .digits)
      (trueSum X' sec .nonce (Γ.chal t.d (some β) (some (X' .digits)))) (X' .rounding)) := by
  simp only [Attempt.view0, chal0_eq Γ sh hpub hatt hsec hs hgd, sum_row sh hpub hatt hsec .digits 0 hgd (by decide),
    sum_true hpub hatt hsec .nonce _ hg₂, sum_row sh hpub hatt hsec .rounding _ hg₃ (by decide)]
  rfl

/-- Round 3 of an honest signer under an honest coordinator that has taken every true message of the next two rows, on a
view that passes the public test. -/
theorem third_true (hf : find st b a = some (B, t)) (i : Fin N) (n₀ r₀ : Vec 6 Fq × Tag r) (β : Binding)
    (hu : t.under i = some β) (htook : t.took i .digits = some (X' .digits)) (hh : B.honest = true)
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec)
    (hg₂ : ∀ k ∈ B.S, t.got k .nonce = some (message B t k .nonce (Γ.chal t.d (some β) (some (X' .digits)))))
    (hg₃ : ∀ k ∈ B.S, t.got k .rounding = some (message B t k .rounding (Γ.chal t.d (some β) (some (X' .digits)))))
    (hi : i ∈ B.S) (hc : B.cert (some i) = none) (htk : t.took i .nonce = none)
    (hp : Passes t.d Γ.t (Γ.chal t.d (some β) (some (X' .digits))) (Γ.view t.d (Γ.chal t.d (some β) (some (X' .digits)))
      (X' .digits) (trueSum X' sec .nonce (Γ.chal t.d (some β) (some (X' .digits)))) (X' .rounding))) :
    let c := Γ.chal t.d (some β) (some (X' .digits))
    let t₁ := (t.take i .nonce (trueSum X' sec .nonce c)).take i .rounding (X' .rounding)
    let m₄ := message B t₁ i .mask c
    Can (· = (.sends [m₄], st.set b (B.put a (t₁.send i .mask m₄)), X))
      (host Γ A sh (.inr (.third b a i n₀ r₀)) (st, X)) := by
  intro c t₁ m₄
  have hc' : t.chalOf Γ i = c := chalOf_eq Γ hu htook
  have e := third_step Γ A sh st X b a B t hf i n₀ r₀ β hu (X' .digits) htook hh (trueSum X' sec .nonce c) (X' .rounding) _ _
    (sum_true hpub hatt hsec .nonce c hg₂) (sum_row sh hpub hatt hsec .rounding c hg₃ (by decide)) hc htk
    (by rw [hc']; exact tag_true hpub hatt hsec hi .nonce c)
    (by rw [hc']; exact (tag_true hpub hatt hsec hi .rounding c).trans (by rw [trueSum_ne _ _ (by decide)]))
    (by rw [hc']; exact hp)
  simp only [hc'] at e
  exact e

/-- Round 4 of an honest signer under an honest coordinator that has taken every true message of the mask: it outputs its
signature. -/
theorem fourth_true (hf : find st b a = some (B, t)) (i : Fin N) (s₀ : Vec 6 Fq × Tag r) (β : Binding)
    (hu : t.under i = some β) (m₄ : Msg N r) (hs : t.sent i .mask = some m₄) (v : Gyre.Online.View)
    (hv : t.viewOf Γ i = some v) (hh : B.honest = true) (hpub : B.pub = loadPub B.S B.sg B.co sh)
    (hatt : t.pub = attPub B t.sg t.co X') (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (c : Fin 256 → ℤ)
    (hg : ∀ k ∈ B.S, t.got k .mask = some (message B t k .mask c)) (hi : i ∈ B.S) (hc : B.cert (some i) = none)
    (htk : t.took i .mask = none) :
    Can (· = (.outputs (Γ.sign β.msg (t.chalOf Γ i) v (X' .mask)), st.set b (B.put a (t.take i .mask (X' .mask))), X))
      (host Γ A sh (.inr (.fourth b a i s₀)) (st, X)) :=
  fourth_step Γ A sh st X b a B t hf i s₀ β hu m₄ hs v hv hh (X' .mask) _ (sum_row sh hpub hatt hsec .mask c hg (by decide))
    hc htk ((tag_true hpub hatt hsec hi .mask c).trans (by simp only [trueSum_ne _ _ (show Row.mask ≠ .nonce by decide),
      sumTag, rowChal_ne (show Row.mask ≠ .nonce by decide)]))
end

/-- Two batches and attempts that agree on what a signer's message reads. -/
def Same (B : Batch N r) (t : Attempt N r) (B₀ : Batch N r) (t₀ : Attempt N r) : Prop :=
  B.S = B₀.S ∧ B.sg = B₀.sg ∧ B.pub = B₀.pub ∧ t.sg = t₀.sg

theorem message_congr {B B₀ : Batch N r} {t t₀ : Attempt N r} (h : Same B t B₀ t₀) (j : Fin N) (row : Row)
    (c : Fin 256 → ℤ) : message B t j row c = message B₀ t₀ j row c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [message, h1, h2, h3, h4]

theorem Same.take {B B₀ : Batch N r} {t t₀ : Attempt N r} (h : Same B t B₀ t₀) (i : Fin N) (row : Row) (M : Vec 6 Fq) :
    Same B (t.take i row M) B₀ t₀ := h

theorem got_congr {B B₀ : Batch N r} {t t₀ : Attempt N r} (hm : Same B t B₀ t₀) {f : Fin N → Row → Option (Msg N r)}
    {row : Row} {c : Fin 256 → ℤ} (h : ∀ k ∈ B.S, f k row = some (message B₀ t₀ k row c)) :
    ∀ k ∈ B.S, f k row = some (message B t k row c) :=
  fun k hk => (h k hk).trans (congrArg some (message_congr hm k row c).symm)

section
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq)
variable {st : State N r} {X : Hidden} {b a : ℕ} {B : Batch N r} {t : Attempt N r} {X' : Row → Vec 6 Fq} {sec : Vec 5 Fq}
  {B₀ : Batch N r} {t₀ : Attempt N r}

theorem first_ref (hf : find st b a = some (B, t)) (j : Fin N) (β : Binding) (hβ : (B.bindings j).head? = some β)
    (hj : j ∈ B.S \ Γ.C) (hc : B.cert (some j) = none) (hu : t.under j = none) (ha : β.first ≤ a) (hbd : B.Bound Γ β)
    (hs : B.honest = true → t.started = some β) (hm : Same B t B₀ t₀) :
    Can (· = (.sends [message B₀ t₀ j .digits 0], st.set b { B.put a { t.send j .digits (message B₀ t₀ j .digits 0) with
        under := update t.under j (some β) } with top := update B.top j (max (B.top j) (a + 1)) }, X))
      (host Γ A sh (.inr (.first b a j)) (st, X)) := by
  have e := first_step Γ A sh st X b a B t hf j β hβ hj hc hu ha hbd hs
  rwa [message_congr hm] at e

theorem deliver_ref (hf : find st b a = some (B, t)) (row : Row) (j : Fin N) (m₀ : Msg N r) (c : Fin 256 → ℤ)
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X') (hj : j ∉ Γ.C) (hm : Same B t B₀ t₀)
    (hsent : t.sent j row = some (message B₀ t₀ j row c))
    (hch : rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S)) (hc0 : rowChal row c = rowChal row (t.chal0 Γ B.S))
    (hh : B.honest = true) (hc : B.cert none = none) (hjS : j ∈ B.S) (hd : t.Due Γ B.S row) (hg : t.got j row = none) :
    Can (· = (.taken, st.set b (B.put a { t with got := update t.got j (update (t.got j) row (some (message B₀ t₀ j row c))) }), X))
      (host Γ A sh (.inr (.deliver b a row j m₀)) (st, X)) := by
  rw [← message_congr hm] at hsent ⊢
  exact deliver_true Γ A sh st X b a B t hf row j m₀ c hpub hatt hj hsent hch hc0 hh hc hjS hd hg

theorem second_ref (hf : find st b a = some (B, t)) (i : Fin N) (s₀ : Vec 6 Fq × Tag r) (β : Binding) (d : Vec 6 Fq)
    (htd : t.d = d) (hu : t.under i = some β) (hh : B.honest = true) (hpub : B.pub = loadPub B.S B.sg B.co sh)
    (hatt : t.pub = attPub B t.sg t.co X') (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (hm : Same B t B₀ t₀)
    (hg : ∀ j ∈ B.S, t.got j .digits = some (message B₀ t₀ j .digits 0)) (hi : i ∈ B.S) (hc : B.cert (some i) = none)
    (htk : t.took i .digits = none) :
    let t₁ := t.take i .digits (X' .digits)
    let c := Γ.chal d (some β) (some (X' .digits))
    Can (· = (.sends [message B₀ t₀ i .nonce c, message B₀ t₀ i .rounding c], st.set b (B.put a ((t₁.send i .nonce
        (message B₀ t₀ i .nonce c)).send i .rounding (message B₀ t₀ i .rounding c))), X))
      (host Γ A sh (.inr (.second b a i s₀)) (st, X)) := by
  dsimp only
  have hc' : (t.take i .digits (X' .digits)).chalOf Γ i = Γ.chal d (some β) (some (X' .digits)) := by
    rw [chalOf_eq Γ (t := t.take i .digits (X' .digits)) hu (E := X' .digits) (by simp [Attempt.take])]
    simp only [Attempt.take, htd]
  have e := second_true Γ A sh (X := X) (X' := X') hf i s₀ β hu hh hpub hatt hsec (got_congr hm hg) hi hc htk
  dsimp only at e
  rw [hc'] at e
  have h1 : message B (t.take i .digits (X' .digits)) i .nonce (Γ.chal d (some β) (some (X' .digits))) =
      message B₀ t₀ i .nonce (Γ.chal d (some β) (some (X' .digits))) := message_congr hm _ _ _
  rw [h1] at e
  have h2 : message B ((t.take i .digits (X' .digits)).send i .nonce (message B₀ t₀ i .nonce
      (Γ.chal d (some β) (some (X' .digits))))) i .rounding (Γ.chal d (some β) (some (X' .digits))) =
      message B₀ t₀ i .rounding (Γ.chal d (some β) (some (X' .digits))) := message_congr hm _ _ _
  rw [h2] at e
  exact e

theorem deliver_later_ref (hf : find st b a = some (B, t)) (row : Row) (j : Fin N) (m₀ : Msg N r) (β : Binding)
    (d : Vec 6 Fq) (htd : t.d = d) (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (hj : j ∉ Γ.C) (hm : Same B t B₀ t₀)
    (hgd : ∀ k ∈ B.S, t.got k .digits = some (message B₀ t₀ k .digits 0)) (hs : t.started = some β)
    (hu : t.under j = some β) (htook : t.took j .digits = some (X' .digits))
    (hsent : t.sent j row = some (message B₀ t₀ j row (Γ.chal d (some β) (some (X' .digits)))))
    (hh : B.honest = true) (hc : B.cert none = none) (hjS : j ∈ B.S) (hd : t.Due Γ B.S row) (hg : t.got j row = none) :
    Can (· = (.taken, st.set b (B.put a { t with got := update t.got j (update (t.got j) row
        (some (message B₀ t₀ j row (Γ.chal d (some β) (some (X' .digits)))))) }), X))
      (host Γ A sh (.inr (.deliver b a row j m₀)) (st, X)) := by
  have hgd' := got_congr hm hgd
  subst htd
  exact deliver_ref Γ A sh hf row j m₀ _ hpub hatt hj hm hsent
    (by rw [chalOf_eq Γ hu htook, chal0_eq Γ sh hpub hatt hsec hs hgd']) (by rw [chal0_eq Γ sh hpub hatt hsec hs hgd'])
    hh hc hjS hd hg

theorem due_ref (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (hm : Same B t B₀ t₀)
    (hgd : ∀ k ∈ B.S, t.got k .digits = some (message B₀ t₀ k .digits 0)) {row : Row}
    (hrow : row = .nonce ∨ row = .rounding) : t.Due Γ B.S row :=
  due_digits Γ sh hpub hatt hsec (got_congr hm hgd) hrow

theorem due_mask_ref (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (hm : Same B t B₀ t₀) {β : Binding} (hs : t.started = some β)
    (d : Vec 6 Fq) (htd : t.d = d)
    (hgd : ∀ k ∈ B.S, t.got k .digits = some (message B₀ t₀ k .digits 0))
    (hg₂ : ∀ k ∈ B.S, t.got k .nonce = some (message B₀ t₀ k .nonce (Γ.chal d (some β) (some (X' .digits)))))
    (hg₃ : ∀ k ∈ B.S, t.got k .rounding = some (message B₀ t₀ k .rounding (Γ.chal d (some β) (some (X' .digits)))))
    (hp : Passes d Γ.t (Γ.chal d (some β) (some (X' .digits))) (Γ.view d (Γ.chal d (some β) (some (X' .digits)))
      (X' .digits) (trueSum X' sec .nonce (Γ.chal d (some β) (some (X' .digits)))) (X' .rounding))) :
    t.Due Γ B.S .mask := by
  subst htd
  have hgd' := got_congr hm hgd
  refine ⟨_, view0_eq Γ sh hpub hatt hsec hs hgd' (got_congr hm hg₂) (got_congr hm hg₃), ?_⟩
  rw [chal0_eq Γ sh hpub hatt hsec hs hgd']
  exact hp

theorem third_ref (hf : find st b a = some (B, t)) (i : Fin N) (n₀ r₀ : Vec 6 Fq × Tag r) (β : Binding) (d : Vec 6 Fq)
    (htd : t.d = d) (hu : t.under i = some β) (htook : t.took i .digits = some (X' .digits)) (hh : B.honest = true)
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (hm : Same B t B₀ t₀)
    (hg₂ : ∀ k ∈ B.S, t.got k .nonce = some (message B₀ t₀ k .nonce (Γ.chal d (some β) (some (X' .digits)))))
    (hg₃ : ∀ k ∈ B.S, t.got k .rounding = some (message B₀ t₀ k .rounding (Γ.chal d (some β) (some (X' .digits)))))
    (hi : i ∈ B.S) (hc : B.cert (some i) = none) (htk : t.took i .nonce = none)
    (hp : Passes d Γ.t (Γ.chal d (some β) (some (X' .digits))) (Γ.view d (Γ.chal d (some β) (some (X' .digits)))
      (X' .digits) (trueSum X' sec .nonce (Γ.chal d (some β) (some (X' .digits)))) (X' .rounding))) :
    let c := Γ.chal d (some β) (some (X' .digits))
    let t₁ := (t.take i .nonce (trueSum X' sec .nonce c)).take i .rounding (X' .rounding)
    Can (· = (.sends [message B₀ t₀ i .mask c], st.set b (B.put a (t₁.send i .mask (message B₀ t₀ i .mask c))), X))
      (host Γ A sh (.inr (.third b a i n₀ r₀)) (st, X)) := by
  subst htd
  dsimp only
  have e := third_true Γ A sh (X := X) (X' := X') hf i n₀ r₀ β hu htook hh hpub hatt hsec
    (got_congr hm hg₂) (got_congr hm hg₃) hi hc htk hp
  dsimp only at e
  rw [message_congr ((hm.take _ _ _).take _ _ _)] at e
  exact e

theorem fourth_ref (hf : find st b a = some (B, t)) (i : Fin N) (s₀ : Vec 6 Fq × Tag r) (β : Binding)
    (hu : t.under i = some β) (m₄ : Msg N r) (hs : t.sent i .mask = some m₄) (v : Gyre.Online.View)
    (hv : t.viewOf Γ i = some v) (hh : B.honest = true) (hpub : B.pub = loadPub B.S B.sg B.co sh)
    (hatt : t.pub = attPub B t.sg t.co X') (hsec : ∑ j ∈ B.S, Layer.weight B.S j • sh j = sec) (hm : Same B t B₀ t₀)
    (c c' : Fin 256 → ℤ) (hcc : t.chalOf Γ i = c') (hg : ∀ k ∈ B.S, t.got k .mask = some (message B₀ t₀ k .mask c))
    (hi : i ∈ B.S) (hc : B.cert (some i) = none) (htk : t.took i .mask = none) :
    Can (· = (.outputs (Γ.sign β.msg c' v (X' .mask)), st.set b (B.put a (t.take i .mask (X' .mask))), X))
      (host Γ A sh (.inr (.fourth b a i s₀)) (st, X)) := by
  rw [← hcc]
  exact fourth_true Γ A sh (X := X) (X' := X') hf i s₀ β hu m₄ hs v hv hh hpub hatt hsec c (got_congr hm hg) hi hc htk
end

/-- A batch that holds only what a signer's message reads: its signers, their coins and its public values. -/
def refBatch (S : Finset (Fin N)) (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) (pub : BatchPub N r) : Batch N r :=
  ⟨S, true, sg, co, pub, [], [], fun _ => [], 0, fun _ => none⟩
/-- An attempt that holds only the signers' coins. -/
def refAtt (sg : Fin N → SignerAtt N r) : Attempt N r :=
  ⟨0, sg, 0, ⟨0, 0, 0⟩, none, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩

/-- **An honest run of the protocol with public blame signs** (one holder, threshold one). On the path where the attempt
draws the nonce of `y = 0`, zero masks and a zero dither, and for any coins of the checkers, every test of a tag passes,
the public test passes, and the holder outputs a signature on the bound message that the stock verifier accepts. -/
theorem honest_path (Γ : Setting 1) (hT : Γ.T = 1) (hC : Γ.C = ∅) {s : Pair} (hs : s ∈ Stock.key.support)
    (ht : Γ.t = image Γ.a.2 s) (sh : Fin 1 → Vec 5 Fq) (hsh : sh 0 = modq s.1) (d : Vec 6 Fq) (msg : Bytes) (X₀ : Hidden)
    (sg₀ : Fin 1 → SignerBatch 1 r) (co₀ : CoordBatch 1 r) (sgA : Fin 1 → SignerAtt 1 r) (coA : CoordAtt 1 r) :
    Can (fun res => res.1.1 = msg ∧ law (accepts (fixedHash Γ.H) 55 (PK.of Γ.a Γ.t) res.1.1 res.1.2) = PMF.pure True)
      ((honestNet (r := r) d ⟨msg, 1, 0⟩).serve (host Γ Γ.a.2 sh) ([], X₀)) := by
  have hsec : ∑ j ∈ (univ : Finset (Fin 1)), Layer.weight univ j • sh j = modq s.1 := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    simp [Layer.weight, hsh]
  set β : Binding := ⟨msg, 1, 0⟩ with hβ
  set rows := drawnRows Γ.a.2 d (Gyre.Online.wide 0) 0 (0, 0) with hrows
  set c := Γ.chal d (some β) (some (rows .digits)) with hc
  set sgB : Fin 1 → SignerBatch 1 r := fun j => if j ∈ Γ.C then noBatch j else sg₀ j with hsgB
  set coB : CoordBatch 1 r := if true = true then co₀ else noCoord with hcoB
  set sgT : Fin 1 → SignerAtt 1 r := fun j => if j ∈ Γ.C then noAtt j else sgA j with hsgT
  set Bref := refBatch univ sgB coB (loadPub univ sgB coB sh) with hBref
  set tref := refAtt sgT with htref
  have hp0 := zero_passes Γ hs ht d β
  dsimp only at hp0
  rw [trueSum_ne _ _ (show Row.digits ≠ .nonce by decide), trueSum_ne _ _ (show Row.rounding ≠ .nonce by decide)] at hp0
  have one : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim j 0
  refine can_ask _ _ _ _ _ _ (batch_step Γ Γ.a.2 sh [] X₀ univ (by simp [hT]) true noBatch noCoord sg₀ co₀) ?_
  refine can_ask _ _ _ _ _ _ (prepare_step Γ Γ.a.2 sh _ _ 0 _ rfl (fun _ => rfl) d noAtt 0 sgA coA (Gyre.Online.wide 0) 0 (0, 0)
    zero_mem_maskKey) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (request_step Γ Γ.a.2 sh _ _ 0 _ rfl β rfl rfl (by simp) (fun a t h hs => by
      cases a with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp at hs
      | succ a => simp at h)) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (bind_step Γ Γ.a.2 sh _ _ 0 _ rfl 0 β (by simp [hC]) rfl (fun _ => by simp) (by simp)
    (by simp)) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (start_step Γ Γ.a.2 sh _ _ 0 0 _ _ rfl β rfl rfl rfl rfl
    (fun j _ => by rw [one j]; exact List.mem_singleton.2 rfl) le_rfl) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (first_ref Γ Γ.a.2 sh (B₀ := Bref) (t₀ := tref) rfl 0 β rfl
    (Finset.mem_sdiff.2 ⟨mem_univ _, by simp [hC]⟩) rfl rfl le_rfl (fun j _ => by rw [one j]; exact List.mem_singleton.2 rfl)
    (fun _ => rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (deliver_ref Γ Γ.a.2 sh (B₀ := Bref) (t₀ := tref) (X' := rows) rfl .digits 0 0 0 (by rfl)
    (by rfl) (by simp [hC]) (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (mem_univ _) (by rfl)
    (by rfl)) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (second_ref Γ Γ.a.2 sh (B₀ := Bref) (t₀ := tref) (X' := rows) (sec := modq s.1) rfl 0 0 β d
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hsec (by exact ⟨rfl, rfl, rfl, rfl⟩) (fun j _ => by rw [one j]; rfl)
    (mem_univ _) (by rfl) (by rfl)) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (deliver_later_ref Γ Γ.a.2 sh (B₀ := Bref) (t₀ := tref) (X' := rows) (sec := modq s.1) rfl
    .nonce 0 0 β d (by rfl) (by rfl) (by rfl) hsec (by simp [hC]) (by exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun j _ => by rw [one j]; rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (mem_univ _)
    (due_ref Γ sh (B₀ := Bref) (t₀ := tref) (X' := rows) (by rfl) (by rfl) hsec (by exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun j _ => by rw [one j]; rfl) (Or.inl rfl)) (by rfl)) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (deliver_later_ref Γ Γ.a.2 sh (B₀ := Bref) (t₀ := tref) (X' := rows) (sec := modq s.1) rfl
    .rounding 0 0 β d (by rfl) (by rfl) (by rfl) hsec (by simp [hC]) (by exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun j _ => by rw [one j]; rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (mem_univ _)
    (due_ref Γ sh (B₀ := Bref) (t₀ := tref) (X' := rows) (by rfl) (by rfl) hsec (by exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun j _ => by rw [one j]; rfl) (Or.inr rfl)) (by rfl)) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (third_ref Γ Γ.a.2 sh (B₀ := Bref) (t₀ := tref) (X' := rows) (sec := modq s.1) rfl 0 0 0 β d
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hsec (by exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun j _ => by rw [one j]; rfl) (fun j _ => by rw [one j]; rfl) (mem_univ _) (by rfl) (by rfl) hp0) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (deliver_later_ref Γ Γ.a.2 sh (B₀ := Bref) (t₀ := tref) (X' := rows) (sec := modq s.1) rfl
    .mask 0 0 β d (by rfl) (by rfl) (by rfl) hsec (by simp [hC]) (by exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun j _ => by rw [one j]; rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (mem_univ _)
    (due_mask_ref Γ sh (B₀ := Bref) (t₀ := tref) (X' := rows) (by rfl) (by rfl) hsec (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl)
      d (by rfl) (fun j _ => by rw [one j]; rfl) (fun j _ => by rw [one j]; rfl) (fun j _ => by rw [one j]; rfl) hp0)
    (by rfl)) ?_
  dsimp only [Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine can_ask _ _ _ _ _ _ (fourth_ref Γ Γ.a.2 sh (B₀ := Bref) (t₀ := tref) (X' := rows) (sec := modq s.1) rfl 0 0 β
    (by rfl) (message Bref tref 0 .mask c) (by rfl) (Γ.view d c (rows .digits) (trueSum rows (modq s.1) .nonce c) (rows .rounding))
    (by rfl) (by rfl) (by rfl) (by rfl) hsec (by exact ⟨rfl, rfl, rfl, rfl⟩) c c (by rfl) (fun j _ => by rw [one j]; rfl)
    (mem_univ _) (by rfl) (by rfl)) ?_
  refine ⟨rfl, ?_⟩
  exact verifies_true Γ hs ht d (Gyre.Online.wide 0) 0 zero_mem_maskKey β (c := c) hc
    (trueSum_ne _ _ (show Row.digits ≠ .nonce by decide) c).symm rfl
    (trueSum_ne _ _ (show Row.rounding ≠ .nonce by decide) c).symm (trueSum_ne _ _ (show Row.mask ≠ .nonce by decide) c).symm hp0

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- The adversary of an honest run in the game: it names no corrupt holder and runs `honestNet` with one holder. -/
def honestForger (d : Vec 6 Fq) (msg : Bytes) : Forger H expandA 1 r where
  σ := Unit
  first _ := pure (∅, ())
  rest _ _ := honestNet d ⟨msg, 1, 0⟩

/-- The honest adversary makes one batch and prepares one attempt. -/
theorem honestForger_bounds (d : Vec 6 Fq) (msg : Bytes) : (honestForger (r := r) H expandA d msg).Bounds 1 1 := by
  intro _ _
  constructor <;> simp [honestForger, honestNet, Prog.Calls, Ask.isBatch, Ask.isPrepare, Sum.elim]

/-- **The game with public blame can be played to a signature.** With one holder, threshold one and no corrupt party, for
every hash, ExpandA, opened value `D` and message, the honest run ends with a positive chance in a signature on the message
that the stock verifier accepts. -/
theorem honest_plays (d : Vec 6 Fq) (msg : Bytes) :
    0 < (World.plain H expandA).Pr (play 1 (honestForger (r := r) H expandA d msg) fun f => f.out.1 = msg ∧ f.Verifies f.out) := by
  have hc : Can (fun b : Prop => b) (play 1 (honestForger (r := r) H expandA d msg) fun f => f.out.1 = msg ∧ f.Verifies f.out) := by
    obtain ⟨s, hs⟩ := (Stock.key).support_nonempty
    unfold play
    refine can_bind _ _ ⟨Classical.arbitrary Rho, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine ⟨s, hs, ?_⟩
    dsimp only [honestForger, Prog.bind, pure]
    refine can_bind (Prog.ret ((∅ : Finset (Fin 1)), ())) _ ?_
    dsimp only [Can]
    rw [if_neg (by simp)]
    refine can_bind _ _ ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine can_bind _ _ (can_mono ?_ _ (honest_path (r := r) ⟨H, (Classical.arbitrary Rho, expandA (Classical.arbitrary Rho)),
      image (expandA (Classical.arbitrary Rho)) s, 1, ∅⟩ rfl rfl hs rfl (Layer.shamir (modq s.1) 0) (by simp [Layer.shamir]) d msg 0
      noBatch noCoord noAtt 0))
    · intro res h
      exact h
  obtain ⟨a, ha, h⟩ := can_support _ hc
  have e : a = True := eq_true h
  subst e
  exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ha) (PMF.apply_ne_top _ _)
end Game

/-! ## The game can be won -/

/-- The forger that names no corrupt holder, asks nothing of the parties, and searches for a signature on the empty
message. -/
def search (H : Bytes → Out) (expandA : Rho → Mat) (N r : ℕ) : Forger H expandA N r where
  σ := (Rho × Mat) × Vec 6 Fq
  first pk := pure (∅, pk)
  rest pk _ := pure ([], epsilon fun σ => accepts (fixedHash H) 55 (.of pk.1 pk.2) [] σ = pure True)

/-- **The game with public blame can be won.** For every hash, ExpandA, count of holders and threshold `T ≥ 1`, the
searching forger makes no batch and prepares no attempt, and wins with chance 1. -/
theorem winnable (H : Bytes → Out) (expandA : Rho → Mat) (N r T : ℕ) (hT : 1 ≤ T) :
    (search H expandA N r).Bounds 0 0 ∧
      (World.plain H expandA).Pr (play T (search H expandA N r) Final.Forged) = 1 := by
  refine ⟨fun _ _ => ⟨trivial, trivial⟩, ?_⟩
  change (LowerBounds.Exact.law (play T (search H expandA N r) Final.Forged) True).toReal = 1
  have e : LowerBounds.Exact.law (play T (search H expandA N r) Final.Forged) = .pure True := by
    refine (Gyre.Online.law_bind _ _).trans ((congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _))
    refine (Gyre.Online.law_draw Stock.key _).trans ?_
    refine (bind_congr_support _ fun s hs => ?_).trans (PMF.bind_const _ _)
    have found := epsilon_spec (Witness.exists_accepted H a (Stock.key_short hs))
    change LowerBounds.Exact.law (if T ≤ (∅ : Finset (Fin N)).card then pure False else _) = _
    have hn : ¬ T ≤ (∅ : Finset (Fin N)).card := by rw [Finset.card_empty]; omega
    refine (congrArg LowerBounds.Exact.law (if_neg hn)).trans ?_
    refine (Gyre.Online.law_draw _ _).trans ((congrArg _ (funext fun c1 => ?_)).trans (PMF.bind_const _ _))
    refine (congrArg LowerBounds.Exact.law (?_ : _ = pure True)).trans (Gyre.Online.law_pure _)
    change (pure (Final.Forged _) : Prog Empty (fun _ => Unit) Prop) = _
    congr 1
    refine eq_true ⟨?_, ?_⟩
    · change LowerBounds.Exact.law (accepts (fixedHash H) 55 _ [] _) = _
      rw [found, Gyre.Online.law_pure]
    · rintro ⟨B, hB, -⟩; simp at hB
  rw [e, PMF.pure_apply_self, ENNReal.toReal_one]
end GyreHelped.Witness.BlameRun
