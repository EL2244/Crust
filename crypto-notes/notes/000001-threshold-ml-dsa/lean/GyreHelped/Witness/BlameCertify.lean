import GyreHelped.Witness.BlameGuess
/-! # Public blame: certificates in runs of the game

`GyreHelped.Blame.FalseShareCertifies` and `FalseSumCertifies` say that a due message or sum whose tag fails makes the
party that tests it publish it, with a statement on which the judge names its author. This file plays two runs of the game
in which this happens, each with chance 1.

* **A false tag of a corrupt holder** (`tagLie_names`). Two holders, holder 1 corrupt, an honest coordinator, one batch and
  one prepared attempt. After the honest holder's digits, holder 1 sends its true share of the digits and its true tag
  shares, with a tag `ε ≠ 0` for the coordinator where the true tag is zero. The coordinator's test fails, it drops the batch
  and publishes the message, and the judge names holder 1.
* **A false sum of a corrupt coordinator** (`sumLie_names`). One holder, a corrupt coordinator, one batch and one prepared
  attempt. The coordinator returns to the holder the true sum of the digits, `Δ` plus the holder's share, which it computes
  from the public values and the holder's message, with the holder's tag moved by `ε ≠ 0`. The holder's test fails, it
  drops the batch and publishes the sum, and the judge names the coordinator.

In both runs the adversary moves only a tag, so the test fails whatever the keys. A false value with a true tag would pass
a key with chance `q^-r` instead (`GyreHelped.Witness.BlameGuess.guess_frames` plays the coordinator's side of that
chance). -/
noncomputable section
namespace GyreHelped.Witness.BlameCertify
open Classical Function Common
open Finset hiding image
open GyreHelped.Blame
open GyreHelped.Witness.BlameRun
open GyreHelped.Witness.BlameGuess
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal BigOperators

variable {N r : ℕ}

theorem shareTag_digits (B : Batch N r) (t : Attempt N r) (j : Fin N) (c : Fin 256 → ℤ) (M : Vec 6 Fq) (tags : Fin N → Tag r) :
    shareTag B t j .digits c M tags = shareTag B t j .digits 0 M tags := by
  simp only [shareTag, rowChal_ne (show Row.digits ≠ .nonce by decide)]

/-- A signer whose coins are zero has the tag zero on the zero message of the digits. -/
theorem shareTag_zero {B : Batch N r} {t : Attempt N r} {sh : Fin N → Vec 5 Fq} {X' : Row → Vec 6 Fq}
    (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X') {j : Fin N} (hj : j ∈ B.S)
    (h1 : B.sg j = ⟨0, 0, 0, 0⟩) (h2 : t.sg j = ⟨0, 0⟩) (c : Fin 256 → ℤ) : shareTag B t j .digits c 0 0 = 0 := by
  have e := shareTag_message hpub hatt hj .digits 0
  rw [message_zero B t j h1 h2] at e
  rw [shareTag_digits]
  exact e

theorem find_cert {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hf : find st b a = some (B, t))
    (k : Party N → Option (Stmt N r)) : find (st.set b { B with cert := k }) b a = some ({ B with cert := k }, t) := by
  unfold find at hf ⊢
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hf
  obtain ⟨B₁, hB₁, t₁, ht₁, rfl, rfl⟩ := hf
  have hb : b < st.length := (List.getElem?_eq_some_iff.1 hB₁).1
  simp [List.getElem?_set, hb, ht₁]

/-- Round 2 under a corrupt coordinator: a sum of the digits whose tag fails makes the signer drop the batch and publish it. -/
theorem second_fail_eq (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (st : State N r) (X : Hidden) (b a : ℕ)
    (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t)) (i : Fin N) (s : Vec 6 Fq × Tag r) (β : Binding)
    (hu : t.under i = some β) (hh : B.honest = false) (hc : B.cert (some i) = none) (htk : t.took i .digits = none)
    (hs : s.2 ≠ sumTag B t i .digits 0 s.1) :
    host Γ A sh (.inr (.second b a i s)) (st, X) =
      pure ((drop st b B i (.sum b a .digits 0 i s.1 s.2)).1, (drop st b B i (.sum b a .digits 0 i s.1 s.2)).2, X) := by
  simp [host, parties, hf, hu, received, hh, hc, htk, hs]

/-! ## A false tag of a corrupt holder -/

/-- The adversary's network for a false tag of holder 1: the run of `guessNet` up to the honest holder's digits, and then
holder 1's true share of the digits (zero) and true tag shares (zero), with the tag `ε` for the coordinator. -/
def tagLieNet (ε : Tag r) : Prog (Empty ⊕ Ask 2 r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig) :=
  .ask (.inr (.batch univ true noBatch noCoord)) fun _ =>
  .ask (.inr (.prepare 0 0 noAtt 0)) fun _ =>
  .ask (.inr (.request 0 bind₀)) fun _ =>
  .ask (.inr (.bind 0 0 bind₀)) fun _ =>
  .ask (.inr (.start 0 0 bind₀)) fun _ =>
  .ask (.inr (.first 0 0 0)) fun _ =>
  .ask (.inr (.deliver 0 0 .digits 0 0)) fun _ =>
  .ask (.inr (.deliver 0 0 .digits 1 (0, 0, ε))) fun _ =>
  .ret ([], ⟨[], 0, 0⟩)

/-- The honest coordinator of batch 0 has published holder 1's message of the digits with the tag `ε`, and on it the judge names
holder 1. -/
def NamesSigner (ε : Tag r) (f : Final 2 r) : Prop :=
  ∃ B, f.st[0]? = some B ∧ B.honest = true ∧ B.cert none = some (.share 0 0 .digits 0 1 (0, 0, ε)) ∧
    judge f.Γ f.st (.share 0 0 .digits 0 1 (0, 0, ε)) = some (some 1)

theorem names_signer (Γ : Setting 2) (s : Pair) (sh : Fin 2 → Vec 5 Fq) (out : Bytes × Sig) (X : Hidden)
    {st : State 2 r} {B : Batch 2 r} {t : Attempt 2 r} {X' : Row → Vec 6 Fq} (hf : find st 0 0 = some (B, t))
    (hh : B.honest = true) (hC : (1 : Fin 2) ∈ Γ.C) (hS : (1 : Fin 2) ∈ B.S) (hpub : B.pub = loadPub B.S B.sg B.co sh)
    (hatt : t.pub = attPub B t.sg t.co X') (hz1 : B.sg 1 = ⟨0, 0, 0, 0⟩) (hz2 : t.sg 1 = ⟨0, 0⟩) (c : Fin 256 → ℤ)
    (hc : c = 0) (ε : Tag r) (hε : ε ≠ 0) :
    NamesSigner ε (⟨Γ, s, sh, out, st.set 0 { B with cert := update B.cert none (some (.share 0 0 .digits c 1 (0, 0, ε))) },
      X⟩ : Final 2 r) := by
  subst hc
  have hf' := find_cert hf (update B.cert none (some (.share 0 0 .digits 0 1 (0, 0, ε))))
  refine ⟨{ B with cert := update B.cert none (some (.share 0 0 .digits 0 1 (0, 0, ε))) }, (find_some hf').1, hh, by simp, ?_⟩
  refine if_pos ⟨Or.inl hC, _, t, hf', hS, ?_⟩
  show ε ≠ shareTag B t 1 .digits 0 0 0
  rw [shareTag_zero hpub hatt hS hz1 hz2]
  exact hε

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- The adversary of the false tag: it names holder 1 as corrupt and runs `tagLieNet`. -/
def tagLieForger (ε : Tag r) : Forger H expandA 2 r where
  σ := Unit
  first _ := pure ({1}, ())
  rest _ _ := tagLieNet ε

theorem tagLieForger_bounds (ε : Tag r) : (tagLieForger H expandA ε).Bounds 1 1 := by
  intro _ _
  constructor <;> simp [tagLieForger, tagLieNet, Prog.Calls, Ask.isBatch, Ask.isPrepare, Sum.elim]

set_option maxRecDepth 20000 in
theorem tagLie_lo (ε : Tag r) (hε : ε ≠ 0) :
    1 ≤ law (play 2 (tagLieForger (r := r) H expandA ε) (NamesSigner ε)) True := by
  unfold play
  refine lo_bind fun a _ => ?_
  refine lo_bind fun s _ => ?_
  refine lo_pure_bind (v := (({1} : Finset (Fin 2)), ())) ?_
  dsimp only
  rw [if_neg (by decide)]
  refine lo_bind fun coef _ => ?_
  set Γ : Setting 2 := ⟨H, a, image a.2 s, 2, {1}⟩ with hΓ
  set sh := Layer.shamir (modq s.1) coef with hsh
  have hC0 : (0 : Fin 2) ∉ Γ.C := by simp [Γ]
  have hC1 : (1 : Fin 2) ∈ Γ.C := by simp [Γ]
  refine lo_ask_draw _ _ _ _ _ (batch_eq Γ a.2 sh [] 0 univ (by simp [Γ]) true noBatch noCoord) fun sg₀ _ => ?_
  refine lo_draw_bind _ _ _ fun co₀ _ => ?_
  dsimp only [pure, Prog.bind]
  refine lo_ask_draw _ _ _ _ _ (prepare_eq Γ a.2 sh _ _ 0 _ rfl (fun _ => rfl) 0 noAtt 0) fun sg₁ _ => ?_
  refine lo_draw_bind _ _ _ fun co₁ _ => ?_
  refine lo_draw_bind _ _ _ fun xi _ => ?_
  refine lo_draw_bind _ _ _ fun u _ => ?_
  refine lo_draw_bind _ _ _ fun e _ => ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (request_eq Γ a.2 sh _ _ 0 _ rfl bind₀ rfl rfl (by simp) (fun a t h hs => by
      cases a with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp at hs
      | succ a => simp at h)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (bind_eq Γ a.2 sh _ _ 0 _ rfl 0 bind₀ (Finset.mem_sdiff.2 ⟨mem_univ _, hC0⟩) rfl (fun _ => by simp)
    (by simp) (by simp)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (start_eq Γ a.2 sh _ _ 0 0 _ _ rfl bind₀ rfl rfl rfl rfl (fun j hj => by
      fin_cases j
      · exact List.mem_singleton.2 rfl
      · exact absurd (Finset.mem_sdiff.1 hj).2 (by simp [Γ])) le_rfl) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  set sgB : Fin 2 → SignerBatch 2 r := fun j => if j ∈ Γ.C then noBatch j else sg₀ j with hsgB
  set coB : CoordBatch 2 r := if true = true then co₀ else noCoord with hcoB
  set sgT : Fin 2 → SignerAtt 2 r := fun j => if j ∈ Γ.C then noAtt j else sg₁ j with hsgT
  set Bref := refBatch univ sgB coB (loadPub univ sgB coB sh) with hBref
  set tref := refAtt sgT with htref
  refine lo_ask _ _ _ _ (first_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl 0 bind₀ rfl
    (Finset.mem_sdiff.2 ⟨mem_univ _, hC0⟩) rfl rfl le_rfl (fun j hj => by
      fin_cases j
      · exact List.mem_singleton.2 rfl
      · exact absurd (Finset.mem_sdiff.1 hj).2 (by simp [Γ])) (fun _ => rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (deliver_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl .digits 0 0 0
    (X' := drawnRows a.2 0 xi u e) (by rfl) (by rfl) hC0 (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (mem_univ _) (by rfl) (by rfl)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ ((deliverC_eq Γ a.2 sh _ _ 0 0 _ _ rfl .digits 1 (0, 0, ε) hC1 rfl rfl (mem_univ _) (by rfl) (by rfl)).trans
    (if_neg ?_)) ?_
  · rw [shareTag_zero (sh := sh) (X' := drawnRows a.2 0 xi u e) (by rfl) (by rfl) (mem_univ _) (by rfl) (by rfl)]
    exact hε
  · exact lo_pure (names_signer Γ s sh _ _ (X' := drawnRows a.2 0 xi u e) rfl rfl hC1 (mem_univ _) (by rfl) (by rfl) (by rfl)
      (by rfl) _ (rowChal_ne (by decide) _) ε hε)

/-- **A false tag of a corrupt holder leaves a certificate against it, for sure.** With two holders, holder 1 corrupt, an
honest coordinator, one batch and one prepared attempt, holder 1's message of the digits with a false tag for the coordinator
makes the coordinator publish it, and the judge names holder 1, with chance 1. -/
theorem tagLie_names (ε : Tag r) (hε : ε ≠ 0) :
    (tagLieForger H expandA ε).Bounds 1 1 ∧
      (World.plain H expandA).Pr (play 2 (tagLieForger (r := r) H expandA ε) (NamesSigner ε)) = 1 := by
  refine ⟨tagLieForger_bounds H expandA ε, le_antisymm ?_ ?_⟩
  · change (law _ True).toReal ≤ 1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  · have h := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (tagLie_lo H expandA ε hε)
    rwa [ENNReal.toReal_one] at h
end Game

/-! ## A false sum of a corrupt coordinator -/

/-- The value `Δ` of the digits in the public values of a new attempt, or zero. -/
def handedOf : Option (AttPub N r) → Vec 6 Fq
  | some p => p.handed .digits
  | none => 0
/-- The first message that a step sends, or zero. -/
def sentOf : Step N r → Msg N r
  | .sends (m :: _) => m
  | _ => 0

/-- The adversary's network for a false sum, with one holder and a corrupt coordinator. It makes a batch with a corrupt
coordinator, prepares one attempt after `D = 0`, has the holder sign a binding and send its digits, and returns to the holder
the true sum of the digits, `Δ` plus the holder's share, with the tag for the holder moved by `ε`. -/
def sumLieNet (ε : Tag r) : Prog (Empty ⊕ Ask 1 r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig) :=
  .ask (.inr (.batch univ false noBatch noCoord)) fun _ =>
  .ask (.inr (.prepare 0 0 noAtt 0)) fun (p : Option (AttPub 1 r)) =>
  .ask (.inr (.bind 0 0 bind₀)) fun _ =>
  .ask (.inr (.first 0 0 0)) fun (o : Step 1 r) =>
  .ask (.inr (.second 0 0 0 (handedOf p + (sentOf o).1, (sentOf o).2.1 0 + ε))) fun _ =>
  .ret ([], ⟨[], 0, 0⟩)

/-- The holder has published the true sum of the digits, `Δ` plus the share that it sent, with its tag share moved by `ε`, and
on it the judge names the coordinator of batch 0, which is corrupt. -/
def NamesCoord (ε : Tag r) (f : Final 1 r) : Prop :=
  ∃ B t m, find f.st 0 0 = some (B, t) ∧ B.honest = false ∧ t.sent 0 .digits = some m ∧
    B.cert (some 0) = some (.sum 0 0 .digits 0 0 (t.pub.handed .digits + m.1) (m.2.1 0 + ε)) ∧
    judge f.Γ f.st (.sum 0 0 .digits 0 0 (t.pub.handed .digits + m.1) (m.2.1 0 + ε)) = some none

theorem sumLie_fails {B : Batch 1 r} {t : Attempt 1 r} {B₀ : Batch 1 r} {t₀ : Attempt 1 r} {sh : Fin 1 → Vec 5 Fq}
    {X' : Row → Vec 6 Fq} (hpub : B.pub = loadPub B.S B.sg B.co sh) (hatt : t.pub = attPub B t.sg t.co X')
    (hm : Same B t B₀ t₀) (hS : B.S = univ) (ε : Tag r) (hε : ε ≠ 0) :
    (message B₀ t₀ 0 .digits 0).2.1 0 + ε ≠ sumTag B t 0 .digits 0 (t.pub.handed .digits + (message B₀ t₀ 0 .digits 0).1) := by
  rw [← message_congr hm]
  have key := sumTag_messages hpub hatt (i := 0) (by rw [hS]; exact mem_univ _) .digits 0
  rw [hS, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton] at key
  rw [show (default : Fin 1) = 0 from rfl] at key
  rw [key]
  intro h
  exact hε (by simpa using h)

theorem names_coord (Γ : Setting 1) (s : Pair) (sh : Fin 1 → Vec 5 Fq) (out : Bytes × Sig) (X : Hidden)
    {st : State 1 r} {B : Batch 1 r} {t : Attempt 1 r} (hf : find st 0 0 = some (B, t)) (hh : B.honest = false)
    (hS : (0 : Fin 1) ∈ B.S) (m : Msg 1 r) (hm : t.sent 0 .digits = some m) (ε : Tag r) (M : Vec 6 Fq) (tag : Tag r)
    (hM : M = t.pub.handed .digits + m.1) (ht : tag = m.2.1 0 + ε) (hne : tag ≠ sumTag B t 0 .digits 0 M) :
    NamesCoord ε (⟨Γ, s, sh, out, (drop st 0 B 0 (.sum 0 0 .digits 0 0 M tag)).2, X⟩ : Final 1 r) := by
  have hf' := find_cert hf (update B.cert (some 0) (some (.sum 0 0 .digits 0 0 M tag)))
  refine ⟨{ B with cert := update B.cert (some 0) (some (.sum 0 0 .digits 0 0 M tag)) }, t, m, hf', hh, hm,
    by rw [← hM, ← ht]; simp, ?_⟩
  rw [← hM, ← ht]
  refine if_pos ⟨fun B'' t'' h'' hh'' => ?_, _, t, hf', hS, hne⟩
  have e := h''.symm.trans hf'
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact absurd hh'' (by simp [hh])

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- The adversary of the false sum: it names no corrupt holder, is the coordinator of its batch, and runs `sumLieNet`. -/
def sumLieForger (ε : Tag r) : Forger H expandA 1 r where
  σ := Unit
  first _ := pure (∅, ())
  rest _ _ := sumLieNet ε

theorem sumLieForger_bounds (ε : Tag r) : (sumLieForger H expandA ε).Bounds 1 1 := by
  intro _ _
  constructor <;> simp [sumLieForger, sumLieNet, Prog.Calls, Ask.isBatch, Ask.isPrepare, Sum.elim]

set_option maxRecDepth 20000 in
theorem sumLie_lo (ε : Tag r) (hε : ε ≠ 0) :
    1 ≤ law (play 1 (sumLieForger (r := r) H expandA ε) (NamesCoord ε)) True := by
  unfold play
  refine lo_bind fun a _ => ?_
  refine lo_bind fun s _ => ?_
  refine lo_pure_bind (v := ((∅ : Finset (Fin 1)), ())) ?_
  dsimp only
  rw [if_neg (by simp)]
  refine lo_bind fun coef _ => ?_
  set Γ : Setting 1 := ⟨H, a, image a.2 s, 1, ∅⟩ with hΓ
  set sh := Layer.shamir (modq s.1) coef with hsh
  refine lo_ask_draw _ _ _ _ _ (batch_eq Γ a.2 sh [] 0 univ (by simp [Γ]) false noBatch noCoord) fun sg₀ _ => ?_
  refine lo_draw_bind _ _ _ fun co₀ _ => ?_
  dsimp only [pure, Prog.bind]
  refine lo_ask_draw _ _ _ _ _ (prepare_eq Γ a.2 sh _ _ 0 _ rfl (fun _ => rfl) 0 noAtt 0) fun sg₁ _ => ?_
  refine lo_draw_bind _ _ _ fun co₁ _ => ?_
  refine lo_draw_bind _ _ _ fun xi _ => ?_
  refine lo_draw_bind _ _ _ fun u _ => ?_
  refine lo_draw_bind _ _ _ fun e _ => ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (bind_eq Γ a.2 sh _ _ 0 _ rfl 0 bind₀ (Finset.mem_sdiff.2 ⟨mem_univ _, by simp [Γ]⟩) rfl
    (fun h => by simp at h) (by simp) (by simp)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  set sgB : Fin 1 → SignerBatch 1 r := fun j => if j ∈ Γ.C then noBatch j else sg₀ j with hsgB
  set coB : CoordBatch 1 r := if false = true then co₀ else noCoord with hcoB
  set sgT : Fin 1 → SignerAtt 1 r := fun j => if j ∈ Γ.C then noAtt j else sg₁ j with hsgT
  set Bref := refBatch univ sgB coB (loadPub univ sgB coB sh) with hBref
  set tref := refAtt sgT with htref
  refine lo_ask _ _ _ _ (first_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl 0 bind₀ rfl
    (Finset.mem_sdiff.2 ⟨mem_univ _, by simp [Γ]⟩) rfl rfl le_rfl (fun j _ => by
      rw [Subsingleton.elim j 0]; exact List.mem_singleton.2 rfl) (fun h => by simp at h)
    (by exact ⟨rfl, rfl, rfl, rfl⟩)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (second_fail_eq Γ a.2 sh _ _ 0 0 _ _ rfl 0 _ bind₀ (by rfl) rfl (by rfl) (by rfl) ?_) ?_
  · exact sumLie_fails (sh := sh) (X' := drawnRows a.2 0 xi u e) (B₀ := Bref) (t₀ := tref) (by rfl) (by rfl)
      (by exact ⟨rfl, rfl, rfl, rfl⟩) rfl ε hε
  · refine lo_pure (names_coord Γ s sh _ _ rfl rfl (mem_univ _) (message Bref tref 0 .digits 0) (by rfl) ε _ _
      (by rfl) (by rfl) ?_)
    exact sumLie_fails (sh := sh) (X' := drawnRows a.2 0 xi u e) (B₀ := Bref) (t₀ := tref) (by rfl) (by rfl)
      (by exact ⟨rfl, rfl, rfl, rfl⟩) rfl ε hε

/-- **A false sum of a corrupt coordinator leaves a certificate against it, for sure.** With one holder, a corrupt
coordinator, one batch and one prepared attempt, the true sum of the digits with a false tag makes the holder drop the batch
and publish the sum, and the judge names the coordinator, with chance 1. -/
theorem sumLie_names (ε : Tag r) (hε : ε ≠ 0) :
    (sumLieForger H expandA ε).Bounds 1 1 ∧
      (World.plain H expandA).Pr (play 1 (sumLieForger (r := r) H expandA ε) (NamesCoord ε)) = 1 := by
  refine ⟨sumLieForger_bounds H expandA ε, le_antisymm ?_ ?_⟩
  · change (law _ True).toReal ≤ 1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
  · have h := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (sumLie_lo H expandA ε hε)
    rwa [ENNReal.toReal_one] at h
end Game

end GyreHelped.Witness.BlameCertify
