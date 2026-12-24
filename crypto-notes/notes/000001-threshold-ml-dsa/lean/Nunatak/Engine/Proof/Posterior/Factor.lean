import Nunatak.Engine.Proof.Posterior.Plug
import Nunatak.Engine.Proof.Toward.Frame
/-! # The engine toward a corrupt signer is the engine over the box

With the hidden values of the table of seeds set to those of a table `T`, the host in which both proofs toward a corrupt signer
are simulated is the engine over the box, with the questions answered from `T`. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

section Seeds
variable {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {keys : Party → PairKey} {piece : Party → ModPair} {A : Mat}
  {Θ : SeedTable F M} {T : Sid → Omega M} {rq : Request} {sd : Sid} {i : Signer}

theorem known_sid : (known Fpr keys piece rq sd i).sid = sd := rfl
theorem known_i : (known Fpr keys piece rq sd i).i = i := rfl
theorem known_rq : (known Fpr keys piece rq sd i).rq = rq := rfl
theorem lacking_hidden (c : Corruption) (roles : Roles) : roles (lacking (hiddenPiece c roles)) = c.party := by
  simp only [hiddenPiece, Corruption.role, lackedBy, lacking, Fin.rev_rev, Equiv.apply_symm_apply]
theorem lacking_ne {roles : Roles} {K : Piece} (hK : K ≠ hiddenPiece c roles) : roles (lacking K) ≠ c.party := fun e => hK (by
  simp only [hiddenPiece, Corruption.role, ← e, Equiv.symm_apply_apply, lackedBy, lacking, Fin.rev_rev])
theorem hidden_of_at {roles : Roles} (h : c.At roles (roleOf i)) : hiddenPiece c roles = pieceOf (1 - i) := by
  unfold hiddenPiece
  rw [h.2]
  fin_cases i <;> rfl
theorem pieceOf_ne (i : Signer) : pieceOf i ≠ pieceOf (1 - i) := by fin_cases i <;> decide
theorem two_ne (i : Signer) : (2 : Piece) ≠ pieceOf i := by fin_cases i <;> decide

theorem fetched_named (ha : c.active = true) {K : Piece} (hK : K ≠ hiddenPiece c rq.plan.roles) :
    fetched c Fpr keys Θ rq sd K = namedSeeds Fpr keys rq sd K := by
  have hp : ¬ hiddenKey c (rq.plan.roles (lacking K)) := fun h => lacking_ne hK (h ha)
  unfold fetched namedSeeds SeedView.of tableView
  simp only [hp, if_false]
theorem fetched_other {K : Piece} (hK : K ≠ hiddenPiece c rq.plan.roles) :
    fetched c Fpr keys (withTable c Θ T) rq sd K = fetched c Fpr keys Θ rq sd K := by
  unfold fetched SeedView.of tableView withTable
  simp only [lacking_ne hK, if_false]
theorem fetched_hidden {s : Sid} (hs : s ∈ namesOf rq sd) :
    fetched c Fpr keys (withTable c Θ T) rq sd (hiddenPiece c rq.plan.roles) s = setOmega (Θ (c.party, s)) (T s) := by
  have hk : hiddenKey c c.party := fun _ => rfl
  unfold fetched cutAt SeedView.of tableView withTable
  simp only [hs, lacking_hidden, hk, if_true]
theorem self_mem_namesOf (rq : Request) (sd : Sid) : sd ∈ namesOf rq sd := List.mem_cons_self
theorem old_mem_namesOf {x : Sid × Fin cap} (hx : x ∈ rq.plan.old) : x.1 ∈ namesOf rq sd :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem hx)
theorem stay_withTable : (fun n => (withTable c Θ T n).stay) = fun n => (Θ n).stay := by
  funext n
  unfold withTable
  split <;> rfl

/-- The setting of a batch on whole seeds. -/
def rawSetting (A : Mat) (piece : Party → ModPair) (i : Signer) (raw : Piece → Sid → Seed F M) (rq : Request) (sd : Sid)
    (g : ℕ → Vec 5 (ZMod 8)) : Setting F M :=
  ⟨A, rq, sd, i, raw (pieceOf i), raw 2, raw (pieceOf (1 - i)), raw (pieceOf (1 - i)) sd,
    keyPieceAt piece rq.plan.roles (pieceOf i), g⟩
/-- The hidden values of a batch in whole seeds. -/
def rawHidden (i : Signer) (raw : Piece → Sid → Seed F M) (sd : Sid) : Hidden M :=
  ((raw (pieceOf (1 - i)) sd).fields, if i = 1 then (raw (pieceOf (1 - i)) sd).halves else (raw (pieceOf (1 - i)) sd).halvesB)

theorem raw_hiddenSeed (raw : Piece → Sid → Seed F M) (g) :
    (rawSetting A piece i raw rq sd g).hiddenSeed (rawHidden i raw sd) = raw (pieceOf (1 - i)) := by
  funext s
  by_cases hs : s = sd
  · subst hs
    refine (hidden_at (rawSetting A piece i raw rq s g) _).trans ?_
    simp only [rawSetting, rawHidden, Seed.fields]
    generalize raw (pieceOf (1 - i)) s = v
    fin_cases i <;> rfl
  · exact if_neg hs
theorem raw_seeds (raw : Piece → Sid → Seed F M) (g) :
    (rawSetting A piece i raw rq sd g).seeds (rawHidden i raw sd) = raw := by
  funext K
  unfold Setting.seeds
  rw [raw_hiddenSeed]
  show (if K = pieceOf i then raw (pieceOf i) else if K = 2 then raw 2 else raw (pieceOf (1 - i))) = raw K
  by_cases h1 : K = pieceOf i
  · rw [if_pos h1, h1]
  · rw [if_neg h1]
    by_cases h2 : K = 2
    · rw [if_pos h2, h2]
    · rw [if_neg h2]
      congr 1; revert h1 h2; fin_cases i <;> fin_cases K <;> simp [pieceOf]

theorem raw_view (raw : Piece → Sid → Seed F M) (g) : viewOf A rq sd raw i (keyPieceAt piece rq.plan.roles (pieceOf i)) =
    ((rawSetting A piece i raw rq sd g).viewDealt (rawHidden i raw sd), (rawSetting A piece i raw rq sd g).tags (rawHidden i raw sd)) := by
  unfold Setting.viewDealt Setting.dealt Setting.tags
  rw [raw_hiddenSeed, raw_seeds]
  rfl
theorem raw_half (raw : Piece → Sid → Seed F M) (g m t o) : halfOf A rq sd raw (1 - i) g m t o =
    ((rawSetting A piece i raw rq sd g).inputs (rawHidden i raw sd)).myHalf
      ((rawSetting A piece i raw rq sd g).part (rawHidden i raw sd)) (runState m t) o := by
  unfold Setting.inputs Setting.part Setting.dealt
  rw [raw_hiddenSeed, raw_seeds]
  unfold halfOf partOfSeeds
  have : (1 - i = 0) = (i = 1) := by fin_cases i <;> simp
  simp only [this]
  rfl

variable (h : c.At rq.plan.roles (roleOf i))
include h
theorem raw_toward : rawHidden i (fetched c Fpr keys (withTable c Θ T) rq sd) sd = (T sd).toward i := by
  unfold rawHidden
  rw [← hidden_of_at h, fetched_hidden (self_mem_namesOf rq sd)]
  rfl
/-- A setting on the seeds of the table is alike the setting of what the corrupt signer knows. -/
theorem alike_known {S : Setting F M} (X) (g) (hA : S.A = A) (hrq : S.rq = rq) (hsd : S.sid = sd) (hi : S.i = i)
    (hown : S.own = fetched c Fpr keys (withTable c Θ T) rq sd (pieceOf i))
    (hC : S.seedC = fetched c Fpr keys (withTable c Θ T) rq sd 2) (hkey : S.key = keyPieceAt piece rq.plan.roles (pieceOf i))
    (hold : ∀ x ∈ rq.plan.old, (S.old x.1).nonce x.2 = X x.1 x.2) :
    Alike S ((known Fpr keys piece rq sd i).setting A X g) := by
  refine ⟨hA, hrq, hsd, hi, ?_, ?_, hkey, fun x hx _ => ?_⟩
  · rw [setting_own, hown, fetched_named h.1 (by rw [hidden_of_at h]; exact pieceOf_ne i)]; simp only [known]
  · rw [setting_seedC, hC, fetched_named h.1 (by rw [hidden_of_at h]; exact two_ne _)]; simp only [known]
  · rw [hrq] at hx
    exact (hold x hx).trans (if_pos hx).symm
theorem alike_raw (g g') : Alike (rawSetting A piece i (fetched c Fpr keys (withTable c Θ T) rq sd) rq sd g)
    ((known Fpr keys piece rq sd i).setting A (nonces T) g') :=
  alike_known (Θ := Θ) (T := T) h _ _ rfl rfl rfl rfl (by simp only [rawSetting]) (by simp only [rawSetting]) rfl fun x hx => by
    simp only [rawSetting]
    rw [← hidden_of_at h, fetched_hidden (old_mem_namesOf hx)]
    rfl
theorem redraw_eq (z : RState F M) (st : Protocol.State M) (hi : signerOf c rq.plan.roles = some i) :
    redrawFields c A piece (fetched c Fpr keys (withTable c Θ T) rq sd) rq sd z st =
      afresh A T (known Fpr keys piece rq sd i) (heldAt (pieceOf (1 - i)) z st) := by
  have e1 : Alike (postSetting A piece i (fetched c Fpr keys (withTable c Θ T) rq sd) rq sd
      fun s => (fetched c Fpr keys (withTable c Θ T) rq sd (pieceOf (1 - i)) s).nonce)
      ((known Fpr keys piece rq sd i).setting A (nonces T) 0) :=
    alike_known (Θ := Θ) (T := T) h _ _ rfl rfl rfl rfl (by simp only [postSetting]) (by simp only [postSetting]) rfl fun x hx => by
      simp only [postSetting]
      rw [← hidden_of_at h, fetched_hidden (old_mem_namesOf hx)]
      rfl
  have e2 : Alike (postSetting A piece i (fetched c Fpr keys (withTable c Θ T) rq sd) rq sd
      (heldX (pieceOf (1 - i)) (fetched c Fpr keys (withTable c Θ T) rq sd) z st))
      ((known Fpr keys piece rq sd i).setting A (fun s n => (heldAt (pieceOf (1 - i)) z st s n).getD (nonces T s n)) 0) :=
    alike_known (Θ := Θ) (T := T) h _ _ rfl rfl rfl rfl (by simp only [postSetting]) (by simp only [postSetting]) rfl fun x hx => by
      simp only [postSetting]
      unfold heldX heldAt
      cases z.indexOf (x.1, x.2.val)
      · dsimp only
        rw [← hidden_of_at h, fetched_hidden (old_mem_namesOf hx)]
        rfl
      · rfl
  have e3 := raw_toward (Fpr := Fpr) (keys := keys) (Θ := Θ) (T := T) (sd := sd) h
  unfold rawHidden at e3
  have e4 (L : Piece) := e1.seeds ((T sd).toward i) L
  have e5 (L : Piece) := (e4 L).nonce
  have e6 (L : Piece) := (e4 L).eta
  rw [e1.sid] at e5 e6
  simp only [setting_sid, known] at e5 e6
  unfold redrawFields afresh
  simp only [h.1, if_true, hi]
  rw [e2.kernel, e3, e1.tags, e1.w1At]
  simp only [known, e5, e6]
end Seeds

/-- The questions to the box answered from the table `T`, and the other calls passed on. -/
def fromBox {Q : Type} {R : Q → Type} (A : Mat) (keeps : Bool) (T : Sid → Omega M) :
    (x : Q ⊕ Question F M) → Prog Q R (Two R Question.Reply x)
  | .inl y => call y
  | .inr (.first D) => pure ((D.setting A (nonces T) 0).tags ((T D.sid).toward D.i),
      (D.setting A (nonces T) 0).viewDealt ((T D.sid).toward D.i))
  | .inr (.half D g m t o) => pure (((D.setting A (nonces T) g).inputs ((T D.sid).toward D.i)).myHalf
      ((D.setting A (nonces T) g).part ((T D.sid).toward D.i)) (runState m t) o)
  | .inr (.join D g m t held) => sample (answer A keeps T (.join D g m t held))
  | .inr (.free s) => sample (answer (F := F) A keeps T (.free s))
  | .inr .peek => pure T
/-- The kernel of the signing fields in the form that keeps or redraws. -/
def kernelOf (c : Corruption) (A : Mat) (piece : Party → ModPair) (keeps : Bool) : FieldKernel F M :=
  if keeps then keepFields c else redrawFields c A piece

section Via
variable {Q : Type} {R : Q → Type} (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)
  (piece : Party → ModPair) (A : Mat) (Θ : SeedTable F M) (keeps : Bool) (T : Sid → Omega M)
theorem via_beyond {α : Type} (p : Prog Q R α) : (p.via beyond).via (fromBox (F := F) A keeps T) = p := by
  rw [via_via]
  exact (congrArg p.via (funext fun y => via_call (R := Two R Question.Reply) _ (Sum.inl y))).trans (via_self p)
theorem via_askBox (x : Question F M) :
    (askBox (R := R) x).via (fromBox A keeps T) = fromBox (R := R) A keeps T (.inr x) :=
  via_call (R := Two R Question.Reply) _ (Sum.inr x)
theorem at_of_signerOf {roles : Roles} {i : Signer} (ha : c.active = true) (h : signerOf c roles = some i) :
    c.At roles (roleOf i) := by
  unfold signerOf at h
  split at h
  · next e => cases h; exact ⟨ha, e⟩
  · split at h
    · next e => cases h; exact ⟨ha, e⟩
    · cases h
theorem via_askFields (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    (askFields (R := R) c Fpr keys piece rq sd z st).via (fromBox A keeps T) =
      sample (kernelOf c A piece keeps (fetched c Fpr keys (withTable c Θ T) rq sd) rq sd z st) := by
  have hk : keepFields c (fetched c Fpr keys (withTable c Θ T) rq sd) rq sd z st = PMF.pure (T sd).1 := by
    unfold keepFields
    rw [fetched_hidden (self_mem_namesOf rq sd)]
    rfl
  unfold askFields kernelOf
  split
  · next e =>
    rw [via_askBox]
    cases keeps
    · simp only [fromBox, answer, Bool.false_eq_true, if_false, redrawFields, e]
    · simp only [fromBox, answer, if_true, hk]
  · next i e =>
    have ha : c.active = true := by by_contra h; rw [if_neg h] at e; cases e
    rw [if_pos ha] at e
    refine (via_askBox A keeps T _).trans ?_
    cases keeps
    · simp only [joinOf, fromBox, answer, Bool.false_eq_true, if_false, redraw_eq (at_of_signerOf c ha e) z st e]
    · simp only [joinOf, fromBox, answer, if_true, hk, known]
theorem via_viewBox (rq : Request) (sd : Sid) (i : Signer) (key : ModPair) :
    (viewBox (R := R) c Fpr keys piece A Θ rq sd i key).via (fromBox A keeps T) =
      pure (viewOf A rq sd (fetched c Fpr keys (withTable c Θ T) rq sd) i key) := by
  unfold viewBox
  rw [via_ite, via_map, via_map, via_askBox, via_askBox]
  split
  · next h =>
    rw [h.2, raw_view (piece := piece) _ 0, (alike_raw h.1 0 0).tags, (alike_raw h.1 0 0).viewDealt, raw_toward h.1]
    simp only [fromBox, map_pure, known_sid, known_i]
  · rfl
theorem via_halfBox (rq : Request) (sd : Sid) (me : Signer) (g m t o) :
    (halfBox (R := R) c Fpr keys piece A Θ rq sd me g m t o).via (fromBox A keeps T) =
      pure (halfOf A rq sd (fetched c Fpr keys (withTable c Θ T) rq sd) me g m t o) := by
  unfold halfBox
  rw [via_ite, via_map, via_askBox, via_askBox]
  split
  · next h =>
    have e : me = 1 - (1 - me) := by fin_cases me <;> rfl
    conv_rhs => rw [e, raw_half (piece := piece), (alike_raw h g g).myHalf _ (by simp only [rawSetting, setting_gOld]), raw_toward h]
    simp only [fromBox, known_sid, known_i]
  · rfl
end Via

section Hosts
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (Θ : SeedTable F M)
  (keeps : Bool) (T : Sid → Omega M)
theorem via_settleBox (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    (settleBox c Fpr keys (truePiece c s named) a.2 Θ rq sd z st).via (fromBox a.2 keeps T) =
      settleAt H E Fpr c a s named keys (kernelOf c a.2 (truePiece c s named) keeps) (withTable c Θ T) rq sd z st := by
  unfold settleBox
  rw [via_bind, via_askFields c Fpr keys _ a.2 Θ]
  simp only [settleAt, Hook.eager]
  refine bind_congr fun ω => ?_
  rw [via_pure, ideal_congr (seedP' := seedsWith c rq.plan.roles sd (fetched c Fpr keys (withTable c Θ T) rq sd) ω)]
  intro K
  by_cases hK : K = hiddenPiece c rq.plan.roles
  · simp only [seedsWith, hK, true_and, if_true, Seed.withFields, Seed.fields]
  · simp only [seedsWith, hK, false_and, if_false, fetched_other hK]
theorem via_hookBox : (hookBox H E Fpr c a s named keys Θ).via (fromBox a.2 keeps T) =
    hookStay H E Fpr c a s named keys (kernelOf c a.2 (truePiece c s named) keeps) (withTable c Θ T) := by
  simp only [hookBox, Hook.via, via_beyond, via_settleBox H E, hookStay, stay_withTable]
  rfl
theorem via_plugBox : (plugBox H E Fpr c a s named keys Θ).via (fromBox a.2 keeps T) =
    plugSeven H E Fpr c a s named keys (kernelOf c a.2 (truePiece c s named) keeps) (withTable c Θ T) := by
  simp only [plugBox, Plug.via, via_beyond, via_settleBox H E, via_viewBox, via_halfBox]
  rfl
/-- A step of the host is a step of the engine over the box, with the questions answered from the table. -/
theorem hostSeven_eq (pc : Party → ModPair) :
    hostSeven H E Fpr c a s named keys (kernelOf c a.2 (truePiece c s named) keeps) pc (withTable c Θ T) =
      under (oracles H E) fun x u => (engineWith c (opsBox H E Fpr c a s named keys Θ pc) x u).via (fromBox a.2 keeps T) := by
  simp only [opsBox, engineWith_stage_via, Ops.honest_via, via_hookBox, via_plugBox]
  rfl
end Hosts
end Nunatak.Engine.Posterior
