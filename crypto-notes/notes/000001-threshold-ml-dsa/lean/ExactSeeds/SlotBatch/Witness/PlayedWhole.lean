import ExactSeeds.SlotBatch.Witness.PlayedKeySigns
import ExactSeeds.SlotBatch.Proof.Joined.Moved
import SeedEngine.Setup.Witness.PassesAtSize
/-! # One deployment with a set-up at the sizes in use, and runs of the whole game on it -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setup.Setting (Serves Wire atHolders)
open SeedEngine.Setup.Witness.Serving (under_ok serves)
open GyreHelped.Links (Key Digest)
open SlotBatch.Witness SlotBatch.Witness.Join
open scoped BigOperators

section Counts
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting} {T : Serves S.E Y.keying P}
  {W : P.Wiring} {τ run} {c₀ : W.κ.CT} {α : Type} {B : S.Caller α}
/-- The messages to the set-up and the admissions come first. -/
theorem afterSetUp_eq : ∃ p : Prog (Acts S P W) (Acts.Ans W) Unit,
    (∀ o : Acts S P W → Bool, (∀ c, Wire.isHash (.inl c) = false → o (.inl (.inl (.inl c))) = false) → (∀ y, o (.inl (.inr y)) = false) →
      p.Calls o 0) ∧ ∀ B : S.Caller α, afterSetUp Y T W τ run c₀ B = p >>= fun _ => B.via fun c => call (R := Acts.Ans W) (.inr c) := by
  let say (c : Wire W) := call (R := Acts.Ans (S := S) W) (.inl (.inl (.inl c)))
  refine ⟨do
    let salts ← atHolders τ fun j => say (.start (run j) j τ)
    let cts ← atHolders τ fun j => say (.name (run j) fun l => (salts l).getD (Classical.arbitrary _))
    let sent ← atHolders τ fun j => say (.deal (run j) fun l => ((cts l).bind (·.2 j)).getD c₀)
    let macs ← atHolders τ fun j => say (.echo (run j) fun U => (sent (P.maker τ U)).getD 0 j U)
    let _ ← atHolders τ fun j => some <$> say (.finish (run j) fun l => (macs l).getD 0 j)
    univ.toList.forM fun j : S.E.H => call (R := Acts.Ans W) (.inl (.inr (S.holder.symm j, run (T.same j)))),
    fun o h₁ h₂ => ?_, fun B => by simp only [afterSetUp, LawfulMonad.bind_assoc, say]⟩
  have k {β : Type} (f : P.H → Prog (Acts S P W) (Acts.Ans W) (Option β)) (h : ∀ j, (f j).Calls o 0) : (atHolders τ f).Calls o 0 :=
    (Prog.Calls.each (a := 0) fun _ => Prog.Calls.ite (h _) (Prog.Calls.pure _ _)).map
  have a (c : Wire W) (h : Wire.isHash (.inl c) = false) : (say c).Calls o 0 := .call_zero (h₁ c h) 0
  refine (k _ fun _ => a _ rfl).bind (b := 0) fun _ => (k _ fun _ => a _ rfl).bind (b := 0) fun _ =>
    (k _ fun _ => a _ rfl).bind (b := 0) fun _ => (k _ fun _ => a _ rfl).bind (b := 0) fun _ =>
    (k _ fun _ => (a _ rfl).map).bind (b := 0) fun _ => ?_
  induction (univ.toList : List S.E.H) with
  | nil => trivial
  | cons j l ih => exact (Prog.Calls.call_zero (h₂ _) 0).bind (b := 0) fun _ => ih
theorem afterSetUp_keeps {B : S.Forger} {m n} (h : Suite.Keeps B m n) : Attacker.Keeps (afterSetUp Y T W τ run c₀ B) m n 0 := by
  obtain ⟨p, hp, e⟩ := afterSetUp_eq (Y := Y) (T := T) (τ := τ) (run := run) (c₀ := c₀) (α := S.Kid × Bytes × Sig)
  rw [e]
  have one {o a} (h : B.Calls o a) : (p >>= fun _ => B.via fun c => call (R := Acts.Ans W) (.inr c)).Calls (Acts.mark o) a :=
    .bind_le (hp _ (fun _ _ => rfl) fun _ => rfl) (fun _ => .via (k := 1) (fun c => by rw [one_mul]; exact .call _) h) (by omega)
  have few {β : Type} {f : (c : S.Calls) → S.Answers c → Option β} {a} (h : SeedEngine.Setting.Few f a B ∅) :
      SeedEngine.Setting.Few (Acts.taken f) a (p >>= fun _ => B.via fun c => call (R := Acts.Ans W) (.inr c)) ∅ :=
    .bind (o := Sum.isRight) (fun | .inl _, _, h => nomatch h | .inr _, _, _ => rfl) (hp _ (fun _ _ => rfl) fun _ => rfl) fun _ =>
      SeedEngine.Keyed.Proof.few_via (f' := Acts.taken f) (fun c => .inr ⟨Sum.inr c, id, (id_map _).symm, fun _ => rfl⟩) h
  exact ⟨.bind_le (hp _ (fun _ h => h) fun _ => rfl) (fun _ => .via (o := fun _ => false) (k := 0) (fun c => .call_zero rfl _) (.none _ 0))
    le_rfl, one h.1, one h.2, one h.3, one h.4, few h.5, one h.6, one h.7, one h.8, one h.9, few h.10, one h.11, one h.12, one h.13,
    one h.14⟩
theorem afterSetUp_calls {o a} (h : B.Calls o a) : (afterSetUp Y T W τ run c₀ B).Calls (Acts.mark o) a := by
  obtain ⟨p, hp, e⟩ := afterSetUp_eq (Y := Y) (T := T) (τ := τ) (run := run) (c₀ := c₀) (α := α)
  rw [e]
  exact .bind_le (hp _ (fun _ _ => rfl) fun _ => rfl) (fun _ => .via (k := 1) (fun c => by rw [one_mul]; exact .call _) h) (by omega)
end Counts

variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)
/-- Keys of 256 bits, and a value under each label. -/
def plainRing (h : Γ.f = S.E.f ∧ ∀ A, (S.J A).E.f = S.E.f) : S.Keyring where
  Key := Fin (2 ^ 256)
  Raw₀ u := u.Ans
  Raw₁ _ u := u.Ans
  Raw₂ u := u.Ans
  read₀ _ _ := id
  read₁ _ _ _ := id
  read₂ _ := id
  degree := h
theorem plainRing_reads (h) (p₀ : S.E.Program) (p : (A : Mat) → (S.J A).E.Program)
    (family : ∀ B, B ∈ G.family ↔ B.map S.holder.toEmbedding ∈ S.E.family)
    (covers : ∀ A B, B ∈ (S.J A).E.family ↔ B.map ((S.J A).holder.symm.trans S.holder).toEmbedding ∈ S.E.family) :
    (plainRing S h).Reads 0 0 := by
  have near (β : Type) [Fintype β] [Nonempty β] : statDist ((unif β).map id) (unif β) ≤ 0 := by rw [PMF.map_id, statDist_self]
  exact ⟨⟨le_rfl, fun _ _ _ _ => near _, .inr ⟨p₀, fun _ _ _ => rfl⟩⟩, fun A => ⟨le_rfl, fun _ _ _ _ => near _, .inr ⟨p A, fun _ _ _ => rfl⟩⟩,
    fun _ => near _, covers, family⟩

theorem card_key : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem card_digest : Fintype.card Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
/-- The set-up, with keys of 32 bytes, digests of 64 bytes, one name of a run for each holder and any three hashes. -/
abbrev setUp {z expandA} (Y : (calm z expandA).Keyring) (h₁ h₂ h₃) :=
  SeedEngine.Setup.Witness.Serving.under (calm z expandA).E Y.keying (0 : Fin 25) Key h₁ h₂ h₃

/-! ## Means over the functions of a deployment -/
section Means
variable {S} (I : Installation Γ) (U : SeedEngine.Sets I.G.H Γ.f)
theorem holders_empty : I.holders ∅ = ∅ := filter_false_of_mem fun _ _ => notMem_empty _
/-- The keyed functions of the deployment that give those of the moved data. -/
def backF (F : I.P.Dg → (I.under ∅ U).Y.keying.Fn) : I.P.Dg → I.Y.keying.Fn := fun n k => fun
  | .inl (.seed a b) => F n k (.inl (.seed a b)) | .inl (.join a b c) => F n k (.inl (.join a b c))
  | .inl (.pad a b c) => F n k (.inl (.pad a b c)) | .inl (.verdict a b c) => F n k (.inl (.verdict a b c))
  | .inl (.cover a b c) => F n k (.inl (.cover a b c))
  | .inr (y, ⟨kid, .inl (.seed a b)⟩) => F n k (.inr (y, ⟨kid, .inl (.seed a b)⟩))
  | .inr (y, ⟨kid, .inl (.join a b c)⟩) => F n k (.inr (y, ⟨kid, .inl (.join a b c)⟩))
  | .inr (y, ⟨kid, .inl (.pad a b c)⟩) => F n k (.inr (y, ⟨kid, .inl (.pad a b c)⟩))
  | .inr (y, ⟨kid, .inl (.verdict a b c)⟩) => F n k (.inr (y, ⟨kid, .inl (.verdict a b c)⟩))
  | .inr (y, ⟨kid, .inl (.cover a b c)⟩) => F n k (.inr (y, ⟨kid, .inl (.cover a b c)⟩))
  | .inr (y, ⟨kid, .inr (.seed a b)⟩) => F n k (.inr (y, ⟨kid, .inr (.seed a b)⟩))
  | .inr (y, ⟨kid, .inr (.pad a b c)⟩) => F n k (.inr (y, ⟨kid, .inr (.pad a b c)⟩))
  | .inr (y, ⟨kid, .inr (.verdict a b c)⟩) => F n k (.inr (y, ⟨kid, .inr (.verdict a b c)⟩))
  | .inr (y, ⟨kid, .inr (.mac a b c)⟩) => F n k (.inr (y, ⟨kid, .inr (.mac a b c)⟩))
  | .inr (y, ⟨kid, .inr (.cover a b c)⟩) => F n k (.inr (y, ⟨kid, .inr (.cover a b c)⟩))
theorem moveF_bijective : Bijective (β := I.P.Dg → (I.under ∅ U).Y.keying.Fn)
    fun F : I.P.Dg → I.Y.keying.Fn => (Installation.under { I with F := F } ∅ U).F :=
  bijective_iff_has_inverse.2 ⟨backF I U, fun F => by funext n k l; rcases l with u | ⟨y, kid, u | u⟩ <;> cases u <;> rfl,
    fun F => by funext n k l; rcases l with u | ⟨y, kid, u | u⟩ <;> cases u <;> rfl⟩
theorem moveW_bijective : Bijective fun F : I.P.K → I.P.Known => (Move.wiring ∅ { I.W with F := F }).F :=
  bijective_iff_has_inverse.2 ⟨fun F k => fun
    | (n, a, .inl (.key V)) => F k (n, a, .inl (.key V))
    | (n, a, .inl (.send V j l)) => F k (n, a, .inl (.send V j l))
    | (n, a, .inl (.echo j l h)) => F k (n, a, .inl (.echo j l h))
    | (n, a, .inr y) => F k (n, a, .inr y),
    fun F => by funext k ⟨n, a, z⟩; rcases z with (_ | _ | _) | _ <;> rfl,
    fun F => by funext k ⟨n, a, z⟩; rcases z with (_ | _ | _) | _ <;> rfl⟩
theorem mean_moved (H τ run c₀) {α : Type} (B : (I.under ∅ U).S.Caller α) (φ) : I.meanChance U H τ run c₀ B φ =
    meanChance H ∅ (I.under ∅ U).Y (I.under ∅ U).T (I.under ∅ U).W τ run c₀ B φ := by
  refine Fintype.expect_bijective _ (moveF_bijective I U) _ _ fun F => Fintype.expect_bijective _ (moveW_bijective I) _ _ fun F' => ?_
  exact congrArg (fun C => wholeChance (S := (I.under ∅ U).S) H C _ _ _ _ _ φ) (holders_empty I)
/-- What a coordinator does in the moved game with many keys, it does after the set-up, but for failures of decapsulation. -/
theorem after_le (tr : Transfers) {e k} (fits : I.Fits e ∅ k 0 0) (size : Fintype.card I.P.Id = 25 ∧ Fintype.card I.P.H = 25) (H)
    {τ run} (serve : I.T.fits τ) (inj : Injective run) {α : Type} (B : (I.under ∅ U).S.Caller α) {φ} (blind : Test.Blind φ) {c : ℝ}
    (h : ∀ κ₀ κ, c ≤ keysChance H ∅ (onKnown κ₀ κ B) φ) (c₀) : c - 625 * I.W.κ.failure ≤ I.meanChance U H τ run c₀ B φ := by
  have m := (Proof.wholeDeploys e Γ I _ _ _ fits ∅ U ((holders_empty I).le.trans (empty_subset _))).1
  have m' : (I.under ∅ U).Fits e ∅ k 0 0 := (congrArg (fun C => (I.under ∅ U).Fits e C _ _ _) (holders_empty I)).mp m
  rw [mean_moved]
  refine le_trans ?_ (tr H e _ _ _ _ _ _ (I.under ∅ U).W _ τ run c₀ α B φ c m'.setUp m'.key m'.batches m'.runs m'.reads serve
    inj.injOn blind h)
  have f : 0 ≤ I.W.κ.failure := ENNReal.toReal_nonneg
  have n : Fintype.card (I.under ∅ U).P.Slot ≤ 25 * 25 := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul size.1.le ((Fintype.card_subtype_le _).trans_eq size.2)
  have n' : (Fintype.card (I.under ∅ U).P.Slot : ℝ) ≤ 625 := by exact_mod_cast n
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right n' f) _
end Means

/-- The deployment on which the runs are played. -/
abbrev installed (z : Choice) (e : Rho → Mat) (h₁ h₂ h₃) (F : Digest → (plainRing (calm z e) ⟨rfl, fun _ => rfl⟩).keying.Fn)
    (W : (setUp (plainRing (calm z e) ⟨rfl, fun _ => rfl⟩) h₁ h₂ h₃).Wiring) : Installation (profile z.lever) :=
  let Y := plainRing (calm z e) ⟨rfl, fun _ => rfl⟩
  ⟨_, calm z e, Y, setUp Y h₁ h₂ h₃, serves (E := (calm z e).E) (K := Y.keying) (j₀ := (0 : Fin 25)) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
    (Fintype.equivFinOfCardEq card_key), F, W⟩
theorem installed_fits (z e h₁ h₂ h₃ F W) : (installed z e h₁ h₂ h₃ F W).Fits e ∅ (Engine.least z.brief) 0 0 := by
  have met := (calm_full z e).2.1
  have fits := engine_fits nobody z.lever z.brief
  have spare := (fits.engine.packs .two (.top 0 0) ⟨rfl, nofun⟩).1
  refine ⟨under_ok (E := (calm z e).E) (by decide : 8 + 2 ≤ Fintype.card (Fin 25)) fun B h => ?_, met.fits,
    fun A => (met.batches A).fits.1, fits, plainRing_reads _ _ (calmPlan z e).prog
      (fun A => Prep.Design.program (session nobody z.lever z.brief A []).y) met.family.1 met.family.2⟩
  exact le_of_le_of_eq (by rw [(runs_met nobody z.lever z.brief).slots.1]; decide) (spare.keys B ((met.family.1 B).2 (map_refl.symm ▸ h))).symm
theorem onWide {ψ : ∀ {Γ : Profile} (I : Installation Γ), I.P.Terms → (I.P.H → I.P.Id) → Prop}
    (h : ∀ z e h₁ h₂ h₃ F W, ψ (installed z e h₁ h₂ h₃ F W) () id) : OnWide @ψ := fun lever brief again =>
  let z : Choice := ⟨lever, brief, again⟩
  ⟨profile lever, Join.wide lever, fun e => ⟨_, calm z e, plainRing (calm z e) ⟨rfl, fun _ => rfl⟩,
    setUp _ (fun _ => 0) (fun _ => 0) fun _ => 0, calm_full z e, Fintype.card_fin _, card_key, card_digest, Fintype.card_fin 25,
    Fintype.card_fin 25, fun h₁ h₂ h₃ => ⟨_, (), id, fun F W => ⟨installed_fits z e h₁ h₂ h₃ F W, h z e h₁ h₂ h₃ F W⟩⟩⟩⟩

section Blind
variable {S} {H : Bytes → Out} {C : Finset G.H}
theorem blind_of {α : Type} {kid : α → S.Kid} {ψ : (a : α) → S.Memory → (kid a).J.State → Prop}
    (h : ∀ a m k k' p, ψ a m ⟨k, p⟩ → ψ a m ⟨k', p⟩) : Test.Blind fun a m st => ψ a m (st (kid a)) := fun a m st st' e x =>
  h a m (st (kid a)).known (st' (kid a)).known _ (e (kid a) ▸ x)
theorem answered_blind (msg) : (Answered H C msg : S.Test _).Blind := blind_of (kid := Prod.fst) (ψ := fun (a : S.Kid × Bytes × Sig) m u =>
  a.2.1 = msg ∧ (Stored C a m (fun _ => .start _) ∧ u.Signed C a.2.1 ∧ u.GivenOn H C a.1.pk (fun i => (m.keys i a.1).getD 0) a.2.1 a.2.2 ∧
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of a.1.pk.1 a.1.pk.2) a.2.1 a.2.2 = pure True ∨
    Stored C a m (fun _ => .start _) ∧ Odd H a.1 msg)) fun _ _ _ _ _ => id
end Blind
theorem wholeSigns_of (tr : Transfers) : WholeSigns := onWide fun z e h₁ h₂ h₃ F W H msg U => by
  let I := installed z e h₁ h₂ h₃ F W
  have none := holders_empty I
  have any := Signing.leads_any z e H msg (U := U) none
  refine ⟨Signing.leads z e H msg (I.holders ∅) U 0 (fun _ => Classical.arbitrary _) fun _ => 0,
    Signing.both_keeps z e H msg 0 (none.le.trans (empty_subset _)) _ _, fun c₀ => ⟨afterSetUp_keeps (Signing.both_keeps z e H msg 0 (none.le.trans (empty_subset _)) _ _), ?_, ?_⟩⟩
  · exact (after_le I U tr (installed_fits ..) ⟨Fintype.card_fin 25, Fintype.card_fin 25⟩ H trivial injective_id _
      (fun _ _ _ _ _ => id) (fun a b => (any a b).1) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Stored C)) none.symm)
  · exact (after_le I U tr (installed_fits ..) ⟨Fintype.card_fin 25, Fintype.card_fin 25⟩ H trivial injective_id _ (answered_blind msg)
      (fun a b => (any a b).2) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Answered H C msg)) none.symm)

theorem wholeIssues_of (tr : Transfers) : WholeIssues := by
  obtain ⟨A, o, never⟩ := Signing.neverOdd
  refine ⟨A, o, onWide fun z e h₁ h₂ h₃ F W same H light msg U => ?_⟩
  let I := installed z e h₁ h₂ h₃ F W
  have none := holders_empty I
  have any := Signing.leads_any z e H msg (U := U) none
  have test : Answered (S := (I.under ∅ U).S) H (I.holders ∅) msg =
      fun a m st => a.2.1 = msg ∧ Issued (S := (I.under ∅ U).S) H (I.holders ∅) a m st :=
    funext₃ fun a m st => propext (and_congr_right fun _ => or_iff_left fun c => never H light _ _ _ a.1 msg rfl (same _) c.2)
  refine ⟨Signing.leads z e H msg (I.holders ∅) U 0 (fun _ => Classical.arbitrary _) fun _ => 0,
    Signing.both_keeps z e H msg 0 (none.le.trans (empty_subset _)) _ _, fun c₀ => ⟨afterSetUp_keeps (Signing.both_keeps z e H msg 0 (none.le.trans (empty_subset _)) _ _), ?_⟩⟩
  exact ((after_le I U tr (installed_fits ..) ⟨Fintype.card_fin 25, Fintype.card_fin 25⟩ H trivial injective_id _ (answered_blind msg)
    (fun a b => (any a b).2) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Answered H C msg)) none.symm)).trans_eq
    (congrArg (I.meanChance U H () id c₀ _) test)
end ExactSeeds.SlotBatch.Joined.Witness
