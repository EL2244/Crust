import ExactSeeds.Joined.Witness.KeySigns
import ExactSeeds.Joined.Witness.RunsWins
import ExactSeeds.Joined.Proof.Moved
import SeedEngine.Setup.Witness.PassesAtSize
/-! # One deployment with a set-up at the sizes in use, and runs of the whole game on it -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setup.Setting (Serves Wire atHolders)
open SeedEngine.Setup.Witness.Serving (under_ok serves)
open GyreHelped.Links (Key Digest)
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
    (none : S.E.family = ∅ ∧ ∀ A, (S.J A).E.family = ∅) : (plainRing S h).Reads 0 0 := by
  have near (β : Type) [Fintype β] [Nonempty β] : statDist ((unif β).map id) (unif β) ≤ 0 := by rw [PMF.map_id, statDist_self]
  exact ⟨⟨le_rfl, fun _ _ _ _ => near _, .inr ⟨p₀, fun _ _ _ => rfl⟩⟩, fun A => ⟨le_rfl, fun _ _ _ _ => near _, .inr ⟨p A, fun _ _ _ => rfl⟩⟩,
    fun _ => near _, fun A B => by rw [none.1, none.2 A]; simp⟩

theorem card_key : Fintype.card Key = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
theorem card_digest : Fintype.card Digest = 2 ^ 512 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
/-- The set-up, with keys of 32 bytes, digests of 64 bytes, one name of a run for each holder and any three hashes. -/
abbrev setUp {expandA} (Y : (calm expandA).Keyring) (h₁ h₂ h₃) :=
  SeedEngine.Setup.Witness.Serving.under (calm expandA).E Y.keying (0 : Fin 9) Key h₁ h₂ h₃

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
theorem after_le (tr : Transfers) {e} (fits : I.Fits e ∅ (q ^ 11) 0 0) (size : Fintype.card I.P.Id = 9 ∧ Fintype.card I.P.H = 9) (H)
    {τ run} (serve : I.T.fits τ) (inj : Injective run) {α : Type} (B : (I.under ∅ U).S.Caller α) {φ} (blind : Test.Blind φ) {c : ℝ}
    (h : ∀ κ₀ κ, c ≤ keysChance H ∅ (onKnown κ₀ κ B) φ) (c₀) : c - 81 * I.W.κ.failure ≤ I.meanChance U H τ run c₀ B φ := by
  have m := (Proof.wholeDeploys e Γ I _ _ _ fits ∅ U ((holders_empty I).le.trans (empty_subset _))).1
  have m' : (I.under ∅ U).Fits e ∅ (q ^ 11) 0 0 := (congrArg (fun C => (I.under ∅ U).Fits e C _ _ _) (holders_empty I)).mp m
  rw [mean_moved]
  refine le_trans ?_ (tr H e _ _ _ _ _ _ (I.under ∅ U).W _ τ run c₀ α B φ c m'.setUp m'.key m'.batches m'.runs m'.reads serve
    inj.injOn blind h)
  have f : 0 ≤ I.W.κ.failure := ENNReal.toReal_nonneg
  have n : Fintype.card (I.under ∅ U).P.Slot ≤ 9 * 9 := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul size.1.le ((Fintype.card_subtype_le _).trans_eq size.2)
  have n' : (Fintype.card (I.under ∅ U).P.Slot : ℝ) ≤ 81 := by exact_mod_cast n
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right n' f) _
end Means

/-- The deployment on which the runs are played. -/
abbrev installed (e : Rho → Mat) (h₁ h₂ h₃) (F : Digest → (plainRing (calm e) ⟨rfl, fun _ => rfl⟩).keying.Fn)
    (W : (setUp (plainRing (calm e) ⟨rfl, fun _ => rfl⟩) h₁ h₂ h₃).Wiring) : Installation (nine true) :=
  let Y := plainRing (calm e) ⟨rfl, fun _ => rfl⟩
  ⟨_, calm e, Y, setUp Y h₁ h₂ h₃, serves (E := (calm e).E) (K := Y.keying) (j₀ := (0 : Fin 9)) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
    (Fintype.equivFinOfCardEq card_key), F, W⟩
theorem installed_fits (e h₁ h₂ h₃ F W) : (installed e h₁ h₂ h₃ F W).Fits e ∅ (q ^ 11) 0 0 :=
  ⟨under_ok (E := (calm e).E) (by decide : 4 + 2 ≤ Fintype.card (Fin 9)) fun _ h => (notMem_empty _ h).elim, suite_fits ..,
    fun _ => setup_fits .., runs_fits .., plainRing_reads _ _ (Prep.Key.Design.program (Keygen.order _ _))
      (fun A => Prep.Design.program (order _ false 0)) ⟨rfl, fun _ => rfl⟩⟩
theorem onNine {ψ : ∀ {Γ : Profile} (I : Installation Γ), I.P.Terms → (I.P.H → I.P.Id) → Prop} (h : ∀ e h₁ h₂ h₃ F W, ψ (installed e h₁ h₂ h₃ F W) () id) : OnNine @ψ :=
  ⟨nine true, ⟨rfl, rfl, rfl, rfl⟩, fun e => ⟨_, calm e, plainRing (calm e) ⟨rfl, fun _ => rfl⟩,
    setUp _ (fun _ => 0) (fun _ => 0) fun _ => 0, calm_full e, Fintype.card_fin _, card_key, card_digest, Fintype.card_fin 9,
    Fintype.card_fin 9, fun h₁ h₂ h₃ => ⟨_, (), id, fun F W => ⟨installed_fits e h₁ h₂ h₃ F W, h e h₁ h₂ h₃ F W⟩⟩⟩⟩

section Blind
variable {S} {H : Bytes → Out} {C : Finset G.H}
theorem blind_of {α : Type} {kid : α → S.Kid} {ψ : (a : α) → S.Memory → (kid a).J.State → Prop}
    (h : ∀ a m k k' p, ψ a m ⟨k, p⟩ → ψ a m ⟨k', p⟩) : Test.Blind fun a m st => ψ a m (st (kid a)) := fun a m st st' e x =>
  h a m (st (kid a)).known (st' (kid a)).known _ (e (kid a) ▸ x)
theorem served_blind (msg) : (Served H C msg : S.Test _).Blind := blind_of (kid := Prod.fst) (ψ := fun (a : S.Kid × Bytes × Sig) m u =>
  a.2.1 = msg ∧ (Stored C a m (fun _ => .start _) ∧ u.Signed C a.2.1 ∧ u.GivenOn H C a.1.pk (fun i => (m.keys i a.1).getD 0) a.2.1 a.2.2 ∧
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of a.1.pk.1 a.1.pk.2) a.2.1 a.2.2 = pure True ∨ Odd H a.1 msg)) fun _ _ _ _ _ => id
end Blind
theorem wholeSigns_of (tr : Transfers) : WholeSigns := onNine fun e h₁ h₂ h₃ F W H msg U => by
  let I := installed e h₁ h₂ h₃ F W
  have none := holders_empty I
  have any := Signing.leads_any e H msg (U := U) none
  refine ⟨Signing.leads e H msg (I.holders ∅) U 0 (fun _ => Classical.arbitrary _) fun _ => 0, fun c₀ =>
    ⟨afterSetUp_keeps (Signing.both_keeps e H msg 0 (none.le.trans (empty_subset _)) _ _), ?_, ?_⟩⟩
  · exact (after_le I U tr (installed_fits ..) ⟨Fintype.card_fin 9, Fintype.card_fin 9⟩ H trivial injective_id _
      (fun _ _ _ _ _ => id) (fun a b => (any a b).1) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Stored C)) none.symm)
  · exact (after_le I U tr (installed_fits ..) ⟨Fintype.card_fin 9, Fintype.card_fin 9⟩ H trivial injective_id _ (served_blind msg)
      (fun a b => (any a b).2) c₀).trans_eq (congrArg (fun C => I.meanChance U H () id c₀ _ (Served H C msg)) none.symm)

theorem retell_same {S : Suite Γ G} {α : Type} {B : S.Caller α} (κ) (h : B.Calls (onKeys fun _ => true) 0) :
    B.via (retell κ) = B := by
  induction B with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask c k ih =>
    have e := funext fun r => ih r ((h.2 r).mono (Nat.sub_le ..))
    rcases c with z | c
    · exact congrArg (Prog.ask _) e
    · cases c <;> first | exact congrArg (Prog.ask _) e | exact absurd h.1 (by simp [onKeys])
/-- The forger finds a short key and signs on the nonce 0. -/
def solve {S : Suite Γ G} (H : Bytes → Out) (y : S.Kid × (G.H → G.Wires)) : S.Kid × Bytes × Sig :=
  (y.1, [], ExactSeeds.Witness.zeroSig H y.1.pk.1 (ExactSeeds.Witness.someKey y.1.pk) [])
theorem solve_le {S : Suite Γ G} {H : Bytes → Out} (few : #(∅ : Finset G.H) < Γ.approvers) (i : G.H) (cap strong)
    {B : S.Caller (S.Kid × (G.H → G.Wires))} {ε : ℝ} (pos : 0 ≤ ε) (bad : Keygen.fails H ∅ B ≤ .ofReal ε) :
    1 - ε ≤ keysChance H ∅ (solve H <$> B) fun a m st => Wins H ∅ cap strong m a.1 (st a.1) a.2.1 a.2.2 := by
  unfold Keygen.fails at bad
  rw [keysChance, Env.Pr, ← mean_ind_true, serve_map, bind_map_left, bind_pure_comp, Env.law_map, mean_map, sub_le_iff_le_add,
    ← ENNReal.toReal_one]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => ind_le_one _) pos ?_
  rw [← mean_const ((SeedEngine.Setting.real S.X).law (B.serve (host call ∅ (apart H ∅))
    (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none))) 1]
  refine (mean_le_add_bad _ (B := fun r => ¬ Keygen.Gave ∅ r.1 r.2.1 r.2.2) (fun _ => le_rfl) fun r _ good => (ind_pos ?_).ge).trans
    (add_le_add le_rfl bad)
  obtain ⟨hw, s, named, s₁, s₂, t, keys, -⟩ := not_not.1 good
  have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image r.1.1.pk.1.2 s' = r.1.1.pk.2 := ⟨s, ⟨s₁, s₂⟩, t.symm⟩
  simp only [hw, Option.elim, solve]
  refine ⟨⟨i, notMem_empty _, (keys _ (notMem_empty _)).trans_ne nofun⟩, ?_, (start_attempts ∅ _).trans_le (Nat.zero_le _), ?_⟩
  · have := ExactSeeds.Witness.zeroSig_accepts H r.1.1.pk.1 [] h.choose_spec.1.1 h.choose_spec.1.2
    rwa [h.choose_spec.2, ← show ExactSeeds.Witness.someKey r.1.1.pk = h.choose from dif_pos h] at this
  · split_ifs
    · rintro ⟨_, -, _, k, -⟩
      exact List.not_mem_nil k
    · exact start_unsigned ∅ _ few _
theorem make_begins {S : Suite Γ G} (p : S.E.Plan) (none₁ : ∀ s l, p.lasting s l = none) (i : G.H) {o : S.Calls → Bool}
    (ho : ∀ c, o c = match c with | .inr (.start j _) => decide (j = i) | _ => false) : (Keygen.make p).Calls o 1 := by
  rw [funext ho]
  refine .map (Prog.Calls.serve (k := 1) (fun c μ => ?_) (Keygen.upTo_begins p i none₁) _)
  cases c <;> simp only [Keygen.mirror]
  case start j x _ => exact .map ((Prog.Calls.call _).mono (by simp [Keygen.begins, Equiv.symm_apply_eq]))
  case hash | fix | draw => exact .map (.call_zero rfl _)
  case join | reply | verdict => split <;> first | trivial | exact .map (.call_zero rfl _)
  all_goals trivial
theorem keeps_few {S : Suite Γ G} {α β : Type} {B : S.Caller α} (g : α → β)
    (c : Suite.Keeps B ⟨2 ^ 21, 2 ^ 21, 2 ^ 21, 2 ^ 21, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩) : Suite.Keeps (g <$> B) fewKeys fewUnder :=
  ⟨(c.1.mono (by decide)).map, (c.2.mono (by decide)).map, (c.3.mono (by decide)).map, (c.4.mono (by decide)).map, Proof.few_map c.5,
    (c.6.mono (Nat.zero_le _)).map, (c.7.mono (Nat.zero_le _)).map, (c.8.mono (Nat.zero_le _)).map, (c.9.mono (Nat.zero_le _)).map,
    Proof.few_map (c.10.mono Subset.rfl (Nat.zero_le _)), (c.11.mono (Nat.zero_le _)).map, (c.12.mono (Nat.zero_le _)).map,
    (c.13.mono (Nat.zero_le _)).map, (c.14.mono (Nat.zero_le _)).map⟩
theorem game_eq {S : Suite Γ G} (Y : S.Keyring) {P} (T : Serves S.E Y.keying P) (F W H C cap strong) (B : S.Attacker W) :
    wholeGame Y T F W H C cap strong B =
      wholeChance H C Y T F W B fun a m st => Wins H C cap strong m a.1 (st a.1) a.2.1 a.2.2 := rfl
/-- The test of a win. -/
def won {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) : S.Test (S.Kid × Bytes × Sig) :=
  fun a m st => Wins H C cap strong m a.1 (st a.1) a.2.1 a.2.2
theorem won_blind {S : Suite Γ G} (H C cap strong) : (won H C cap strong : S.Test _).Blind :=
  blind_of (kid := Prod.fst) (ψ := fun (a : S.Kid × Bytes × Sig) m u => Wins H C cap strong m a.1 u a.2.1 a.2.2) fun _ _ _ _ _ => id
theorem solve_any {S : Suite Γ G} (H) (pos : 0 < Γ.approvers) (i : G.H) (cap strong) {B : S.Caller (S.Kid × (G.H → G.Wires))}
    (apart : B.Calls (onKeys fun _ => true) 0)
    (bad : ∀ κ₀, Keygen.fails H ∅ (call (R := S.Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => B) ≤ 1 / 2 ^ 68) (κ₀ κ) :
    1 - 1 / 2 ^ 68 ≤ keysChance H ∅ (onKnown κ₀ κ (solve H <$> B)) (won H ∅ cap strong) := by
  rw [onKnown, retell_same κ apart.map, ← _root_.map_bind]
  exact solve_le pos i cap strong (by positivity) ((bad κ₀).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp))
theorem meanGame_eq (I : Installation Γ) (U H τ run c₀ cap strong) (B : (I.under ∅ U).S.Forger) :
    I.meanChance U H τ run c₀ B (won H ∅ cap strong) = I.meanGame U H τ run c₀ cap strong B :=
  (congrArg (fun C => I.meanChance U H τ run c₀ B (won (S := (I.under ∅ U).S) H C cap strong)) (holders_empty I).symm).trans
    (expect_congr rfl fun F _ => expect_congr rfl fun F' _ => (game_eq (S := (I.honest U F F').S) (I.honest U F F').Y
      (I.honest U F F').T (I.honest U F F').F (I.honest U F F').W H (I.holders ∅) cap strong _).symm)
theorem wholeWins_of (tr : Transfers) : WholeWins := onNine fun e h₁ h₂ h₃ F W H U cap strong =>
  let I := installed e h₁ h₂ h₃ F W
  have none := holders_empty I
  ⟨solve H <$> maker e (I.holders ∅) U 0, fun c₀ => ⟨afterSetUp_keeps (keeps_few _ (maker_keeps e 0 (none.le.trans (empty_subset U.1)))),
    fun i => afterSetUp_calls (make_begins (S := (calm e).under (I.holders ∅) U) (movedPlan e _ U 0) (fun _ _ => rfl) i fun c => by
      rcases c with _ | c
      · rfl
      · cases c <;> first | exact decide_eq_decide.2 .rfl | rfl).map,
    (after_le I U tr (installed_fits ..) ⟨Fintype.card_fin 9, Fintype.card_fin 9⟩ H trivial injective_id _ (won_blind H ∅ cap strong)
      (solve_any (S := (calm e).under (I.holders ∅) U) H (by decide : 0 < 5) (0 : Fin 9) cap strong (maker_apart e 0)
        (maker_any e 0 none H)) c₀).trans_eq (meanGame_eq ..)⟩⟩
end ExactSeeds.Joined.Witness
