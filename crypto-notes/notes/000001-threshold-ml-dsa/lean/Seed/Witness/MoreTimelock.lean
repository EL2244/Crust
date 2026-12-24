import Seed.Witness.Run
import Seed.Statement.Timelock
import Seed.Proof.Keys.Zeros
/-! # The timelock: honest messages open, the game can be played, and the test of the tag is needed -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Witness
open Classical Common Seed.Keys Seed.Timelock
variable {C Lb : Type} (k : Timelock.Kem C)

theorem verdict_honest (T : Tables Lb C) (x : Ek × Keys.Vec) (m : Word) (l : Lb) (M : Word)
    (h : k.dec x.2 (k.encaps x.1 m).2 = m) : verdict k T x l (sealMsg T (k.encaps x.1 m) l M) = some M := by
  simp [verdict, openMsg, sealMsg, Timelock.Kem.decaps, h]

/-- An honest sealed message fails to open to its message on a share fails of the keys and coins at most. -/
theorem honest_opens (T : Tables Lb C) (l : Lb) (M : Word) :
    share (fun d : Rho × (Fin 8192 → Bool) × Word => verdict k T (k.keyOf d.1 (cbd d.2.1)) l
      (sealMsg T (k.encaps (k.keyOf d.1 (cbd d.2.1)).1 d.2.2) l M) ≠ some M) ≤ fails k := by
  unfold fails share
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun d hd => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  exact fun e => hd (verdict_honest k T _ _ l M e)

/-- A change of the masked message is refused, unless the changed message has the same tag. -/
theorem changed_refused (T : Tables Lb C) (x : Ek × Keys.Vec) (m : Word) (l : Lb) (M δ : Word)
    (h : k.dec x.2 (k.encaps x.1 m).2 = m)
    (ht : T.1 ((k.encaps x.1 m).1, l, (k.encaps x.1 m).2, M + δ) ≠ T.1 ((k.encaps x.1 m).1, l, (k.encaps x.1 m).2, M)) :
    verdict k T x l (let b := sealMsg T (k.encaps x.1 m) l M; (b.1, b.2.1, b.2.2 + δ)) = none := by
  simp only [verdict, openMsg, sealMsg, Timelock.Kem.decaps, h, if_true]
  rw [if_neg]
  convert ht using 2
  abel_nf

/-- Decryption never fails. -/
def Exact : Prop := ∀ r y m, k.dec (k.keyOf r y).2 (k.encaps (k.keyOf r y).1 m).2 = m
/-- A toy KEM whose ciphertext is its message. It is exact, and has no secrecy. -/
def toy : Timelock.Kem Word := ⟨0, fun _ m _ => m, fun _ c => c, fun m _ => (m, 0), 0, 0, 0, fun _ _ => false⟩
theorem toy_exact : Exact toy := fun _ _ _ => rfl

/-- A reader that tests no tag. -/
def openLoose (T : Tables Lb C) (κ : Word) (b : Sent C) : Option Word := some (b.2.2 - T.2.1 (κ, b.2.1))
/-- The timelock's answers with that reader. -/
def answerLoose (a : Fin 8224 → Zp) (ω : Fin 44 → Zp) (t : Keys.Vec) (x : Word × C) (β : Bool) (T : Tables Lb C)
    (h : Held Lb) : (u : Timelock.Call Lb C) → u.Reply
  | .verdict l b => ((secret a).map fun y => (k.keyOf (rho ω) y)).bind fun y =>
      if ∀ c ∈ h, (l, b) ≠ (c.1, sealMsg T x c.1 (if β then c.2.2 else c.2.1)) then
        openLoose T (k.decaps y (T.2.2 (pack y.2)) b.1) b else none
  | u => answer k a ω t x β T h u

theorem share_mono' {Ω : Type} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ z, E z → E' z) : share E ≤ share E' := by
  unfold share
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact h z hz)) (Nat.cast_nonneg _)
theorem share_inst {Ω : Type} (I1 I2 : Fintype Ω) (E : Ω → Prop) : @share Ω I1 E = @share Ω I2 E := by
  cases Subsingleton.elim I1 I2; rfl
theorem share_not' {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) : share (fun z => ¬ E z) = 1 - share E := by
  unfold share
  have h0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h0]
  norm_cast
  rw [add_comm, ← Finset.card_univ]
  convert Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) E using 3
  ext z; simp

/-- A run that ends in the event on each draw of G gives a chance of at least the share of G. -/
theorem le_chance_of_runs {Q α St Ω : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] {h : Ω → (x : Q) → St → R x × St}
    {init : St} {A : Prog Q R α} {E : α → Ω → St → Prop} {G : Ω → Prop}
    (hr : ∀ ω, G ω → ∃ r, Runs (h ω) A init r ∧ E r.1 ω r.2) : share G ≤ chance h init A E := by
  have e : share G = (((unif Ω).bind fun ω => PMF.pure (G ω)) True).toReal :=
    (chance_of_runs (h := h) (init := init) (A := .ret ()) (E := fun _ ω _ => G ω)
      fun ω => ⟨_, Runs.ret _ _ _, Iff.rfl⟩).symm.trans (by simp only [chance, lawWith, PMF.pure_map])
  rw [e, chance, PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.toReal_mono (by rw [← PMF.bind_apply]; exact PMF.apply_ne_top _ _)
    (ENNReal.tsum_le_tsum fun ω => mul_le_mul_right ?_ _)
  by_cases hG : G ω
  · obtain ⟨r, h1, h2⟩ := hr ω hG
    rw [show lawWith (fun x s => PMF.pure (h ω x s)) A init = PMF.pure r from h1, PMF.pure_map, eq_true hG, eq_true h2]
  · simp [hG]

variable [Fintype C] [Fintype Lb]
/-- The timelock's game with that reader. -/
def winLoose (𝒜 : Timelock.Adversary Lb C) : ℝ :=
  chance (fun (d : Timelock.Draws Lb C) (u : Timelock.Call Lb C) h =>
      (answerLoose k d.1 d.2.1 (((keyOf k d).map (·.1.2)).getD 0)
        (k.encaps (((keyOf k d).map (·.1)).getD 0) d.2.2.1) d.2.2.2.1 d.2.2.2.2 h u, u.step h))
    none 𝒜 fun b d _ => b = d.2.2.2.1

/-- The adversary asks for a challenge on the messages 0 and δ, adds δ to the masked message and asks for a verdict. A
reader that tests no tag gives M_β + δ, which is 0 exactly when β is true. -/
def flip (l : Lb) (δ : Word) : Timelock.Adversary Lb C :=
  .ask (.challenge l 0 δ) fun r => match r with
    | none => .ret false
    | some b => .ask (.verdict l (b.1, b.2.1, b.2.2 + δ)) fun z => .ret (decide (z = some 0))

/-- The test of the tag is needed. With a reader that tests no tag, one verdict tells the bit on every draw on which the
view has a key and the challenge decrypts, for any KEM. -/
theorem needs_tag (l : Lb) {δ : Word} (hδ : δ ≠ 0) : share (fun d : Timelock.Draws Lb C => ∃ y ∈ secret d.1,
    k.dec (k.keyOf (rho d.2.1) y).2 (k.encaps (k.keyOf (rho d.2.1) y).1 d.2.2.1).2 = d.2.2.1) ≤
      winLoose k (flip (C := C) l δ) := by
  refine le_chance_of_runs fun d ⟨y, (hs : secret d.1 = some y), hk⟩ => ?_
  have hkey : keyOf k d = some (k.keyOf (rho d.2.1) y) := by simp [keyOf, hs]
  have hc : (answerLoose k d.1 d.2.1 (((keyOf k d).map (·.1.2)).getD 0)
      (k.encaps (((keyOf k d).map (·.1)).getD 0) d.2.2.1) d.2.2.2.1 d.2.2.2.2 none (.challenge l 0 δ) :
      Option (Sent C)) = some (sealMsg d.2.2.2.2 (k.encaps (k.keyOf (rho d.2.1) y).1 d.2.2.1) l
        (if d.2.2.2.1 then δ else 0)) := by simp [answerLoose, answer, hs, hkey]
  set x := k.encaps (k.keyOf (rho d.2.1) y).1 d.2.2.1 with hx
  set b := sealMsg d.2.2.2.2 x l (if d.2.2.2.1 then δ else 0) with hb
  have hne : (b.1, b.2.1, b.2.2 + δ) ≠ b := fun e => hδ (by
    have := congrArg (fun z : Sent C => z.2.2) e
    simpa using this)
  have hd : k.decaps (k.keyOf (rho d.2.1) y) (d.2.2.2.2.2.2 (pack (k.keyOf (rho d.2.1) y).2)) x.2 = x.1 := by
    simp only [Timelock.Kem.decaps, hx]
    rw [hk, if_pos rfl]
  have hv : (answerLoose k d.1 d.2.1 (k.keyOf (rho d.2.1) y).1.2 x d.2.2.2.1 d.2.2.2.2
      ((Timelock.Call.challenge (C := C) l 0 δ).step none) (.verdict l (b.1, b.2.1, b.2.2 + δ)) : Option Word) =
      some (b.2.2 + δ - d.2.2.2.2.2.1 (x.1, b.2.1)) := by
    have hb1 : b.1 = x.2 := by rw [hb]; rfl
    simp only [answerLoose, hs, Option.map_some, Option.bind_some]
    have hcond : ∀ c ∈ (Timelock.Call.challenge (C := C) l 0 δ).step none, (l, b.1, b.2.1, b.2.2 + δ) ≠
        (c.1, sealMsg d.2.2.2.2 x c.1 (if d.2.2.2.1 = true then c.2.2 else c.2.1)) := fun c hc' e => by
      have hc'' : c = (l, 0, δ) := by simpa [Timelock.Call.step, eq_comm] using hc'
      subst hc''
      exact hne ((congrArg Prod.snd e).trans hb.symm)
    rw [ite_cond_eq_true _ _ (eq_true hcond)]
    simp only [openLoose, hb1, hd]
  refine ⟨(decide (some (b.2.2 + δ - d.2.2.2.2.2.1 (x.1, b.2.1)) = some (0 : Word)), some (l, 0, δ)),
    Runs.ask ?_, ?_⟩
  · dsimp only
    rw [hkey] at hc ⊢
    simp only [Option.map_some, Option.getD_some] at hc ⊢
    rw [hc]
    refine Runs.ask ?_
    dsimp only
    rw [← hx, hv]
    exact Runs.ret _ _ _
  · have h2 : ∀ w : Word, w + w = 0 := fun w => funext fun i => by
      simp only [Pi.add_apply, Pi.zero_apply, ← two_mul]
      exact zero_mul _
    rcases hβ : d.2.2.2.1
    · simp [hb, sealMsg, hβ, hδ]
    · simp only [hb, sealMsg, hβ, if_true, decide_eq_true_eq, Option.some.injEq]
      generalize d.2.2.2.2.2.1 (x.1, d.2.2.2.2.1 (x.1, l, x.2, δ)) = m
      rw [show δ + m + δ - m = δ + δ by abel, h2]

/-- For a KEM that does not fail, that chance is at least 1 - 2^-83. -/
theorem needs_tag_exact (hk : Exact k) (l : Lb) {δ : Word} (hδ : δ ≠ 0) :
    1 - 0.9 / 2 ^ 83 ≤ winLoose k (flip (C := C) l δ) := by
  refine le_trans ?_ (needs_tag k l hδ)
  have h3 : share (fun d : Timelock.Draws Lb C => secret d.1 = none) = share (fun a => secret a = none) := by
    let R := (Fin 44 → Zp) × Word × Bool × Tables Lb C
    have i1 : Fintype R := .ofFinite _
    have i2 : Nonempty R := ⟨(0, 0, false, fun _ => 0, fun _ => 0, fun _ => 0)⟩
    have h := Keys.share_fst (Ω := Fin 8224 → Zp) (Ω' := R) (fun a => secret a = none)
    refine Eq.trans ?_ h
    exact share_inst _ _ _
  have h4 := share_not' (fun d : Timelock.Draws Lb C => secret d.1 = none)
  have h5 : share (fun d : Timelock.Draws Lb C => ¬ secret d.1 = none) ≤ share fun d : Timelock.Draws Lb C =>
      ∃ y ∈ secret d.1, k.dec (k.keyOf (rho d.2.1) y).2 (k.encaps (k.keyOf (rho d.2.1) y).1 d.2.2.1).2 = d.2.2.1 :=
    share_mono' fun d h => (Option.ne_none_iff_exists'.1 h).imp fun y hy => ⟨hy, hk _ y _⟩
  have h6 := keyLikely
  unfold KeyLikely at h6
  linarith

/-- The adversary reads the key, seals M itself through the game's hashes, and returns the verdict. -/
def ownMessage (l : Lb) (m M : Word) : Prog (Timelock.Call Lb C) Timelock.Call.Reply (Option Word) :=
  .ask .start fun st => st.2.elim (.ret none) fun z =>
    .ask (.tag ((k.encaps (rho z.1, z.2) m).1, l, (k.encaps (rho z.1, z.2) m).2, M)) fun tg =>
      .ask (.mask ((k.encaps (rho z.1, z.2) m).1, tg)) fun mk =>
        .ask (.verdict l ((k.encaps (rho z.1, z.2) m).2, tg, M + mk)) fun r => .ret r

theorem Runs.step {Q α St : Type} {R : Q → Type} {h : (x : Q) → St → R x × St} {x : Q} {k : R x → Prog Q R α}
    {s s' : St} {a : R x} {r : α × St} (e : h x s = (a, s')) (hr : Runs h (k a) s' r) : Runs h (.ask x k) s r :=
  Runs.ask (by rw [e]; exact hr)

theorem ownMessage_runs (l : Lb) (m M : Word) (a : Fin 8224 → Zp) (ω : Fin 44 → Zp) (t : Keys.Vec) (x : Word × C)
    (β : Bool) (T : Tables Lb C) :
    Runs (fun u h => (answer k a ω t x β T h u, u.step h)) (ownMessage k l m M) none
      (((secret a).map (k.keyOf (rho ω))).bind fun y => verdict k T y l (sealMsg T (k.encaps (rho ω, t) m) l M),
        none) := by
  refine Runs.step (a := (fun i => a i * a i, (secret a).map fun _ => (ω, t))) (s' := none)
    (by simp only [answer, Timelock.Call.step]) ?_
  rcases hs : secret a with _ | y
  · exact Runs.ret _ _ _
  · simp only [Option.map_some, Option.elim_some, Option.bind_some]
    generalize k.encaps (rho ω, t) m = z
    refine Runs.step (a := T.1 (z.1, l, z.2, M)) (s' := none) (by simp only [answer, Timelock.Call.step]) ?_
    refine Runs.step (a := T.2.1 (z.1, T.1 (z.1, l, z.2, M))) (s' := none) (by simp only [answer, Timelock.Call.step]) ?_
    exact Runs.step (a := verdict k T (k.keyOf (rho ω) y) l (sealMsg T z l M)) (s' := none)
      (by simp [answer, hs, Timelock.Call.step, sealMsg]) (Runs.ret _ _ _)

/-- In the timelock's game a reader opens a message that the adversary sealed through the game's hashes, whenever the
view has a key, for any KEM that does not fail (toy is one). -/
theorem self_sealed_opens (hk : Exact k) (l : Lb) (m M : Word) :
    chance (fun (d : Timelock.Draws Lb C) (u : Timelock.Call Lb C) h =>
      (answer k d.1 d.2.1 (((keyOf k d).map (·.1.2)).getD 0)
        (k.encaps (((keyOf k d).map (·.1)).getD 0) d.2.2.1) d.2.2.2.1 d.2.2.2.2 h u, u.step h))
      none (ownMessage k l m M) (fun r d _ => r = (secret d.1).map fun _ => M) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun d => ⟨_, ownMessage_runs .., iff_true_intro ?_⟩).trans share_true
  dsimp only [keyOf]
  rcases secret d.1 with _ | y
  · rfl
  · exact verdict_honest k _ (k.keyOf (rho d.2.1) y) m l M (hk _ y m)
end Seed.Witness
