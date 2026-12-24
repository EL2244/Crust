import Consensus.Witness.Honest
import Consensus.Witness.Control
import Consensus.Proof.Group
/-! # The premises on a signer beside the chain can be met, and they are needed -/
noncomputable section
namespace Consensus.Witness.Side
open Common Common.Threshold

/-- The pairs of term and header that a log accepts. -/
def taken (log : Log) : List (Term × Header) := log.filterMap fun | (.accept T h _, _) => some (T, h) | _ => none
theorem mem_taken {log T h} (a : Accepted log T h) : (T, h) ∈ taken log := by
  obtain ⟨why, r, m⟩ := a
  exact List.mem_filterMap.2 ⟨_, m, rfl⟩

open Honest in
/-- In the honest run across a turn, after more than f keys of the first term have leaked, the test passes on a header
of the second term and the premises hold. -/
theorem covered : ¬ Few log T0 ∧ Held G log (digest (S G) b4) ∧ Covered G log (digest (S G) b4) := by
  have all : ∀ x ∈ taken log, x.1 = T1 ∨ x.1 = T0 ∧ digest toy x.2 ≠ digest toy b4 := by decide +kernel
  have strict : Strict log T1.turn :=
    .turn (T := T0) (c := cert T0 [0, 1, 2]) (.genesis (by decide +kernel)) (by decide +kernel) (by decide)
  refine ⟨notFew0, ⟨b4, rfl, .inr ⟨T1, strict, by decide +kernel⟩⟩, fun T h _ a => ?_, fun T h e _ a => ?_⟩
  · rcases all _ (mem_taken a) with e | ⟨e, -⟩ <;> cases e
    exacts [.inl few1, .inr settled0]
  · rcases all _ (mem_taken a) with e' | ⟨-, e'⟩
    · cases e'; exact .inr few1
    · exact absurd e e'

open Control in
/-- **A control.** A node that lags behind in a settled term is shown f + 1 attestations made with keys that leaked late.
The run has no forgery and no collision, the test passes, and the header is off the chain. -/
theorem misled : ∃ (G : Setting) (log : Log) (h : Header), 2 ≤ G.length ∧ Sound G log ∧ Clean G log ∧ Apart G log ∧
    Held G log (digest (S G) h) ∧ Off G log h := by
  have g : goodB real fewAttestationsRun 2 b0 inputs = true := by decide +kernel
  simp only [goodB, Bool.and_eq_true] at g
  have gen : Did fewAttestationsRun (.launch b0) := by decide +kernel
  refine ⟨chain 2 b0, fewAttestationsRun, z1', le_rfl, sound_real _ _ ▸ sound g.1.1, clean_real _ _ ▸ clean g.1.2,
    apart _ g.2, ⟨z1', rfl, .inr ⟨T0, .genesis gen, by decide +kernel⟩⟩, .inr (.inr ⟨z1, ⟨_, List.suffix_rfl,
      .settled (T := T0) (c := cert T0 [0, 1, 2]) (.genesis gen) (by decide +kernel) (by decide)
        (settled (v := real) 3 (by decide +kernel))⟩, fun c => ?_, fun c => ?_⟩)⟩
  all_goals rcases above_height c with e | e
  all_goals revert e; decide +kernel

/-- The list of members meets both forms of the gate, with the test before each command to sign. -/
theorem list_gates {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Witness.Statement N → Bytes)
    (names : Bytes → Option Digest) (late : Bool) :
    Signing.Gates (Witness.list (Γ := Γ) code) ⟨names, fun x => ∃ r, x = .inl (.sign r)⟩ late := by
  cases late with
  | false => exact fun r => ⟨r, rfl⟩
  | true =>
    intro i run x c st hx
    rcases x with t | x
    · cases t with
      | sign r => exact absurd ⟨r, rfl⟩ hx
      | _ => intro y hy; cases hy
    · intro y hy; cases List.mem_singleton.mp hy

/-! ## A joint run that reaches a signature -/

/-- A toy signature scheme whose verifier accepts any signature that is present. -/
abbrev plain : SigScheme Empty fun _ => Unit := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
abbrev one := Witness.list (Γ := plain) (N := 1) fun _ => []
abbrev key : ℕ × Finset (Fin 1) := (1, {0})
abbrev hold : Holding (Witness.ListTypes 1 plain) := ⟨key, Witness.committeeOf key⟩
abbrev gen := Honest.b0
abbrev signing : Signing one := ⟨fun _ => some (digest toy gen), fun x => ∃ r, x = .inl (.sign r)⟩
/-- The adversary launches the chain if told to, asks the one member to sign, and shows genesis to the client. -/
def joint (launch : Bool) : Joint one := fun _ => do
  if launch then let _ ← call (R := JReply one) (.inl (.launch gen))
  let y ← call (R := JReply one) (.inr (.step 0 0 (.inl (.sign ⟨hold, {0}, [], ()⟩))))
  pure (⟨hold, [], key, {0}, [], fun _ => y.bind (·.1)⟩, gen)
/-- The client accepts the header under the premise of GroupClient at level 0, and the header was trusted. -/
def good : Goal one ((Forgery (Witness.ListTypes 1 plain) × Header) × Record (Tag (Witness.ListTypes 1 plain))) :=
  fun ((f, h), log, tests) g => do
    let M := Witness.listModel (Γ := plain) (N := 1) fun _ => []
    pure ((← M.valid g.log 0 f) ∧ signing.names f.msg = some (digest toy h) ∧
      M.New g.log (Misled one (chain 2 gen) signing false tests g.log) false 0 f ∧ Once log h)
theorem each_one {Q β : Type} {R : Q → Type} (f : Fin 1 → Prog Q R β) :
    Common.each 1 f = (f 0).bind fun a => .ret fun _ => a := by
  show (f 0).bind (fun a => .ret (Fin.cons (α := fun _ => β) a Fin.elim0)) = _
  congr 1; funext a; congr 1; funext i; rw [Subsingleton.elim (α := Fin 1) i 0]; rfl

/-- With the chain launched, the test passes, the member signs, and the client accepts under the premise. -/
theorem signs : (Witness.listModel fun _ => []).adv .closed ∅ good (embed one (chain 2 gen) 0 signing (joint true)) = 1 := by
  have a1 : Allowed (chain 2 gen) [] (.launch gen) := ⟨rfl, fun _ ⟨_, h⟩ => by cases h⟩
  have a2 : Held (chain 2 gen) [(.launch gen, none)] (digest toy gen) := ⟨gen, rfl, .inl (.genesis ⟨none, by simp⟩)⟩
  have a3 : Once [(.launch gen, none)] gen := ⟨_, List.suffix_rfl, .genesis ⟨none, by simp⟩⟩
  have a4 : Covered (chain 2 gen) [(.launch gen, none)] (digest toy gen) :=
    ⟨fun _ _ _ ⟨_, _, h⟩ => by simp at h, fun _ _ _ _ ⟨_, _, h⟩ => by simp at h⟩
  unfold Model.adv
  rw [pr_eq]
  simp [Env.closed, Env.fixed, Model.game, Model.play, embed, fronted, joint, nodes, test, chainInside, sideAnswer,
    answer, a1, a2, a3, Call.shows, Call.act, lift, Prog.via, Model.answer, each_one, serve_bind, Log.Corrupt, Log.Started,
    Witness.listModel, Model.static, Witness.statementFor, Witness.statementOf, onOracles, good, Model.valid, Log.add]
  have fin : ∀ (a : ENNReal) (P : Prop), a = 1 → P → a.toReal * (ind P).toReal = 1 := fun a P e h => by
    simp [e, ind_true h]
  refine fin _ _ (PMF.pure_apply_self ()) ?_
  refine ⟨⟨.inl rfl, fun h r => ?_⟩, fun h _ ⟨r, _, c, _, i, _, run, _, _, d, early, _, m, no⟩ => ?_⟩
  · have : h = hold := by
      induction r with
      | first => rfl
      | next _ ag => obtain ⟨_, _, _, _, _, _, _, _, e⟩ := ag; simp at e
    subst this
    simp [Model.Fit, Model.Honest, Log.Party, Log.Corrupt, Witness.committeeOf]
  · simp only [List.mem_singleton, Prod.mk.injEq] at m
    obtain ⟨-, rfl, rfl⟩ := m
    exact no a4

/-- With no launch the node holds no header, the test fails, and the client gets no valid signature. -/
theorem refuses : (Witness.listModel fun _ => []).adv .closed ∅ (fun r g => (Witness.listModel fun _ => []).valid g.log 0 r.1.1)
    (embed one (chain 2 gen) 0 signing (joint false)) = 0 := by
  have a2 : ¬ Held (chain 2 gen) [] (digest toy gen) := by
    rintro ⟨h, -, s | ⟨T, -, _, _, m⟩⟩
    · cases s with
      | genesis d => obtain ⟨_, m⟩ := d; cases m
      | turn _ d _ => obtain ⟨_, m⟩ := d; cases m
    · cases m
  unfold Model.adv
  rw [pr_eq]
  simp [Env.closed, Env.fixed, Model.game, Model.play, embed, fronted, joint, nodes, test, chainInside, sideAnswer,
    a2, lift, Prog.via, each_one, serve_bind, Model.valid, ind]

abbrev ungated : Signing one := ⟨fun _ => some (digest toy gen), fun _ => False⟩
/-- **A control.** With no gate the member signs a header that no node holds. The client errs with chance 1, while the
forger of the threshold scheme fails and the lists' term is 0. -/
theorem noGate : let M := Witness.listModel (Γ := plain) (N := 1) fun _ => []
    M.adv .closed ∅ (clientWrong one M (chain 2 gen) ungated false 0) (embed one (chain 2 gen) 0 ungated (joint false)) = 1 ∧
    M.adv .closed ∅ (M.unapproved 0) (groupForger one (chain 2 gen) 0 ungated (joint false)) = 0 ∧
    listsTerm (chain 2 gen) 0 (around one M ungated .closed ∅ (joint false)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have off : Off (chain 2 gen) [] gen := .inl fun ⟨early, he, t⟩ => by
      rw [List.suffix_nil] at he
      subst he
      cases t with
      | genesis d => obtain ⟨_, m⟩ := d; cases m
      | few _ d _ => obtain ⟨_, _, m⟩ := d; cases m
      | settled _ d _ _ => obtain ⟨_, m⟩ := d; cases m
      | parent _ d => obtain ⟨_, m⟩ := d; cases m
    unfold Model.adv
    rw [pr_eq]
    simp [Env.closed, Env.fixed, Model.game, Model.play, embed, fronted, joint, nodes, chainInside, off, Prog.via,
      Model.answer, each_one, serve_bind, Log.Corrupt, Log.Started, Witness.listModel, Model.static, Witness.statementFor,
      Witness.statementOf, onOracles, clientWrong, Model.valid, Log.add]
    have fin : ∀ (a : ENNReal) (P : Prop), a = 1 → P → a.toReal * (ind P).toReal = 1 := fun a P e h => by
      simp [e, ind_true h]
    refine fin _ _ (PMF.pure_apply_self ()) ?_
    refine ⟨⟨.inl rfl, fun h r => ?_⟩, rfl, fun h _ ⟨r, _, c, _, i, _, run, _, _, d, early, _, m, no⟩ => by cases m⟩
    have : h = hold := by
      induction r with
      | first => rfl
      | next _ ag => obtain ⟨_, _, _, _, _, _, _, _, e⟩ := ag; simp at e
    subst this
    simp [Model.Fit, Model.Honest, Log.Party, Log.Corrupt, Witness.committeeOf]
  · unfold Model.adv
    rw [pr_eq]
    simp [Env.closed, Env.fixed, Model.game, Model.play, groupForger, embed, fronted, joint, nodes, chainInside, Prog.via,
      Model.answer, each_one, serve_bind, Log.Corrupt, Log.Started, Witness.listModel, Model.static, Witness.statementFor,
      Witness.statementOf, onOracles, Model.unapproved, Model.forged, Model.valid, Log.add]
    refine .inr ((congrArg ENNReal.toReal (ind_false fun ⟨_, new⟩ => new hold .first ⟨⟨hold, {0}, [], ()⟩, ⟨rfl, rfl⟩,
      (0 : Fin 1), ?_, (0 : Fin 1), rfl, 0, _, _, List.mem_singleton.2 rfl⟩)).trans ENNReal.toReal_zero)
    simp [Witness.committeeOf]
  · have e : ∀ C : Closed ((Bytes × Bytes) × (Bytes × Bytes)), toy.coll C =
        chance (C.bind fun x => .ret (x.1 ≠ x.2 ∧ toy.hash x.1.1 x.1.2 = toy.hash x.2.1 x.2.2)) := fun _ => rfl
    simp only [listsTerm, Finset.range_zero, Finset.sum_empty, zero_add]
    refine (e _).trans ?_
    rw [chance_eq]
    simp [Env.closed, Env.fixed, sideFinder, sidePlay, sideRun, around, fronted, joint, nodes, signerInside, lift,
      Prog.via, Model.answer, each_one, serve_bind, Log.Corrupt, Log.Started, Witness.listModel, Model.static,
      Witness.statementFor, Witness.statementOf, onOracles, ind]

end Consensus.Witness.Side
