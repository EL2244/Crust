import Graupel.Proof.Delivery.TieRunShortA
open Graupel.Control
/-! # Graupel: steps W1 and W2 of the honest coordinator under fixed primitives, after the strings are drawn -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F F' : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task}
  {I : Finset Attempt} {msg : Bytes} (D : Dealt)

variable (F T N) in
/-- The rest of the coordinator's first rounds, after the request. -/
def tailK (pk : PK) (t : Task) (I : Finset Attempt) (msg : Bytes) (y : (Digest × Bodies) × ByParty Output) : Player F T N Record :=
  let run {β : Type} (p : Code E β) := asks F T N (p.via (primitives F fun _ => 0))
  match y with
  | ((rid, x), r) => do
  let o ← run (each 56 fun a => each 128 fun j => unmask r j a)
  let μ ← run (digest shake pk msg)
  let c ← run (each 56 fun a => if a ∈ I then
    openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
      | none => pure none
      | some streams => let w := (x a).1 - ∑ j ∈ t.signers, (streams j).getD 0
        Option.map (w, ·) <$> pickOffset pk.A μ w
    else pure none)
  let r ← Control.round F T N 1 (.inr (.openers o)) t.signers.toList
  let sum (a : Attempt) : ValueShare := ∑ j, (sharesIn (r j) a).getD 0
  pure ⟨rid, c, fun a => (c a).map fun _ => Fin.ofNat P4 (((sum a).val + 2 ^ 7) / 2 ^ 8)⟩
theorem firstRounds_split (pk t I msg) :
    firstRounds F T N pk t I msg = requested F T N pk t I msg t.signers.toList >>= tailK F T N pk t I msg := rfl

variable (F' g T N) in
/-- Party j has opened the attempts of I on the view, and r holds its reply. -/
structure OpenedH (t : Task) (I : Finset Attempt) (msg : Bytes) (rid view : Digest) (x : Bodies) (j : Party)
    (kept : ByAttempt (Kept E)) (r : Option Output) (w : Conf F T N) : Prop where
  (secrets : (w.state j).secrets = (D.state E T N j).secrets) (alive : State.Alive (w.state j) rid)
  (run : (w.state j).run 1 = .opened t rid view (digestOf g D.table.pk msg) x kept) (has : ∀ a, (kept a).isSome ↔ a ∈ I)
  (fit : ∀ a, ∀ v ∈ kept a, (x a).2 j = some (g (.wCommit rid a j v.opener)).1)
  (reply : let keys := (D.state E T N j).secrets.keys
    r = some (.openers view (fun a => ((kept a).map (·.opener)).map (xor · (maskOf F' g keys j t.signers view a)))
      (gates F' keys j t.signers view id)))
/-- The coordinator recovers the openers of all signers. -/
theorem sure_unmaskH {F₀ : Primitives E} {rid view x keys} {w : Conf F T N} {r : ByParty Output} {k : Party → ByAttempt (Kept E)}
    (no : ∀ j ∉ t.signers, r j = none) (h : ∀ j ∈ t.signers, OpenedH F' T N g D t I msg rid view x j (k j) (r j) w) (j a) :
    Sure (answers F₀ g keys) (unmask r j a) (· = if j ∈ t.signers then (k j a).map (·.opener) else none) := by
  unfold unmask
  split_ifs with m
  · have key : (fun i => (openersIn (r i)).2.2 j) = gates F' (D.state E T N j).secrets.keys j t.signers view fun _ => j := by
      funext i
      by_cases n : i ∈ t.signers
      · rw [(h i n).reply]
        dsimp only [openersIn, gates, Dealt.state, id]
        rw [min_comm i j, max_comm i j]
        simp [m, n, eq_comm]
      · simp [no i n, openersIn, gates, n]
    rw [key, (h j m).reply]
    dsimp only [openersIn]
    cases k j a
    exacts [rfl, congrArg some (xor_xor ..)]
  · rw [no j m]; rfl

variable (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
  (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include few many good any has
theorem serves_requested {u : Party → Seed} {r : ByParty Output} {w : Conf F T N} (h : AfterB1 F' T N g (C := C) D t u r w) :
    Serves F F' T N g (prepRest F T N t r >>= fun b => (b, ·) <$>
        Control.round F T N 1 (.inl (.sign (request T N D.table.pk t b.1 I msg))) t.signers.toList) w fun y =>
      let blocks := blocksOf g E D.table t (tidOf F' D t) (listOf F' T N g D t u) (openersOf F' T N D t u)
      (¬ ∀ b ∈ blocks, E.passes b) ∨ Shape D.table C 768 (Asked T N D.table.pk t y.1.1.1 I msg t.signers) y.2.log ∧
        y.1.1.1 = batchId F' g D.table t (tidOf F' D t) (listOf F' T N g D t u) (openersOf F' T N D t u) ∧
        (∀ j ∉ t.signers, y.1.2 j = none) ∧ ∃ view, Live.Batch F' T N g D t y.1.1.1 y.1.1.2 blocks u ∧ ∀ j ∈ t.signers,
          OpenedH F' T N g D t I msg y.1.1.1 view y.1.1.2 j
            (fun a => if a ∈ I then (Live.made F' T N g D t y.1.1.1 blocks u j a).map (·.1) else none) (y.1.2 j) y.2 := by
  refine Serves.bind (serves_prepRest D few many good h) ?_
  rintro ⟨⟨rid, x⟩, w⟩ (failed | ⟨sh, erid, view, batch, h⟩)
  · exact sure_all _ fun _ => .inl failed
  dsimp only at sh erid h batch ⊢
  refine Serves.map (Sure.mono (round_allH (cmd' := Asked T N D.table.pk t rid I msg t.signers) sh (by omega) (fun j m => (good j m).2)
    (fun _ _ _ u => by cases u.1) (fun _ _ _ => .inl) (fun _ m _ e => .inr ⟨m, (Sum.inl.inj e).symm⟩)
    fun j m => ⟨.sign t.signers rid I msg, by rw [(h j m).secrets]; exact if_pos rfl, step_sign (μ := digestOf g D.table.pk msg)
      (h j m).idle (h j m).batch ⟨any, fun a u => ((h j m).has a).2 (has a u)⟩ (by rw [(h j m).secrets]; rfl) rfl⟩) ?_)
  rintro ⟨r, v, ⟨⟩⟩ ⟨sh, yes, no, -⟩
  refine .inr ⟨sh, erid, no, F'.hash (.request view I (digestOf g D.table.pk msg)), batch, fun j m => ?_⟩
  obtain ⟨_, e, q, ev⟩ := yes j m
  obtain ⟨rfl, q'⟩ := Prod.mk.inj q
  dsimp only at q' e ev ⊢
  refine ⟨by rw [q']; exact (h j m).secrets, by rw [q']; exact ⟨_, _, _, _, update_self ..⟩, by rw [q']; rfl,
    fun a => ?_, fun a y u => ?_, by rw [(h j m).secrets] at e; exact e⟩
  · by_cases u : a ∈ I
    · rw [if_pos u]; exact iff_of_true (((h j m).has a).2 (has a u)) u
    · simp [u]
  · exact (h j m).fit a y (by split_ifs at u; exacts [u, nomatch u])
end Graupel.Luck.Tie
