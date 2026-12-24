import Block.Late.Proof.Late
/-! # The note of release is exact, and only round 1 and round 4 touch it -/
noncomputable section
namespace Block.Late
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit row)
set_option linter.unusedSectionVars false
variable [kit : Kit] {i n : ℕ} {m : Machine}
section
variable {o : (Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool} (ho : ∀ x, o (.inl (.inl x)) = false)
include ho
theorem calls_ora (x) : (ora x).Calls o 0 := ⟨by rw [ho]; rfl, fun _ => trivial⟩
theorem calls_digest (pk msg) : (digest (ora <| .hash ·) pk msg).Calls o 0 := Prog.Calls.digest (k := 0) (fun _ => calls_ora ho _) pk msg
theorem calls_pick (A mu w) : (pick (ora <| .hash ·) A mu w).Calls o 0 :=
  Prog.Calls.bind (a := 16 * 0) (b := 0) (.each fun _ => .map (calls_ora ho _)) fun _ =>
    Prog.Calls.bind (a := 16 * 0) (b := 0) (.each fun _ => .map (calls_ora ho _)) fun _ => trivial
theorem calls_openV (x : Attempt) (first ρ d A mu W) : (x.openV first (ora <| .hash ·) ρ d A mu W).Calls o 0 :=
  Prog.Calls.bind (a := 0) (b := 0) (calls_pick ho ..) fun _ => trivial
theorem calls_assemble (pk msg p W pub y Z) : (assemble (ora <| .hash ·) pk msg p W pub y Z).Calls o 0 :=
  Prog.Calls.bind (a := 4 * 0) (b := 0) (Prog.Calls.accepts (k := 0) (fun _ => calls_ora ho _) _ _ _ _) fun _ => trivial
end
theorem third_bind {α β : Type} {p : Party α} {k : α → Party β} (hp : p.Calls fourth 0) (hk : ∀ a, (k a).Calls fourth 0) :
    (p >>= k).Calls fourth 0 := Prog.Calls.bind (a := 0) (b := 0) hp hk
theorem third_act (x) (h : fourth (.inr x) = false := by rfl) : (act x).Calls fourth 0 := ⟨by rw [h]; rfl, fun _ => trivial⟩
theorem third_ora (x) : (ora x).Calls fourth 0 := calls_ora (fun _ => rfl) x
theorem third_fetch (sid t new) : (m.fetch sid t new).Calls fourth 0 := ⟨le_rfl, fun _ => trivial⟩
theorem third_given {x : Party Prop} {k} (hx : x.Calls fourth 0) (hk : k.Calls fourth 0) : (m.given x k).Calls fourth 0 :=
  third_bind hx fun _ => .ite hk trivial
theorem third_keying (sid t L) : (m.keying i n sid t L).Calls fourth 0 := by
  unfold Machine.keying
  dsimp only
  split
  iterate 3 exact third_bind (third_act _) fun _ => trivial
  · exact third_given (third_act _) trivial
  · exact third_given (third_act _) (third_bind (third_ora _) fun _ => third_bind (third_ora _) fun _ =>
      third_bind (third_act _) fun _ => trivial)
  · exact third_bind (third_ora _) fun _ => third_bind (third_ora _) fun _ => third_bind (third_act _) fun _ => trivial
  · split
    exacts [third_given (third_act _) (third_bind (third_ora _) fun _ => .ite trivial trivial),
      third_given (third_act _) trivial]
  · trivial
theorem third_join (sid t hd listed L) : (m.join n sid t hd listed L).Calls fourth 0 := by
  unfold Machine.join
  split
  · refine third_given (third_act _) (third_bind (third_fetch ..) fun _ => ?_)
    split
    exacts [third_bind (third_ora _) fun _ => trivial, trivial]
  · exact third_given (third_act _) (third_bind (third_ora _) fun _ => .ite trivial trivial)
  · trivial
theorem third_batch (sid t old hd L) : (m.batch i n sid t old hd L).Calls fourth 0 := by
  unfold Machine.batch
  split
  · exact third_bind (third_ora _) fun _ => third_bind (third_act _) fun _ => trivial
  · exact third_bind (third_act _) fun _ => trivial
  · exact third_given (third_act _) trivial
  · exact third_given (third_act _) trivial
  · trivial
theorem third_online (sid a msg c L) (h : ∀ σ v W p, L = [.sum σ, .v v, .W W] → c = some p → m.loaded sid = none) : (m.online i n sid a msg c L).Calls fourth 0 := by
  unfold Machine.online
  cases e : m.loaded sid with
  | none => trivial
  | some b =>
    refine third_bind (third_ora _) fun A => ?_
    dsimp only
    split
    · exact third_bind (third_act _) fun _ => third_bind (third_act _) fun _ => trivial
    · refine third_bind (calls_digest (fun _ => rfl) ..) fun _ => third_bind (calls_openV (fun _ => rfl) ..) fun _ => ?_
      split
      exacts [third_bind (third_act _) fun _ => trivial, trivial]
    · exact third_bind (third_act _) fun _ => trivial
    · exact nomatch e.symm.trans (h _ _ _ _ rfl rfl)
    · trivial
theorem third_gather (key msg pub W Z) : (m.gather n key msg pub W Z).Calls fourth 0 := by
  refine third_bind (third_ora _) fun _ => third_bind (calls_digest (fun _ => rfl) ..) fun _ =>
    third_bind (calls_pick (fun _ => rfl) ..) fun _ => ?_
  split
  exacts [third_bind (calls_assemble (fun _ => rfl) ..) fun _ => trivial, trivial]
theorem third {x} (h : releases n x m = none) : (m.step i n x).Calls fourth 0 := by
  cases x with
  | inl c =>
    show (m.start i n c).Calls fourth 0
    unfold Machine.start
    split
    · exact third_bind (third_fetch ..) fun _ => by split; exacts [third_keying .., trivial]
    · trivial
    · exact .ite (third_bind (third_fetch ..) fun _ => by split; exacts [third_keying .., trivial]) trivial
    · exact .ite ⟨le_rfl, fun _ => trivial⟩ trivial
    · cases m.stored _ with
      | none => trivial
      | some x => exact third_bind (third_fetch ..) fun _ => by split; exacts [third_batch .., trivial]
    · exact .ite (third_online _ _ _ _ _ nofun) trivial
    · trivial
    · trivial
  | inr x =>
    unfold Machine.step
    dsimp only
    split
    iterate 3 first | exact third_keying .. | exact third_join .. | exact third_batch ..
    · rename_i run
      refine third_online _ _ _ _ _ fun σ v W p e c => ?_
      cases e; subst c
      simpa only [releases, run, Option.map_eq_none_iff] using h
    exacts [third_gather .., trivial]
omit kit in
theorem exact : Exact := fun i n x m => by
  refine ⟨fun l y => ⟨release_mem, fun h => by simp [notes, h]⟩, fun y h => ?_, third⟩
  unfold releases at h
  split at h
  swap; · cases h
  split at h
  swap; · cases h
  rename_i σ _ sid a msg p v W run
  obtain ⟨b, ld, e⟩ := Option.map_eq_some_iff.1 h
  refine ⟨sid, a, msg, p, σ, v, W, b, rfl, run, ld, e.symm, ?_, ?_⟩
  swap
  · simp only [Machine.step, run, Machine.online, ld, Option.elim]; rfl

/-- No release among the notes. -/
abbrev Plain (p : Machine.Result) : Prop := Leaves (fun r => ∀ y, .release y ∉ r.1.2) p
theorem plain_given {x : Party Prop} {k} (hk : Plain k) : Plain (m.given x k) :=
  Core.leaves_seq _ fun r => by split_ifs; exacts [hk, nofun]
attribute [local irreducible] pick digest assemble Attempt.openV in
/-- A step that takes no request notes no release under the early notes. -/
theorem plain {x} (h : ∀ r, x ≠ .inl (.sign r)) : Plain (m.step i n x) := by
  have q (m : Machine) : Plain m.quiet := nofun
  have e (o) (l : List (Note τ)) (m : Machine) (h : ∀ y : Bytes, Note.release (τ := τ) y ∉ l) : Plain (pure ((o, l), m)) := h
  have ky (m : Machine) (sid t L) : Plain (m.keying i n sid t L) := by
    unfold Machine.keying; dsimp only
    split <;> repeat' first | exact q _ | exact e _ _ _ (by simp) | refine plain_given ?_ | refine Core.leaves_seq _ fun _ => ?_ | split
  have bt (m : Machine) (sid t old hd L) : Plain (m.batch i n sid t old hd L) := by
    unfold Machine.batch; dsimp only
    split <;> repeat' first | exact q _ | refine plain_given ?_ | refine Core.leaves_seq _ fun _ => ?_
  rcases x with c | x
  · show Plain (m.start i n c)
    unfold Machine.start
    split
    any_goals exact (h _ rfl).elim
    all_goals (try unfold Option.elim) <;>
      repeat' first | exact q _ | exact ky .. | exact bt .. | exact e _ _ _ (by simp) | refine Core.leaves_seq _ fun _ => ?_ | split
  · unfold Machine.step; dsimp only
    split
    · exact ky ..
    · unfold Machine.join
      split <;> repeat' first | exact q _ | exact e _ _ _ (by simp) | refine plain_given ?_ | refine Core.leaves_seq _ fun _ => ?_ | split
    · exact bt ..
    · unfold Machine.online
      cases m.loaded _
      · exact q _
      refine Core.leaves_seq _ fun _ => ?_
      dsimp only
      split <;> repeat' first | contradiction | exact q _ | refine Core.leaves_seq _ fun _ => ?_ | split
    · unfold Machine.gather
      repeat' first | exact q _ | exact e _ _ _ (by simp) | refine Core.leaves_seq _ fun _ => ?_ | split
    · exact q _
end Block.Late
