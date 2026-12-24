import Block.Joined.Proof.Given.Members
import Block.Joined.Proof.Path.Live
import Block.Joined.Proof.Path.Past
import Block.Joined.Proof.Path.Relayed
import Block.Joined.Proof.Placing.Ok
/-! # The premises of the join can be met, and an honest key generation passes through both halves

The chance below is shown to be positive and no more. `Witness/Path` goes on to a block and a signature under the rules of `admit`. -/
noncomputable section
namespace Block.Joined.Witness
open Common Common.Threshold Moulin Finset Classical Function
open MoulinBlock.Engine MoulinBlock.Engine.Witness
open Block.Joined.Layout (kindOf placing opened coinOf)

/-- Two committees of three parties at `T = 2`, which share the parties 1 and 2. -/
def two : Members := ⟨6, ![0, 0, 0, 1, 1, 1], ![0, 1, 2, 1, 2, 3], fun _ => 2⟩
/-- **The committees are fit** with `T - 1` corrupt parties in each committee. -/
def Fits : Prop := ∀ [Params], two.Ok {1}
/-- **Each program can be played.** No opened formula reads a square that opened at once, the number of rounds is fixed, and on some
true values the program gives outputs. These are the premises of the engine's theorems on honest runs. -/
def Programs : Prop := ∀ [Params] (Z : Members) C R (t : Job Z C R),
  Plain t (layout t) ((kindOf t).last - 3) ∧ MoulinBlock.Engine.Witness.Lives t (layout t)
/-- **Each task has a consistent account**, so the claim on the programs speaks of each kind of session. In one such account the
coordinator adds nothing, which is the premise of `AddsUp`. -/
def Accounts : Prop := ∀ [Params] (Z : Members) C R (t : Job Z C R), Z.Ok C → t.Ok →
  ∃ coins a u out, a.t = t ∧ Consistent layout coins a u out ∧ a.σ none = 0
/-- **An honest key generation on the engine hands each party its part.** A coordinator that relays all messages makes the
session pass, and each party of the committee may then fetch what the engine gave it. -/
def Hands : Prop := ∀ [Params] (Q : Caps) (Z : Members) C R n ρ (v : Entry), Z.Ok C → 0 < R → Z.n ≤ n → let t : Job Z C R := ⟨.make ρ⟩
  t.Ok → Disjoint (Z.com ρ).parties C →
  0 < chance 0 (rules n) (after Q Z C R).upper (fun _ _ => relays t (layout t) 21 v) fun _ w => let b := w.1.1.1.shared.1.1
    (b.drawn v.sid).isSome ∧ ∀ i ∈ (Z.com ρ).parties, (b.may (· ∈ C) i v.sid (.keygen (Z.com ρ)) false).isSome

theorem fits : Fits := by
  intro _
  refine ⟨by decide, fun ρ => ?_⟩
  rcases ρ with _ | _ | ρ
  · exact .inl (by unfold Fit; simp only [Members.com, two]; refine ⟨le_rfl, by decide, by decide, ?_⟩; convert (by decide : #(({0, 1, 2} : Finset ℕ).filter (· ∈ ({1} : Finset ℕ))) < 2) using 3; decide)
  · exact .inl (by unfold Fit; simp only [Members.com, two]; refine ⟨le_rfl, by decide, by decide, ?_⟩; convert (by decide : #(({1, 2, 3} : Finset ℕ).filter (· ∈ ({1} : Finset ℕ))) < 2) using 3; decide)
  · refine .inr ⟨image_eq_empty.2 (filter_eq_empty_iff.2 fun j _ => ?_), le_rfl, by show 2 ≤ 128; omega⟩
    fin_cases j <;> simp [two]
theorem programs : Programs := fun _ _ _ _ => ⟨Path.plain (Placing.placingOk _) _, Path.lives (Placing.placingOk _) _⟩
theorem fitting : Layout.LayoutsFit := Names.layoutsFit Placing.placingOk
attribute [local irreducible] layout handed
theorem accounts : Accounts := fun Z C R t ok ht => by
  obtain ⟨a, u, out, e, h1, h2, h3, h4, h5, -, h6⟩ := past_zero reaches 0 (setup_ok ok) ht (rules_ok fitting 0 t ht)
    (programs Z C R t).1 (programs Z C R t).2
  subst e
  generalize hp : a.points u = p
  refine ⟨a.t.to.toList.map (·, p, a.last.g), a, u, out, rfl, ⟨h1, h2, h3, h4, h5, fun ρ hρ => ?_⟩, h6⟩
  rw [hp]
  exact ⟨p, List.mem_map.2 ⟨ρ, Option.mem_toList.2 hρ, rfl⟩, rfl, fun _ _ => rfl⟩
section
variable [Params] {Q : Caps} (C : Finset ℕ) (c : Committee τ) (sid : ℕ)
def Ready (b : Prep) : Prop := (b.drawn sid).isSome ∧ ∀ i ∈ c.parties, (b.may (· ∈ C) i sid (.keygen c) false).isSome
variable {C c sid}
theorem ready (fit : Fit (· ∈ C) c) (hd : Disjoint c.parties C) : Takes Q false C .empty sid (.keygen c) ∧
    ∀ f : ℕ → Fetched, Ready C c sid { enrol Q false C .empty sid (.keygen c) with drawn := update Prep.empty.drawn sid f } := by
  have tk : enrol Q false C .empty sid (.keygen c) =
      { Prep.empty with named := update Prep.empty.named sid (some (.keygen c, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 0) } :=
    congrArg (fun b : Prep => { b with coins := [] }) (if_pos ⟨rfl, fit, ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩, trivial⟩)
  refine ⟨⟨rfl, by rw [tk]; simp⟩, fun f => ⟨by simp, fun i hi => ?_⟩⟩
  simp only [Prep.may, tk, update_self, Option.bind_some]
  rw [if_pos ⟨trivial, disjoint_left.1 hd hi, Set.notMem_empty _, hi⟩]; rfl
end
theorem hands : Hands := by
  intro _ Q Z C R n ρ v ok hR hn t ht hd
  let K := rest Q Z C R
  have fit : Fit (· ∈ C) (Z.com ρ) := (ok.2 ρ).resolve_right fun h =>
    absurd (h.2.1.trans ((ht.1 ρ rfl).trans_eq (card_eq_zero.2 (image_eq_empty.1 h.1)))) (by omega)
  refine relayed (U := (K.after layout).upper) (ρ := rules n) (n := 14) v (setup_ok ok) ht hn (disjoint_left.2 fun j hj c =>
      disjoint_left.1 hd (mem_image_of_mem _ (by simpa [t, MoulinBlock.Engine.Task.old, MoulinBlock.Engine.Task.new, MoulinBlock.Engine.Task.to, Moulin.Engine.Setup.on] using hj))
        (mem_filter.1 c).2) (ruled K layout) (rules_ok fitting n t ht) (programs Z C R t).1 (programs Z C R t).2 hR
    (E := fun w => Ready C (Z.com ρ) v.sid w.1.1.1.shared.1.1) (fun _ _ => id)
    (((K.law_step layout _ _).trans (K.law_pure _ _)).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) fun e he r hr => ?_
  have et : taskOf v.key (coinOf e.told) e.t = .keygen (Z.com ρ) := congrArg (taskOf v.key _) he
  have rd := ready (Q := Q) (sid := v.sid) fit hd
  rw [← et] at rd
  have h1 := (K.law_step layout (K.handOver v e _) _).symm.trans (rfl : _ = distM 0 ((K.after layout).upper.enter v e _)) ▸ hr
  have h2 (w : K.St) (h : Takes Q false C w.1.1.shared.1.1 v.sid (taskOf v.key (coinOf e.told) e.t)) : K.handOver v e w =
      sample (handed v (honestPart e)) >>= fun f => pure (some (),
        entered Q false C w.1 v.sid (taskOf v.key (coinOf e.told) e.t) (Live e.t (opened e.told)) f, w.2) :=
    (if_pos trivial).trans (congrArg _ (if_pos h))
  rw [h2 _ rd.1] at h1
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
  obtain ⟨f, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hf
  have := rd.2 f
  rw [et] at this ⊢
  exact this
end Block.Joined.Witness
