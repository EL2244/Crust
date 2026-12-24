import Refine.GlazeLasting.Statement.Pool
import Refine.GlazeLasting.Proof.Use.Channel
import Refine.GlazeLasting.Proof.Use.Coin
import Refine.MoulinUnaided.Proof.PrepBase
/-! # Facts on requests and on the fields of their rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs

namespace Ask
variable {a : Ask}
abbrev ps (a : Ask) : Parties := ⟨false, a.indices, 0⟩
@[simp] theorem indices_length : a.indices.length = a.set.length := by simp [indices]
theorem places_signers : a.ps.places .signers = List.range a.set.length := by simp [Parties.places]
theorem old {j} (h : j < a.set.length) : ¬ a.ps.IsNew j := by simp [Parties.IsNew, h]
theorem fields_signers (r) : ∀ f ∈ a.fields r, f.src = .signers := by
  unfold fields
  rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> cases a.tossed <;> simp [nonces, plain, commitments, Plan.fields, Plan.field, Field.values]
theorem fields_ne (r) : a.fields r ≠ [] := by
  unfold fields
  rcases r with _ | _ | _ | _ | _ | _ | _ | r <;> cases a.tossed <;> simp [nonces, Plan.fields]
theorem senders_fields (r) : senders (a.fields r) = .signers := by
  have h := fields_signers (a := a) r
  have n := fields_ne (a := a) r
  generalize a.fields r = l at h n
  obtain _ | ⟨f, l⟩ := l
  · exact absurd rfl n
  · rw [senders, if_pos fun g hg => (h g (by simp [hg])).trans (h f (by simp)).symm, h f (by simp)]
namespace Fits
variable (h : a.Fits)
include h
theorem layout : a.L.Fits := h.2.2.2.2.1
theorem size : 2 ≤ a.set.length ∧ a.set.length ≤ 32 := ⟨h.1, h.2.1⟩
theorem fine : a.ps.Fine := ⟨by simpa using h.2.1.trans (by norm_num), by simp, fun _ => rfl⟩
theorem plan : a.plan.Fits := by
  obtain ⟨p1, p2, -, p4⟩ := h.layout.opened_length
  exact ⟨p1, p2, p4, h.layout.2.2.2.1, by cases e : a.tossed <;> simp [Ask.plan, e]⟩
theorem entry : 64 ≤ a.entry ∧ a.entry ≤ 2 ^ 18 := by have := h.layout.blocks_le; unfold Ask.entry; omega
theorem used : a.L.used ≤ a.plan.n := h.layout.opened_length.2.2.1
end Fits
/-- What a request on a group holds. -/
theorem of_ok {g store form set blocks groups tree} (h : of g store form set blocks groups tree = .ok a) :
    a.set = set ∧ a.L.per = g.row.core.per_block.val ∧ a.L.blocks = blocks ∧ a.L.groups = groups ∧ (a.tossed ↔ g.row.form.kind.val = 4) ∧
      a.key = bytes g.digest.val ∧ a.sn = bytes g.«name».val ∧ a.store = store ∧ a.form = form ∧ set.length = g.row.core.signers.val := by
  unfold of need at h
  dsimp only at h
  split at h
  · rename_i c
    cases e : Layout.of g.row.core.per_block.val blocks groups g.row.core.chain.val g.row.comb.val tree <;> rw [e] at h <;> cases h
    obtain ⟨-, e⟩ := Layout.of_fits e
    simp [e, c.2.1]
  · cases h
end Ask

/-! ## Replies -/
section
variable {a : Ask} {ch : Chan} {fs : List Field} {Y y} (hp : ch.parties = a.ps) (hj : ch.place < a.set.length) (h : Heard ch fs Y y)
include hp hj h
theorem heard_came {more} {i : ℕ} (hf : more <+: fs.drop i) : Came Y y a.set.length i more := by
  obtain ⟨h1, h2, rfl⟩ := h
  refine ⟨h1, by rw [h2.1, hp]; simp, fun k f e => ?_⟩
  have e' : y.fields[i + k]? = some f := by
    rw [← List.getElem?_drop]; exact (List.prefix_iff_getElem?.1 hf k (List.getElem?_eq_some_iff.1 e).1).trans (by
      rw [(List.getElem?_eq_some_iff.1 e).2])
  exact ⟨e', h2.1 ▸ (h2.2 _ f e').1 fun _ => .inl (hp ▸ Ask.old hj)⟩
theorem heard_fits {i f} (hf : fs[i]? = some f) : Fits (f.common a.ps) (y.common.getD i []) := by
  obtain ⟨-, h2, rfl⟩ := h
  exact hp ▸ (h2.2 _ f hf).1 fun _ => .inl (hp ▸ Ask.old hj)
/-- A field that lists entries of n bytes. -/
theorem heard_length {i r entry} (hf : fs[i]? = some (plain r entry .signers .signers)) (hr : (plain r entry .signers .signers).Lists) :
    (y.common.getD i []).length = a.set.length * len entry := by
  have := (heard_fits hp hj h hf).1
  rw [this]
  cases r <;> simp only [Field.Lists, plain] at hr <;>
    simp [Field.common, plain, Ask.places_signers, MoulinUnaided.Wire.len_flatMap, Field.entryOf, Function.comp_def]
end
theorem sized_plain {ch : Chan} {r entry x} (hr : (plain r entry .signers .signers).Lists ∨ r = .summed) (h : x.length = len entry) :
    Sized ch (plain r entry .signers .signers) x := fun _ c => by
  rw [h]
  simp only [plain] at c
  cases r <;> simp [Field.Lists, plain] at hr <;> simp [plain, Field.sent, Field.entryOf, c]
theorem sized_sends {a : Ask} {ch : Chan} {σ : Sess} {m d x} (hp : ch.parties = a.ps) (h : Sends σ m d x) (hs : σ.plan = a.plan ∧ σ.pairs.set = a.set ∧ σ.pairs.place = ch.place) :
    List.Forall₂ (Sized ch) (a.plan.fields a.set.length m) x ∧ x.length ≤ 2 := by
  have e := h.2 a.ps (by simp [Sess.size, hs.2.1])
  rw [hs.1, Sess.size, hs.2.1, hs.2.2, ← hp] at e
  have n : x.length = (a.plan.fields a.set.length m).length := by simpa using congrArg List.length e
  refine ⟨List.forall₂_of_length_eq_of_get n.symm fun i h1 h2 _ _ => ?_, by rw [n]; cases m <;> simp [Plan.fields]⟩
  have := List.getElem_of_eq e (i := i) (by simpa using h2)
  simp only [List.getElem_map] at this
  simp only [List.get_eq_getElem, this]
  have no : ∀ f ∈ a.plan.fields a.set.length m, ∀ t, f.route ≠ .echo t := by cases m <;> simp [Plan.fields, Plan.field]
  have := no _ (List.getElem_mem h1)
  split
  · rename_i t e; exact absurd e (this t)
  · rfl
end Refine.GlazeLasting.Pool
