import Refine.GlazeLevers.Statement.Pool
import Refine.GlazeLevers.Proof.Pool.Products
import Refine.GlazeLevers.Proof.Pool.Chains
import Refine.GlazeLasting.Proof.Pool
/-! # Facts on requests and on the fields of their rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs

theorem planned : Planned := fun L h =>
  ⟨Products.some_sample h, h.2.2.2.2.2.2.2.1, Products.last_le, h.2.2.2.1, L.samples_le, Products.few, Products.front, Products.named h, Products.chain⟩
/-- The lengths beside the channel. -/
theorem _root_.Refine.GlazeLevers.Plan.small {p : Plan} (h : p.Fits) {s} (hs : s ≤ 32) (rank) : p.sentSamples ≤ 2 ^ 30 ∧ p.summed s ≤ 2 ^ 30 ∧ p.quotients s rank ≤ 2 ^ 30 ∧
    p.sentBits s ≤ 2 ^ 30 ∧ p.carries s rank ≤ 2 ^ 30 := by
  obtain ⟨-, a, b, -, -, c, -⟩ := h
  have := Lay.cap_le p.cls
  have n : p.samples ≤ 256 := by unfold Plan.n at a; omega
  have sb : p.sb ≤ 132 := Nat.sub_le ..
  have q : qb s ≤ 5 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hs
  have y : yb s ≤ 33 := by have := Nat.log2_le_self s; unfold yb; omega
  have cb' : cb s ≤ 64 := by
    have : Nat.clog 2 (15 * s + 1) ≤ 9 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
    unfold cb GlazeLasting.productBits; split_ifs <;> omega
  have r (k) : (ranked k s rank).length ≤ k := (List.length_filter_le ..).trans (by simp)
  have m {a b c d : ℕ} (x : a ≤ c) (y : b ≤ d) : 32 * a * b ≤ 32 * c * d := Nat.mul_le_mul (Nat.mul_le_mul_left _ x) y
  have := m n sb; have := m (b.trans n) sb; have := m ((Nat.sub_le p.samples p.last).trans n) (Nat.add_le_add sb q); have := m ((r p.last).trans (b.trans n)) q
  have := m (show p.products.length ≤ 640 by omega) cb'; have := m ((r p.products.length).trans (show _ ≤ 640 by omega)) y
  unfold Plan.sentSamples Plan.summed Plan.quotients Plan.sentBits Plan.carries; omega

namespace Ask
variable {a : Ask}
abbrev ps (a : Ask) : Parties := ⟨false, a.indices, 0⟩
@[simp] theorem indices_length : a.indices.length = a.set.length := by simp [indices]
theorem places_signers : a.ps.places .signers = List.range a.set.length := by simp [Parties.places]
theorem old {j} (h : j < a.set.length) : ¬ a.ps.IsNew j := by simp [Parties.IsNew, h]
theorem multiply_le : 4 ≤ a.multiply ∧ a.multiply ≤ 5 := by unfold multiply; split <;> omega
theorem stage_cases (r) : (r = 0 ∧ a.stage r = .nonces) ∨ (r = 1 ∧ a.stage r = .upload) ∨ (r = 2 ∧ a.stage r = .toss) ∨ (r = 3 ∧ ¬ a.hashed ∧ a.stage r = .project) ∨
    (r + 1 = a.multiply ∧ a.stage r = .early) ∨ (a.multiply ≤ r ∧ a.stage r = .chain) := by
  unfold stage multiply
  by_cases c : a.hashed <;> rcases r with _ | _ | _ | _ | _ | r <;> simp [c]
theorem stage_chain {r} : a.stage r = .chain ↔ a.multiply ≤ r := by
  have := multiply_le (a := a)
  rcases stage_cases (a := a) r with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, n, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> simp [e] <;> omega
theorem stage_upload {r} : a.stage r = .upload ↔ r = 1 := by
  have := multiply_le (a := a)
  rcases stage_cases (a := a) r with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, n, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> simp [e] <;> omega
theorem stage_early {r} (h : r + 1 = a.multiply) : a.stage r = .early := by
  have := multiply_le (a := a)
  rcases stage_cases (a := a) r with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h', n, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> first | exact e | omega | (unfold multiply at h; rw [if_neg n] at h; omega)
theorem fields_zero : a.fields 0 = nonces .signers := by simp [fields, stage]
theorem fields_one : a.fields 1 = commitments 1 .signers .signers :: plain .listed [.bytes a.entry] .signers .signers :: a.plan.fields .listed := by simp [fields, stage]
theorem fields_two : a.fields 2 = plain (.echo (tossName 1)) [.bytes 96] .signers .signers :: if a.hashed then a.plan.fields .project else [] := by simp [fields, stage]
theorem fields_three (n : ¬ a.hashed) : a.fields 3 = a.plan.fields .project := by simp [fields, stage, n]
theorem fields_early {r} (h : r + 1 = a.multiply) : a.fields r = a.plan.fields .early := by rw [fields, stage_early h]
theorem fields_chain {r} (h : a.multiply ≤ r) : a.fields r = [] := by rw [fields, stage_chain.2 h]
theorem fields_signers (r) : ∀ f ∈ a.fields r, f.src = .signers := by
  unfold fields
  cases a.stage r <;> by_cases c : a.hashed <;> simp [c, nonces, plain, commitments, Plan.fields, GlazeLasting.Plan.field]
theorem senders_fields (r) : senders (a.fields r) = .signers := by
  have h := fields_signers (a := a) r
  generalize a.fields r = l at h
  obtain _ | ⟨f, l⟩ := l
  · rfl
  · rw [senders, if_pos fun g hg => (h g (by simp [hg])).trans (h f (by simp)).symm, h f (by simp)]
namespace Fits
variable (h : a.Fits)
include h
theorem layout : a.L.Fits := h.2.2.2.2.1
theorem size : 2 ≤ a.set.length ∧ a.set.length ≤ 32 := ⟨h.1, h.2.1⟩
theorem fine : a.ps.Fine := ⟨by simpa using h.2.1.trans (by norm_num), by simp, fun _ => rfl⟩
theorem plan : a.plan.Fits := planned _ h.layout
theorem blocks : 1 ≤ a.L.blocks ∧ a.L.blocks ≤ 2 ^ 14 := by have := Lay.sizes h.layout; have := h.layout.2.1; omega
theorem taken : a.row.Taken := h.2.2.2.2.2.2
theorem entry : 64 ≤ a.entry ∧ a.entry ≤ 2 ^ 20 := by have := h.blocks; unfold Ask.entry; omega
end Fits
/-- What a request on a group holds. -/
theorem of_ok {g row store form set blocks groups v} (h : of g row store form set blocks groups v = .ok a) :
    a.set = set ∧ a.L.per = g.row.core.per_block.val ∧ a.L.blocks = blocks ∧ a.L.groups = groups ∧ a.row = row ∧
      a.key = bytes g.digest.val ∧ a.sn = bytes g.«name».val ∧ a.store = store ∧ a.form = form ∧ set.length = g.row.core.signers.val := by
  unfold of need Layout.of at h
  dsimp only at h
  split at h
  · rename_i c
    split at h
    · rename_i e
      simp only [MoulinUnaided.Wire.ok_bind] at h
      split at h <;> cases h
      split at e <;> cases e
      simp [c.2.1]
    · cases h
  · cases h
end Ask

theorem hashed_spec [Ext] [Class.Laws] {q : pool.Request} {a} (h : RequestIs q a) : q.plan.class.hashed ⦃ b => b = true ↔ a.hashed ⦄ := by
  have e : q.plan.class = a.L.cls := congrArg Plan.cls h.plan
  exact spec_mono (Class.Laws.hashed q.plan.class) fun b hb => by rw [hb, e]; rfl

theorem stage_eq [Ext] (a b : pool.Stage) : pool.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (stageOf a = stageOf b)) := by
  cases a <;> cases b <;> simp [stageOf, pool.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, pool.Stage.read_discriminant]

theorem mod_fine {n} (h : n ≤ 2 ^ 23) : (Form.mod Moulin.P n).Fine := by
  have := usize_big
  simp only [Form.Fine, Form.mod, MoulinUnaided.Wire.bitsOf_P]
  exact ⟨by omega, by omega, fun _ => by norm_num⟩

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
    simp [Field.common, plain, Ask.places_signers, MoulinUnaided.Wire.len_flatMap, Field.entryOf]
end
theorem sized_sends {a : Ask} {ch : Chan} {σ : Sess} {m d x} (hp : ch.parties = a.ps) (h : Sends σ m d x) (hs : σ.plan = a.plan ∧ σ.pairs.set = a.set ∧ σ.pairs.place = ch.place) :
    List.Forall₂ (Sized ch) (a.plan.fields m) x ∧ x.length = 1 := by
  have e := h.2 a.ps (by simp [Sess.size, hs.2.1])
  rw [hs.1, hs.2.2, ← hp] at e
  have n : x.length = (a.plan.fields m).length := by simpa using congrArg List.length e
  refine ⟨List.forall₂_of_length_eq_of_get n.symm fun i h1 h2 _ _ => ?_, by rw [n]; cases m <;> simp [Plan.fields]⟩
  have := List.getElem_of_eq e (i := i) (by simpa using h2)
  simp only [List.getElem_map] at this
  simp only [List.get_eq_getElem, this]
  have no : ∀ f ∈ a.plan.fields m, ∀ t, f.route ≠ .echo t := by cases m <;> simp [Plan.fields, GlazeLasting.Plan.field]
  have := no _ (List.getElem_mem h1)
  split
  · rename_i t e; exact absurd e (this t)
  · rfl
end Refine.GlazeLevers.Pool
