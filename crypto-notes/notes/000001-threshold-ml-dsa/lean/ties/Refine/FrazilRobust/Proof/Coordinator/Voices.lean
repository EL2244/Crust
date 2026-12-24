import Refine.FrazilRobust.Proof.Coordinator.Sheaves
import Refine.SeedEngine.Proof.Large.Lists
import Refine.SeedEngine.Proof.Large.Six
import Refine.SeedEngine.Proof.K.Bytes
/-! # The fields of a signer -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable {α β : Type} {s : Signer} {v : Voice}

theorem rel_at [Inhabited β] {ρ : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ ρ a b) (i : ℕ) (hi : i < a.length) : ρ a[i] b[i]! := by
  rw [getElem!_pos b i (h.length_eq ▸ hi)]
  exact (List.forall₂_iff_get.1 h).2 i hi _
theorem rel_of [Inhabited β] {ρ : α → β → Prop} {a : List α} {b : List β} (l : a.length = b.length) (h : ∀ i (hi : i < a.length), ρ a[i] b[i]!) :
    List.Forall₂ ρ a b := List.forall₂_iff_get.2 ⟨l, fun i h1 h2 => by have := h i h1; rwa [getElem!_pos b i h2] at this⟩
theorem rel_set {ρ : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ ρ a b) (i : ℕ) {x y} (e : ρ x y) :
    List.Forall₂ ρ (a.set i x) (b.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h k ih => cases i; exacts [.cons e k, .cons h (ih _)]
theorem get_mem [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by rw [getElem!_pos l i h]; exact List.getElem_mem _

/-- All fields at once. -/
structure Says (s : Signer) (v : Voice) : Prop where
  red : ∀ x ∈ s.sent.val, RedSix x.p.val
  sent : s.sent.val.map both = v.sent
  terms : s.terms.val.map (fun x => (elsK x.1.val, bytes x.2.val)) = v.terms
  chain : s.chain.map (bytes ·.val) = v.chain
  accept : bytes s.accept.val = v.accept
  bundles : nats s.bundles.val = v.bundles
theorem _root_.Refine.FrazilRobust.IsVoice.says (h : IsVoice s v) : Says s v := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, rfl, rfl, rfl, rfl, rfl⟩
theorem Says.voice (h : Says s v) : IsVoice s v := ⟨h.red, by obtain ⟨⟩ := h; cases v; simp_all⟩
theorem Says.at (h : Says s v) (k : ℕ) (hk : k < s.sent.val.length) : IsBoth s.sent.val[k] v.sent[k]! :=
  ⟨map_at! h.sent k hk, h.red _ (List.getElem_mem _)⟩
/-- New elements of one kind. -/
theorem Says.put (h : Says s v) (k : Usize) {o y} (e : IsBoth o y) : Says { s with sent := s.sent.set k o } { v with sent := v.sent.set k.val y } :=
  { h with
    red := fun x m => (List.mem_or_eq_of_mem_set (by simpa using m)).elim (h.red x) fun c => c ▸ e.2
    sent := by simp [← h.sent, ← e.1] }
@[simp] theorem both_k (a b : Both) : (a ++ b).k = a.k ++ b.k := rfl
@[simp] theorem both_p (a b : Both) : (a ++ b).p = a.p ++ b.p := rfl
theorem _root_.Refine.FrazilRobust.IsBoth.lengths {o y} (h : IsBoth o y) : o.k.val.length = y.k.length ∧ o.p.val.length = y.p.length := by
  rw [← h.1]; simp [both, elsK, elsSix]
theorem _root_.Refine.FrazilRobust.IsBoth.k_at {o y} (h : IsBoth o y) (i : ℕ) (hi : i < o.k.val.length) : elK o.k.val[i] = y.k.getD i 0 := by
  rw [← h.1]; simp [both, elsK, hi]
theorem _root_.Refine.FrazilRobust.IsBoth.p_at {o y} (h : IsBoth o y) (i : ℕ) (hi : i < o.p.val.length) : IsSix o.p.val[i] (y.p.getD i 0) :=
  ⟨h.2 _ (List.getElem_mem _), by rw [← h.1]; simp [both, elsSix, hi]⟩
theorem extend_k (v : alloc.vec.Vec seed_engine.k.K) (s : Slice seed_engine.k.K) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_spec' seed_engine.k.K.Insts.CoreCloneClone (fun _ => rfl) v s h
theorem kinds_val : (UScalar.cast .Usize story.COIN).val = 0 ∧ (UScalar.cast .Usize story.KEYS).val = 1 ∧ (UScalar.cast .Usize story.KEEPERS).val = 2 ∧
    (UScalar.cast .Usize story.MASK).val = 4 ∧ story.BODY.val = 3 ∧ story.CHAIN.val = 2 ∧ story.TAG.val = 16 := by
  simp [story.COIN, story.KEYS, story.KEEPERS, story.MASK, story.BODY, story.CHAIN, story.TAG]
theorem Counts.k {f} (h : Counts v f) {k} (hk : k < 5) : v.sent[k]!.k.length = if OverP k then 0 else f k := by
  have := congrArg Prod.fst (h.2 k hk); split_ifs at this ⊢ <;> exact this
theorem Counts.p {f} (h : Counts v f) {k} (hk : k < 5) : v.sent[k]!.p.length = if OverP k then f k else 0 := by
  have := congrArg Prod.snd (h.2 k hk); split_ifs at this ⊢ <;> exact this
theorem bodyBytes_le {p : Profile} (h : Served p) (r : Robust p) : 32 * p.t.val ≤ bodyBytes p ∧ bodyBytes p ≤ 4096 ∧ bundles p ≤ 1280 ∧ 0 < bundles p ∧
    termsBytes p = 32 * p.t.val := by
  have := robust_sizes r; have := h.bundles_le
  have e : termsBytes p = 32 * p.t.val := if_pos r.kind.1
  unfold bodyBytes; omega

end Refine.FrazilRobust.Proof.Bureau
