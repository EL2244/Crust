import Refine.FrazilRobust.Proof.Coordinator.Next
import Refine.FrazilRobust.Proof.Coordinator.Course
/-! # A list that has ended or passed -/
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

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X
theorem voice_accept {s v} (h : IsVoice s v) : bytes s.accept.val = v.accept := by rw [h.2]
theorem voice_bundles {s v} (h : IsVoice s v) : nats s.bundles.val = v.bundles := by rw [h.2]
theorem mem_getElem! {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem modify_set {α : Type} (l : List α) (f : α → α) {i : ℕ} (h : i < l.length) : l.modify i f = l.set i (f l[i]) :=
  List.ext_getElem (by simp) fun k _ _ => by rw [List.getElem_modify, List.getElem_set]; split <;> simp_all
theorem chi_length {p d i v χ} (h : chi p d i v = some χ) : χ.length = bundles p := by
  simp only [chi, manyF, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  simp
theorem rel_mem {α γ : Type} {Q Q' : α → γ → Prop} {l : List α} {k : List γ} (h : List.Forall₂ Q l k) (f : ∀ a, ∀ b ∈ k, Q a b → Q' a b) :
    List.Forall₂ Q' l k := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (f _ _ (by simp) h) (ih fun a b m => f a b (by simp [m]))
theorem zeros_bytes : bytes (Array.repeat 64#usize 0#u8).val = zeros 64 := by simp [zeros, bytes, byte]
theorem those_flag {l : List ℕ} {f : ℕ → Prop} {j : ℕ} {b : Bool} (h : b = true ↔ f j) : those (l ++ [j]) f = those l f ||| if b then 2 ^ j else 0 := by
  rw [those_concat]
  by_cases c : f j
  · rw [if_pos c, if_pos (h.2 c)]
  · rw [if_neg c, if_neg (mt h.1 c)]
theorem empty_val (α : Type) : (Std.Array.empty α).to_slice.val = [] := rfl
theorem small_cast {x : Usize} (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem wide_cast (x : U32) : (UScalar.cast .Usize x).val = x.val := by simp
theorem _root_.Refine.FrazilRobust.Ended.opened_le (h : Ended g c) : c.opened ≤ 16 := by
  have := h.1.sizes; have := h.2
  omega
/-- A member of a subset of the signers has a rank. -/
theorem signer_of {U j : ℕ} (hU : U &&& c.tale.signers = U) (h : j ∈ rising U) : j ∈ c.all :=
  mem_rising.2 ⟨(mem_rising.1 h).1, sub_iff.1 hU j (mem_rising.1 h).2⟩
theorem _root_.Refine.FrazilRobust.Ended.rank_lt (h : Ended g c) {j} (m : j ∈ c.all) : rankIn c.tale.signers j < c.voices.length := by
  have := h.1.sizes; have := rankIn_lt m
  have : card c.tale.signers = c.all.length := rfl
  omega
theorem draw_length (O : Office) (x : Bytes) : (O.draw x).2.length = 32 := by simp [Office.draw, short, Mldsa.read]
theorem empty_sums (n : ℕ) : (List.replicate n (alloc.vec.Vec.new seed_engine.fq.F)).map (elsF ·.val) = .replicate n [] := by simp [elsF]
theorem no_sums_spec (n : Usize) : alloc.vec.from_elem (core.clone.CloneallocvecVec seed_engine.fq.F.Insts.CoreCloneClone) (.new _) n ⦃ v =>
    v.val = .replicate n.val (.new _) ⦄ := empties_spec _ (fun _ => rfl) n
variable [X : frazil_robust.Ext]
theorem d_spec (G : Ground g t) (hr : IsCourse r c) : story.Story.d r.story ⦃ d => bytes d.val = c.tale.d ⦄ :=
  hr.reads.tale ▸ ((tales_holds G.words).2.2 r.story).1
/-- A list joins the state beside the job. -/
theorem St.toside {r : Run} (h : St g t B R a none C O (tags c ++ E)) (hr : IsCourse r c) (w : Waits g c ∧ c.tale.steps = [] ∧ c.cut = 0) (v) :
    St g t B R a (some (c, gotIn v.val)) { C with beside := some (r, v) } { O with beside := some (c, gotIn v.val) } E :=
  ⟨h.sound, h.is.move { h.fields with } rfl ⟨h.is.work.1, .some ⟨hr, rfl⟩⟩, h.roster, h.inv.toside w _⟩
theorem St.unside {y} (h : St g t B R a (some y) C O E) : St g t B R a none { C with beside := none } { O with beside := none } (tags y.1 ++ E) :=
  ⟨h.sound, h.is.move { h.fields with } rfl ⟨h.is.work.1, .none⟩, h.roster, h.inv.unside⟩
/-- The list beside, as the code holds it. -/
theorem St.beside (h : St g t B R a β C O E) : Option.Rel (fun a b => IsCourse a.1 b.1 ∧ gotIn a.2.val = b.2) C.beside β := h.inv.beside.1 ▸ h.is.work.2
theorem St.n (h : St g t B R a β C O E) : C.terms.n.val = g.profile.n.val := by rw [h.terms]; exact h.ground.sizes.2.2.2.2.1

end Refine.FrazilRobust.Proof.Bureau
