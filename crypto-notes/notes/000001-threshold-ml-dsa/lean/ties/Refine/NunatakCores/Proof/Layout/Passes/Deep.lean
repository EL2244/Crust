import Refine.NunatakCores.Proof.Layout.Passes.Link
/-! # A bound on the rounds of a program -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open seed_engine.program hiding Ring Unit
variable {c : Program} {k m : ℕ}

/-- All wires, public vectors, places and factors stand by round k. -/
structure Deep (k : ℕ) (c : Program) : Prop where
  nodes : ∀ y ∈ c.plan.nodes.val, y.ready.val ≤ k
  publics : ∀ u ∈ c.plan.publics.val, u.ready.val ≤ k
  steps : ∀ s ∈ c.plan.steps.val, s.round.val ≤ k
  factors : c.plan.factors_ready.val ≤ k
/-- The call names no round after k. -/
def Timed (k : ℕ) (c : Program) : Call → Prop
  | .given _ _ r _ | .ofSet _ _ r | .givenPublic _ r | .factors _ r | .input _ _ _ r | .loose _ _ _ _ r | .sum _ _ r | .cut _ _ _ r
  | .note _ _ r => r.val ≤ k
  | .keep f _ r | .open f _ r => max (readyOf c f) r.val < k
  | .sourceUp _ | .sourceDown _ | .sourceSmall _ | .keepUnder .. => False
  | _ => True
theorem Deep.mono (h : Deep k c) (e : k ≤ m) : Deep m c :=
  ⟨fun y a => (h.nodes y a).trans e, fun y a => (h.publics y a).trans e, fun y a => (h.steps y a).trans e, h.factors.trans e⟩
theorem Deep.new (t p) : Deep 0 (Build.new t p) := ⟨by simp [Build.new], by simp [Build.new], by simp [Build.new], by simp [Build.new]⟩

theorem in_vec {α : Type} {l : List α} {x} (h : x ∈ (Build.vec l).val) : x ∈ l := by
  unfold Build.vec at h; split at h <;> simp_all
theorem in_snoc {α : Type} {v : alloc.vec.Vec α} {x y} (h : x ∈ (snoc v y).val) : x ∈ v.val ∨ x = y := by simpa using in_vec h
theorem word_under {n : ℕ} (h : n ≤ k) : (word n).val ≤ k := (Nat.mod_le ..).trans h
theorem Deep.of {c' : Program} (h : Deep k c) (e1 : c'.plan.nodes = c.plan.nodes) (e2 : c'.plan.publics = c.plan.publics)
    (e3 : c'.plan.steps = c.plan.steps) (e4 : c'.plan.factors_ready = c.plan.factors_ready) : Deep k c' :=
  ⟨e1 ▸ h.nodes, e2 ▸ h.publics, e3 ▸ h.steps, e4 ▸ h.factors⟩
variable (h : Deep k c)
include h
theorem Deep.node (w : ℕ) : (node c.plan w).ready.val ≤ k := by
  by_cases hw : w < c.plan.nodes.val.length
  · exact h.nodes _ (by simp [Batch.node, hw])
  · rw [Batch.node, getElem!_neg c.plan.nodes.val w hw]; exact Nat.zero_le _
theorem Deep.shown (u : ℕ) : (shown c.plan u).ready.val ≤ k := by
  by_cases hw : u < c.plan.publics.val.length
  · exact h.publics _ (by simp [Batch.shown, hw])
  · rw [Batch.shown, getElem!_neg c.plan.publics.val u hw]; exact Nat.zero_le _
theorem Deep.most {α : Type} (l : List α) (f : α → ℕ) : Build.most (l.map fun x => (Batch.node c.plan (f x)).ready.val) ≤ k :=
  most_le fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact h.node _
theorem Deep.readyOf (f : Form) : Build.readyOf c f ≤ k := h.most _ id
theorem Deep.need (p : Prop) : Deep k (Build.need c p) := h.of rfl rfl rfl rfl
theorem Deep.addLine {r n f w u s i} : Deep k (Build.addLine r n f w u s i c) := h.of rfl rfl rfl rfl
theorem Deep.addNode {y : Node} (t : y.ready.val ≤ k) : Deep k (Build.addNode y c).2 :=
  ⟨fun x hx => (in_snoc hx).elim (h.nodes x) (· ▸ t), h.publics, h.steps, h.factors⟩
theorem Deep.newNode {r n t U op} (e : t.val ≤ k) : Deep k (Build.newNode r n t U op c).2 := h.addNode e
theorem Deep.addShown {r n t g} (e : t.val ≤ k) : Deep k (Build.addShown r n t g c).2 :=
  ⟨h.nodes, fun x hx => (in_snoc hx).elim (h.publics x) (· ▸ e), h.steps, h.factors⟩
theorem Deep.addStep {s : Step} (e : s.round.val ≤ k) : Deep k (Build.addStep s c).2 :=
  ⟨h.nodes, h.publics, fun x hx => (in_snoc hx).elim (h.steps x) (· ▸ e), h.factors⟩
theorem Deep.drawn {u f r n b} : Deep k (Build.drawn u f r n b c).2 :=
  ⟨fun x hx => (in_snoc hx).elim (h.nodes x) (· ▸ Nat.zero_le _), h.publics, h.steps, h.factors⟩
theorem Deep.apart {u r n s o} : Deep k (Build.apart u r n s o c).2 :=
  ⟨fun x hx => (in_snoc hx).elim (h.nodes x) (· ▸ Nat.zero_le _), h.publics, h.steps, h.factors⟩
theorem Deep.masked {s : Step} {f U} (e : s.round.val ≤ k) : Deep k (Build.masked s f U c).2 :=
  Deep.addStep (s := { s with mask := _, «public» := _, out := _ }) (Deep.newNode (Deep.addShown h.drawn e) e) e
theorem Deep.told {s : Step} (e : s.round.val ≤ k) : Deep k (Build.told s c).2 :=
  Deep.addStep (s := { s with «public» := _ }) (Deep.addShown h e) e
theorem Deep.opened {f U r i} (e : max (Build.readyOf c f) r.val < k) : Deep k (Build.opened f U r i c).2 :=
  Deep.addLine (Deep.told (h.need _) (word_under e))
theorem Deep.listed {j r n t} (e : t.val ≤ k) : Deep k (Build.listed' j r n t c).2 := h.masked (s := bare t (.Input j) r n (one j)) e
theorem Deep.input {j r n t} (e : t.val ≤ k) : Deep k (Build.input j r n t c).2 := Deep.listed (h.need _) e
theorem Deep.given {r n t U} (e : t.val ≤ k) : Deep k (Build.given r n t U c).2 := Deep.newNode (h.need _) e
omit h in
theorem Deep.mapM {α β : Type} (f : α → Makes β) (hf : ∀ x d, Deep k d → Deep k (f x d).2) (l : List α) :
    ∀ c, Deep k c → Deep k (l.mapM f c).2 := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih => intro c h; rw [mapM_cons_run]; exact ih _ (hf x c h)

theorem Deep.next {x : Call} (m : May c x) (t : Timed k c x) : Deep k (x.next c) := by
  clear m
  cases x
  case sourceUp | sourceDown | sourceSmall | keepUnder => exact t.elim
  case turnTo | tie | numbers | checkRing | guard | «seal» => exact h.of rfl rfl rfl rfl
  case low a => exact Deep.newNode (h.need _) (h.node _)
  case output w =>
    refine ⟨fun y hy => ?_, h.publics, h.steps, h.factors⟩
    rcases List.mem_or_eq_of_mem_set (in_vec hy) with a | rfl
    exacts [h.nodes y a, h.node _]
  case source => exact (h.need _).drawn
  case paired n =>
    simp only [Call.next, paired]
    split
    exacts [h.apart, h.apart.apart]
  case given | ofSet => exact Deep.newNode (h.need _) t
  case givenPublic => exact h.addShown t
  case xor a b => exact Deep.newNode (h.need _) (word_under (max_le (h.node _) (h.node _)))
  case not a => exact Deep.newNode (h.need _) (h.node _)
  case and a p | flip a p => exact Deep.newNode (h.need _) (word_under (max_le (h.node _) (h.shown _)))
  case concat l => exact Deep.newNode (h.need _) (word_under (h.most l (·.1.val)))
  case sumOf l b => exact Deep.newNode (h.need _) (word_under (h.most l (·.val)))
  case input => exact h.input t
  case keep f U r => exact Deep.addLine (Deep.masked (h.need _) (word_under t))
  case «open» => exact h.opened t
  case loose => exact Deep.addStep (Deep.drawn (h.need _)) t
  case sum => exact h.told t
  case cut => exact Deep.addStep (Deep.addShown (Deep.addShown (h.need _) t) t) t
  case claim => exact Deep.addLine (h.need _)
  case factors => exact ⟨h.nodes, h.publics, h.steps, word_under (max_le h.factors t)⟩
  case sourceInAll n => exact Deep.mapM _ (fun _ _ a => a.apart) _ c h
  case zeros => exact h.newNode (Nat.zero_le _)
  case note => exact Deep.told (h.need _) t

theorem Deep.coin {after : ℕ} (e : after ≤ k) : Deep (k + 1) (Build.coin after c).2 :=
  have a : Deep k (Build.source .All .K 1#usize c).2 := (h.need _).drawn
  (a.mono (Nat.le_succ _)).opened (Nat.lt_succ_of_le (max_le (a.readyOf _) (word_under e)))
theorem Deep.dealer {after j s} (e : after + 4 ≤ k) : Deep k (Build.dealer after j s c).2 := by
  have r := word_under e
  rw [dealer_eq]
  exact Deep.addLine (Deep.addLine (Deep.given (Deep.given (Deep.given (Deep.given (Deep.listed (h.need _) r) r) r) r) r))
omit h in
theorem then_snd {α β γ : Type} (x : Makes α) (y : Makes β) (f : α → β → γ) (c : Program) :
    ((do let a ← x; let b ← y; pure (f a b) : Makes γ) c).2 = (y (x c).2).2 := rfl
theorem Deep.nu {j} (k1 : 1 ≤ k) : Deep k (nuOf j c).2 := by
  unfold nuOf
  rw [then_snd _ _ fun v b => (j, v, b)]
  exact Deep.input (h.need _).drawn (by simpa using k1)
theorem Deep.sums {after x} (e : after + 2 ≤ k) : Deep k (sumsOf after x c).2 := by
  unfold sumsOf
  rw [then_snd _ _ fun (note : Place × Public) k => (x.1, (⟨0#usize, x.2.1, x.2.2, note.1, k⟩ : Sums))]
  exact Deep.input (h.told (word_under e)) (word_under e)
/-- The link adds four rounds at most. -/
theorem Deep.link (k1 : 1 ≤ k) : Deep (k + 4) (Build.link c).2 := by
  have a : afterOf c.plan ≤ k := max_le (max_le k1 h.factors) (h.most _ fun w : Wire => w.val)
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after at *
  have h0 := Deep.mapM nuOf (fun _ _ d => d.nu k1) (ownersOf c.plan) c h
  generalize (ownersOf c.plan).mapM nuOf c = x at *
  have h1 := (h0.coin a).mono (m := k + 2) (by omega)
  generalize Build.coin after x.2 = b at *
  have h2 := Deep.mapM (sumsOf after) (fun _ _ d => d.sums (by omega)) x.1 _ h1
  generalize x.1.mapM (sumsOf after) b.2 = s at *
  have h3 := (h2.coin (after := after + 2) (by omega)).mono (m := k + 4) (by omega)
  generalize Build.coin (after + 2) s.2 = e at *
  have h4 := Deep.mapM (fun x : ℕ × Sums => Build.dealer after x.1 x.2) (fun _ _ d => d.dealer (by omega)) s.1 _ h3
  generalize s.1.mapM (fun x : ℕ × Sums => Build.dealer after x.1 x.2) e.2 = d at *
  exact h4.of rfl rfl rfl rfl
theorem Deep.weighedOf (k1 : 1 ≤ k) : Build.weighedOf c ≤ k := by
  refine max_le (max_le k1 (most_le fun x hx => ?_)) (most_le fun x hx => ?_)
  · obtain ⟨s, a, rfl⟩ := List.mem_map.1 hx
    exact h.steps s (List.mem_of_mem_filter a)
  · obtain ⟨L, -, rfl⟩ := List.mem_map.1 hx
    exact h.readyOf _

end Refine.NunatakCores.Proof.Pass
