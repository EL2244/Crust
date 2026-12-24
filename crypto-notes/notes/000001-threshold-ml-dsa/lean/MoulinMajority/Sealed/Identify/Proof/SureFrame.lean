import MoulinMajority.Sealed.Identify.Proof.SureFrameA
/-! # What the code of the coordinator leaves alone -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
theorem spares_unwrapped {l v s S last x} {T : Finset (Party G)} (hs : s ⊆ T) : Spares w T c true (unwrapped (D := D) l v s S last c x) := (keeps_unwrapped hs).spares
theorem spares_opened {s last x} {T : Finset (Party G)} (hs : s ⊆ T) : Spares w T c true (h.opened (D := D) dec t s last c x) := (keeps_opened hs).spares
theorem spares_disclose : Spares w t.parties c false (h.disclose (D := D) t c) := keeps_disclose.spares
theorem spares_early {key p x} : Spares w t.parties c false (early (D := D) dec t key c p h x) := (keeps_early p h x fun e => by cases e).spares
/-- With two or more rounds in the record, no salt is due. -/
theorem early_trace {key p x} (two : 2 ≤ h.log.rounds.length) (b : Base w z) :
    Gives w.o (early (D := D) dec t key c p h x) m z fun _ _ z' => z'.2 = z.2 :=
  (keeps_early (q := true) p h x (fun _ => two) m z b).mono fun _ _ _ u => u.2.2.2.1 rfl
theorem disclose_trace (b : Base w z) : Gives w.o (h.disclose (D := D) t c) m z fun _ _ z' => z'.2 = z.2 :=
  (keeps_disclose (q := true) m z b).mono fun _ _ _ u => u.2.2.2.1 rfl
theorem spares_late {i phase} {p : PostCommit G β} {x opens due} : Spares w t.parties c true (late (D := D) dec t i c phase p h x opens due) :=
  (keeps_late p h x opens due).spares
theorem spares_phases {pub i n p signed} : Spares w t.parties c true (phases (D := D) dec t pub i c h n p signed) := (keeps_phases n p signed).spares
theorem spares_rest {pub i key n κ x} : Spares w t.parties c true (rest (D := D) t h dec pub i key c n κ x) := keeps_rest.spares
theorem keeps_batch {pub S i key K n} : Keeps w ∅ 0 false false (batch (D := D) dec pub S i key K n) := by
  intro m z b
  rw [batch]
  refine Gives.bind (Gives.hear fun a z₀ f => Gives.bind (Gives.modify (Gives.bind ?_)))
  have b₀ : Base w (noted (m, ({ task := some (.batch S.toFinset key K) } : Seen G V)) z₀) := base_steady.2 _ _ (base_steady.free f b)
  have le : Le m { m with procs := m.procs ++ S.map fun j => (j, a.proc j) } := ⟨List.subset_append_left .., Subset.refl _, List.Subset.refl _⟩
  have s₀ : Spared ∅ 0 m z (noted (m, ({ task := some (.batch S.toFinset key K) } : Seen G V)) z₀) := fun _ _ _ hp hj _ ha => free_proc (z' := z₀) b f hp hj ha
  refine (start_rule (t := .batch S.toFinset key K) (c := a.proc) rfl b₀ fun j hj => List.mem_append_right _ (List.mem_map.2
    ⟨j, by simpa [Task.parties] using hj, rfl⟩)).mono fun y m₁ z₁ ⟨b₁, l₁, _, _, s₁, new⟩ => ?_
  have s₂ : Spared ∅ 0 m z z₁ := fun j p q hp hj n ha => s₁ j p q (le.1 hp) hj (fun u => nomatch u.1) (s₀ j p q hp hj n ha)
  dsimp only
  split
  · exact Gives.pure ⟨b₁, le.trans l₁, s₂, nofun, nofun⟩
  rename_i none
  have fin (p : Coordinator D (Option (Finding G) × Bool)) (tail : Keeps w (Task.batch S.toFinset key K).parties a.proc false false p) :
      Gives w.o p m₁ z₁ fun _ m' z' => Base w z' ∧ Le m m' ∧ Spared ∅ 0 m z z' ∧ (false = true → z'.2 = z.2) ∧ (false = true → m'.shown = m.shown) := by
    refine (tail m₁ z₁ b₁).mono fun _ m₂ z₂ ⟨b₂, l₂, s₃, _⟩ => ⟨b₂, (le.trans l₁).trans l₂, fun j p q hp hj n ha =>
      s₃ j p q (l₁.1 (le.1 hp)) hj (fun ⟨u, e⟩ => ?_) (s₂ j p q hp hj n ha), nofun, nofun⟩
    rcases new j (mem_sdiff.2 ⟨u, hj⟩) with v | ⟨_, -, v, -⟩
    · exact (sorted_none none u).1 v.1
    · have := s₀ j p q hp hj n ha; rw [e, v] at this; cases this
  refine fin _ (.bind (.point _) fun _ => .bind (.point _) fun _ => .bind (.point _) fun _ => .bind (keeps_early _ _ _ fun e => by cases e) fun y => ?_)
  split
  exacts [keeps_rest, .pure _]
/-- A batch moves no process that was held and alive before it. -/
theorem spares_batch {pub S i key K n} : Spares w ∅ 0 false (batch (D := D) dec pub S i key K n) := keeps_batch.spares
theorem keeps_lifetime {pub key K} (n) : ∀ p, Keeps w ∅ 0 false false (lifetime (D := D) dec pub key K n p) := by
  induction n with
  | zero => exact fun _ => .pure _
  | succ n ih =>
    intro p
    rw [lifetime]
    refine .bind (.hear fun e => by cases e) fun a => ?_
    split
    · exact .bind keeps_batch fun _ => .bind (ih _) fun _ => .pure _
    · exact .pure _
theorem spares_lifetime {pub key K n p} : Spares w ∅ 0 false (lifetime (D := D) dec pub key K n p) := (keeps_lifetime n p).spares
theorem Clashed.mono {m' : Held G} (u : Clashed w m) (le : Le m m') : Clashed w m' := let ⟨x, a, b⟩ := u; ⟨x, le.2.2 a, b⟩
theorem Crooked.mono {m' : Held G} (u : Crooked w m z) (le : Le m m') (s : Spared ∅ c m z z') : Crooked w m' z' :=
  let ⟨S, key, K, rid, th, b, k, ok, v, n⟩ := u
  ⟨S, key, K, rid, th, b, k, ok, fun j hj => let ⟨p, a, hp, ha, r⟩ := v j hj
    ⟨p, a, le.1 hp, s j p a hp (mem_sdiff.1 hj).2 (fun e => nomatch e.1) ha, r⟩, n⟩
end MoulinMajority.Sealed.Identify.Sure
