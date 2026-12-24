import MoulinMajority.Sealed.OnBytes.Keys.Starts.Counts
import MoulinMajority.Sealed.OnBytes.Keys.Fresh.Bytes
import MoulinMajority.Sealed.OnBytes.Ids.Proof.Starts
/-! # With no copy, each identifier goes back to a start, also with key generation -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Starts
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types)
open Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Ids (Tallies Changes view)
open MoulinMajority.Sealed.OnBytes.Keys.Fresh (Held Trace trace_seat)
open MoulinMajority.Sealed.OnBytes.Keys.Making
variable {G : Setup} {α : Type} {W : Wire G} {T : Site} {K : MoulinMajority.Kem}

theorem of_trace {Q : Type} {R : Q → Type} {nt} {p : Prog Q R α} {L : Fresh.Marks G} {P'} {P : α → Prop} (h : Trace nt p L P') (u : ∀ a L, P' a L → P a) : Leaves P p := by
  induction p generalizing L with
  | ret a => exact u _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y => ih y (h y)
def views (d : Desk G) (p : ℕ) : Option (Task G × Option Dig) := (d.procs p).map (view ·.proc)
def AllHeld (d : Desk G) : Prop := ∀ p, ∀ a ∈ d.procs p, Held a.proc.t a.proc.memory
theorem views_set (d : Desk G) (n p a) : views { d with named := n, procs := update d.procs p (some a) } = update (views d) p (some (view a.proc)) := funext fun q => by
  by_cases c : q = p
  · subst c; simp [views]
  · simp [views, update_of_ne c]
theorem AllHeld.set {d : Desk G} (h : AllHeld d) (n p) {a : Seat G} (s : Held a.proc.t a.proc.memory) : AllHeld { d with named := n, procs := update d.procs p (some a) } := fun q b m => by
  by_cases c : q = p
  · subst c; simp only [update_self] at m; cases m; exact s
  · simp only [update_of_ne c] at m; exact h q b m
theorem leaves_desk {d : Desk G} (h : AllHeld d) (i) (x : Command (types G Unit) ⊕ Order G) (copy : ∀ p p', x = .inr (.copy p p') → p = p') :
    Leaves (fun y => AllHeld y.2 ∧ Changes (fun t => ∃ p s q, x = .inr (.start p t s q)) (views d) (views y.2) (y.1.mark.map fun z => (z.1, z.2.1))) (d.step i W x) := by
  have give {Q} (p z) : Leaves (fun y => AllHeld y.2 ∧ Changes Q (views d) (views y.2) (y.1.mark.map fun z => (z.1, z.2.1))) (d.give i W p z) := by
    unfold Desk.give; split
    swap; · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
    rename_i a e
    refine Rule.leaves_bind (of_trace (P := fun y => ∀ b ∈ y, Held a.proc.t b.2.1.proc.memory ∧ b.2.1.proc.t = a.proc.t ∧ (a.proc.depth ≠ 0 → b.2.1.proc.depth ≠ 0 ∧ b.2.1.proc.rid = a.proc.rid))
      (trace_seat (L := []) (h p a e) _ _) fun _ _ v b m => ⟨(v b m).memory, (v b m).t, (v b m).up⟩) fun y u => ?_
    split
    swap; · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
    rename_i w b _
    obtain ⟨s, t, k⟩ := u _ rfl
    dsimp only at s t k
    refine ⟨h.set _ p (t ▸ s :), .inr (.inr ⟨p, a.proc.t, (view a.proc).2, (view b.proc).2, by rw [views, e]; rfl, (views_set ..).trans (by rw [← t]; rfl), fun c => ?_, ?_⟩)⟩
    · have c : a.proc.depth ≠ 0 := fun z => by simp [view, z] at c
      simp [view, c, k c]
    · by_cases z : b.proc.depth = 0 <;> simp [view, z, t]
  unfold Desk.step
  split
  · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
  · split
    swap; · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
    split
    swap; · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
    exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ =>
      ⟨h.set _ _ ⟨fun _ => sane_fresh, nofun⟩, .inr (.inl ⟨_, _, ⟨_, _, _, rfl⟩, views_set .., rfl⟩)⟩
  · cases copy _ _ rfl
    show _ ∧ _
    simp only [update_eq_self, ite_self]
    exact ⟨h, .inl ⟨rfl, rfl⟩⟩
  · exact give ..
  · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (give ..) fun _ u => u
theorem marked_step {P} (w : Log (layered W)) (i run x) (y : Said G) (z) : z ∈ marked P (w.add (.step i run x y [])) ↔
    (∃ t, (y.mark.map fun z => (z.1, z.2.1)) = some (t, z) ∧ P i t) ∨ z ∈ marked P w := by
  obtain ⟨_, _, _ | ⟨t, rid, n⟩, _, _⟩ := y
  · simp [marked, Log.add]
  · by_cases a : P i t <;> simp [marked, Log.add, a]
    exact or_congr_left eq_comm
/-- The count on bytes. -/
def Counts (P : Party G → Task G → Prop) (c : Config (Making.onBytes T K G)) (k : ℕ) : Prop :=
  (∀ i, AllHeld (c.state i).1.2) ∧ Tallies P (fun i => views (c.state i).1.2) (marked P (RealKem.plain (Making.asRead c)).log) k
theorem Counts.card {P} {c : Config (Making.onBytes T K G)} {k} (h : Counts P c k) : #(marked P (RealKem.plain (Making.asRead c)).log) ≤ k := let ⟨_, _, _, n⟩ := h; (Nat.le_add_right ..).trans n
/-- The bytes name the task t, up to its key. -/
def Names (T : Site) (task : Bytes) (t : Task G) : Prop := ∃ t' name, (decodeParts task).bind (T.shape (G := G)) = some (t', name) ∧
  (t = t' ∨ ∃ S key key' k, t = .batch S key k ∧ t' = .batch S key' k)
theorem leaves_order (pk cx l) (b : Bid) : Leaves (fun o => (∀ p t s q, o = .start p t s q → ∃ p task period seed, b = .open p task period seed ∧ Names T task t) ∧
    ∀ p p', o = .copy p p' → p = p' ∨ b = .copy p p') (T.order (G := G) pk cx l b) := by
  have refused (p) : (∀ p' t s q, Order.copy (G := G) p p = .start p' t s q → ∃ p task period seed, b = .open p task period seed ∧ Names T task t) ∧
    ∀ q q', Order.copy (G := G) p p = .copy q q' → q = q' ∨ b = .copy q q' := ⟨nofun, fun _ _ e => by cases e; exact .inl rfl⟩
  cases b with
  | copy => exact ⟨nofun, fun _ _ e => by cases e; exact .inr rfl⟩
  | feed => exact ⟨nofun, nofun⟩
  | «open» p task period seed =>
    simp only [Site.order]
    split
    swap; · exact refused p
    rename_i parts t name e
    split
    swap; · exact refused p
    obtain ⟨q, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e₃, e₄⟩ := Option.map_eq_some_iff.1 e₂
    cases e₄
    split
    · exact ⟨fun _ _ _ _ v => by cases v; exact ⟨_, _, _, _, rfl, _, _, by rw [e₁]; exact e₃, .inl rfl⟩, nofun⟩
    · refine Rule.leaves_bind (Rule.leaves_true _) fun y _ => ?_
      show _ ∧ _
      dsimp only
      by_cases v : parts.getD (parts.length - 2) [] = y
      swap; · rw [if_neg v]; exact refused p
      rw [if_pos v]
      exact ⟨fun _ _ _ _ v => by cases v; exact ⟨_, _, _, _, rfl, _, _, by rw [e₁]; exact e₃, .inr ⟨_, _, _, _, rfl, rfl⟩⟩, nofun⟩
    · exact refused p
theorem Counts.step {P} {c : Config (Making.onBytes T K G)} {k w i run x} (h : Counts P c k) (copy : ∀ p p', x ≠ .inr (.copy p p'))
    (q : ∀ p task period seed t, x = .inr (.open p task period seed) → Names T task t → P i t → 1 ≤ w) :
    Leaves (fun r => Counts P r.2 (k + w)) ((Model.static fun c => c.T - 1 : Model (Making.onBytes T K G)).answer (.step i run x) c) := by
  rw [Model.answer]; split_ifs
  swap; · exact ⟨h.1, let ⟨l, a, b⟩ := h.2; ⟨l, a, b.trans (Nat.le_add_right ..)⟩⟩
  have go (v) : Leaves (fun y => y.1.2 = [] ∧ AllHeld y.2.1.2 ∧ Changes (fun t => ∃ p task period seed, x = .inr (.open p task period seed) ∧ Names T task t)
      (views (c.state i).1.2) (views y.2.1.2) (y.1.1.mark.map fun z => (z.1, z.2.1))) ((Making.onBytes T K G).step i run x v (c.state i)) := by
    refine leaves_via (Rule.leaves_bind (Rule.leaves_true _) fun cx _ => Rule.leaves_bind (P := fun o => (∀ p t s q, o = .inr (.start p t s q) →
      ∃ p task period seed, x = .inr (.open p task period seed) ∧ Names T task t) ∧ ∀ p p', o = .inr (.copy p p') → p = p') ?_ fun o u => ?_) _
    · rcases x with z | b
      · exact ⟨nofun, nofun⟩
      exact Rule.leaves_bind (leaves_via (leaves_order _ _ _ b) _) fun o u => ⟨fun p t s q e => let ⟨_, _, _, _, a, b⟩ := u.1 p t s q (Sum.inr.inj e); ⟨_, _, _, _, congrArg _ a, b⟩,
        fun p p' e => (u.2 p p' (Sum.inr.inj e)).resolve_right fun v => copy p p' (congrArg _ v)⟩
    · refine Rule.leaves_bind (leaves_via (leaves_first _ (leaves_via (leaves_desk (W := T.wire) (h.1 i) i o u.2) _) _) _) fun y v => ⟨rfl, v.1, ?_⟩
      exact v.2.imp_right (.imp_left fun ⟨p, t, ⟨_, _, _, e⟩, a⟩ => ⟨p, t, u.1 _ _ _ _ e, a⟩)
  refine Rule.leaves_bind (Rule.leaves_true _) fun v _ => Rule.leaves_bind (leaves_first _ (go v) _) fun ⟨⟨⟨y, l⟩, s⟩, sh⟩ u => ?_
  obtain ⟨rfl, u₁, u₂⟩ := u
  have at' (j) : (@update _ _ (fun a b => propDecidable (a = b)) c.state i s j).1.2 = update (fun j => (c.state j).1.2) i s.1.2 j := by
    by_cases e : j = i
    · subst e; simp only [update_self]
    · rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e, update_of_ne e]
  refine ⟨fun j => (at' j).symm ▸ ?_, ?_⟩
  · by_cases e : j = i
    · subst e; rwa [update_self]
    · rw [update_of_ne e]; exact h.1 j
  · have e : (fun j => views (@update _ _ (fun a b => propDecidable (a = b)) c.state i s j).1.2) = update (fun j => views (c.state j).1.2) i (views s.1.2) := funext fun j => by
      rw [at']; exact apply_update (fun _ d => views d) _ _ _ _
    show Tallies P (fun j => views (@update _ _ (fun a b => propDecidable (a = b)) c.state i s j).1.2) _ _
    rw [e]
    exact h.2.step u₂ (fun t ⟨_, _, _, _, a, b⟩ => q _ _ _ _ t a b) fun z => marked_step (RealKem.plain (Making.asRead c)).log i run _ y z
end MoulinMajority.Sealed.OnBytes.Keys.Starts
