import MoulinMajority.Sealed.OnBytes.Moves.Starts.Proof.Kem
import MoulinMajority.Sealed.OnBytes.Moves.Fresh.Walk
import MoulinMajority.Sealed.OnBytes.Keys.Starts.Proof.Counted
/-! # With no copy, each identifier goes back to a start, also with resharing -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Starts
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.Ids (Tallies Changes view Least)
open MoulinMajority.Sealed.OnBytes.Moves.Fresh (Held trace_seat Walk fair adds)
open MoulinMajority.Sealed.OnBytes.Keys.Starts (of_trace)
open RealKem (real)
variable {G : Setup} {α : Type} {W : Wire G} {T : Making.Site} {K : MoulinMajority.Kem}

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
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
    split
    · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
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
  obtain ⟨_, _, _ | ⟨t, rid, n⟩, _, _, _⟩ := y
  · simp [marked, Log.add]
  · by_cases a : P i t <;> simp [marked, Log.add, a]
    exact or_congr_left eq_comm
def Counts (P : Party G → Task G → Prop) (c : Config (real K W)) (k : ℕ) : Prop :=
  (∀ i, AllHeld (c.state i).1.2) ∧ Tallies P (fun i => views (c.state i).1.2) (marked P (RealKem.plain c).log) k
theorem Counts.step {P} {c : Config (real K W)} {k w i run x} (h : Counts P c k) (copy : ∀ p p', x = .inr (.copy p p') → p = p')
    (q : ∀ p t s parts, x = .inr (.start p t s parts) → P i t → 1 ≤ w) :
    Leaves (fun r => Counts P r.2 (k + w)) ((Model.static fun c => c.T - 1 : Model (real K W)).answer (.step i run x) c) := by
  rw [Model.answer]; split_ifs
  swap; · exact ⟨h.1, let ⟨l, a, b⟩ := h.2; ⟨l, a, b.trans (Nat.le_add_right ..)⟩⟩
  have go (v) : Leaves (fun y => y.1.2 = [] ∧ AllHeld y.2.1.2 ∧ Changes (fun t => ∃ p s q, x = .inr (.start p t s q))
      (views (c.state i).1.2) (views y.2.1.2) (y.1.1.mark.map fun z => (z.1, z.2.1))) ((real K W).step i run x v (c.state i)) :=
    leaves_via (Rule.leaves_bind (Making.leaves_first _ (leaves_via (leaves_desk (W := W) (h.1 i) i x copy) _) _) fun y v => by exact ⟨rfl, v⟩) _
  refine Rule.leaves_bind (Rule.leaves_true _) fun v _ => Rule.leaves_bind (Making.leaves_first _ (go v) _) fun ⟨⟨⟨y, l⟩, s⟩, sh⟩ u => ?_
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
    exact h.2.step u₂ (fun t ⟨_, _, _, a⟩ => q _ t _ _ a) fun z => marked_step (RealKem.plain c).log i run _ y z
/-- The move starts a process whose party and task meet P. -/
def begins (P : Party G → Task G → Prop) : Threshold.Move (real K W) → Bool | .step i _ (.inr (.start _ t ..)) => decide (P i t) | _ => false
theorem counts_serve {P} (g) (p : Prog (Threshold.Move (real K W)) Threshold.Move.Reply α) : ∀ L n k (c : Config (real K W)), Walk fair adds p L (fun _ _ => True) → Law.Calls (begins P) p n →
    Counts P c k → ∀ r ∈ (fixed g (p.serve (Model.static fun c => c.T - 1 : Model (real K W)).answer c)).support, #(marked P (RealKem.plain r.2).log) ≤ k + n := by
  induction p with
  | ret a => exact fun _ _ _ c _ _ ⟨_, _, _, h⟩ r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ((Nat.le_add_right ..).trans h).trans (Nat.le_add_right ..)
  | draw q k ih => exact fun L n _ c s f h r m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b L n _ c (s b mb) (f b mb) h r m
  | ask x f ih =>
    intro L n k c s u h r m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
    have next : Leaves (fun y => Counts P y.2 (k + (begins P x).toNat)) ((Model.static fun c => c.T - 1 : Model (real K W)).answer x c) := by
      cases x with
      | oracle z => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => h
      | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact h
      | ideal b j => rw [Model.answer]; split_ifs; exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => h, h]
      | step i run x => exact h.step s.1.1 fun _ _ _ _ e a => by simp [e, begins, a]
    have := ih _ _ _ _ y.2 (s.2 _) (u.2 _) (leaves_at next y my) r m
    have := u.1
    omega
theorem reach_few {A : Threshold.Adversary (real K W) α} {U V} (h : ∀ i, Walk fair adds (A i) [] fun _ _ => True) (a : ∀ i, Law.Calls (begins fun _ _ => True) (A i) U)
    (b : ∀ i, Law.Calls (begins Least) (A i) V) (win : Goal (layered W) α) : RealKem.reach K W win A ≤ RealKem.reach K W (few U V win) A := by
  have := countable_oracle (G := G)
  rw [RealKem.reach_eq, RealKem.reach_eq, chance_on, chance_on]
  have cut (a b : ℝ≥0∞) (u : a ≤ 1 * b + lazy (Oracle.law G) (pure false) (fun _ => none) true + 0) : a ≤ b := by
    simpa [show lazy (Oracle.law G) (pure false) (fun _ => none) = .pure false from rfl] using u
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (cut _ _ (lazy_le _ _ _ _ 1 0 fun g => ?_))
  rw [one_mul, add_zero, Hop.play, Hop.play, fixed_bind, fixed_bind, bind_true, bind_true]
  refine le_add_right (avg_le_avg fun y my => ?_)
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r mr => le_of_eq ?_
  rw [RealKem.start'', fixed_map] at my
  obtain ⟨z, mz, rfl⟩ := (PMF.mem_support_map_iff ..).1 my
  have blank (i) : (z.2.1 i).1.2 = {} := by
    obtain ⟨_, -, mz⟩ := (PMF.mem_support_bind_iff ..).1 mz
    obtain ⟨_, -, mz⟩ := (PMF.mem_support_bind_iff ..).1 mz
    obtain ⟨_, -, mz⟩ := (PMF.mem_support_bind_iff ..).1 mz
    cases (PMF.mem_support_pure_iff ..).1 mz; rfl
  have first (P) : Counts (K := K) (W := W) P ⟨⟨z.1, G.corrupt.toList.map .corrupt⟩, z.2.1, z.2.2⟩ 0 :=
    ⟨fun i => (blank i).symm ▸ nofun, [], fun j p t o v => by simp [views, blank] at v, by simp [marked, RealKem.plain]⟩
  have a := counts_serve g _ _ _ _ _ (h _) (a _) (first _) r mr
  have b := counts_serve g _ _ _ _ _ (h _) (b _) (first _) r mr
  rw [zero_add] at a b
  simp only [few, eq_true (show Scarce U V _ from ⟨a, b⟩), and_true, bind_pure]
def _root_.MoulinMajority.Task.setKey (k : KeyInfo) : Task G → Task G | .batch S _ K => .batch S k K | .reshare S _ ρ => .reshare S k ρ | t => t
/-- The bid names a task whose party and task meet P. -/
def names (P : Party G → Task G → Prop) : Threshold.Move (Making.onBytes T K G) → Bool
  | .step i _ (.inr (.open _ task ..)) => decide (∃ ρ ρ' t y, Making.shape (G := G) ((decodeParts task).getD []) ρ ρ' = some (t, y) ∧ P i t) | _ => false
theorem relay_begins {P : Party G → Task G → Prop} (hP : ∀ i t t', t.setKey ⟨0, 0, 0, 0, 0⟩ = t'.setKey ⟨0, 0, 0, 0, 0⟩ → P i t → P i t') {A : Threshold.Adversary (Making.onBytes T K G) α} {n}
    (h : ∀ i, Law.Calls (names P) (A i) n) (i) : Law.Calls (begins P) ((Making.relay T K G α).run A i) n := by
  have named (pk cx l i run) (b : Making.Bid) : Leaves (fun o => begins (K := K) (W := Making.wire G) P (.step i run (.inr o)) → names (T := T) (K := K) P (.step i run (.inr b)))
      (Making.order pk cx i l b) := by
    cases b with
    | copy => exact nofun
    | feed p y =>
      cases y with
      | sign => show begins P (.step _ _ (.inr (ite _ _ _))) → _; split_ifs <;> exact nofun
      | _ => exact nofun
    | file p =>
      refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
      show begins P (.step _ _ (.inr (ite _ _ _))) → _; split_ifs <;> exact nofun
    | «open» p task period seed joins =>
      suffices ∀ s key j ρ ρ', Leaves (fun o => begins (K := K) (W := Making.wire G) P (.step i run (.inr o)) → ∃ ρ ρ' t y, Making.shape (G := G) ((decodeParts task).getD []) ρ ρ' = some (t, y) ∧ P i t)
        (Making.startOn pk i p ((decodeParts task).getD []) s key j ρ ρ') from leaves_imp (this _ _ _ _ _) fun _ u v => decide_eq_true (u v)
      intro s key j ρ ρ'
      unfold Making.startOn
      refine (apply_ite (Leaves _) ..).mpr ?_
      split_ifs
      swap; · exact nofun
      split
      · next e => exact fun v => ⟨_, _, _, _, e, of_decide_eq_true v⟩
      iterate 2
        next e =>
        refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
        show begins P (.step _ _ (.inr (ite _ _ _))) → _
        split_ifs
        exacts [fun v => ⟨_, _, _, _, e, hP _ _ _ (by rfl) (of_decide_eq_true v)⟩, nofun]
      exact nofun
  have host (x s) : Law.Calls (onBelow (begins P)) ((Making.relay T K G α).host x s) (names P x).toNat := by
    cases x with
    | oracle z => exact Law.calls_map.2 ((Making.short_back ..).none fun _ => rfl)
    | corrupt i => exact ⟨le_rfl, fun _ => trivial⟩
    | ideal c j => exact ⟨le_rfl, fun _ => trivial⟩
    | step i run x =>
      refine Law.calls_mono (Making.calls_then (P := fun o => begins (K := K) (W := Making.wire G) P (.step i run o) → names (T := T) (K := K) P (.step i run x))
        (m := (names (T := T) (K := K) P (.step i run x)).toNat) (Making.ordered_calls s i x _ 0 fun z => (Making.short_back ..).none fun _ => rfl) ?_
        fun o u => ⟨Bool.toNat_le_toNat (Bool.le_iff_imp.2 u), fun _ => trivial⟩) (by omega)
      cases x with
      | inl c => exact nofun
      | inr b => exact Rule.leaves_bind (leaves_via (leaves_via (named _ _ _ i run b) _) _) fun _ u => u
  simpa only [zero_mul, add_zero] using Making.run_calls (Making.first_calls (k := 0) (k' := 0) i (fun _ => le_rfl) fun _ => le_rfl) fun j s => Making.serve_like host _ s n (h j)
end MoulinMajority.Sealed.OnBytes.Moves.Starts
