import Ogive.Proof.Three.OrderDesk
/-! # Calls of the clerk for blocks keep the order of steps -/
noncomputable section
namespace Ogive.Three.Proof.OrderStep
open Classical Function Common Three.Front Clerk MarksStep
variable {Γ : Setting} {v : Way} {β β' : Books Γ} {e e' : Extra Γ} {i : Γ.Party} {k k' : Desk Γ} {a : Rho × Mat} {x₀ : Option Pair}

theorem Kept.redo (h : Kept β e i k) {p b d} (a : Around β β' e e' i p b d) (seen : k'.seen = k.seen) (unseen : ∀ pid, p pid → pid ∈ k.seen)
    (pools : ∀ pid P, k'.pools pid = some P → p pid ∧ Pooled β' e' i pid P ∨ ¬ p pid ∧ k.pools pid = some P)
    (blocks : ∀ y x, k'.blocks y = some x → b y ∧ Blocked β' e' i y x ∨ ¬ b y ∧ k.blocks y = some x)
    (free : ∀ y x, k'.free y = some x → e'.mark i y = some x)
    (lists : ∀ y x, k'.lists y = some x → d y ∧ Lined β' e' i y x ∨ ¬ d y ∧ k.lists y = some x) : Kept β' e' i k' :=
  h.around a seen unseen (fun _ _ q => (pools _ _ q).elim (fun c => by rw [if_pos c.1]; exact c.2) fun c => by rw [if_neg c.1]; exact c.2)
    (fun _ _ q => (blocks _ _ q).elim (fun c => by rw [if_pos c.1]; exact c.2) fun c => by rw [if_neg c.1]; exact c.2) free
    fun _ _ q => (lists _ _ q).elim (fun c => by rw [if_pos c.1]; exact c.2) fun c => by rw [if_neg c.1]; exact c.2
theorem snd_ne {α : Type} {x y : α} (h : x ≠ y) : (i, x) ≠ (i, y) := fun q => h (congrArg Prod.snd q)
theorem Pooled.seat {pid P} (h : Pooled β e i pid P) : β.seat i pid ≠ none := by
  obtain ⟨P', m, -⟩ := h
  unfold Books.seat; rw [show β.pools pid = some P' from m]; nofun
theorem released {l : List Attempt} (h : ∀ y x, k.free y = some x → e.mark i y = some x) (y x) (q : (k.release l).free y = some x) : (e.free i l).mark i y = some x := by
  simp only [Keeper.release] at q; simp only [Extra.free, update_self]
  cases f : l.find? fun a => (a.pid, a.j) = y <;> rw [f] at q
  · exact h _ _ q
  · exact q
section
variable {pid : Hash} {b K : ℕ} {P : Pool Γ} (h : Kept β e i k) (t : Tidy v β e)
include h
theorem commit_pre (hP : k.pools pid = some P) (room : 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ b ∧ b + K ≤ P.J) : Pre β e (.commit i pid b K) := by
  obtain ⟨P', m, -, J, -, s, n, -⟩ := (h.pools _ _ hP).2
  exact ⟨P', m, s, room.1, room.2.1, n.trans room.2.2.1, J ▸ room.2.2.2⟩
theorem open_pre {cm sum} (c : k.blocks (pid, b) = some (.committed K) ∧ sum = below K sum) : Pre β e (.open i pid b K cm sum) :=
  ⟨(h.blocks _ _ c.1).1, (h.blocks _ _ c.1).2, c.2⟩
theorem take_pre {cm sum ct sd} (c : k.blocks (pid, b) = some (.opened K cm sum ct)) : Pre β e (.take i pid b K sd) :=
  ⟨⟨_, (h.blocks _ _ c).1, rfl⟩, (h.blocks _ _ c).2⟩
include t
theorem commit_post (hP : k.pools pid = some P) (room : 1 ≤ K ∧ K ≤ 64 ∧ P.next ≤ b ∧ b + K ≤ P.J) {r} (n : Next v a x₀ β e (.commit i pid b K) r β' e')
    (fine : e'.Fine) : Kept β' e' i (k.setPool pid { P with next := b + K }) ∧ ∀ y, r = some (some y) → Blocked β' e' i (pid, b) (.committed K) := by
  obtain ⟨s, P', m, S, J, T, sits, nx, kt⟩ := h.pools _ _ hP
  have unsent : β.sent (i, pid, b) = none := by
    cases c : β.sent (i, pid, b) with
    | none => rfl
    | some y => obtain ⟨_, -, -, k1, -, -, le, -⟩ := t.blocks.sent i pid b y.1 y.2 c; omega
  have shut : β.opens (i, pid, b) = none := by
    cases c : β.opens (i, pid, b) with
    | none => rfl
    | some o => obtain ⟨_, _, z, -⟩ := t.blocks.opens _ _ _ _ c; rw [unsent] at z; cases z
  have free : k.blocks (pid, b) = none := by
    cases c : k.blocks (pid, b) with
    | none => rfl
    | some y =>
      have := h.blocks _ _ c
      cases y with
      | committed => obtain ⟨⟨_, z⟩, -⟩ := this; rw [unsent] at z; cases z
      | opened => have z := this.1; rw [shut] at z; cases z
  have go {β' : Books Γ} (ar : Around β β' e { e with next := update e.next (i, pid) (b + K) } i (· = pid) (· = (pid, b)) ⊥) :
      Kept β' { e with next := update e.next (i, pid) (b + K) } i (k.setPool pid { P with next := b + K }) := by
    refine h.redo ar (by simp only [Keeper.setPool]) (fun _ c => c ▸ s) ?_ ?_ h.free ?_ <;> simp only [Keeper.setPool]
    · refine fun _ _ q => (upd_some q).imp (fun c => ⟨c.1, ?_⟩) id
      obtain ⟨rfl, c⟩ := c; cases c
      exact ⟨P', ar.pools _ _ m, S, J, T, sits, by simp only [update_self, le_refl], kt⟩
    · exact fun y _ q => .inr ⟨fun c => (by rw [c, free] at q; cases q), q⟩
    · exact fun _ _ q => .inr ⟨id, q⟩
  cases n with
  | dead d => exact absurd fine d
  | idle c => exact absurd c.1 (h.pools _ _ hP).2.seat
  | commitNo _ c =>
    exact ⟨go ⟨fun _ _ q => q, fun _ c => ⟨update_of_ne (snd_ne c) _ _, rfl⟩, fun _ _ => ⟨rfl, rfl, id⟩, fun _ _ => ⟨rfl, rfl, rfl, id, rfl⟩⟩,
      fun y q => by rcases c with c | c <;> rw [c] at q <;> cases q⟩
  | commit x _ =>
    exact ⟨go ⟨fun _ _ q => q, fun _ c => ⟨update_of_ne (snd_ne c) _ _, rfl⟩, fun _ c => ⟨update_of_ne (snd_ne c) _ _, rfl, id⟩,
      fun _ _ => ⟨rfl, rfl, rfl, id, rfl⟩⟩, fun _ _ => ⟨⟨x, by simp only [update_self]⟩, shut⟩⟩
theorem open_post {cm sum r} (p : Pre β e (.open i pid b K cm sum)) (n : Next v a x₀ β e (.open i pid b K cm sum) r β' e') (fine : e'.Fine) :
    r.elim (Kept β' e' i (k.setBlock (pid, b) none)) fun y => Kept β' e' i (k.setBlock (pid, b) (some (.opened K cm sum y.1))) := by
  have go {ct} {e' : Extra Γ} (c : e'.next = e.next ∧ e'.kits = e.kits ∧ e'.taken = e.taken ∧ e'.shown = e.shown ∧ e'.coined = e.coined ∧ e'.mark = e.mark) :
      Kept (noteOpen β i pid b ⟨K, cm, sum, ct⟩) e' i (k.setBlock (pid, b) (some (.opened K cm sum ct))) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
    refine h.redo (p := ⊥) (b := (· = (pid, b))) (d := ⊥) ⟨fun _ _ q => q, fun _ _ => by rw [c1, c2]; exact ⟨rfl, rfl⟩,
      fun _ c => ⟨rfl, update_of_ne (snd_ne c) _ _, by rw [c3]; exact id⟩, fun _ _ => ⟨rfl, rfl, rfl, by rw [c4]; exact id, by rw [c5]⟩⟩
      (by simp only [Keeper.setBlock]) nofun ?_ ?_ ?_ ?_ <;>
      simp only [Keeper.setBlock]
    · exact fun _ _ q => .inr ⟨id, q⟩
    · refine fun _ _ q => (upd_some q).imp (fun c => ⟨c.1, ?_⟩) id
      obtain ⟨rfl, c⟩ := c; cases c
      exact ⟨by simp only [noteOpen, update_self], fun m => by have := (t.blocks.taken _ (c3 ▸ m)).1; rw [p.2.1] at this; cases this⟩
    · rw [c6]; exact h.free
    · exact fun _ _ q => .inr ⟨id, q⟩
  cases n with
  | dead d => exact absurd fine d
  | idle c => obtain rfl : r = none := c; exact h.spend _
  | «open» => exact go ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | complete => exact go ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
omit t
theorem take_post {cm sum ct sd r} (hP : k.pools pid = some P) (c : k.blocks (pid, b) = some (.opened K cm sum ct))
    (n : Next v a x₀ β e (.take i pid b K sd) r β' e') (fine : e'.Fine) :
    r.elim (Kept β' e' i (k.setBlock (pid, b) none)) fun w => Kept β' e' i ((k.setBlock (pid, b) none).release (blockAt P pid b K w ct)) := by
  cases n with
  | dead d => exact absurd fine d
  | idle c => obtain rfl : r = none := c; exact h.spend _
  | takeNo => exact (h.spend _).still ⟨fun _ _ q => q, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, id⟩, fun _ _ => ⟨rfl, rfl, rfl, id, rfl⟩⟩ rfl
  | @take _ _ _ _ _ Q o l w seat ho _ =>
    obtain ⟨P', m, -, -, T, -⟩ := (h.pools _ _ hP).2
    obtain ⟨Q', m', rfl⟩ := Option.map_eq_some_iff.1 seat
    obtain rfl : P' = Q' := Option.some.inj (Eq.trans (Eq.symm m) m')
    obtain rfl : o = ⟨K, cm, sum, ct⟩ := Option.some.inj (ho.symm.trans (h.blocks _ _ c).1)
    have same : blockAt P pid b K w ct = blockAt P' pid b K w ct := by unfold blockAt; rw [T]
    show Kept _ (Extra.free _ i (blockAt P' pid b K w ct)) i _
    rw [same]
    refine h.redo (p := ⊥) (b := (· = (pid, b))) (d := ⊥) ⟨fun _ _ q => q, fun _ _ => ⟨rfl, rfl⟩,
      fun _ c => ⟨rfl, rfl, fun m => (List.mem_cons.1 m).resolve_left (snd_ne c)⟩, fun _ _ => ⟨rfl, rfl, rfl, id, rfl⟩⟩
      (by simp only [Keeper.setBlock, Keeper.release]) nofun ?_ ?_
      (released (k := k.setBlock (pid, b) none) (e := { e with taken := (i, pid, b) :: e.taken }) h.free) ?_ <;> simp only [Keeper.setBlock, Keeper.release]
    · exact fun _ _ q => .inr ⟨id, q⟩
    · exact fun _ _ q => (upd_some q).imp (fun c => nomatch c.2) id
    · exact fun _ _ q => .inr ⟨id, q⟩
end
end Ogive.Three.Proof.OrderStep
