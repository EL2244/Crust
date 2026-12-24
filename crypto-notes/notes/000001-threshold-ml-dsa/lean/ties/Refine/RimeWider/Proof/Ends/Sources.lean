import Refine.RimeWider.Statement
import Refine.RimeWider.Proof.Ends.Combine
import Refine.RimeWider.Proof.Keygen.Reply
/-! # Each group that a call gives was read from its record -/
noncomputable section
namespace Refine.RimeWider.Ends
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_wider
open Common hiding fixed part

theorem holds_at {α : Type} {x : Result α} {p : α → Prop} {a : α} (h : x ⦃ v => p v ⦄) (e : x = ok a) : p a := by
  obtain ⟨b, hb, hp⟩ := spec_imp_exists h
  rw [e, Result.ok.injEq] at hb; exact hb ▸ hp
theorem gives_ok {α β : Type} {P : α → β → Prop} {a : α} {s : Except Why β} (h : Gives P (.Ok a) s) : ∃ b, s = .ok b ∧ P a b := by
  cases s with
  | error w => exact h.elim
  | ok b => exact ⟨b, rfl, h⟩
variable {φ : Fns}
theorem expanded_group {g i seeds a} (h : expanded φ g i seeds = .ok a) : a.g = g := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl
theorem assemble_group {g i seeds a} (h : assemble φ g i seeds = .ok a) : a.g = g := by
  obtain ⟨_, e, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; exact expanded_group e
theorem trusted_on {ρ r e g} (h : trusted φ ρ r e = .ok g) : Group.on φ ρ r = .ok g := by
  iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
  exact h
theorem load_group {ρ s i r e parcel a} (h : load φ ρ s i r e parcel = .ok a) : Group.on φ ρ r = .ok a.g := by
  obtain ⟨g, k, h⟩ := bind_ok h
  iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
  exact assemble_group h ▸ trusted_on k
theorem fills {z ρ} (hz : IsRow z ρ) (hn : ρ ∈ nine) (h : Served φ ρ.title) : Fills φ ρ :=
  have t := (tame hz.listed).title
  h _ (by rw [List.take_of_length_le t.1.le]; exact t.2 hn)
/-- In round 8 the loaded party has the group of the run's record. -/
def Loaded (φ : Fns) (u : Run) : Prop := u.round = 8 → ∀ a ∈ u.signer, Group.on φ u.d.row (u.record φ) = .ok a.g
theorem entry_same {u w : Run} {body m} (h : u.entry φ body = .ok (w, m)) : w = { u with mine := body } := by
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl
theorem loaded_start {seed i d fresh u m} (h : Run.start φ seed i d fresh = .ok (u, m)) : Loaded φ u := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  rw [entry_same h]
  exact fun c => absurd c (show ¬ 1 = 8 by decide)
theorem start_plain {seed i d fresh u m} (h : Run.start φ seed i d fresh = .ok (u, m)) : u.d.bound = false := by
  obtain ⟨_, e, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  rw [entry_same h]
  exact (described_nine e).2
theorem reply_d {u w : Run} {b m} (h : u.reply φ b = .ok (.send w m)) : w.d = u.d := by
  rw [reply_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok h
  unfold Run.after at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h
  obtain ⟨z, e, h⟩ := bind_ok h
  obtain ⟨⟨w₂, _⟩, e₂, h⟩ := bind_ok h
  cases h
  rw [entry_same e₂]
  exact (step_d e :)
theorem loaded_eighth {w w' : Run} {body} (h : w.eighth φ = .ok (w', body)) (mine : Bytes) : Loaded φ { w' with mine := mine } := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨g, hg, h⟩ := bind_ok h
  obtain ⟨a, ha, h⟩ := bind_ok h
  cases h
  rintro - _ ⟨⟩
  rw [assemble_group ha]
  exact hg
theorem loaded_step {w : Run} {r : ℕ} {z : Run × Bytes} (hr : w.round = r + 1) (h : w.step φ r = .ok z) (mine : Bytes) :
    Loaded φ { z.1 with mine := mine } := by
  have early (e : z.1.replies = w.replies) (c : r ≠ 7) : Loaded φ { z.1 with mine := mine } := fun k => by
    simp only [Run.round, e] at hr k; omega
  unfold Run.step at h
  split at h
  · cases h; exact early rfl (by decide)
  · cases h; exact early rfl (by decide)
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h; exact early rfl (by decide)
  · obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; cases h; exact early rfl (by decide)
  · cases h; exact early rfl (by decide)
  · cases h; exact early rfl (by decide)
  · exact loaded_eighth h _
theorem loaded_reply {u w : Run} {b m} (h : u.reply φ b = .ok (.send w m)) : Loaded φ w := by
  rw [reply_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok h
  unfold Run.after at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok h; cases h
  obtain ⟨z, e, h⟩ := bind_ok h
  obtain ⟨⟨w₂, _⟩, e₂, h⟩ := bind_ok h
  cases h
  rw [entry_same e₂]
  exact loaded_step (by simp [Run.round]) e _
theorem done_group {u : Run} {b a r c} (k : Loaded φ u) (h : u.reply φ b = .ok (.done a r c)) : Group.on φ u.d.row r = .ok a.g := by
  rw [reply_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok h
  unfold Run.after at h
  split at h
  · rename_i r8
    obtain ⟨a', e, h⟩ := bind_ok h
    cases h
    refine k r8 _ ?_
    cases s : u.signer with
    | none => rw [s] at e; cases e
    | some x => rw [s] at e; cases e; rfl
  · obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    cases h

variable [rime_wider.Ext] {R : Links} (K : KeyClaims φ R) (U : RunClaims φ R) (M : MeasuredClaims φ R)
include U in
theorem running {d : Slice U8} (hd : Served φ (bytes d.val)) {x} (h : Running d x) : ∃ u, R.run x u ∧ Loaded φ u ∧ u.d.bound = false := by
  induction h with
  | start e =>
    have step := holds_at (U.start _ _ _ _ hd) e
    obtain ⟨⟨u, m⟩, e, k⟩ := gives_ok step
    exact ⟨u, k.1, loaded_start e, start_plain e⟩
  | reply _ e ih =>
    obtain ⟨u, hu, -, p⟩ := ih
    have step := holds_at (U.reply _ u _ hu (by simp [p])) e
    obtain ⟨n, e, k⟩ := gives_ok step
    cases n with
    | send w m => exact ⟨w, k.1, loaded_reply e, reply_d e ▸ p⟩
    | done => exact k.elim
include K U M in
theorem source {y record named} (hF : ∀ b ∈ named, Served φ b) (h : Source y record named) :
    ∃ ρ g, Group.on φ ρ record = .ok g ∧ R.group y g := by
  cases h with
  | read e =>
    have step := holds_at (K.read _ (hF _ List.mem_cons_self)) e
    obtain ⟨g, r, k⟩ := gives_ok step
    exact ⟨_, g, read_on r, k⟩
  | checked e =>
    have step := holds_at (K.check _ _ _ (hF _ List.mem_cons_self)) e
    obtain ⟨g, e, k⟩ := gives_ok step
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    exact ⟨_, _, e, k⟩
  | loaded hz hn e ey =>
    have step := holds_at (K.load _ _ _ _ _ _ _ hz (fills hz hn (hF _ List.mem_cons_self))) e
    obtain ⟨a, e, k⟩ := gives_ok step
    have hy := holds_at (K.signer _ a k).2.1 ey
    exact ⟨_, _, load_group e, hy⟩
  | onRow hz hn e ey =>
    have step := holds_at (K.loadOn _ _ _ _ _ _ _ hz (fills hz hn (hF _ List.mem_cons_self))) e
    obtain ⟨a, e, k⟩ := gives_ok step
    have hy := holds_at (K.signer _ a k).2.1 ey
    exact ⟨_, _, load_group e, hy⟩
  | measured hz hn l e ey =>
    have step := holds_at (M.load _ _ _ _ _ _ _ _ hz (fills hz hn (hF _ List.mem_cons_self)) l) e
    obtain ⟨a, e, k⟩ := gives_ok step
    obtain ⟨g, r, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨a', x, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    have hy := holds_at (M.signer _ _ _ k).shows.1 ey
    exact ⟨_, g, trusted_on r, expanded_group x ▸ hy⟩
  | made hu e ey =>
    obtain ⟨u, hu, l, p⟩ := running U (hF _ List.mem_cons_self) hu
    have step := holds_at (U.reply _ u _ hu (by simp [p])) e
    obtain ⟨n, e, k⟩ := gives_ok step
    cases n with
    | send => exact k.elim
    | done a r c =>
      have hy := holds_at (K.signer _ a k.1).2.1 ey
      have hr : bytes _ = r := k.2.1
      exact ⟨_, a.g, hr ▸ done_group l e, hy⟩
end Refine.RimeWider.Ends
