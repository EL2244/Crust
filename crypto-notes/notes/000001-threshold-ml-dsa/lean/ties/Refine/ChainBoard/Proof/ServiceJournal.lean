import Refine.ChainBoard.Statement
import Rust.Std.Spec

/-! # The journal -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Rust

theorem nats_inj {a b : List U8} : nats a = nats b ↔ a = b :=
  (List.map_injective_iff.2 fun _ _ e => UScalar.eq_of_val_eq e).eq_iff

theorem vec_eq (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  have e : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref := by
    simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]
  rw [e, slice_eq, spec_ok, decide_eq_true_eq, deref_val, deref_val]

theorem journals : Journals := by
  refine ⟨fun h b s => by simp [journal.Journal.new, journal], fun j h b => ?_,
    fun j h => by simp [journal.Journal.joins, journal], fun j => ?_, fun h tip start ht => ?_⟩
  · unfold journal.Journal.finalized Journal.finalized
    split
    · rw [spec_ok, if_pos (by simp only [journal]; scalar_tac)]; rfl
    rw [if_neg (by simp only [journal]; scalar_tac)]
    apply spec_bind (vec_eq b j.board)
    intro c hc
    split
    · rw [spec_ok, if_pos (by simp only [journal, nats_inj]; exact hc.1 ‹_›)]; rfl
    · rw [if_neg (by simp only [journal, nats_inj]; exact fun e => ‹¬ _› (hc.2 e)), vec_clone]
      simp [core.mem.replace, journal]
  · unfold journal.Journal.mark Journal.mark
    split <;> rw [spec_ok] <;> simp only [journal] <;> scalar_tac
  · unfold journal.pick pick
    split
    · rw [spec_ok, if_pos (by scalar_tac)]; rfl
    rw [if_neg (by scalar_tac)]
    rcases h with _ | h
    · rw [spec_ok]; rfl
    simp only [Option.map_some]
    step as ⟨i, hi⟩
    split
    · rw [spec_ok, if_pos (by scalar_tac)]; rfl
    split
    · rw [spec_ok, if_pos (by scalar_tac)]; rfl
    split
    · rw [spec_ok, if_neg (by scalar_tac), if_pos (by scalar_tac)]; rfl
    · rw [spec_ok, if_neg (by scalar_tac), if_neg (by scalar_tac)]; rfl

namespace Journal
variable {enc : ℕ → List ℕ} {Opens : ℕ → Prop} [DecidablePred Opens] {start : ℕ} {n : Node} {x : Saved}

/-- The board has not changed from height a to height b. -/
def Still (enc : ℕ → List ℕ) (a b : ℕ) : Prop := ∀ y, a ≤ y → y ≤ b → enc y = enc b

theorem Still.succ {a b} (h : Still enc a b) (d : enc (b + 1) = enc b) : Still enc a (b + 1) := fun y h1 h2 => by
  rcases Nat.lt_or_ge b y with c | c
  · rw [show y = b + 1 by omega]
  · exact (h y h1 c).trans d.symm

theorem Still.refl (a) : Still enc a a := fun y h1 h2 => by rw [show y = a by omega]

/-- The disk holds x, which fits the tip and whose mark covers all joins. -/
structure Fit (enc : ℕ → List ℕ) (start : ℕ) (n : Node) (x : Saved) : Prop where
  disk : n.disk = some x
  nodup : n.joined.Nodup
  marked : ∀ h ∈ n.joined, h ≤ x.seen
  low : start ≤ n.tip
  above : start ≤ x.height
  seen : x.height ≤ x.seen
  after : x.after = enc x.height
  near : x.height ≤ n.tip ∧ Still enc x.height n.tip ∨ x.height = n.tip + 1 ∧ x.before = enc n.tip

structure Inv (enc : ℕ → List ℕ) (start : ℕ) (n : Node) (x : Saved) : Prop where
  fit : Fit enc start n x
  board : n.journal.board = enc n.tip
  barred : ∀ h ∈ n.joined, h ≤ n.tip ∨ h ≤ n.journal.seen
  height : n.journal.height ≤ x.height
  ahead : x.height = n.tip + 1 → n.journal.height = x.height ∧ x.height ≤ n.journal.seen

/-- A start at the height at which the stores begin. -/
theorem begins {s} (tip : n.tip = s) (nodup : n.joined.Nodup)
    (marked : ∀ h ∈ n.joined, h ≤ (n.disk.map (·.seen)).getD 0) :
    ∃ r y, n.restart (s, enc s) = some r ∧ Inv enc s r y := by
  subst tip
  have p : pick (n.disk.map (·.height)) n.tip n.tip = .first := by unfold pick; rw [if_pos le_rfl]
  let seen := (n.disk.map (·.seen)).getD 0
  let y : Saved := ⟨n.tip, max n.tip seen, enc n.tip, enc n.tip⟩
  refine ⟨{ n with journal := ⟨n.tip, enc n.tip, seen⟩, disk := some y }, y, by simp only [Node.restart, p]; rfl,
    ⟨⟨rfl, nodup, fun h m => ?_, le_rfl, le_rfl, ?_, rfl,
    .inl ⟨le_rfl, .refl _⟩⟩, rfl, fun h m => .inr (marked h m), le_rfl, fun e => ?_⟩⟩
  · exact (marked h m).trans (le_max_right _ _)
  · exact le_max_left _ _
  · exact absurd e (Nat.succ_ne_self _).symm

theorem restart {k} (h : Fit enc start n x) (hk : Knows enc start n.tip k) :
    ∃ r y, n.restart k = some r ∧ Inv enc start r y := by
  have low := h.low
  have above := h.above
  by_cases c : n.tip ≤ k.1
  · rcases hk with rfl | ⟨e, l⟩
    · exact begins (by dsimp only at c; omega) h.nodup (by rw [h.disk]; exact h.marked)
    · omega
  have k1 : k.1 ≤ start := by
    rcases hk with rfl | ⟨e, -⟩
    · exact le_rfl
    · omega
  rcases h.near with ⟨a, still⟩ | ⟨a, before⟩
  · have p : pick (some x.height) n.tip k.1 = .after := by
      simp only [pick]; rw [if_neg c, if_neg (by omega), if_neg (by omega)]
    refine ⟨{ n with journal := ⟨x.height, x.after, x.seen⟩ }, x, by simp [Node.restart, h.disk, p],
      ⟨h.disk, h.nodup, h.marked, low, above, h.seen, h.after, h.near⟩, ?_, fun y m => .inr (h.marked y m), le_rfl,
      fun _ => ⟨rfl, h.seen⟩⟩
    exact h.after.trans (still _ le_rfl a)
  · have p : pick (some x.height) n.tip k.1 = .before := by
      simp only [pick]; rw [if_neg c, if_neg (by omega), if_pos (by omega)]
    exact ⟨{ n with journal := ⟨x.height, x.before, x.seen⟩ }, x, by simp [Node.restart, h.disk, p],
      ⟨h.disk, h.nodup, h.marked, low, above, h.seen, h.after, h.near⟩, before, fun y m => .inr (h.marked y m), le_rfl,
      fun _ => ⟨rfl, h.seen⟩⟩

/-- The three cases of a write. -/
theorem written (h : Inv enc start n x) :
    (x.height = n.tip + 1 ∧ n.written enc = { n with journal := { n.journal with board := enc (n.tip + 1) } }) ∨
    (x.height ≤ n.tip ∧ enc (n.tip + 1) = enc n.tip ∧ n.written enc = n) ∨
    (x.height ≤ n.tip ∧ n.written enc = { n with
      journal := { n.journal with height := n.tip + 1, board := enc (n.tip + 1) }
      disk := some ⟨n.tip + 1, max (n.tip + 1) n.journal.seen, enc n.tip, enc (n.tip + 1)⟩ }) := by
  have near := h.fit.near
  have height := h.height
  have ahead := h.ahead
  by_cases c : n.tip + 1 ≤ n.journal.height
  · exact .inl ⟨by omega, by simp [Node.written, Journal.finalized, c]⟩
  by_cases d : enc (n.tip + 1) = enc n.tip
  · exact .inr (.inl ⟨by omega, d, by simp [Node.written, Journal.finalized, c, h.board, d]⟩)
  · exact .inr (.inr ⟨by omega, by simp [Node.written, Journal.finalized, Journal.mark, c, h.board, d]⟩)

theorem fit_written (h : Inv enc start n x) : ∃ y, Fit enc start (n.written enc) y := by
  have f := h.fit
  rcases written h with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact ⟨x, f.disk, f.nodup, f.marked, f.low, f.above, f.seen, f.after, f.near⟩
  · exact ⟨x, f⟩
  · refine ⟨_, rfl, f.nodup, fun a m => ?_, f.low, f.low.trans (Nat.le_succ _), le_max_left _ _, rfl, .inr ⟨rfl, rfl⟩⟩
    have := h.barred a m
    dsimp only; omega

theorem fit_joins (hO : ∀ h, Opens (h + 1) → enc (h + 1) ≠ enc h) (h : Inv enc start n x) :
    ∃ y, Fit enc start ((n.written enc).joins Opens) y := by
  unfold Node.joins
  split
  swap
  · exact fit_written h
  rename_i c
  have f := h.fit
  rcases written h with ⟨k, e⟩ | ⟨-, d, -⟩ | ⟨-, e⟩
  · have := (h.ahead k).2
    rw [e] at c; dsimp only at c; omega
  · exact absurd d (hO _ c.1)
  · rw [e] at c ⊢
    dsimp only at c
    refine ⟨_, rfl, List.nodup_cons.2 ⟨fun m => ?_, f.nodup⟩, fun a m => ?_, f.low, f.low.trans (Nat.le_succ _),
      le_max_left _ _, rfl, .inr ⟨rfl, rfl⟩⟩
    · have := h.barred _ m; dsimp only at this; omega
    · rcases List.mem_cons.1 m with rfl | m
      · exact le_max_left _ _
      · have := h.barred a m; dsimp only; omega

theorem fit_stops {m} (hO : ∀ h, Opens (h + 1) → enc (h + 1) ≠ enc h) (h : Inv enc start n x)
    (s : Stops enc Opens n m) : m.tip = n.tip ∧ ∃ y, Fit enc start m y := by
  rcases s with rfl | rfl | rfl
  · exact ⟨rfl, x, h.fit⟩
  · exact ⟨rfl, fit_written h⟩
  · exact ⟨by unfold Node.joins; split <;> rfl, fit_joins hO h⟩

theorem joins_same : ((n.written enc).joins Opens).disk = (n.written enc).disk ∧
    ((n.written enc).joins Opens).journal = (n.written enc).journal ∧
    ∀ a ∈ ((n.written enc).joins Opens).joined, a = n.tip + 1 ∨ a ∈ n.joined := by
  unfold Node.joins; split
  · exact ⟨rfl, rfl, fun a m => List.mem_cons.1 m⟩
  · exact ⟨rfl, rfl, fun a m => .inr m⟩

theorem final (hO : ∀ h, Opens (h + 1) → enc (h + 1) ≠ enc h) (h : Inv enc start n x) :
    ∃ y, Inv enc start { (n.written enc).joins Opens with tip := n.tip + 1 } y := by
  obtain ⟨y, g⟩ := fit_joins hO h
  obtain ⟨d, j, m⟩ := joins_same (enc := enc) (Opens := Opens) (n := n)
  have f := h.fit
  have disk := d.symm.trans g.disk
  have main : (y.height ≤ n.tip + 1 ∧ Still enc y.height (n.tip + 1)) ∧
      (n.written enc).journal.board = enc (n.tip + 1) ∧ (n.written enc).journal.seen = n.journal.seen ∧
      (n.written enc).journal.height ≤ y.height := by
    rcases written h with ⟨k, e⟩ | ⟨k, c, e⟩ | ⟨-, e⟩ <;> rw [e] at disk ⊢
    · obtain rfl : x = y := Option.some.inj (f.disk.symm.trans disk)
      exact ⟨⟨k.le, k ▸ .refl _⟩, rfl, rfl, h.height⟩
    · obtain rfl : x = y := Option.some.inj (f.disk.symm.trans disk)
      rcases f.near with a | a
      · exact ⟨⟨by omega, a.2.succ c⟩, h.board.trans c.symm, rfl, h.height⟩
      · omega
    · obtain rfl := Option.some.inj disk
      exact ⟨⟨le_rfl, .refl _⟩, rfl, rfl, le_rfl⟩
  obtain ⟨near, board, seen, height⟩ := main
  refine ⟨y, ⟨g.disk, g.nodup, g.marked, f.low.trans (Nat.le_succ _), g.above, g.seen, g.after, .inl near⟩,
    j ▸ board, fun a k => ?_, j ▸ height, fun e => ?_⟩
  · dsimp only at k ⊢
    rw [j, seen]
    rcases m a k with rfl | k
    · exact .inl le_rfl
    · have := h.barred a k; omega
  · dsimp only at e; omega

end Journal

theorem kept : Kept := by
  intro enc Opens _ hO start n h
  have inv : ∃ x, Journal.Inv enc start n x := by
    induction h with
    | first e =>
      obtain ⟨r, y, e', i⟩ := Journal.begins (enc := enc) (n := ⟨_, none, ⟨0, [], 0⟩, []⟩) rfl List.nodup_nil nofun
      exact ⟨y, Option.some.inj (e'.symm.trans e) ▸ i⟩
    | final _ ih => exact ih.elim fun _ i => Journal.final hO i
    | stops _ s k e ih =>
      obtain ⟨x, i⟩ := ih
      obtain ⟨t, y, f⟩ := Journal.fit_stops hO i s
      obtain ⟨r, z, e', i⟩ := Journal.restart f (t ▸ k)
      exact ⟨z, Option.some.inj (e'.symm.trans e) ▸ i⟩
    | @outlives _ _ m t _ _ s e ih =>
      obtain ⟨x, i⟩ := ih
      obtain ⟨-, y, f⟩ := Journal.fit_stops hO i s
      obtain ⟨r, z, e', i⟩ := Journal.begins (enc := enc) (n := { m with tip := t }) rfl f.nodup
        (by dsimp only; rw [f.disk]; exact f.marked)
      exact ⟨z, Option.some.inj (e'.symm.trans e) ▸ i⟩
  obtain ⟨x, i⟩ := inv
  refine ⟨i.board, i.fit.nodup, fun m k s hk => ?_⟩
  obtain ⟨t, y, f⟩ := Journal.fit_stops hO i s
  refine ⟨?_, fun l => ?_⟩
  · obtain ⟨r, -, e, -⟩ := Journal.restart f (t ▸ hk)
    rw [e]; rfl
  · have : ¬ m.tip ≤ k.1 := by
      rcases hk with rfl | ⟨e, -⟩
      · dsimp only; omega
      · omega
    simp [Node.restart, pick, this]

end Refine.ChainBoard.Proof
