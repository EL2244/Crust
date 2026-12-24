import Refine.StatelessKeygen.Proof.ReadLast
import Refine.StatelessKeygen.Proof.WriteDisk
/-! # The disk, read from bytes -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)

variable {α β δ : Type} {r : bytes.Reader}
theorem read_names_into (d : keygen.disk.Disk) (hd : d.named.val = []) (i : Inside r) : keygen.disk.Disk.read_names d r ⦃
    Into r (upTo 64 (take 64)) fun d' l => d' = { d with named := d'.named } ∧ strings d'.named.val = l ∧ l.length ≤ 64 ⦄ := by
  unfold keygen.disk.Disk.read_names upTo
  refine into_try (byte_took r i) fun v _ r₁ e i₁ => ?_
  subst e
  have hv := size8 v
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, named_eq]
  generalize UScalar.cast .Usize v = n at hv ⊢
  rw [← hv]
  split
  · rw [must_no (by scalar_tac)]; exact into_err i₁
  have hn : n.val ≤ 64 := by scalar_tac
  rw [must_yes hn, times_eq]
  unfold keygen.disk.Disk.read_names_loop
  refine read_loop _ (·.2) _ (fun t l => t.1 = { d with named := t.1.named } ∧ strings t.1.named.val = l)
    (fun z => (packed z, z.2.2)) _ n (d, r₁) i₁ ⟨rfl, by simp [hd, strings]⟩ ?_ ?_
  · rintro j it it' ⟨s, r⟩ l hj en i hl ⟨h1, h2⟩
    have : s.named.val.length = j.val := by simpa [strings, hl] using congrArg List.length h2
    have := usize_big
    simp only [keygen.disk.Disk.read_names_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (view_took r i) ?_
    rintro ⟨y, r'⟩ ⟨g1, g2, ⟨x, w, rfl, e, rfl⟩ | ⟨rfl, e⟩⟩
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, eo⟩
      dsimp only at h1 h2
      exact .inl ⟨_, _, rfl, g1, g2, e, by rw [h1], by rw [← h2, eo]; simp [strings]⟩
    · simp only [uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
      exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, g1, g2, e⟩)
  · rintro it it' ⟨s, r⟩ l en hl ⟨h1, h2⟩
    simp only [keygen.disk.Disk.read_names_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, s, rfl, rfl, h1, h2, hl ▸ hn⟩
theorem read_part_into (d : keygen.disk.Disk) (j : Usize) (hj : j.val < 4) (i : Inside r) : keygen.disk.Disk.read_part d j r ⦃
    Into r (maybe (do let n ← byte; let p ← take 32; pure (Part.mk n p))) fun d' x => d' = { d with parts := d'.parts } ∧
      toParts d'.parts = fun k => if k = j.val then x.or (toParts d.parts k) else toParts d.parts k ⦄ := by
  unfold keygen.disk.Disk.read_part maybe
  refine into_try (read_flag_took r i) fun b _ r₁ e i₁ => ?_
  subst e; cases b <;>
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok,
      Bool.false_eq_true, if_false, if_true, reads_map, reads_assoc, reads_pure]
  · exact into_ok ⟨rfl, by simp⟩ i₁
  refine into_try (byte_took r₁ i₁) fun v _ r₂ e i₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine into_try (key_took r₂ i₂) fun p _ r₃ e i₃ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨a, ea⟩
  refine Took.done ⟨rfl, funext fun k => ?_⟩ i₃
  simp only [toParts, ea, Array.set_val_eq, List.getElem?_set]
  by_cases c : k = j.val
  · simp [c, hj, toPart]
  · simp [c, Ne.symm c]
theorem read_parts_into (d : keygen.disk.Disk) (hd : toParts d.parts = fun _ => none) (i : Inside r) :
    keygen.disk.Disk.read_parts d r ⦃ Into r ((others d.me.val d.me.val).mapM fun j =>
        (j, ·) <$> maybe (do let n ← byte; let p ← take 32; pure (Part.mk n p)))
      fun d' l => d' = { d with parts := d'.parts } ∧ toParts d'.parts = fun j => (l.lookup j).join ⦄ := by
  unfold keygen.disk.Disk.read_parts keygen.disk.Disk.read_parts_loop
  rw [parties_eq]
  refine others_loop d.me _ keygen.disk.Disk.read_part _ _ d i ⟨rfl, hd⟩ ?_ ?_ ?_
  · rintro s j r l hj _ i ⟨h1, h2⟩ hl
    have no : l.lookup j.val = none := List.lookup_eq_none_iff.2 fun x hx => by have := hl x hx; simp; omega
    refine spec_mono (read_part_into s j hj i) fun z g => Took.imp g ?_
    rintro s' y ⟨k1, k2⟩
    refine ⟨by rw [k1, h1], funext fun a => ?_⟩
    rw [k2, h2, lookup_snoc l _ _ hl]
    dsimp only
    split_ifs with c
    · rw [c, no]; simp
    · rfl
  · rintro k it it' s r l ⟨h, -⟩ en
    have : s.me = d.me := by rw [h]
    simp only [keygen.disk.Disk.read_parts_loop.body, en, bind_tc_ok, uncurry_apply_pair, this]
    split
    · congr 1; funext ⟨y, _, _⟩; cases y <;> simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]
    · rfl
  · intros; simp only [keygen.disk.Disk.read_parts_loop.body, *, bind_tc_ok, uncurry_apply_pair]

/-- The call gave the disk that p gives on all bytes that r has left, or a refusal. -/
def Body (r : bytes.Reader) (p : Reads Disk) (z : Res Unit × keygen.disk.Disk) : Prop :=
  match z.1, p.all (rest r) with
  | .Ok _, some d => toDisk z.2 = d ∧ GoodDisk z.2
  | .Err _, none => True
  | _, _ => False
theorem Body.next {p : Reads β} {k : β → Reads Disk} {w r₁ z} (e : p (rest r) = some (w, rest r₁)) (g : Body r₁ (k w) z) :
    Body r (p >>= k) z := by rw [Body, Reads.all, bind_some e]; exact g
theorem Body.stop {p : Reads β} {k : β → Reads Disk} {a d} (e : p (rest r) = none) : Body r (p >>= k) (.Err a, d) := by
  rw [Body, Reads.all, bind_none e]; trivial
theorem body_try {f : Result (Res α × bytes.Reader)} {p : Reads β} {rel : α → β → Prop}
    (hf : f ⦃ y r₁ => Took r p rel y r₁ ⦄) {K : Res α × bytes.Reader → Result (Res Unit × keygen.disk.Disk)}
    {k : β → Reads Disk} (hk : ∀ v w r₁, rel v w → Inside r₁ → K (.Ok v, r₁) ⦃ Body r₁ (k w) ⦄)
    (he : ∀ r₁, ∃ d, K (.Err .Malformed, r₁) = ok (.Err .Malformed, d) := by
      intro _; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]; exact ⟨_, rfl⟩) :
    (f >>= K) ⦃ Body r (p >>= k) ⦄ := by
  refine spec_bind hf ?_
  rintro ⟨y, r₁⟩ ⟨-, h2, ⟨v, w, rfl, e, h⟩ | ⟨rfl, e⟩⟩
  · exact spec_mono (hk v w r₁ h h2) fun _ g => g.next e
  · obtain ⟨s, he⟩ := he r₁
    rw [he]; exact (spec_ok _).2 (Body.stop e)
theorem body_done {d w} (h : toDisk d = w ∧ GoodDisk d) (i : Inside r) :
    (do let b ← bytes.Reader.done r
        if b then ok (.Ok (), d) else ok (.Err .Malformed, d) : Result (Res Unit × _)) ⦃ Body r (pure w) ⦄ := by
  have e : (pure w : Reads Disk).all (rest r) = if rest r = [] then some w else none := rfl
  rw [done_eq r i, bind_tc_ok]
  split <;> rename_i c <;> rw [decide_eq_true_eq] at c <;> rw [spec_ok, Body, e]
  · rw [if_pos c]; exact h
  · rw [if_neg c]; trivial

variable [Outside]
theorem read_body_spec (d : keygen.disk.Disk) (x : Slice U8) (hm : d.me.val < 4) (h0 : d.named.val = [])
    (h1 : toParts d.parts = fun _ => none) (em : d.marked = none) (ec : d.committed = none) (el : d.last = none) :
    keygen.disk.Disk.read_body d x ⦃ Body ⟨x, 0#usize⟩ (toDisk d).readBody ⦄ := by
  unfold keygen.disk.Disk.read_body Disk.readBody
  rw [new_eq, bind_tc_ok]
  refine spec_bind (read_names_into d h0 (inside_new x)) ?_
  rintro ⟨y, d₁, r₁⟩ g
  obtain ⟨-, i₁, ⟨l, rfl, e, e1, rfl, hn⟩ | ⟨rfl, e⟩⟩ := g.cases
  swap
  · simp only [uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 (Body.stop e)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_mono (spec_bind (read_parts_into d₁ (by rw [e1]; exact h1) i₁) ?_) fun _ g => Body.next e g
  rintro ⟨y, d₂, r₂⟩ g
  have me₁ : d₁.me = d.me := by rw [e1]
  rw [me₁] at g
  obtain ⟨-, i₂, ⟨l, rfl, e, e2, ep⟩ | ⟨rfl, e⟩⟩ := g.cases
  swap
  · simp only [uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 (Body.stop e)
  refine spec_mono ?_ fun _ g => Body.next e g
  generalize d₂.parts = ps at e2 ep
  generalize d₁.named = ns at e1 hn
  subst e1 e2
  replace hn : ns.val.length ≤ 64 := by simpa [strings] using hn
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, maybe, readHeld, reads_map, reads_assoc, reads_pure, toDisk]
  refine body_try (read_flag_took r₂ i₂) fun b _ r₃ e i₃ => ?_
  subst e; cases b <;>
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true, reads_assoc, reads_pure]
  · refine body_try (read_flag_took r₃ i₃) fun b _ s₁ e j₁ => ?_
    subst e; cases b <;>
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true, reads_assoc, reads_pure]
    · refine body_try (read_flag_took s₁ j₁) fun b _ t₁ e k₁ => ?_
      subst e; cases b <;>
        simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true, reads_assoc, reads_pure]
      · exact body_done ⟨by simp only [toDisk, *, Option.map_none], hm, hn, by simp [em], by simp [ec], by simp [el]⟩ k₁
      refine body_try (last_read_took t₁ k₁ _ hm) fun l _ t₂ ⟨e, hl⟩ k₂ => ?_
      subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact body_done ⟨by simp only [toDisk, *, Option.map_some, Option.map_none], hm, hn,
        by simp [em], by simp [ec], by rintro _ ⟨⟩; exact hl⟩ k₂
    refine body_try (read_list_took s₁ j₁) fun L' _ s₂ ⟨e, hL'⟩ j₂ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine body_try (read_bytes_took s₂ j₂ L' _ hL') fun y' x' s₃ ⟨ey', hy'⟩ j₃ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine body_try (read_sigs_took s₃ j₃) fun c' _ s₄ ⟨e, hc'⟩ j₄ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine body_try (read_flag_took s₄ j₄) fun b _ t₁ e k₁ => ?_
    subst e; cases b <;>
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true, reads_assoc, reads_pure]
    · exact body_done ⟨by simp only [toDisk, *, Option.map_some, Option.map_none], hm, hn,
        by simp [em], by rintro _ ⟨⟩; exact ⟨hL', hy', hc'⟩, by simp [el]⟩ k₁
    refine body_try (last_read_took t₁ k₁ _ hm) fun l _ t₂ ⟨e, hl⟩ k₂ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact body_done ⟨by simp only [toDisk, *, Option.map_some, Option.map_none], hm, hn,
      by simp [em], by rintro _ ⟨⟩; exact ⟨hL', hy', hc'⟩, by rintro _ ⟨⟩; exact hl⟩ k₂
  refine body_try (read_list_took r₃ i₃) fun L _ r₄ ⟨e, hL⟩ i₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine body_try (read_bytes_took r₄ i₄ L _ hL) fun y x r₅ ⟨ey, hy⟩ i₅ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine body_try (certificate_read_took r₅ i₅) fun c _ r₆ ⟨e, hc⟩ i₆ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine body_try (read_flag_took r₆ i₆) fun b _ s₁ e j₁ => ?_
  subst e; cases b <;>
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true, reads_assoc, reads_pure]
  · refine body_try (read_flag_took s₁ j₁) fun b _ t₁ e k₁ => ?_
    subst e; cases b <;>
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true, reads_assoc, reads_pure]
    · exact body_done ⟨by simp only [toDisk, *, Option.map_some, Option.map_none], hm, hn,
        by rintro _ ⟨⟩; exact ⟨hL, hy, hc⟩, by simp [ec], by simp [el]⟩ k₁
    refine body_try (last_read_took t₁ k₁ _ hm) fun l _ t₂ ⟨e, hl⟩ k₂ => ?_
    subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact body_done ⟨by simp only [toDisk, *, Option.map_some, Option.map_none], hm, hn,
      by rintro _ ⟨⟩; exact ⟨hL, hy, hc⟩, by simp [ec], by rintro _ ⟨⟩; exact hl⟩ k₂
  refine body_try (read_list_took s₁ j₁) fun L' _ s₂ ⟨e, hL'⟩ j₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine body_try (read_bytes_took s₂ j₂ L' _ hL') fun y' x' s₃ ⟨ey', hy'⟩ j₃ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine body_try (read_sigs_took s₃ j₃) fun c' _ s₄ ⟨e, hc'⟩ j₄ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine body_try (read_flag_took s₄ j₄) fun b _ t₁ e k₁ => ?_
  subst e; cases b <;>
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Bool.false_eq_true, if_false, if_true, reads_assoc, reads_pure]
  · exact body_done ⟨by simp only [toDisk, *, Option.map_some, Option.map_none], hm, hn,
      by rintro _ ⟨⟩; exact ⟨hL, hy, hc⟩, by rintro _ ⟨⟩; exact ⟨hL', hy', hc'⟩, by simp [el]⟩ k₁
  refine body_try (last_read_took t₁ k₁ _ hm) fun l _ t₂ ⟨e, hl⟩ k₂ => ?_
  subst e; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  exact body_done ⟨by simp only [toDisk, *, Option.map_some], hm, hn,
    by rintro _ ⟨⟩; exact ⟨hL, hy, hc⟩, by rintro _ ⟨⟩; exact ⟨hL', hy', hc'⟩, by rintro _ ⟨⟩; exact hl⟩ k₂

variable {C : Calls} (law : Laws C)
include law
theorem read_head_spec (x : Slice U8) : keygen.disk.Disk.read_head x ⦃ r => Gives r (C.readHead (bytes x.val)) fun a b =>
    toDisk a = b ∧ GoodDisk a ∧ a.named.val = [] ∧ (toParts a.parts = fun _ => none) ∧ a.marked = none ∧
      a.committed = none ∧ a.last = none ⦄ := by
  unfold keygen.disk.Disk.read_head Calls.readHead
  simp only [head_eq, head_fields_eq, bind_tc_ok, lift, parties_eq, draws]
  split
  · rw [if_neg fun g => by have := g.1; simp at this; scalar_tac]; exact (spec_ok _).2 rfl
  have len : 199 ≤ x.val.length := by scalar_tac
  step as ⟨b0, e0⟩
  step as ⟨b1, e1⟩
  step as ⟨b2, e2⟩
  step as ⟨b3, e3⟩
  have er : (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val = number ((bytes x.val).take 4) := by
    rw [u32_from_le, make_val, ← bytes_take, Stateless.four_list (x.val.take 4) (by simp; omega), e0, e1, e2, e3]; simp
  generalize core.num.U32.from_le_bytes _ = rules at er
  rw [← er]
  step as ⟨s, es⟩
  have es : bytes s.val = (bytes x.val).take 135 := by rw [es, ← bytes_take]; simp [List.slice]
  refine spec_bind (head_digest_spec law rules s (by have := congrArg List.length es; simp at this; omega)) fun a ea => ?_
  step as ⟨s2, es2⟩
  have es2 : bytes s2.val = ((bytes x.val).drop 135).take 64 := by rw [es2, ← bytes_drop, ← bytes_take]; simp [List.slice]
  step as ⟨b, eb⟩
  rw [Array.val_to_slice, ea, es, es2] at eb
  split
  swap; · rw [if_neg fun g => ‹¬ b = true› (eb.2 g.2.1)]; exact (spec_ok _).2 rfl
  have at' (k : ℕ) (h : k < x.val.length) : (((bytes x.val)[k]!).val : ℕ) = (x.val[k]).val := by
    rw [getElem!_pos _ _ (by simpa using h)]; simp [bytes]
  step as ⟨me, em⟩
  step as ⟨dr, ed⟩
  step as ⟨lo, el⟩
  have em : ((bytes x.val)[68]!).val = me.val := by rw [at' 68 (by omega), em]
  have ed : ((bytes x.val)[69]!).val = dr.val := by rw [at' 69 (by omega), ed]
  have el : ((bytes x.val)[70]!).val = lo.val := by rw [at' 70 (by omega), el]
  have := size8 me
  rw [em, ed, el]
  split
  · rw [if_neg fun g => by have := g.2.2.1; scalar_tac]; exact (spec_ok _).2 rfl
  split
  · rw [if_neg fun g => by have := g.2.2.2.1; scalar_tac]; exact (spec_ok _).2 rfl
  split
  · rw [if_neg fun g => by have := g.2.2.2.2; scalar_tac]; exact (spec_ok _).2 rfl
  rw [if_pos ⟨by simpa using len, eb.1 ‹_›, by scalar_tac, by scalar_tac, by scalar_tac⟩]
  simp only [keygen.disk.Disk.start, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨s4, e4⟩
  have l4 : s4.val.length = 64 := by rw [e4]; simp [List.slice]; omega
  step as ⟨s5, e5⟩
  step as ⟨s7, e7⟩
  have l7 : s7.val.length = 64 := by rw [e7]; simp [List.slice]; omega
  step as ⟨s8, e8⟩
  have np : toParts (Array.repeat 4#usize none) = fun _ => none := funext fun i => by
    simp only [toParts, Array.repeat_val, List.getElem?_replicate]; split <;> rfl
  refine ⟨?_, ⟨by scalar_tac, by simp, nofun, nofun, nofun⟩, rfl, np, rfl, rfl, rfl⟩
  simp only [toDisk, Disk.start, np, this, Option.map_none, Disk.mk.injEq, true_and, and_true]
  rw [Array.from_slice_val _ _ (by rw [e5]; simpa using l4), Array.from_slice_val _ _ (by rw [e8]; simpa using l7), e5, e8, e4, e7,
    ← bytes_drop, ← bytes_drop, ← bytes_take, ← bytes_take]
  refine ⟨by simp [List.slice], ?_, by simp [List.slice], rfl⟩
  rw [decide_eq_decide, Fin.ext_iff, el, UScalar.eq_equiv]; rfl
theorem disk_head_spec (x : Slice U8) : keygen.disk.Disk.head x ⦃ r =>
    Gives r (C.readHead (bytes x.val)) fun a b => toDisk a = b ∧ GoodDisk a ⦄ := by
  refine spec_mono (read_head_spec law x) fun y g => ?_
  cases y <;> cases e : C.readHead (bytes x.val) <;> rw [e] at g <;> first | exact g | exact ⟨g.1, g.2.1⟩
theorem disk_decode_spec (x : Slice U8) (hx : x.val.length < 2 ^ 48) : keygen.disk.Disk.decode x ⦃ r =>
    Gives r (C.readDisk (bytes x.val)) fun a b => toDisk a = b ∧ GoodDisk a ⦄ := by
  unfold keygen.disk.Disk.decode keygen.disk.Disk.read Calls.readDisk
  refine spec_bind (read_head_spec law x) fun y g => ?_
  cases y <;> cases e : C.readHead (bytes x.val) <;> rw [e] at g
  · exact g.elim
  swap
  · simp only [branch_err, try_err, bind_tc_ok]; exact (spec_ok _).2 g
  swap; · exact g.elim
  rename_i d _
  obtain ⟨rfl, good, h0, h1, em, ec, el⟩ := g
  have next (f : Disk → Except Abort Disk) : Except.ok (toDisk d) >>= f = f (toDisk d) := rfl
  simp only [branch_ok, bind_tc_ok, head_eq, lift, next, bytes_length]
  step as ⟨i, ei⟩
  split
  · rw [if_neg fun g => by have := g.1; scalar_tac]; exact (spec_ok _).2 rfl
  have len : 263 ≤ x.val.length := by scalar_tac
  step as ⟨n, en⟩
  have en : n.val = x.val.length - 64 := by simpa using en
  step as ⟨s, es⟩
  have es : bytes s.val = (bytes x.val).take n.val := by rw [es, ← bytes_take]; simp [List.slice]
  refine spec_bind (disk_digest_spec law d.rules s (by have := congrArg List.length es; simp at this; omega)) fun a ea => ?_
  have : n.val ≤ x.val.length := by omega
  step as ⟨s2, es2⟩
  step as ⟨b, eb⟩
  rw [Array.val_to_slice, ea, es, es2, bytes_drop] at eb
  rw [← en]
  split
  swap; · rw [if_neg fun g => ‹¬ b = true› (eb.2 g.2)]; exact (spec_ok _).2 rfl
  rw [if_pos ⟨len, eb.1 ‹_›⟩]
  step as ⟨s3, es3⟩
  have es3 : bytes s3.val = ((bytes x.val).take n.val).drop 199 := by
    rw [es3, ← bytes_take, ← bytes_drop, List.drop_take]; simp [List.slice]
  refine spec_bind (read_body_spec d s3 good.me h0 h1 em ec el) ?_
  rintro ⟨y, d'⟩ g
  rw [Body, rest_new, es3] at g
  cases y <;> cases e : (toDisk d).readBody.all (((bytes x.val).take n.val).drop 199) <;> rw [e] at g <;>
    first | exact g.elim | exact (spec_ok _).2 g | exact (spec_ok _).2 rfl

end Refine.StatelessKeygen
