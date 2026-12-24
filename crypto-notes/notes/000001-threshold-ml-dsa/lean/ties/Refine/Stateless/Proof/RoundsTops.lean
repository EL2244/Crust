import Refine.Stateless.Proof.RoundsTags
import Refine.Stateless.Proof.RoundsChecks
/-! # The dealt tags and the view of the top masks in the early rounds, and the dealer's MACs on the top masks -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless

variable [nunatak_stateless.Ext] {T : Streams} {k : keys.Keys}
/-- The dealt tags, the view of the top masks and the view. -/
@[reducible] def trio (r : party.Run) := (r.dealer_tags, r.top_view, r.view)
theorem open_bytes_three {F} {r : party.Run} {e} (h : trio r = F) : Part (party.Run.open_bytes r e) fun y => trio y.2 = F := by
  unfold party.Run.open_bytes
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals assumption
omit [nunatak_stateless.Ext] in
theorem receive_dealt_three {F} {r : party.Run} {x} (h : trio r = F) :
    Part (party.Run.receive_dealt r x) fun y => trio y.2 = F := by
  unfold party.Run.receive_dealt
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals assumption
theorem proof_round_three {F} {r : party.Run} (h : trio r = F) :
    Part (party.Run.proof_round r k) fun y => trio y.2 = (F.1, F.2.2, F.2.2) := by
  unfold party.Run.proof_round
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals (subst h; rfl)
theorem dealer_proof_three {F} {r : party.Run} (h : trio r = F) :
    Part (party.Run.dealer_proof r k) fun y => trio y.2 = (F.1, F.2.2, F.2.2) := by
  unfold party.Run.dealer_proof
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals (subst h; rfl)
theorem hear_other_top {F} {r : party.Run} {x} (h : r.top_view = F) :
    Part (party.Run.hear_other r k x) fun y => y.2.top_view = F := by
  unfold party.Run.hear_other
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals assumption
theorem hear_dealer_top {F} {r : party.Run} {x a} (h : r.top_view = F) :
    Part (party.Run.hear_dealer r k x a) fun y => y.2.1.top_view = F := by
  unfold party.Run.hear_dealer
  repeat' first
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals assumption
theorem hear_proofs_top {r : party.Run} {p} : Part (party.Run.hear_proofs r k p) fun y => y.2.top_view = r.top_view := by
  have h : r.top_view = r.top_view := rfl
  generalize hF : r.top_view = F at h ⊢
  replace h := hF
  unfold party.Run.hear_proofs
  repeat' first
    | with_reducible refine Part.use (hear_other_top (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.use (hear_dealer_top (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals assumption
/-- What an evaluator's early round does to the dealt tags and to the view of the top masks. -/
def Tops (r : party.Run) (y : Res (Std.Array Buf 3#usize × Std.Array Bool 3#usize) × party.Run) : Prop :=
  (r.round.val ≠ r.exchanges.val + 1 → y.2.dealer_tags = r.dealer_tags) ∧ (r.round ≠ r.exchanges → y.2.top_view = r.top_view) ∧
    (r.round = r.exchanges → r.exchanges.val ≠ 0 → ∀ o, y.1 = .Ok o → y.2.top_view = r.view)
omit [nunatak_stateless.Ext] in
theorem tops_same {r r' : party.Run} {y} (h : trio r' = trio r)
    (c : r.round ≠ r.exchanges ∨ r.exchanges.val = 0 ∨ ∃ a, y = .Err a) :
    Tops r (y, r') := by
  simp only [trio, Prod.mk.injEq] at h
  refine ⟨fun _ => h.1, fun _ => h.2.1, fun e n o eo => ?_⟩
  rcases c with c | c | ⟨a, rfl⟩
  exacts [absurd e c, absurd c n, nomatch eo]
omit [nunatak_stateless.Ext] in
theorem tops_set {r r' : party.Run} {y} (h : trio r' = ((trio r).1, (trio r).2.2, (trio r).2.2)) (c : r.round = r.exchanges) :
    Tops r (y, r') := by
  simp only [trio, Prod.mk.injEq] at h
  exact ⟨fun _ => h.1, fun n => absurd c n, fun _ _ _ _ => h.2.1⟩
omit [nunatak_stateless.Ext] in
theorem zero_or {x y : Usize} {P : Prop} (h : x = 0#usize) : x ≠ y ∨ y.val = 0 ∨ P := by
  by_cases c : x = y
  · exact .inr (.inl (by rw [← c, h]; rfl))
  · exact .inl c
theorem evaluator_tops {r : party.Run} {p v} (hr : r.round.val ≤ r.exchanges.val + 2) :
    Part (party.Run.evaluator_round r k p v) (Tops r) := by
  have h : trio r = trio r := rfl
  unfold party.Run.evaluator_round
  repeat' first
    | with_reducible refine Part.use (add_part _ _) fun _ _ => ?_
    | with_reducible refine Part.use (verdicts_same _ _ _) fun ⟨_, _⟩ e => ?_; dsimp only at e; subst e
    | with_reducible refine Part.use (open_bytes_three (F := trio r) (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.use (receive_dealt_three (F := trio r) (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.use (proof_round_three (F := trio r) (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.use hear_proofs_top fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals first
    | exact tops_set (by assumption) (le_antisymm ‹_› (not_lt.1 ‹_›))
    | exact tops_same (by assumption) (.inr (.inr ⟨_, rfl⟩))
    | exact tops_same (by assumption) (zero_or ‹_›)
    | exact tops_same (by assumption) (.inl (ne_of_lt ‹_›))
    | exact tops_same rfl (.inl fun e => absurd e.le ‹_›)
    | exact ⟨fun n => absurd (‹r.round = _› ▸ ‹_›) n, fun _ => ‹_›, fun e => absurd e.le ‹_›⟩
    | (exfalso; scalar_tac)
theorem dealer_tops {r : party.Run} {p} : Part (party.Run.dealer_round r k p) fun y => y.2.dealer_tags = r.dealer_tags ∧
    (r.round ≠ r.exchanges → y.2.top_view = r.top_view) := by
  unfold party.Run.dealer_round
  repeat' first
    | with_reducible refine Part.use (dealer_proof_three (F := trio r) rfl) fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.passed ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
  all_goals first
    | exact ⟨rfl, fun _ => rfl⟩
    | exact ⟨congrArg Prod.fst ‹trio _ = _›, fun n => absurd ‹_› n⟩

omit [nunatak_stateless.Ext] in
theorem words_bytes_spec (w : Slice U64) (out : Buf) (h : out.val.length + 8 * w.val.length < 2 ^ 31) :
    link.words_bytes w out ⦃ r => bytes r.val = bytes out.val ++ wordBytes w.val ⦄ := by
  have := usize_big
  unfold link.words_bytes link.words_bytes_loop
  refine index_loop _ (fun i (v : Buf) => v.val.length = out.val.length + 8 * i ∧
    bytes v.val = bytes out.val ++ wordBytes (w.val.take i)) _ _ _ _ (by simp) (by simp [wordBytes]) ?_ ?_
  · rintro i it it' v hi en ⟨hv, ev⟩
    have hi : i.val < w.val.length := by simpa using hi
    simp only [link.words_bytes_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨y, ey⟩
    step with extend_spec v (core.num.U64.to_le_bytes y).to_slice (by simp; omega) as ⟨v', ev'⟩
    refine ⟨_, rfl, by rw [ev']; simp; omega, ?_⟩
    rw [ev', bytes_append, ev, Std.Array.val_to_slice, u64_to_le, List.take_add_one, List.getElem?_eq_getElem hi, ey]
    simp only [wordBytes, List.flatMap_append, Option.toList_some, List.flatMap_singleton, List.append_assoc]
  · rintro it it' v en ⟨-, ev⟩
    simp only [link.words_bytes_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ev⟩
omit [nunatak_stateless.Ext] in
theorem plane_bytes_spec (w : alloc.vec.Vec U64) (m : Usize) (h : 8 * w.val.length < 2 ^ 31) (hm : m.val ≤ 32) :
    party.plane_bytes w m ⦃ r => bytes r.val = wordBytes w.val ⦄ := by
  have := usize_big
  unfold party.plane_bytes
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
  refine spec_bind (words_bytes_spec _ _ (by simpa [alloc.vec.Vec.with_capacity, deref_val] using h)) fun y ly => ?_
  rw [wipe_vec]; exact (spec_ok _).2 (by simpa [alloc.vec.Vec.with_capacity, deref_val] using ly)
/-- The message to evaluator j + 1 holds the MAC on its halves h just before the tags t. -/
def Marked (T : Streams) (k : keys.Keys) (r : party.Run) (P W : Usize) (h : List U64) (m : Buf) : Prop :=
  ∃ x t : List U8, (if (listing r.session).attempts then ∃ u, party.Run.dealer_tags_for r k P W = ok u ∧ t = u.val else t = []) ∧
    bytes m.val = bytes x ++ etaTag T (bytes (k.seeds.val[P.val]!).val) (bytes r.view.val) (wordBytes h) ++ bytes t
omit [nunatak_stateless.Ext] in
theorem index_part {α : Type} [Inhabited α] {N : Usize} (a : Std.Array α N) (i : Usize) :
    Part (Array.index_usize a i) fun x => x = a.val[i.val]! := fun x e => by
  by_cases c : i.val < N.val
  · rw [at_eq a i c] at e; exact (Result.ok_injective e).symm
  · have l : a.val.length = N.val := a.property
    unfold Array.index_usize at e
    rw [show a[i]? = none from by simp; omega] at e
    have := congrArg Result.match e
    simp at this
theorem mac_part (D : Draws T) (s : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) {h : alloc.vec.Vec U64} {x : Buf}
    (ex : party.plane_bytes h 0#usize = ok x) : Part (link.eta_mac s v x.deref) fun m => h.val.length < 2 ^ 20 →
      bytes m.val = etaTag T (bytes s.val) (bytes v.val) (wordBytes h.val) := fun m em l => by
  have a := plane_bytes_spec h 0#usize (by omega) (by simp)
  rw [ex, spec_ok] at a
  have lx : x.val.length = 8 * h.val.length := by
    rw [← bytes_length, a]; simp [wordBytes, List.length_flatMap, Nat.mul_comm]
  have b := eta_mac_spec D s v x.deref (by rw [deref_val]; omega)
  rw [em, spec_ok, deref_val, a] at b
  simpa using b
theorem dealer_proof_macs (D : Draws T) {r : party.Run} : Part (party.Run.dealer_proof r k) fun y => ∀ o, y.1 = .Ok o →
    (∀ h, adder.Adder.eta_of y.2.adder 0#usize = ok h → h.val.length < 2 ^ 20 →
      Marked T k r r.parties.val[1]! r.parties.val[2]! h.val o.1) ∧
    ∀ h, adder.Adder.eta_of y.2.adder 1#usize = ok h → h.val.length < 2 ^ 20 →
      Marked T k r r.parties.val[2]! r.parties.val[1]! h.val o.2 := by
  have same (a : adder.Adder) (i j : Usize) :
    party.Run.dealer_tags_for { r with adder := a, top_view := r.view } k i j = party.Run.dealer_tags_for r k i j := rfl
  unfold party.Run.dealer_proof
  simp only [at_eq r.parties 1#usize (by simp), at_eq r.parties 2#usize (by simp), bind_tc_ok, kind_eq, same, lift, wipe_vec]
  refine Part.bind fun ⟨_, a⟩ _ => Part.pair ?_
  iterate 8 refine Part.bind fun _ _ => ?_
  refine Part.tried (fun val _ => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  iterate 8 refine Part.bind fun _ _ => ?_
  refine Part.bind fun x₁ _ => Part.bind fun x₂ _ => Part.bind fun h₁ e₁ => Part.bind fun b₁ f₁ => Part.bind fun h₂ e₂ =>
    Part.bind fun b₂ f₂ => Part.use (index_part _ _) fun s₁ g₁ => Part.use (mac_part D _ _ f₁) fun m₁ d₁ =>
    Part.use (extend_part _ _) fun y₁ c₁ => Part.use (index_part _ _) fun s₂ g₂ => Part.use (mac_part D _ _ f₂) fun m₂ d₂ =>
    Part.use (extend_part _ _) fun y₂ c₂ => Part.ite (fun c => ?_) fun c => Part.ret ?_
  · refine Part.bind fun t₁ u₁ => Part.bind fun t₂ u₂ => Part.use (extend_part _ _) fun z₁ w₁ =>
      Part.use (extend_part _ _) fun z₂ w₂ => Part.ret ?_
    rintro _ ⟨⟩
    refine ⟨fun h e l => ?_, fun h e l => ?_⟩
    · obtain rfl := Result.ok_injective (e.symm.trans e₁)
      exact ⟨x₁.val, t₁.val, by rw [attempts_eq, if_pos c]; exact ⟨_, u₁, rfl⟩,
        by rw [w₁, c₁, bytes_append, bytes_append, Std.Array.val_to_slice, d₁ l, g₁, deref_val]; rfl⟩
    · obtain rfl := Result.ok_injective (e.symm.trans e₂)
      exact ⟨x₂.val, t₂.val, by rw [attempts_eq, if_pos c]; exact ⟨_, u₂, rfl⟩,
        by rw [w₂, c₂, bytes_append, bytes_append, Std.Array.val_to_slice, d₂ l, g₂, deref_val]; rfl⟩
  · rintro _ ⟨⟩
    refine ⟨fun h e l => ?_, fun h e l => ?_⟩
    · obtain rfl := Result.ok_injective (e.symm.trans e₁)
      exact ⟨x₁.val, [], by rw [attempts_eq, if_neg c],
        by rw [c₁, bytes_append, Std.Array.val_to_slice, d₁ l, g₁]; simp⟩
    · obtain rfl := Result.ok_injective (e.symm.trans e₂)
      exact ⟨x₂.val, [], by rw [attempts_eq, if_neg c],
        by rw [c₂, bytes_append, Std.Array.val_to_slice, d₂ l, g₂]; simp⟩
theorem dealer_macs (D : Draws T) {r : party.Run} {p} (hn : r.round = r.exchanges) :
    Part (party.Run.dealer_round r k p) fun y => ∀ o, y.1 = .Ok o → y.2.top_view = r.view ∧
      (∀ h, adder.Adder.eta_of y.2.adder 0#usize = ok h → h.val.length < 2 ^ 20 →
        Marked T k r r.parties.val[1]! r.parties.val[2]! h.val o.1.val[1]!) ∧
      ∀ h, adder.Adder.eta_of y.2.adder 1#usize = ok h → h.val.length < 2 ^ 20 →
        Marked T k r r.parties.val[2]! r.parties.val[1]! h.val o.1.val[2]! := by
  unfold party.Run.dealer_round
  refine Part.bind fun a _ => ?_
  rw [if_neg (by rw [hn]; exact lt_irrefl _), if_pos hn]
  refine Part.bind fun ⟨y, r₁⟩ ey => Part.pair ?_
  have hy := dealer_proof_macs D (r := { r with adder := a }) _ ey
  have ht := dealer_proof_three (r := { r with adder := a }) rfl _ ey
  refine Part.tried (fun ⟨m₁, m₂⟩ e => ?_) fun _ _ => Part.passed (Part.ret (by rintro o ⟨⟩))
  simp only [Std.uncurry_apply_pair, bind_tc_ok, asserted 2#usize (by simp), asserted 1#usize (by simp), mut_eq _ 2#usize (by simp),
    mut_eq _ 1#usize (by simp), update_eq _ 2#usize _ (by simp), update_eq _ 1#usize _ (by simp)]
  refine Part.ret ?_
  rintro o ⟨⟩
  refine ⟨congrArg (·.2.1) ht, fun h a l => ?_, fun h a l => ?_⟩
  · exact Eq.mp (congrArg (Marked T k r _ _ h.val) (by simp [Std.Array.make])) ((hy _ e).1 h a l)
  · exact Eq.mp (congrArg (Marked T k r _ _ h.val) (by simp [Std.Array.make])) ((hy _ e).2 h a l)

end Refine.Stateless.Round
