import Refine.PingoHelped.Statement.DealtTraces
import Refine.PingoHelped.Proof.Traces
import Refine.PingoHelped.Proof.Dealt.Rules
/-! # Sequences of calls on one pool of the code, on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Glaze (Runs)

/-- The rank of a block, zero before Roots and five after the end of the pool. -/
def height : Stage → ℕ → ℕ
  | .named .., _ | .coins .., _ => 0
  | .rooted x _, b | .tossed x _, b | .linked x .., b | .ready x .., b => (x.blocks[b]!).rank
  | .ended, _ => 5
theorem rank_le (y : Block) : y.rank ≤ 5 := by cases y <;> simp [Block.rank]
theorem height_le (s b) : height s b ≤ 5 := by cases s <;> simp [height, rank_le]
theorem quiet {B c r s s'} (n : Move.tag c = none) (h : ∀ b, height s' b = height s b ∨ height s' b = 5) : Moves Move.tag B height 5 c r s s' :=
  ⟨fun b => by have := height_le s b; rcases h b with h | h <;> omega, fun _ i b k => by (rw [n] at k; cases k),
    fun b _ _ => by rcases h b with h | h <;> omega⟩
theorem pooled {f x s z s'} (h : Yields (f s) fun r => ∀ b, height r.2 b = height s b ∨ height r.2 b = 5) (e : Signer.pooling f x s = some (z, s')) :
    ∀ b, height s' b = height s b ∨ height s' b = 5 := by
  obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
  rcases y with _ | y <;> cases e2
  · exact fun _ => .inr rfl
  · exact h _ _ e1
theorem planted (S : Signer) (O pid c u v) : Yields (S.plant O pid c u v) fun r => ∀ b, height r.2 b = 0 ∨ height r.2 b = 5 := by
  unfold Signer.plant
  refine .then (Yields.mapM (Q := fun y => y.2.rank = 0) (fun b => ?_) _) fun y hy => .bind fun _ => .pure fun b => ?_
  · repeat' first | exact .pure rfl | refine .bind fun _ => ?_
  · exact at_or (Q := fun y : Block => y.rank = 0 ∨ y.rank = 5) (by simpa using fun _ _ k => .inl (hy _ k)) (.inr rfl) b
/-- A step of a block, by Once and Roles. -/
theorem blocked (S : Signer) (O u a own) {B : Move → ℕ → Prop} {c} {x : Slice U8} {i f s z s'} (hf : f ∈ (S.steps O u a own)[i]?)
    (n : Move.tag c = some (i, blockOf x)) (e : S.blocking f (bytes x.val) s = some (z, s'))
    (hb : i = 1 → S.Admits (approversOf x) ∧ (approversOf x).testBit S.j = a → B c (blockOf x)) :
    Moves Move.tag B height 5 c z.isOk s s' := by
  have same (k : ¬ z.isOk) : Moves Move.tag B height 5 c z.isOk s s := ⟨fun _ => le_rfl, fun r => absurd r k, fun _ _ _ => by omega⟩
  cases s <;> try (cases e; exact same (by simp [Except.isOk, Except.toBool]))
  rename_i y tr l v
  have hi : i < 5 := by have := (List.getElem?_eq_some_iff.1 hf).1; simpa [Signer.steps] using this
  rcases (once S O u a own y tr l v _).1 z s' i f hf e with ⟨rfl, -, k⟩ | ⟨w, hs, k⟩
  · exact same k
  have lv (b) : height s' b = if blockOf x = b ∧ blockOf x < y.blocks.length then w.rank else (y.blocks[b]!).rank := by
    have : height s' b = ((y.blocks.set (blockOf x) w)[b]!).rank := by rw [hs]; split <;> rfl
    rw [this, at_set]; split <;> rfl
  by_cases ok : z.isOk
  swap
  · rw [if_neg ok] at k; subst k
    refine ⟨fun b => ?_, fun r => absurd r ok, fun b h1 h2 => .inl ?_⟩
    · rw [lv]; split <;> [exact rank_le _; exact le_rfl]
    · rw [lv] at h2 ⊢; split <;> [exact le_rfl; (rw [if_neg ‹_›] at h2; simp only [height] at h1; omega)]
  rw [if_pos ok] at k
  change (y.blocks[blockOf x]!).rank = i ∧ _ at k
  have inside : blockOf x < y.blocks.length := by
    by_contra c; rw [getElem!_neg y.blocks _ c] at k; have : (default : Block).rank = 5 := rfl; omega
  have bound : i = 1 → B c (blockOf x) := by
    rintro rfl
    cases hf
    simp only [Signer.blocking] at e
    split_ifs at e
    · cases (Prod.mk.inj (Option.some.inj e)).1; cases ok
    · cases (Prod.mk.inj (Option.some.inj e)).1; cases ok
    obtain ⟨r, e1, e2⟩ := Option.map_eq_some_iff.1 e
    rcases r with _ | r
    · cases (Prod.mk.inj e2).1; cases ok
    have h := (roles S O y tr l _ _ _ r).1 _ _ e1
    exact hb rfl ⟨h.1, h.2.1⟩
  refine ⟨fun b => ?_, fun _ j b e => ?_, fun b h1 h2 => ?_⟩
  · rw [lv]; split
    · rename_i h; rw [← h.1]; simp only [height]; omega
    · exact le_rfl
  · rw [n] at e; cases e
    rw [lv, if_pos ⟨rfl, inside⟩]
    simp only [height]; omega
  · rw [lv] at h2
    split at h2
    · rename_i h; obtain ⟨rfl, -⟩ := h
      simp only [height] at h1
      exact .inr ⟨ok, bound (by omega)⟩
    · simp only [height] at h1; omega

theorem traces_of (h : Opens' ∧ Coins ∧ Roots ∧ Tosses ∧ Links ∧ Readies ∧ Closes ∧ Commits ∧ Reveals ∧ Scores ∧ Proves ∧ Answers) : Traces := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  intro _ hw key S O live hk hm request most fresh p out l e t
  have h0 := h0 hw key S O live request most fresh hk
  rw [e] at h0
  rcases q : (Signer.opens (most.blocks.val, most.attempts.val) (bytes fresh.val) (bytes request.val)).run with _ | _ | y <;> rw [q] at h0
  · exact (ok_not_div h0).elim
  · exact ((spec_ok _).1 h0).elim
  have hs := ((spec_ok _).1 h0).2
  have low : ∀ b, height y.1.2.2 b < 2 := by
    refine (?_ : Yields (Signer.opens _ _) fun r => ∀ b, height r.2.2 b < 2) _ _ q
    unfold Signer.opens
    repeat' first | exact .pure fun _ => Nat.zero_lt_two | refine .bind fun _ => ?_
  set S' : Signer := { S with blocks := y.1.2.1.1, size := y.1.2.1.2 }
  have hk' : IsKey key.val S' := ⟨⟨hk.group.row, hk.group.plan, hk.group.names, hk.group.approvers⟩, hk.place, hk.pairs, hk.turn⟩
  suffices step : ∀ c p s r p', Stands S' O live key.val p s → Move.run c p r p' → ∃ s', Stands S' O live key.val p' s' ∧
      Moves Move.tag (Move.Binds (bytes key.val.group.val.did.val) S) height 5 c r s s' from ⟨t.single step _ hs, t.after step _ hs low⟩
  intro c p s r p' hs e
  cases c
  case start x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 hw _ _ _ _ p s x hk' hm hs).1 e
    refine ⟨s', hs', quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Signer.start; repeat' first | exact .throw | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_ | split)
  case coins x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 hw _ _ _ _ p s x hk' hm hs).2.1 u) e
    refine ⟨s', hs', quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Signer.coins; repeat' first | exact .throw | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_ | split)
  case roots x u v =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h2 hw _ _ _ _ p s x hk' hm hs u v) e
    refine ⟨s', hs', quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Signer.roots; repeat' first | exact .throw | exact planted _ _ _ _ _ _ | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_ | split)
  case toss x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h3 hw _ _ _ _ p s x hk' hm hs) e
    refine ⟨s', hs', quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Signer.toss; repeat' first | exact .throw | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_ | split)
  case link x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h4 hw _ _ _ _ p s x hk' hm hs u) e
    refine ⟨s', hs', quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Signer.link; repeat' first | exact .throw | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_ | split)
  case ready x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h5 hw _ _ _ _ p s x hk' hm hs) e
    refine ⟨s', hs', quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Signer.ready; repeat' first | exact .throw | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_ | split)
  case commit x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h7 hw _ _ _ _ p s x hk' hm hs u) e
    exact ⟨s', hs', blocked S' O (bytes u.val) false none (i := 0) rfl rfl q (by omega)⟩
  case approve x a =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h8 hw _ _ _ _ p s x hk' hm hs).1 a) e
    refine ⟨s', hs', ?_⟩
    simp only [Refine.Pingo.described, Signer.approve, hs.1] at q
    split_ifs at q with d f
    · exact blocked S' O [] true _ (i := 1) rfl rfl q fun _ k => ⟨rfl, k.1, k.2, d, f⟩
    all_goals cases q; exact ⟨fun _ => le_rfl, fun r => (by cases r), fun _ _ _ => by omega⟩
  case help x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h8 hw _ _ _ _ p s x hk' hm hs).2 e
    exact ⟨s', hs', blocked S' O [] false none (i := 1) rfl rfl q fun _ k => ⟨rfl, k.1, k.2⟩⟩
  case score x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h9 hw _ _ _ _ p s x hk' hm hs u) e
    exact ⟨s', hs', blocked S' O (bytes u.val) false none (i := 2) rfl rfl q (by omega)⟩
  case prove x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h10 hw _ _ _ _ p s x hk' hm hs u) e
    exact ⟨s', hs', blocked S' O (bytes u.val) false none (i := 3) rfl rfl q (by omega)⟩
  case answer x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h11 hw _ _ _ _ p s x hk' hm hs) e
    exact ⟨s', hs', blocked S' O [] false none (i := 4) rfl rfl q (by omega)⟩
  case ahead b =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h6 hw _ _ _ _ p s request hk' hm hs b).1 e
    refine ⟨s', hs', quiet rfl fun a => .inl ?_⟩
    cases s <;> try (cases q; rfl)
    obtain ⟨w, k⟩ := (once S' O [] false none _ _ _ _ []).2.1 _ _ q
    cases k; rfl
  case close b =>
    obtain ⟨e, rfl⟩ := e
    have hs' := (h6 hw _ _ _ _ p s request hk' hm hs b).2
    rw [e, spec_ok] at hs'
    refine ⟨_, hs', quiet rfl fun a => ?_⟩
    cases s <;> try exact .inl rfl
    simp only [Signer.close]
    split
    · simp only [Signer.forget, height, at_set]
      split <;> [exact .inr rfl; exact .inl rfl]
    · exact .inl rfl

end Refine.PingoHelped.Dealt
