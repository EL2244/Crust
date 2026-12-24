import Refine.PingoHelped.Statement.Traces
import Refine.PingoHelped.Proof.Rules
/-! # Sequences of calls on one pool of the code -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Glaze (Runs)

section
variable {C ρ σ α β : Type} {run : C → ρ → Bool → ρ → Prop} {tag : C → Option (ℕ × ℕ)} {Binds : C → ℕ → Prop} {S : ρ → σ → Prop}
  {level : σ → ℕ → ℕ} {top : ℕ}
/-- What one call does to the levels of all blocks. -/
structure Moves (tag : C → Option (ℕ × ℕ)) (Binds : C → ℕ → Prop) (level : σ → ℕ → ℕ) (top : ℕ) (c : C) (r : Bool) (s s' : σ) : Prop where
  up : ∀ b, level s b ≤ level s' b
  reply : r = true → ∀ i b, tag c = some (i, b) → level s b ≤ i ∧ i < level s' b ∧ i < top ∧ (2 ≤ i → 2 ≤ level s b)
  bind : ∀ b, level s b < 2 → 2 ≤ level s' b → top ≤ level s' b ∨ r = true ∧ Binds c b
theorem Plays.under (h : ∀ c p s r p', S p s → run c p r p' → ∃ s', S p' s' ∧ Moves tag Binds level top c r s s') {p l} (t : Plays run p l) :
    ∀ s, S p s → ∀ c, (c, true) ∈ l → ∀ i b, tag c = some (i, b) → level s b ≤ i ∧ i < top := by
  induction t with
  | nil => intro _ _ _ k; cases k
  | cons e _ ih =>
    intro s hs c k i b n
    obtain ⟨s', hs', m⟩ := h _ _ _ _ _ hs e
    rcases List.mem_cons.1 k with k | k
    · cases k; exact ⟨(m.reply rfl i b n).1, (m.reply rfl i b n).2.2.1⟩
    · exact ⟨(m.up b).trans (ih s' hs' c k i b n).1, (ih s' hs' c k i b n).2⟩
theorem Plays.single (h : ∀ c p s r p', S p s → run c p r p' → ∃ s', S p' s' ∧ Moves tag Binds level top c r s s') {p l} (t : Plays run p l) :
    ∀ s, S p s → Single tag l := by
  induction t with
  | nil => intro _ _; simp [Single]
  | @cons c p r p' l e t ih =>
    intro s hs
    obtain ⟨s', hs', m⟩ := h _ _ _ _ _ hs e
    have rest := ih s' hs'
    unfold Single at rest ⊢
    cases r
    · simpa using rest
    rcases n : tag c with _ | ⟨i, b⟩
    · simpa [n] using rest
    simp only [List.filter_cons, if_true, List.filterMap_cons, n, List.nodup_cons]
    refine ⟨fun k => ?_, rest⟩
    obtain ⟨⟨d, r⟩, k, n'⟩ := List.mem_filterMap.1 k
    obtain ⟨k, hr⟩ := List.mem_filter.1 k
    obtain rfl : r = true := hr
    have := (t.under h s' hs' d k i b n').1
    have := (m.reply rfl i b n).2.1
    omega
theorem Plays.after (h : ∀ c p s r p', S p s → run c p r p' → ∃ s', S p' s' ∧ Moves tag Binds level top c r s s') {p l} (t : Plays run p l)
    (s) (hs : S p s) (low : ∀ b, level s b < 2) : After tag Binds l := by
  intro l₁ c l₂ i b e n hi
  replace low := low b
  subst e
  induction l₁ generalizing p s with
  | nil =>
    cases t with
    | cons e _ =>
      obtain ⟨s', -, m⟩ := h _ _ _ _ _ hs e
      have := (m.reply rfl i b n).2.2.2 hi
      omega
  | cons y l₁ ih =>
    cases t with
    | cons e t =>
      obtain ⟨s', hs', m⟩ := h _ _ _ _ _ hs e
      by_cases k : level s' b < 2
      · obtain ⟨d, hd, hb⟩ := ih s' hs' k t
        exact ⟨d, List.mem_cons_of_mem _ hd, hb⟩
      rcases m.bind b low (by omega) with k' | ⟨rfl, hb⟩
      · have := t.under h s' hs' c (by simp) i b n
        omega
      · exact ⟨_, List.mem_cons_self, hb⟩
theorem marked_ok {x : Result (core.result.Result α Abort × ρ)} {y : Option (Except Abort β × σ)} {R : α → β → Prop} {r p'}
    (h : Runs x y fun r y => Res R r.1 y.1 ∧ S r.2 y.2) (e : marked x r p') : ∃ z s', y = some (z, s') ∧ S p' s' ∧ r = z.isOk := by
  obtain ⟨a, rfl, rfl⟩ := e
  rcases y with _ | ⟨z, s'⟩
  · exact (ok_not_div h).elim
  · obtain ⟨h1, h2⟩ := (spec_ok _).1 h
    refine ⟨z, s', rfl, h2, ?_⟩
    cases a <;> cases z <;> first | exact h1.elim | rfl
theorem Yields.mapM {γ : Type} {f : γ → P β} {Q : β → Prop} (h : ∀ a, Yields (f a) Q) : ∀ l : List γ, Yields (l.mapM f) fun r => ∀ y ∈ r, Q y
  | [] => by rw [List.mapM_nil]; exact .pure (by simp)
  | a :: l => by
    rw [List.mapM_cons]
    exact .then (h a) fun y hy => .then (Yields.mapM h l) fun r hr => .pure (by simpa using ⟨hy, hr⟩)
theorem at_or {γ : Type} [Inhabited γ] {Q : γ → Prop} {l : List γ} (h : ∀ y ∈ l, Q y) (d : Q default) (b : ℕ) : Q l[b]! := by
  by_cases k : b < l.length
  · rw [getElem!_pos l b k]; exact h _ (List.getElem_mem k)
  · rw [getElem!_neg l b k]; exact d
theorem at_set {γ : Type} [Inhabited γ] (l : List γ) (i j : ℕ) (x : γ) : (l.set i x)[j]! = if i = j ∧ i < l.length then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> first | rfl | omega | simp_all
end

variable {Γ : Family}
/-- The rank of a block, zero before Roots and five after the end of the pool. -/
def level : Stage → ℕ → ℕ
  | .named .., _ | .coins .., _ => 0
  | .rooted x _, b | .tossed x .., b | .ready x .., b => (x.blocks[b]!).rank
  | .ended, _ => 5
theorem rank_le (y : Block) : y.rank ≤ 5 := by cases y <;> simp [Block.rank]
theorem level_le (s b) : level s b ≤ 5 := by cases s <;> simp [level, rank_le]
/-- A call that names no block and leaves each level, or lifts it from zero to zero or five. -/
theorem Moves.quiet {B c r s s'} (n : Move.tag c = none) (h : ∀ b, level s' b = level s b ∨ level s' b = 5) :
    Moves Move.tag B level 5 c r s s' :=
  ⟨fun b => by have := level_le s b; rcases h b with h | h <;> omega, fun _ i b k => by (rw [n] at k; cases k),
    fun b _ _ => by rcases h b with h | h <;> omega⟩
theorem pooled {f x s z s'} (h : Yields (f s) fun r => ∀ b, level r.2 b = level s b ∨ level r.2 b = 5) (e : Refine.Pingo.Signer.pooling f x s = some (z, s')) :
    ∀ b, level s' b = level s b ∨ level s' b = 5 := by
  obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
  rcases y with _ | y <;> cases e2
  · exact fun _ => .inr rfl
  · exact h _ _ e1
theorem planted (K : Signer Γ) (O pid c u) : Yields (K.plant O pid c u) fun r => ∀ b, level r.2 b = 0 ∨ level r.2 b = 5 := by
  unfold Signer.plant
  refine .bind fun _ => .then (Yields.mapM (Q := fun y => y.2.rank = 0) (fun b => ?_) _) fun y hy => .pure fun b => ?_
  · split <;> repeat' first | exact .pure rfl | refine .bind fun _ => ?_
  · exact at_or (Q := fun y : Block => y.rank = 0 ∨ y.rank = 5) (by simpa using fun _ _ k => .inl (hy _ k)) (.inr rfl) b
/-- A step of a block, by Once and Roles. -/
theorem blocked (K : Signer Γ) (O u a own) {B : Move → ℕ → Prop} {c} {x : Slice U8} {i f s z s'} (hf : f ∈ (K.steps O u a own)[i]?)
    (n : Move.tag c = some (i, blockOf x)) (e : Refine.Pingo.blocking f (bytes x.val) s = some (z, s'))
    (hb : i = 1 → K.Admits (approversOf x) ∧ (approversOf x).testBit (K.party K.j) = a → B c (blockOf x)) :
    Moves Move.tag B level 5 c z.isOk s s' := by
  have same (k : ¬ z.isOk) : Moves Move.tag B level 5 c z.isOk s s := ⟨fun _ => le_rfl, fun r => absurd r k, fun _ _ _ => by omega⟩
  cases s <;> try (cases e; exact same (by simp [Except.isOk, Except.toBool]))
  rename_i y tr m
  have hi : i < 5 := by have := (List.getElem?_eq_some_iff.1 hf).1; simpa [Signer.steps] using this
  rcases (once Γ K O u a own y tr m _ z s').1 i f hf e with ⟨rfl, -, k⟩ | ⟨w, rfl, k⟩
  · exact same k
  simp only [show number ((bytes x.val).take 2) = blockOf x from rfl] at *
  have lv (b) : level (.ready { y with blocks := y.blocks.set (blockOf x) w } tr m) b =
      if blockOf x = b ∧ blockOf x < y.blocks.length then w.rank else (y.blocks[b]!).rank := by
    simp only [level, at_set]; split <;> rfl
  by_cases ok : z.isOk
  swap
  · rw [if_neg ok] at k; subst k
    refine ⟨fun b => ?_, fun r => absurd r ok, fun b h1 h2 => .inl ?_⟩
    · rw [lv]; split <;> [exact rank_le _; exact le_rfl]
    · rw [lv] at h2 ⊢; split <;> [exact le_rfl; (rw [if_neg ‹_›] at h2; simp only [level] at h1; omega)]
  rw [if_pos ok] at k
  change (y.blocks[blockOf x]!).rank ≤ i ∧ _ at k
  have inside : blockOf x < y.blocks.length := by
    by_contra c; rw [getElem!_neg y.blocks _ c] at k; have : (default : Block).rank = 5 := rfl; omega
  obtain ⟨v, ev, rfl⟩ : ∃ v, (f y tr m (blockOf x) y.blocks[blockOf x]! ((bytes x.val).drop 2)).run = some (.ok v) ∧ w = v.1.2 := by
    simp only [Refine.Pingo.blocking] at e
    split_ifs at e
    · cases (Prod.mk.inj (Option.some.inj e)).1; cases ok
    · cases (Prod.mk.inj (Option.some.inj e)).1; cases ok
    obtain ⟨v, e1, e2⟩ := Option.map_eq_some_iff.1 e
    rcases v with _ | v
    · cases (Prod.mk.inj e2).1; cases ok
    refine ⟨v, e1, ?_⟩
    have : (y.blocks.set (blockOf x) v.1.2)[blockOf x]! = (y.blocks.set (blockOf x) w)[blockOf x]! :=
      congrArg (fun s : Except Abort Bytes × Stage => match s.2 with | .ready q .. => q.blocks[blockOf x]! | _ => default) e2
    rw [at_set, at_set, if_pos ⟨rfl, inside⟩, if_pos ⟨rfl, inside⟩] at this
    exact this.symm
  have R := roles Γ K O y tr m (blockOf x) y.blocks[blockOf x]! ((bytes x.val).drop 2) v
  have facts : (2 ≤ i → 2 ≤ (y.blocks[blockOf x]!).rank) ∧ (i = 0 → v.1.2.rank = 1) ∧ (i = 1 → B c (blockOf x)) := by
    rcases i with _ | _ | _ | _ | _ | i <;> cases hf
    · obtain ⟨-, _, _, _, _, -, h⟩ := R.2.1 _ ev; rw [h]; exact ⟨by omega, fun _ => rfl, by omega⟩
    · have h := R.1 _ _ ev; exact ⟨by omega, by omega, fun _ => hb rfl ⟨h.1, h.2.1⟩⟩
    · obtain ⟨_, _, _, _, _, _, _, _, h, -⟩ := R.2.2.1 _ ev; rw [h]; exact ⟨fun _ => le_rfl, by omega, by omega⟩
    · obtain ⟨_, _, _, _, _, h, -⟩ := R.2.2.2.1 ev; rw [h]; exact ⟨fun _ => by simp [Block.rank], by omega, by omega⟩
    · rcases R.2.2.2.2 ev with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact ⟨fun _ => by simp [Block.rank], by omega, by omega⟩
  refine ⟨fun b => ?_, fun _ j b e => ?_, fun b h1 h2 => ?_⟩
  · rw [lv]; split
    · rename_i h; rw [← h.1]; simp only [level]; omega
    · exact le_rfl
  · rw [n] at e; cases e
    rw [lv, if_pos ⟨rfl, inside⟩]
    exact ⟨k.1, k.2, hi, facts.1⟩
  · rw [lv] at h2
    split at h2
    · rename_i h; obtain ⟨rfl, -⟩ := h
      simp only [level] at h1
      exact .inr ⟨ok, facts.2.2 (by have := facts.1; have := facts.2.1; omega)⟩
    · simp only [level] at h1; omega

theorem traces_of (refines : Refines) : Traces := by
  intro _ hw Γ key K O live hk hm request most fresh p out l e t
  obtain ⟨St, h0, h⟩ := refines hw Γ key K O live hk hm
  have h0 := h0 request most fresh
  rw [e] at h0
  rcases q : (K.opens (most.blocks.val, most.attempts.val) (bytes fresh.val) (bytes request.val)).run with _ | _ | y <;> rw [q] at h0
  · exact (ok_not_div h0).elim
  · exact ((spec_ok _).1 h0).elim
  have hs := ((spec_ok _).1 h0).2
  have low : ∀ b, level y.1.2.2 b < 2 := by
    refine (?_ : Yields (K.opens _ _) fun r => ∀ b, level r.2.2 b < 2) _ _ q
    unfold Signer.opens
    repeat' first | exact .pure fun _ => Nat.zero_lt_two | refine .bind fun _ => ?_
  suffices step : ∀ c p s r p', St y.1.2.1 p s → Move.run c p r p' → ∃ s', St y.1.2.1 p' s' ∧
      Moves Move.tag (Move.Binds (bytes key.val.group.val.did.val) K) level 5 c r s s' from ⟨t.single step _ hs, t.after step _ hs low⟩
  intro c p s r p' hs e
  obtain ⟨h1, h2, -⟩ := h _ p s hs
  set K' : Signer Γ := { K with blocks := y.1.2.1.1, size := y.1.2.1.2 }
  cases c
  case start x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).1 e
    refine ⟨s', hs', .quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Refine.Pingo.Signer.start; repeat' first | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_)
  case coins x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.1 e
    refine ⟨s', hs', .quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Refine.Pingo.Signer.coins; repeat' first | exact .throw | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_ | split)
  case toss x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.1 e
    refine ⟨s', hs', .quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Signer.toss; repeat' first | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_)
  case ready x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.1 e
    refine ⟨s', hs', .quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Refine.Pingo.Signer.ready; repeat' first | exact .pure fun _ => .inl rfl | refine .bind fun _ => ?_)
  case roots x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 x).2.2.2.2.1 u).1 e
    refine ⟨s', hs', .quiet rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | (unfold Signer.roots; repeat' first | exact .throw | exact planted _ _ _ _ _ | refine .bind fun _ => ?_ | split)
  case commit x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 x).2.2.2.2.1 u).2.1 e
    exact ⟨s', hs', blocked K' O (bytes u.val) false none (i := 0) rfl rfl q (by omega)⟩
  case score x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 x).2.2.2.2.1 u).2.2 e
    exact ⟨s', hs', blocked K' O (bytes u.val) false none (i := 2) rfl rfl q (by omega)⟩
  case approve x a =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 x).2.2.2.2.2.1 a) e
    refine ⟨s', hs', ?_⟩
    simp only [Refine.Pingo.described, Signer.approve] at q
    split_ifs at q with d f
    · exact blocked K' O [] true _ (i := 1) rfl rfl q fun _ k => ⟨rfl, k.1, k.2, d, f⟩
    all_goals cases q; exact ⟨fun _ => le_rfl, fun r => (by cases r), fun _ _ _ => by omega⟩
  case help x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.2.2.1 e
    exact ⟨s', hs', blocked K' O [] false none (i := 1) rfl rfl q fun _ k => ⟨rfl, k.1, k.2⟩⟩
  case prove x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.2.2.2.1 e
    exact ⟨s', hs', blocked K' O [] false none (i := 3) rfl rfl q (by omega)⟩
  case answer x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.2.2.2.2 e
    exact ⟨s', hs', blocked K' O [] false none (i := 4) rfl rfl q (by omega)⟩
  case ahead b =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (y := some (Refine.Pingo.ahead b.val s)) (R := fun _ _ => True) (h2 b).1 e
    refine ⟨s', hs', .quiet rfl fun a => .inl ?_⟩
    obtain rfl : s' = (Refine.Pingo.ahead b.val s).2 := by cases q' : Refine.Pingo.ahead b.val s; rw [q'] at q; cases q; rfl
    cases s <;> simp only [Refine.Pingo.ahead] <;> (try split) <;> rfl
  case close b =>
    obtain ⟨e, rfl⟩ := e
    have hs' := (h2 b).2
    rw [e, spec_ok] at hs'
    refine ⟨_, hs', .quiet rfl fun a => ?_⟩
    cases s <;> try exact .inl rfl
    simp only [Refine.Pingo.close, level, at_set]
    split <;> [exact .inr rfl; exact .inl rfl]

end Refine.PingoHelped
