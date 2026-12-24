import Refine.PingoHelped.Statement.AheadTraces
import Refine.PingoHelped.Proof.Traces
import Refine.PingoHelped.Proof.Ahead.Rules
import Refine.PingoHelped.Proof.Ahead.Turns
import Refine.PingoHelped.Proof.Draws
import Refine.PingoHelped.Proof.Low.EngineModel
import Refine.Pingo.Proof.Engine.Exists
/-! # Helpers ahead: sequences of calls on one pool of the code -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Glaze (Runs)
variable {Γ : Family}

/-- The rank of a block, zero before Roots and eight after the end of the pool. -/
def height : Stage → ℕ → ℕ
  | .named .., _ | .engines .., _ => 0
  | .rooted x _, b | .tossed x .., b => (x.blocks[b]!).rank
  | .echoed r, b | .ready r, b => (r.x.blocks[b]!).rank
  | .ended, _ => 8
def mark (x : Pool) (n : ℕ) : ℕ := if x.series[n]! = none then 1 else 0
/-- One for a spent series. -/
def spent : Stage → ℕ → ℕ
  | .named .., _ | .engines .., _ => 0
  | .rooted x _, n | .tossed x .., n => mark x n
  | .echoed r, n | .ready r, n => mark r.x n
  | .ended, _ => 1
theorem rank_le (y : Block) : y.rank ≤ 8 := by cases y <;> simp [Block.rank]
theorem height_le (s b) : height s b ≤ 8 := by cases s <;> simp [height, rank_le]
theorem mark_le (x n) : mark x n ≤ 1 := by unfold mark; split <;> omega
theorem spent_le (s n) : spent s n ≤ 1 := by cases s <;> simp [spent, mark_le]
theorem mark_mono {x x' : Pool} {n} (h : x.series[n]! = none → x'.series[n]! = none) : mark x n ≤ mark x' n := by
  unfold mark; split <;> [rw [if_pos (h ‹_›)]; omega]
/-- Both records of a call. -/
def Both (B : Move → ℕ → Prop) (m : ℕ) (c : Move) (r : Bool) (s s' : Stage) : Prop :=
  Moves Move.tag B height 8 c r s s' ∧ Moves (Move.series m) (fun _ _ => False) spent 1 c r s s'
def Calm (s s' : Stage) : Prop := (∀ b, height s' b = height s b ∨ height s' b = 8) ∧ ∀ n, spent s n ≤ spent s' n
theorem quiet {B m c r s s'} (n : Move.tag c = none) (n' : Move.series m c = none) (h : Calm s s') : Both B m c r s s' :=
  ⟨⟨fun b => by have := height_le s b; rcases h.1 b with h | h <;> omega, fun _ i b k => by (rw [n] at k; cases k),
    fun b _ _ => by rcases h.1 b with h | h <;> omega⟩,
    h.2, fun _ i b k => by (rw [n'] at k; cases k), fun b _ _ => by have := spent_le s' b; omega⟩
theorem still {B m c r s} (k : r = false) : Both B m c r s s :=
  ⟨⟨fun _ => le_rfl, fun r => by simp [k] at r, fun _ _ _ => by omega⟩, fun _ => le_rfl, fun r => by simp [k] at r, fun _ _ _ => by omega⟩
theorem pooled {f x s z s'} (h : Yields (f s) fun r => Calm s r.2) (e : Holder.pooling f x s = some (z, s')) : Calm s s' := by
  obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
  rcases y with _ | y <;> cases e2
  · exact ⟨fun _ => .inr rfl, fun _ => spent_le _ _⟩
  · exact h _ _ e1
theorem rooted (H : Holder Γ) (O u pid n c w) : Yields (H.roots O u (.engines pid n c w)) fun r => Calm (.engines pid n c w) r.2 := by
  unfold Holder.roots
  refine .bind fun _ => ?_
  split
  · split
    · refine .bind fun _ => .bind fun _ => .bind fun _ => .pure ⟨fun b => ?_, fun _ => Nat.zero_le _⟩
      exact at_or (Q := fun y : Block => y.rank = 0 ∨ y.rank = 8) (fun y hy => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact .inl rfl) (.inr rfl) b
    · exact .pure ⟨fun _ => .inr rfl, fun _ => Nat.zero_le _⟩
  · exact .throw
/-- A step of a block, by Once, InTurn, Next and Spends. -/
theorem blocked (H : Holder Γ) (O u own) {B : Move → ℕ → Prop} {c} {x : Slice U8} {i f s z s'} (hf : f ∈ (H.steps O u own)[i]?)
    (n : Move.tag c = some (i, blockOf x)) (n' : Move.series H.Z.blocks c = if i = 3 then some (0, blockOf x / H.Z.blocks) else none)
    (e : f (bytes x.val) s = some (z, s')) (hb : i = 1 → B c (blockOf x)) : Both B H.Z.blocks c z.isOk s s' := by
  have hi : i < 8 := by have := (List.getElem?_eq_some_iff.1 hf).1; simpa [Holder.steps] using this
  by_cases rd : ∃ r, s = .ready r
  swap
  · have : z = .error .Refused ∧ s' = s := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> cases hf <;> cases s <;> first | exact absurd ⟨_, rfl⟩ rd | (cases e; exact ⟨rfl, rfl⟩)
    obtain ⟨rfl, rfl⟩ := this
    exact still rfl
  obtain ⟨r, rfl⟩ := rd
  obtain ⟨r', rfl, k, others, keep⟩ := once Γ H O u own r _ z s' i f hf e
  change ∀ a ≠ blockOf x, _ at others
  have turn := inTurn Γ H O u own r _ z _ i f hf e
  have nxt := next Γ H O u own r _ z _ i f hf e
  have own' : (r.x.blocks[blockOf x]!).rank ≤ (r'.x.blocks[blockOf x]!).rank ∧ (¬ z.isOk → r' = r ∨ (r'.x.blocks[blockOf x]!).rank = 8) := by
    rcases k with ⟨rfl, -, -⟩ | k
    · exact ⟨le_rfl, fun _ => .inl rfl⟩
    split at k
    · exact ⟨(k.1.trans k.2.le :), fun c => absurd ‹_› c⟩
    · have k : r'.x.blocks[blockOf x]! = .used := k
      rw [k]; exact ⟨rank_le _, fun _ => .inr rfl⟩
  have ranks (ok : z.isOk) : ((r.x.blocks[blockOf x]!).rank = i ∨ i = 6 ∧ (r.x.blocks[blockOf x]!).rank = 4) ∧ (r'.x.blocks[blockOf x]!).rank = i + 1 := by
    obtain ⟨-, _, q, h⟩ := nxt ok
    cases q
    exact ⟨(turn ok).imp_right fun h => ⟨h.1, h.2.2⟩, h⟩
  refine ⟨⟨fun b => ?_, fun ok j b e => ?_, fun b h1 h2 => ?_⟩, fun a => mark_mono (keep a), fun ok j a q => ?_, fun a _ h => ?_⟩
  · simp only [height]
    by_cases q : b = blockOf x
    · rw [q]; exact own'.1
    · rcases others b q with h | h <;> rw [h]
      exact rank_le _
  · rw [n] at e; cases e
    have := ranks ok
    simp only [height]; omega
  · simp only [height] at h1 h2 ⊢
    by_cases q : b = blockOf x
    · subst q
      by_cases ok : z.isOk
      · have := ranks ok
        exact .inr ⟨ok, hb (by omega)⟩
      · rcases own'.2 ok with rfl | h <;> [omega; exact .inl h.ge]
    · rcases others b q with h | h <;> rw [h] at h2 ⊢
      · omega
      · exact .inl le_rfl
  · rw [n'] at q
    split at q <;> cases q
    subst_vars
    cases hf
    have sp := spends Γ H O r r' _ z e
    have := sp.2 (nxt ok).1 (by have := (ranks ok).1; change (r.x.blocks[blockOf x]!).rank = 3; omega)
    have m0 : mark r.x (blockOf x / H.Z.blocks) = 0 := if_neg (sp.1 ok)
    have m1 : mark r'.x (blockOf x / H.Z.blocks) = 1 := if_pos this.1
    simp only [spent, m0, m1]
    omega
  · have := spent_le (.ready r') a; omega

theorem needed (c : Prop) (e) : Yields (need c e) fun _ => c := fun s r h => by
  rw [run_need] at h; split at h <;> cases h; assumption

theorem traces_of (refines : Refines) : Traces := by
  intro _ hw Γ key K O live hk hm hb request most fresh p out e
  obtain ⟨τ, π, counts⟩ : ∃ (τ : Tower) (π : Places Γ.row.T τ.E), ∀ j, π.x j = τ.byte (j + 1) := by
    obtain ⟨τ⟩ := Refine.Pingo.Eng.tower
    have h := hk.parts
    obtain ⟨R, -⟩ := Eng.rigs Γ _ { K.toSigner with blocks := 1, size := 1 } _ τ ⟨h.row, h.set, h.place, h.seeds, h.pairs⟩ (by norm_num)
    exact ⟨R.τ, R.π, R.counts⟩
  obtain ⟨St, h0, h⟩ := refines hw Γ key K τ π counts O live hk hm hb
  have h0 := h0 request most fresh
  rw [e] at h0
  generalize q : (Holder.opens K _ _ _ (bytes request.val)).run = o at h0
  rcases o with _ | _ | y
  · exact (ok_not_div h0).elim
  · exact ((spec_ok _).1 h0).elim
  have hs := ((spec_ok _).1 h0).2
  have low : (y.1.2.1.Fine ∧ bytes request.val = Ahead.request K.signers K.active y.1.2.1) ∧ ∀ b, height y.1.2.2 b < 2 := by
    unfold Holder.opens at q
    obtain ⟨_, _, e1, q⟩ := bind_ok q
    cases e1
    refine (?_ : Yields _ fun r : Bytes × Form × Stage => (r.2.1.Fine ∧ bytes request.val = Ahead.request K.signers K.active r.2.1) ∧ ∀ b, height r.2.2 b < 2) _ _ q
    refine .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .then (needed _ _) fun _ h => .pure ⟨⟨h.2.2.1, h.1⟩, fun _ => Nat.zero_lt_two⟩
  refine ⟨_, low.1.1, low.1.2, fun l t => ?_⟩
  suffices step : ∀ c p s r p', St y.1.2.1 p s → Move.run c p r p' → ∃ s', St y.1.2.1 p' s' ∧
      Both (Move.Binds (bytes key.val.group.val.did.val) K) y.1.2.1.blocks c r s s' by
    have one c p s r p' a b := (step c p s r p' a b).imp fun _ h => And.intro h.1 h.2.1
    exact ⟨t.single one _ hs, t.single (fun c p s r p' a b => (step c p s r p' a b).imp fun _ h => And.intro h.1 h.2.2) _ hs, t.after one _ hs low.2⟩
  intro c p s r p' hs e
  obtain ⟨h1, h2, -⟩ := h _ p s hs
  set H : Holder Γ := ⟨K, τ, π, counts, y.1.2.1⟩
  cases c
  case start x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).1 e
    refine ⟨s', hs', quiet rfl rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | exact fun _ _ e => by cases e | (unfold Holder.start; repeat' first | exact .throw | exact .pure ⟨fun _ => .inl rfl, fun _ => le_rfl⟩ | exact .pure ⟨fun _ => .inr rfl, fun _ => spent_le _ _⟩ | refine .bind fun _ => ?_ | split)
  case engines x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.1 e
    refine ⟨s', hs', quiet rfl rfl (pooled ?_ q)⟩
    cases s <;> first | exact fun _ _ e => by cases e | exact .bind fun _ => .pure ⟨fun _ => .inl rfl, fun _ => le_rfl⟩
  case toss x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.1 e
    refine ⟨s', hs', quiet rfl rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | exact fun _ _ e => by cases e | (simp only [Holder.toss]; repeat' first | exact .throw | exact .pure ⟨fun _ => .inl rfl, fun _ => le_rfl⟩ | exact .pure ⟨fun _ => .inr rfl, fun _ => spent_le _ _⟩ | refine .bind fun _ => ?_ | split)
  case echo x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.1 e
    refine ⟨s', hs', quiet rfl rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | exact fun _ _ e => by cases e | (unfold Holder.echo; repeat' first | exact .throw | exact .pure ⟨fun _ => .inl rfl, fun _ => le_rfl⟩ | exact .pure ⟨fun _ => .inr rfl, fun _ => spent_le _ _⟩ | refine .bind fun _ => ?_ | split)
  case ready x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.1 e
    refine ⟨s', hs', quiet rfl rfl (pooled ?_ q)⟩
    cases s <;> first | exact .throw | exact fun _ _ e => by cases e | (unfold Holder.ready; repeat' first | exact .throw | exact .pure ⟨fun _ => .inl rfl, fun _ => le_rfl⟩ | exact .pure ⟨fun _ => .inr rfl, fun _ => spent_le _ _⟩ | refine .bind fun _ => ?_ | split)
  case roots x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 x).2.2.2.2.2.1 u).1 e
    refine ⟨s', hs', quiet rfl rfl (pooled ?_ q)⟩
    cases s <;> try exact fun _ _ e => by cases e
    exact rooted H O _ _ _ _ _
  case commit x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 x).2.2.2.2.2.1 u).2.1 e
    exact ⟨s', hs', blocked H O (bytes u.val) none (i := 0) rfl rfl rfl q (by omega)⟩
  case score x u =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 x).2.2.2.2.2.1 u).2.2 e
    exact ⟨s', hs', blocked H O (bytes u.val) none (i := 2) rfl rfl rfl q (by omega)⟩
  case approve x a =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok ((h1 x).2.2.2.2.2.2.1 a) e
    refine ⟨s', hs', ?_⟩
    simp only [Refine.Pingo.described, Holder.approve] at q
    split_ifs at q with d f
    · exact blocked H O [] _ (i := 1) rfl rfl rfl q fun _ => ⟨rfl, d, f⟩
    all_goals cases q; exact still rfl
  case prove x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.2.2.2.1 e
    exact ⟨s', hs', blocked H O [] none (i := 3) rfl rfl rfl q (by omega)⟩
  case coin x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.2.2.2.2.1 e
    exact ⟨s', hs', blocked H O [] none (i := 4) rfl rfl rfl q (by omega)⟩
  case second x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.2.2.2.2.2.1 e
    exact ⟨s', hs', blocked H O [] none (i := 5) rfl rfl rfl q (by omega)⟩
  case opening x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.2.2.2.2.2.2.1 e
    exact ⟨s', hs', blocked H O [] none (i := 6) rfl rfl rfl q (by omega)⟩
  case answer x =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (h1 x).2.2.2.2.2.2.2.2.2.2.2 e
    exact ⟨s', hs', blocked H O [] none (i := 7) rfl rfl rfl q (by omega)⟩
  case early b =>
    obtain ⟨z, s', q, hs', rfl⟩ := marked_ok (y := some (Holder.ahead b.val s)) (R := fun _ _ => True) (h2 b).1 e
    obtain rfl : s' = (Holder.ahead b.val s).2 := by cases q' : Holder.ahead b.val s; rw [q'] at q; cases q; rfl
    refine ⟨_, hs', quiet rfl rfl ?_⟩
    cases s <;> try exact ⟨fun _ => .inl rfl, fun _ => le_rfl⟩
    obtain ⟨r', k, k1, k2⟩ := (stays Γ H _).1 b.val _ List.mem_cons_self
    rw [k]
    exact ⟨fun a => (k2 a).imp (congrArg Block.rank) (congrArg Block.rank), fun a => mark_mono (k1 a)⟩
  case close b =>
    obtain ⟨e, rfl⟩ := e
    have hs' := (h2 b).2
    rw [e, spec_ok] at hs'
    refine ⟨_, hs', quiet rfl rfl ?_⟩
    cases s <;> try exact ⟨fun _ => .inl rfl, fun _ => le_rfl⟩
    obtain ⟨r', k, k1, k2⟩ := (stays Γ H _).1 b.val _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [k]
    exact ⟨fun a => (k2 a).imp (congrArg Block.rank) (congrArg Block.rank), fun a => mark_mono (k1 a)⟩

end Refine.PingoHelped.Ahead
