import Refine.GyreHelpedBatch.Proof.Circuit.Consts
/-! # The calls of programs side by side -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {P : Type} [Inhabited P] (I : shows.Program P)
local instance anyShow : Inhabited shows.Show := ⟨⟨alloc.vec.Vec.new _, 0#u32, .Open⟩⟩
omit [Wide] in
theorem put_cell {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  simpa only [alloc.vec.Vec.index_mut_slice_index] using put_spec v i h
theorem move_spec (out v : alloc.vec.Vec shows.Show) (h : out.val.length + v.val.length < 2 ^ 62) :
    shows.move_onto out v ⦃ r => r.val = out.val ++ v.val ⦄ := by
  have := Wide.max
  unfold shows.move_onto shows.move_onto_loop
  refine index_loop _ (fun k (s : _ × alloc.vec.Vec shows.Show) => s.1.val = out.val ++ v.val.take k ∧
    s.2.val.length = v.val.length ∧ ∀ j, k ≤ j → s.2.val[j]! = v.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < v.val.length := by simpa using hi
    dsimp only at h1 h2 h3
    simp only [shows.move_onto_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    step with put_cell as ⟨s, back, es, eb⟩
    have hl (y) : i.val < (back y).val.length := by rw [eb]; simpa [h2]
    have hg (y) : (back y).val[i.val]! = y := by rw [eb, get_set (by omega), if_pos rfl]
    step with vec_get _ _ (hl _) as ⟨s1, e1⟩
    step with vec_get _ _ (hl _) as ⟨s2, e2⟩
    step as ⟨o', eo⟩
    · rw [h1]; simp; omega
    refine ⟨_, rfl, ?_, by simp [eb, h2], fun j hj => ?_⟩
    · rw [eo, h1, e1, e2, hg, es, h3 _ le_rfl, List.take_add_one, List.getElem?_eq_getElem hi, getElem!_pos v.val _ hi]
      simp only [Option.toList_some, List.append_assoc]
    · rw [eb, get_set (by omega), if_neg (by omega), h3 _ (by omega)]
  · rintro it it' ⟨o, w⟩ e ⟨h1, -⟩
    simp only [shows.move_onto_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
theorem join_spec {m : ℕ} (vs : alloc.vec.Vec (alloc.vec.Vec shows.Show)) (out) (ho : out.val = [])
    (h : ∀ b < vs.val.length, vs.val[b]!.val.length = m) (hb : vs.val.length * m < 2 ^ 60) :
    shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop1 ⟨0#usize, vs.len⟩ vs out ⦃ r => r.val = (vs.val.map (·.val)).flatten ⦄ := by
  unfold shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec shows.Show) × alloc.vec.Vec shows.Show) =>
    s.2.val = ((vs.val.take k).map (·.val)).flatten ∧ s.2.val.length = k * m ∧
    s.1.val.length = vs.val.length ∧ ∀ j, k ≤ j → s.1.val[j]! = vs.val[j]!) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · rintro i it it' ⟨w, o⟩ hi e ⟨h1, h0, h2, h3⟩
    have hi : i.val < vs.val.length := by simpa using hi
    dsimp only at h0 h1 h2 h3
    simp only [shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    step with put_cell as ⟨s, back, es, eb⟩
    rw [h3 _ le_rfl] at es
    have hs : s.val.length = m := es ▸ h _ hi
    have : (i.val + 1) * m ≤ vs.val.length * m := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    step with move_spec o s (by omega) as ⟨o', eo⟩
    refine ⟨_, rfl, ?_, by rw [eo, List.length_append, h0, hs, Nat.succ_mul], by simp [eb, h2], fun j hj => ?_⟩
    · rw [eo, h1, es, List.take_add_one, List.getElem?_eq_getElem hi, getElem!_pos vs.val _ hi]
      simp only [Option.toList_some, List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    · rw [eb, get_set (by omega), if_neg (by omega), h3 _ (by omega)]
  · rintro it it' ⟨w, o⟩ e ⟨h1, -⟩
    simp only [shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
omit [Wide] in
theorem get_snoc {T : Type} [Inhabited T] (l : List T) (a : T) (j : ℕ) (h : j ≤ l.length) :
    (l ++ [a])[j]! = if j = l.length then a else l[j]! := by
  split_ifs with c
  · subst c; simp
  · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), getElem!_pos l j (by omega)]
theorem many_ask {B d m : ℕ} (x : shows.Many P) (f : shows.Fresh) (Q : ℕ → List shows.Show → P → Prop)
    (hB : x.parts.val.length = B) (hb : B < 2 ^ 60) (hm : B * m < 2 ^ 60)
    (h : ∀ b < B, ∀ g : shows.Fresh, g.values = f.values → g.next.val = f.next.val + b * d → I.ask x.parts.val[b]! g ⦃ v p g' =>
      g'.values = g.values ∧ g'.next.val = g.next.val + d ∧ v.val.length = m ∧ Q b v.val p ⦄) :
    shows.Many.Insts.Gyre_helpedShowsProgram.ask I x f ⦃ v x' f' => f'.values = f.values ∧ f'.next.val = f.next.val + B * d ∧
      x'.parts.val.length = B ∧ x'.counts.val.length = B ∧ (∀ b < B, x'.counts.val[b]!.val = m) ∧
      ∃ vs : List (List shows.Show), vs.length = B ∧ v.val = vs.flatten ∧ ∀ b < B, vs[b]!.length = m ∧ Q b vs[b]! x'.parts.val[b]! ⦄ := by
  have := Wide.max
  unfold shows.Many.Insts.Gyre_helpedShowsProgram.ask
  let J (k : ℕ) (s : alloc.vec.Vec P × alloc.vec.Vec Usize × shows.Fresh × alloc.vec.Vec (alloc.vec.Vec shows.Show) × Usize) : Prop :=
    s.1.val.length = B ∧ (∀ j, k ≤ j → s.1.val[j]! = x.parts.val[j]!) ∧ s.2.1.val.length = k ∧ s.2.2.1.values = f.values ∧
    s.2.2.1.next.val = f.next.val + k * d ∧ s.2.2.2.1.val.length = k ∧ s.2.2.2.2.val = k * m ∧
    ∀ j < k, s.2.1.val[j]!.val = m ∧ s.2.2.2.1.val[j]!.val.length = m ∧ Q j s.2.2.2.1.val[j]!.val s.1.val[j]!
  have first : shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop0 I ⟨0#usize, x.parts.len⟩ x.parts
      (alloc.vec.Vec.with_capacity Usize x.parts.len) f (alloc.vec.Vec.with_capacity _ x.parts.len) 0#usize ⦃ s => J B s ⦄ := by
    unfold shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop0
    refine index_loop _ J _ _ _ _ (by simp) (by simp [J, hB, alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro i it it' ⟨ps, cs, g, vs, n⟩ hi e ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hi : i.val < B := by simpa [hB] using hi
      dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
      simp only [shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with put_cell as ⟨p, back, ep, eb⟩
      rw [ep, h2 _ le_rfl]
      refine spec_bind (h _ hi g h4 h5) ?_
      rintro ⟨v, p', g'⟩ ⟨a1, a2, a3, a4⟩
      have : (i.val + 1) * m ≤ B * m := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this
      simp only [Std.uncurry_apply_pair]
      step as ⟨cs', ec⟩
      step as ⟨n', en⟩
      step as ⟨vs', ev⟩
      refine ⟨_, rfl, by simp [eb, h1], fun j hj => ?_, by simp [ec, h3], a1.trans h4, by rw [a2, h5, Nat.succ_mul, Nat.add_assoc],
        by simp [ev, h6], by rw [en, h7, Nat.succ_mul]; simp [a3], fun j hj => ?_⟩
      · rw [eb, get_set (by omega), if_neg (by omega), h2 _ (by omega)]
      · dsimp only
        rw [ec, ev, eb, get_set (by omega), get_snoc _ _ _ (by omega), get_snoc _ _ _ (by omega), h3, h6]
        split_ifs with c
        · exact ⟨by simpa using a3, a3, c ▸ a4⟩
        · exact h8 j (by omega)
    · rintro it it' ⟨ps, cs, g, vs, n⟩ e hj
      simp only [shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [hB] using hj⟩
  refine spec_bind first ?_
  rintro ⟨ps, cs, g, vs, n⟩ ⟨h1, -, h3, h4, h5, h6, -, h8⟩
  dsimp only at h1 h3 h4 h5 h6 h8
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (join_spec (m := m) vs _ rfl (fun b hb => (h8 b (h6 ▸ hb)).2.1) (h6 ▸ hm)) fun o eo => (spec_ok _).2 ?_
  refine ⟨h4, h5, h1, h3, fun b hb => (h8 b hb).1, _, by simp [h6], eo, fun b hb => ?_⟩
  rw [getElem!_pos _ b (by simpa [h6]), List.getElem_map, ← getElem!_pos vs.val b (by omega)]
  exact (h8 b hb).2
omit [Wide] in
theorem many_take {B m : ℕ} (x : shows.Many P) (outs : Slice shows.Out) (Q : ℕ → P → Prop) (hB : x.parts.val.length = B)
    (hc : x.counts.val.length = B) (hn : ∀ b < B, x.counts.val[b]!.val = m) (hm : m ≠ 0) (ho : outs.val.length = B * m)
    (h : ∀ b < B, ∀ s : Slice shows.Out, s.val = (outs.val.drop (b * m)).take m → I.take x.parts.val[b]! s ⦃ Q b ⦄) :
    shows.Many.Insts.Gyre_helpedShowsProgram.take I x outs ⦃ x' => x'.parts.val.length = B ∧ ∀ b < B, Q b x'.parts.val[b]! ⦄ := by
  unfold shows.Many.Insts.Gyre_helpedShowsProgram.take
  have first : shows.Many.Insts.Gyre_helpedShowsProgram.take_loop I ⟨0#usize, x.parts.len⟩ x.parts x.counts outs 0#usize ⦃ v =>
      v.val.length = B ∧ ∀ b < B, Q b v.val[b]! ⦄ := by
    unfold shows.Many.Insts.Gyre_helpedShowsProgram.take_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec P × Usize) => s.1.val.length = B ∧ (∀ j, k ≤ j → s.1.val[j]! = x.parts.val[j]!) ∧
      s.2.val = k * m ∧ ∀ j < k, Q j s.1.val[j]!) _ _ _ _ (by simp) (by simp [hB]) ?_ ?_
    · rintro i it it' ⟨ps, a⟩ hi e ⟨h1, h2, h3, h4⟩
      have hi : i.val < B := by simpa [hB] using hi
      dsimp only at h1 h2 h3 h4
      simp only [shows.Many.Insts.Gyre_helpedShowsProgram.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with vec_get as ⟨n, en⟩
      have en : n.val = m := en ▸ hn _ hi
      have : (i.val + 1) * m ≤ B * m := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this
      have := outs.property
      rw [if_pos (by scalar_tac)]
      refine spec_bind (show _ ⦃ (v : alloc.vec.Vec P) => ∃ p', Q i.val p' ∧ v.val = ps.val.set i.val p' ⦄ from ?_) ?_
      · step with put_cell as ⟨p, back, ep, eb⟩
        step as ⟨z, ez⟩
        step as ⟨s, es⟩
        rw [ep, h2 _ le_rfl]
        exact spec_bind (h _ hi s (by rw [es, List.slice, ez, h3, en, Nat.add_sub_cancel_left])) fun p' hp =>
          (spec_ok _).2 ⟨p', hp, eb _⟩
      rintro v ⟨p', hp, eb⟩
      step as ⟨a', ea⟩
      refine ⟨_, rfl, by simp [eb, h1], fun j hj => ?_, by rw [ea, h3, en, Nat.succ_mul], fun j hj => ?_⟩
      · rw [eb, get_set (by omega), if_neg (by omega), h2 _ (by omega)]
      · dsimp only
        rw [eb, get_set (by omega)]
        split_ifs with c
        · exact c ▸ hp
        · exact h4 j (by omega)
    · rintro it it' ⟨ps, a⟩ e ⟨h1, -, -, h4⟩
      simp only [shows.Many.Insts.Gyre_helpedShowsProgram.take_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h1, by simpa [hB] using h4⟩
  exact spec_bind first fun v hv => (spec_ok _).2 hv
theorem many_fresh {B F : ℕ} (x : shows.Many P) (hB : x.parts.val.length = B) (hF : ∀ p, I.fresh p ⦃ n => n.val = F ⦄)
    (hb : B * F < 2 ^ 60) : shows.Many.Insts.Gyre_helpedShowsProgram.fresh I x ⦃ n => n.val = B * F ⦄ := by
  have := Wide.max
  unfold shows.Many.Insts.Gyre_helpedShowsProgram.fresh shows.Many.Insts.Gyre_helpedShowsProgram.fresh_loop
  refine index_loop _ (fun k (s : Usize) => s.val = k * F) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' a hi e h1
    have hi : i.val < B := by simpa [hB] using hi
    simp only [shows.Many.Insts.Gyre_helpedShowsProgram.fresh_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_get as ⟨p, ep⟩
    refine spec_bind (hF p) fun n en => ?_
    have : (i.val + 1) * F ≤ B * F := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    step as ⟨a', ea⟩
    exact ⟨_, rfl, by rw [ea, h1, en, Nat.succ_mul]⟩
  · rintro it it' a e h1
    simp only [shows.Many.Insts.Gyre_helpedShowsProgram.fresh_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hB] using h1⟩
theorem many_shows {B K O : ℕ} (x : shows.Many P) (hB : x.parts.val.length = B)
    (hs : ∀ b < B, I.shows x.parts.val[b]! ⦃ a => nats a.val = [K, O] ⦄) (hK : B * K < 2 ^ 60) (hO : B * O < 2 ^ 60) :
    shows.Many.Insts.Gyre_helpedShowsProgram.shows I x ⦃ a => nats a.val = [B * K, B * O] ⦄ := by
  have := Wide.max
  have two (a : Std.Array Usize 2#usize) {u w} (h : nats a.val = [u, w]) : a.val[0]!.val = u ∧ a.val[1]!.val = w := by
    obtain ⟨c, d, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
    simpa [nats, e] using h
  unfold shows.Many.Insts.Gyre_helpedShowsProgram.shows shows.Many.Insts.Gyre_helpedShowsProgram.shows_loop
  refine index_loop _ (fun k (s : Std.Array Usize 2#usize) => nats s.val = [k * K, k * O]) _ _ _ _ (by simp)
    (by simp [nats, List.replicate]) ?_ ?_
  · rintro i it it' a hi e h1
    have hi : i.val < B := by simpa [hB] using hi
    simp only [shows.Many.Insts.Gyre_helpedShowsProgram.shows_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_get as ⟨p, ep⟩
    refine spec_bind (ep ▸ hs _ hi) fun s es => ?_
    have k1 : (i.val + 1) * K ≤ B * K := Nat.mul_le_mul_right _ hi
    have k2 : (i.val + 1) * O ≤ B * O := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at k1 k2
    obtain ⟨s0, s1⟩ := two s es
    obtain ⟨a0, a1⟩ := two a h1
    step with array_get as ⟨u, eu⟩
    step with array_get as ⟨w, ew⟩
    have eu : u.val = K := eu ▸ s0
    have ew : w.val = i.val * K := ew ▸ a0
    step as ⟨z, ez⟩
    step as ⟨n1, e1⟩
    step with array_get as ⟨u', eu'⟩
    step with array_get as ⟨w', ew'⟩
    have eu' : u'.val = O := eu' ▸ s1
    have ew' : w'.val = i.val * O := by rw [ew', e1, ← a1]; simp
    step as ⟨z', ez'⟩
    step as ⟨n2, e2⟩
    refine ⟨_, rfl, ?_⟩
    rw [e2, e1, show (i.val + 1) * K = z.val by rw [Nat.succ_mul]; omega, show (i.val + 1) * O = z'.val by rw [Nat.succ_mul]; omega]
    obtain ⟨c, d, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
    simp [nats, e]
  · rintro it it' a e h1
    simp only [shows.Many.Insts.Gyre_helpedShowsProgram.shows_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hB] using h1⟩
end Refine.GyreHelpedBatch.Attempt
