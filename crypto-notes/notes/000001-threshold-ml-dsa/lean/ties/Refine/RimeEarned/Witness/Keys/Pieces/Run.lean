import Refine.RimeEarned.Witness.Keys.Pieces.Board
/-! # The run of a party at the toy functions -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Toy
open Classical Rust Fips204 Finset RimeCapped Witness Witness.Keys
open RimeCappedAny (holding whole)
open Rime (ascii xorBytes)
set_option maxRecDepth 100000
attribute [local irreducible] Row.held Row.dealt Row.holders Row.groups

/-- The run of party i on the board of round k. -/
structure On (k i : ℕ) (u : Run) : Prop where
  (t : u.t = board k) (seed : u.seed = seed i) (party : u.i = i) (pair : ∀ j, u.pair j = Z 32) (seeds : ∀ m ∈ five.held i, u.seeds m = Z 32)
/-- The same after its entry of round k. -/
structure At (k i : ℕ) (u : Run) : Prop extends On k i u where
  (opening : 5 ≤ k → u.opening = Z 4448) (mine : u.mine = Z (len k i))
variable {i : ℕ} {u : Run}
theorem entry_toy (u : Run) (body : Bytes) : u.entry toy body = .ok ({ u with mine := body }, body ++ Z 4627) := rfl
theorem draw_toy (u : Run) (s : String) (x : ℕ) : u.draw toy s x = Z 32 := HW_draw ..
theorem started (a : 1 ≤ i) (b : i ≤ 10) {f : Bytes} (hf : f ≠ List.replicate 32 0) : ∃ u, Run.start toy (seed i) desc f = .ok (u, sent 1 i) ∧ At 1 i u := by
  have o : (((List.range' 1 10).erase i).length) = 9 := by rw [List.length_erase_of_mem (mem_parties a b), List.length_range']
  have e (x y : Bytes) : toy.enc x y = (Z 1568, Z 32) := rfl
  rw [Run.start, described]
  simp only [bind, Except.bind, party a b, need_pos hf, entry_toy, e, HW_coin, Run.others, Board.start, D_parties, flat_zero, o, Z_append, D_row]
  exact ⟨_, rfl, ⟨board_start, rfl, rfl, fun _ => rfl, fun _ _ => draw_toy ..⟩, fun h => absurd h (by omega), rfl⟩

/-- What follows the close of a round. -/
def follow (φ : Fns) (u : Run) : Except Why Next := if u.t.round = 8 then u.eighth φ else do
  let (u, body) ← match u.t.round with
    | 2 => pure (u.second φ)
    | 3 => pure (u.third φ)
    | 4 => do need u.Agrees .nobody; pure (u, u.draw φ "coin" 0)
    | 5 => u.fifth φ
    | 6 => pure (u, [])
    | _ => pure (u, u.opening)
  u.send φ body
theorem reply_of (φ : Fns) (u : Run) {b e t} (h₁ : u.t.entries b = .ok e) (h₂ : (e u.i).1 = u.mine ∧ u.t.Signed φ e)
    (h₃ : u.t.close φ b e = .ok t) (h₄ : u.t.Passes φ u.i u.mine) : u.reply φ b = follow φ { u with t := t } := by
  have h : u.heard φ b = .ok e := by
    rw [Run.heard, h₁]
    simp only [bind, Except.bind, need_pos h₂]
    rfl
  rw [Run.reply, h, Run.sound, need_pos h₄]
  simp only [Run.step, bind, Except.bind, h₃]
  rfl
theorem taken {k : ℕ} (hk : 1 ≤ k) (a : 1 ≤ i) (b : i ≤ 10) (h : At k i u) :
    u.reply toy (reply k) = follow toy { u with t := board (k + 1) } := by
  obtain ⟨e, ee, he⟩ := entered k
  exact reply_of toy u (h.t ▸ ee) ⟨by rw [h.party, he i a b, h.mine], fun _ _ => verifies_toy ..⟩ (h.t ▸ closed hk _ e he)
    (by rw [h.t, h.party, h.mine]; exact passed k a b)
theorem second_toy (a : 1 ≤ i) (b : i ≤ 10) (h : On 2 i u) : On 2 i (u.second toy).1 ∧ (u.second toy).2 = Z (len 2 i) := by
  refine ⟨⟨h.t, h.seed, h.party, fun _ => HW_pair .., h.seeds⟩, ?_⟩
  rw [Run.second]
  simp only [Run.others, Run.sealed, HW_seal, h.t, h.party, board_d, D_row, D_parties]
  rw [List.flatMap_congr (g := fun l => Z ((five.dealt i l).length * 32)) fun l hl => ?_, flat_sizes,
    show List.range' 1 10 = List.range' 1 five.N from rfl, erase_sum _ (mem_parties a b) (by rw [dealt_self]; rfl), List.sum_map_mul_right,
    Nat.mul_comm]
  · rfl
  rw [← flat_zero]
  exact List.flatMap_congr fun m hm => by rw [h.seeds m (dealt_held hm), xor_zero _ (Z_length _)]
theorem third_toy (a : 1 ≤ i) (b : i ≤ 10) (h : On 3 i u) : On 3 i (u.third toy).1 ∧ (u.third toy).2 = Z (len 3 i) := by
  refine ⟨⟨h.t, h.seed, h.party, h.pair, fun m hm => ?_⟩, ?_⟩
  · have j1 := holder_in (mem_held.1 hm).1 (List.mem_of_mem_head? (head_in hm))
    rw [List.mem_range'_1, five_N] at j1
    rw [Run.third]
    simp only [Run.sealed, HW_seal, h.t, h.party, board_d, D_row]
    split
    · exact h.seeds m hm
    · next c =>
      have d : m ∈ five.dealt five.holders[m]!.head! i := by
        unfold Row.dealt; exact List.mem_filter.2 ⟨hm, decide_eq_true ⟨fun e => c e.symm, head_in hm⟩⟩
      have p := List.idxOf_lt_length_of_mem d
      have s := below_sum (ρ := five) (fun l => (five.dealt five.holders[m]!.head! l).length) a b
      rw [five_N] at s
      rw [board_body (by omega) j1.1 (by omega), sent_eq, part_Z (n := len 2 _) (by simp only [len, deals]; omega), xor_zero _ (Z_length _)]
  · rw [Run.third]
    simp only [HW_digest, flat_zero, Run.held, h.t, h.party, board_d, D_row, len, Nat.mul_comm]
theorem agrees_toy (a : 1 ≤ i) (b : i ≤ 10) (h : On 4 i u) : u.Agrees := by
  intro m hm l hl
  simp only [Run.held, h.t, h.party, board_d, D_row] at hm hl ⊢
  have p := List.idxOf_lt_length_of_mem hm
  have l1 := holder_in (mem_held.1 hm).1 hl
  have l3 := List.idxOf_lt_length_of_mem (mem_held.2 ⟨(mem_held.1 hm).1, hl⟩)
  rw [List.mem_range'_1, five_N] at l1
  rw [board_body (by omega) l1.1 (by omega), board_body (by omega) a b, part_Z (by simp only [len]; omega), part_Z (by simp only [len]; omega)]
theorem fifth_of (φ : Fns) (u : Run) {ρ : Row} (e : u.t.d.ρ = ρ) {x M}
    (hx : (u.held.filter u.Deals).mapM (fun m => piece φ ρ (u.seeds m) (u.t.salt φ) m) = some x)
    (hm : matrix ρ (u.t.rho φ) = .ok M) {o} (ho : o = packed 23 ρ.k (fun p => (entries (M.times fun p => (x.map (whole · p)).sum) p +
      (x.map (whole · (256 * ρ.l + p))).sum + (u.others.map fun j => (if u.i < j then 1 else -1) *
        (num (φ.HW "keygen-mask" [u.pair j, u.t.salt φ] (2560 * ρ.k)) (10 * p) 10 : ℤ)).sum) % q) ++ u.draw φ "commit-fresh" 0) :
    u.fifth φ = .ok ({ u with opening := o }, φ.HW "contribution" [u.t.d.did φ, u.t.view 4, le 2 u.i, o]) := by
  subst e
  rw [Run.fifth]
  simp only [hx, hm, ho]
  rfl
theorem fifth_toy (h : On 5 i u) : u.fifth toy = .ok ({ u with opening := Z 4448 }, Z 64) := by
  have s (l : List ℕ) {p : ℕ} (hp : p < 2816) : ((l.map fun _ => x₀).map (whole · p)).sum = 0 := by
    rw [List.map_map]
    exact List.sum_eq_zero fun y hy => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
      simp only [Function.comp, whole, x₀_nil p hp]; rfl
  have r : u.t.rho toy = Z 32 := by simp [Board.rho, Board.toss]
  rw [fifth_of toy u (ρ := five) (by rw [h.t]; rfl) (x := (u.held.filter u.Deals).map fun _ => x₀) (o := Z 4448) (by
    rw [← mapM_const]; congr 1; funext m; exact piece_toy ..) (r ▸ matrix_A) ?_, HW_contribution]
  rw [five_k, packed_zero fun p hp => ?_, draw_toy, Z_append]
  rw [times_zero A (fun p hp => s _ (by change p < 1280 at hp; omega)) hp, five_l, s _ (by omega)]
  simp [num_Z]
theorem sends {k : ℕ} {body : Bytes} (a : 1 ≤ i) (b : i ≤ 10) (o : On k i u) (op : 5 ≤ k → u.opening = Z 4448) (e : body = Z (len k i)) :
    ∃ v, u.send toy body = .ok (.round v (sent k i)) ∧ At k i v := by
  have p : u.t.Passes toy u.i body := by rw [o.t, o.party, e]; exact passed k a b
  refine ⟨{ u with mine := body }, ?_, ⟨o.t, o.seed, o.party, o.pair, o.seeds⟩, op, e⟩
  rw [Run.send, entry_toy]
  simp only [bind, Except.bind, Run.sound, need_pos p]
  rw [e, Z_append, sent]; rfl
theorem follow_eq (φ : Fns) (u : Run) : (u.t.round = 2 → follow φ u = (u.second φ).1.send φ (u.second φ).2) ∧
    (u.t.round = 3 → follow φ u = (u.third φ).1.send φ (u.third φ).2) ∧
    (u.t.round = 4 → u.Agrees → follow φ u = u.send φ (u.draw φ "coin" 0)) ∧
    (u.t.round = 5 → ∀ v b, u.fifth φ = .ok (v, b) → follow φ u = v.send φ b) ∧
    (u.t.round = 6 → follow φ u = u.send φ []) ∧ (u.t.round = 7 → follow φ u = u.send φ u.opening) := by
  refine ⟨fun r => ?_, fun r => ?_, fun r a => ?_, fun r v b e => ?_, fun r => ?_, fun r => ?_⟩ <;> rw [follow, if_neg (by omega), r]
  · rfl
  · rfl
  · simp only [need_pos a]; rfl
  · simp only [e]; rfl
  · rfl
  · rfl
theorem stepped {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 6) (a : 1 ≤ i) (b : i ≤ 10) (h : At k i u) :
    ∃ v, u.reply toy (reply k) = .ok (.round v (sent (k + 1) i)) ∧ At (k + 1) i v := by
  rw [taken hk.1 a b h]
  have o : On (k + 1) i { u with t := board (k + 1) } := ⟨rfl, h.seed, h.party, h.pair, h.seeds⟩
  have op : 5 ≤ k → ({ u with t := board (k + 1) } : Run).opening = Z 4448 :=
    h.opening
  generalize ({ u with t := board (k + 1) } : Run) = w at o op
  have r : w.t.round = k + 1 := by rw [o.t, board_round]
  obtain ⟨f2, f3, f4, f5, f6, f7⟩ := follow_eq toy w
  obtain rfl | rfl | rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  · rw [f2 r]; exact sends a b (second_toy a b o).1 (fun h => absurd h (by omega)) (second_toy a b o).2
  · rw [f3 r]; exact sends a b (third_toy a b o).1 (fun h => absurd h (by omega)) (third_toy a b o).2
  · rw [f4 r (agrees_toy a b o)]; exact sends a b o (fun h => absurd h (by omega)) (draw_toy ..)
  · rw [f5 r _ _ (fifth_toy o)]; exact sends a b ⟨o.t, o.seed, o.party, o.pair, o.seeds⟩ (fun _ => rfl) rfl
  · rw [f6 r]; exact sends a b o (fun _ => op le_rfl) Z_zero.symm
  · rw [f7 r]; exact sends a b o (fun _ => op (by omega)) (op (by omega))

/-! ## The key check, the store and Load -/
/-- The pieces and noises are zero. -/
def Zero (i : ℕ) (s : Shares) : Prop := (∀ m, Nil (s.piece m)) ∧ ∀ n ∈ five.own i, Nil (s.noise n)
theorem shared (gid salt seeds : Bytes) (i : ℕ) : ∃ s, shares toy five gid salt i seeds = .ok s ∧ Zero i s := by
  have own {n : ℕ} (h : n ∈ five.own i) : n < five.groups.length := by simpa [Row.own, holding] using (List.mem_filter.1 h).1
  rw [shares]
  simp only [piece_toy]
  rw [every, if_pos fun m _ => by split <;> rfl, every, if_pos fun n hn => by
    split
    · obtain ⟨y, e, -⟩ := noise_toy _ salt hn; rw [e]; rfl
    · rfl]
  refine ⟨_, rfl, fun m p hp => ?_, fun n hn => ?_⟩
  · dsimp only
    split
    exacts [x₀_nil p hp, rfl]
  · dsimp only
    obtain ⟨y, e, z⟩ := noise_toy (fun m => part seeds (32 * (five.held i).idxOf m) 32) salt (own hn)
    rw [if_pos hn, e]; exact z
theorem passes (gid : Bytes) {s : Shares} (h : Zero i s) : KeyCheck toy five gid i s := by
  obtain ⟨-, -, -, x1, x2, d⟩ := five_facts
  intro S _ _
  have z : Nil (s.rest five i S) := fun p hp => by
    rw [Shares.rest, List.sum_eq_zero fun y hy => ?_, List.sum_eq_zero fun y hy => ?_, add_zero]
    all_goals obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
    · rw [h.2 m hm p hp, mul_zero]
    · rw [h.1 m p hp, mul_zero]
  generalize s.rest five i S = x at z
  have r : Nil (five.rounded x) := fun p hp => by rw [Row.rounded, z p hp, zero_add]; exact_mod_cast d
  refine ⟨?_, fun k _ => by rw [no_hits r]; exact Nat.zero_le _⟩
  rw [Row.Good]
  simp only [five_l, five_nP]
  refine ⟨fun p hp => by rw [r _ (by omega)]; exact ⟨by simp, by positivity⟩, fun p hp => by rw [r _ (by omega)]; exact ⟨by simp, by positivity⟩, ?_⟩
  rw [sum_eq_zero fun p hp => by rw [z _ (by have := mem_range.1 hp; omega)]; rfl,
    sum_eq_zero fun p hp => by rw [z _ (by have := mem_range.1 hp; omega)]; rfl]
  have : (0 : ℤ) ≤ (five.X1 : ℤ) - 1 := by omega
  have : (0 : ℤ) ≤ (five.X2 : ℤ) - 1 := by omega
  simp only [mul_zero, add_zero]; positivity
theorem eighth_of (φ : Fns) (u : Run) {g s} (h₁ : u.t.d.group φ (u.t.record φ) = .ok g) (h₂ : shares φ g.ρ g.gid (u.t.salt φ) u.i u.common = .ok s)
    (h₃ : g.ρ.nc ≠ 0) : u.eighth φ = .ok (.check ⟨u, g, s⟩) := by
  rw [Run.eighth, h₁]
  simp only [bind, Except.bind, h₂, if_neg h₃]
  rfl
theorem searched (a : 1 ≤ i) (b : i ≤ 10) (h : At 7 i u) : ∃ s : Search, u.reply toy (reply 7) = .ok (.check s) ∧ On 8 i s.u ∧ s.g = grp ∧
    Zero i s.s := by
  rw [taken (by omega) a b h]
  have o : On 8 i { u with t := board (7 + 1) } := ⟨rfl, h.seed, h.party, h.pair, h.seeds⟩
  generalize ({ u with t := board (7 + 1) } : Run) = w at o
  obtain ⟨s, es, hs⟩ := shared grp.gid (w.t.salt toy) w.common i
  rw [follow, if_pos (by rw [o.t, board_round])]
  exact ⟨⟨w, grp, s⟩, eighth_of toy w (by rw [o.t, board_d, record_eq, grouped.1]) (by rw [o.party, grouped.2]; exact es)
    (by rw [grouped.2]; exact five_facts.2.2.1), o, rfl, hs⟩
theorem finish_of (φ : Fns) (s : Search) (h : KeyCheck φ s.g.ρ s.g.gid s.u.i s.s) {v m} (e : s.u.entry φ [] = .ok (v, m)) :
    Search.finish φ s [s.part 0 s.g.ρ.nc] = .ok ⟨s.g.gid, s.u.mark φ, s.u.t.record φ ++ s.u.t.view 1 ++
      closeBox φ s.u.seed s.u.i s.g (s.u.t.view 1) s.u.common ++ s.s.drawn φ s.g.ρ s.u.i s.u.seed s.g.gid, m⟩ := by
  have T : s.Tiles φ 0 [s.part 0 s.g.ρ.nc] := by simp [Search.Tiles, Search.part]
  rw [Search.finish, need_pos T, need_pos h, Run.certify, e]; rfl
/-- The store of party i. -/
def store (i : ℕ) : Bytes := record ++ Z (192 + 32 * (five.held i).length)
theorem certified {s : Search} (h : On 8 i s.u) (hg : s.g = grp) (hs : Zero i s.s) :
    ∃ z, Search.finish toy s [s.part 0 s.g.ρ.nc] = .ok z ∧ z.store = store i ∧ z.message = sent 8 i := by
  have c : s.u.common = Z (32 * (five.held i).length) := by
    rw [Run.common, Run.held, h.t, h.party, board_d, D_row, List.flatMap_congr h.seeds, flat_zero, Nat.mul_comm]
  refine ⟨_, finish_of toy s (by rw [hg, h.party, grouped.2]; exact passes _ hs) (entry_toy _ _), ?_, rfl⟩
  simp only [h.t, record_eq, board_view (show 1 < 8 by omega), closeBox, c, mac, Shares.drawn, H_zero, Z_length,
    xor_zero _ (Z_length _), Z_append, List.append_assoc, store]
  congr 2; omega
theorem load_of (φ : Fns) {sd b st sg d i g s} (h₁ : describe φ b = .ok d) (h₂ : d.partyOf φ sd = .ok i)
    (h₃ : st.length = d.recordLen + 64 + 32 * (d.ρ.held i).length + 64 + 64)
    (h₄ : d.check φ (st.take d.recordLen) (part st d.recordLen 64) sg = .ok g) {m seeds}
    (hm : m = part st (d.recordLen + 64 + 32 * (d.ρ.held i).length) 64)
    (hs : seeds = xorBytes (φ.H "box" [sd, m] (32 * (d.ρ.held i).length)) (part st (d.recordLen + 64) (32 * (d.ρ.held i).length)))
    (h₅ : mac φ sd i g (part st d.recordLen 64) seeds = m) (h₆ : shares φ g.ρ g.gid (part st d.saltAt 64) i seeds = .ok s)
    (h₇ : s.drawn φ g.ρ i sd g.gid = st.drop (d.recordLen + 64 + 32 * (d.ρ.held i).length + 64)) : load φ sd b st sg = .ok (signer g i s) := by
  subst hm hs
  rw [load, h₁]
  simp only [bind, Except.bind, h₂, need_pos h₃, h₄, need_pos h₅, h₆, need_pos h₇]
  rfl
theorem loaded (a : 1 ≤ i) (b : i ≤ 10) : ∃ s, load toy (seed i) desc (store i) (reply 8) = .ok (signer grp i s) := by
  have n : record.length = D.recordLen := record_facts.1
  obtain ⟨s, es, -⟩ := shared grp.gid _ _ i
  refine ⟨s, load_of toy described (party a b) (by rw [store, List.length_append, n, Z_length, D_row]; omega)
    (by rw [store, List.take_left' n]; exact checked _) rfl rfl ?_ (by rw [grouped.2]; exact es) ?_⟩
  · rw [mac, H_zero, D_row, Nat.add_assoc, store, part_right _ _ n, part_Z (by omega)]
  · rw [Shares.drawn, H_zero, D_row, Nat.add_assoc, Nat.add_assoc, ← List.drop_drop, store, List.drop_left' n, Z_drop]; congr 1; omega
end Refine.RimeEarned.Pieces.Toy
