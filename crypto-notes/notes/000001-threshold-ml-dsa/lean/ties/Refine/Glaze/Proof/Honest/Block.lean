import Refine.Glaze.Proof.Honest.Local
/-! # The steps of a block on well-made requests -/
noncomputable section
namespace Refine.Glaze.Honest
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

open Parse
variable {α β σ : Type} {O : Outside} {Γ : Setting} {κ : Key} {p : Pool} {set : List ℕ}

/-! ## Packed cells -/
theorem pack_append (w : ℕ) (x y : List ℕ) (h : 8 ∣ x.length * w) :
    pack w x ++ pack w y = pack w (x ++ y) := by
  obtain ⟨m, hm⟩ := h
  have l : (pack w x).length = m := by rw [pack_length]; omega
  have nb (y) : number (Fips204.bitsToBytes y) = Fips204.bitsToInteger y := Fips204.number_bitsToBytes y
  have n : number (pack w x ++ pack w y) = number (pack w (x ++ y)) := by
    rw [number, List.map_append, Nat.ofDigits_append, ← number, ← number, List.length_map, l, pack, pack, pack,
      nb, nb, nb, List.flatMap_append,
      Fips204.bitsToInteger_append, Fips204.flatMap_length, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← hm, Nat.mul_comm w]
  rw [← le_number (pack w x ++ pack w y), ← le_number (pack w (x ++ y)), n, List.length_append, l, pack_length, pack_length,
    List.length_append, Nat.add_mul, hm]
  congr 1
  omega
theorem pack_flatMap (w n : ℕ) (f : ℕ → List ℕ) {m : ℕ} (h : ∀ k < n, (f k).length = m * 256 ∧ ∀ v ∈ f k, v < 2 ^ w) :
    (List.range n).flatMap (fun k => pack w (f k)) = pack w ((List.range n).flatMap f) ∧
      ((List.range n).flatMap f).length = n * (m * 256) ∧ ∀ v ∈ (List.range n).flatMap f, v < 2 ^ w := by
  induction n with
  | zero => exact ⟨by simp [pack, Fips204.bitsToBytes], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih fun k hk => h k (by omega)
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨?_, by simp only [List.length_append, b, (h n (by omega)).1, Nat.succ_mul], fun v hv => ?_⟩
    · rw [a, pack_append w _ _ ⟨n * m * 32 * w, by rw [b]; ring⟩]
    · exact (List.mem_append.1 hv).elim (c v) ((h n (by omega)).2 v)
theorem flat_get [Inhabited α] (n m : ℕ) (f : ℕ → List α) (h : ∀ k < n, (f k).length = m) {k x : ℕ} (hk : k < n) (hx : x < m) :
    ((List.range n).flatMap f)[k * m + x]! = (f k)[x]! := by
  have e := chunk (w := m) ((List.range n).map f) k (by simpa using h) (by simpa using hk)
  have : ((List.range n).flatMap f)[k * m + x]! = ((((List.range n).map f).flatten.drop (m * k)).take m)[x]! := by
    simp [List.flatMap, List.getElem!_eq_getElem?_getD, hx, Nat.mul_comm]
  rw [this, e]
  simp
/-- The padded cells of a member, attempt after attempt. -/
def padded (Γ : Setting) (cells pad : ℕ → List ℕ) (k : ℕ) : List ℕ := List.zipWith (fun c r => (c + r) % 2 ^ Γ.bits) (cells k) (pad k)
theorem cellPad_length (H id i b s k n w) : (cellPad H id i b s k n w).length = n := by simp [cellPad]
theorem padded_ok {cells pad : ℕ → List ℕ} {k} (h1 : (cells k).length = Γ.cells) (h2 : (pad k).length = Γ.cells) :
    (padded Γ cells pad k).length = Γ.k * 256 ∧ ∀ v ∈ padded Γ cells pad k, v < 2 ^ Γ.bits := by
  refine ⟨by simp [padded, h1, h2, Setting.cells], fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  simp only [padded, List.getElem_zipWith]
  exact Nat.mod_lt _ (by positivity)
/-- The coordinator's sums of the padded cells, and what the pad seeds open them to. -/
theorem sums_open (H : Hash) (id : Bytes) (b : ℕ) (cells : ℕ → ℕ → List ℕ) (seed : ℕ → Bytes)
    (h : ∀ i ∈ set, ∀ k < Γ.perBlock, (cells i k).length = Γ.cells) :
    ∃ sums, sumCells Γ (set.map fun i => (List.range Γ.perBlock).flatMap fun k =>
        pack Γ.bits (padded Γ (cells i) (fun k => cellPad H id i b (seed i) k Γ.cells Γ.bits) k)) = some sums ∧
      sums.length = Γ.perBlock * (Γ.cells * Γ.bits / 8) ∧
      openSums H Γ id set b sums (set.map seed) = some ((List.range Γ.perBlock).map fun k => (List.range Γ.cells).map fun x =>
        (set.map fun i => (cells i k)[x]!).sum % 2 ^ Γ.bits) := by
  set pad := fun i k => cellPad H id i b (seed i) k Γ.cells Γ.bits
  have ok i (hi : i ∈ set) k (hk : k < Γ.perBlock) := padded_ok (cells := cells i) (pad := pad i) (h i hi k hk) (cellPad_length ..)
  have pf i (hi : i ∈ set) := pack_flatMap Γ.bits Γ.perBlock (padded Γ (cells i) (pad i)) (ok i hi)
  let v := (List.range (Γ.perBlock * Γ.cells)).map fun x =>
    ((set.map fun i => (List.range Γ.perBlock).flatMap (padded Γ (cells i) (pad i))).map (·[x]!)).sum % 2 ^ Γ.bits
  have vl : v.length = Γ.perBlock * Γ.cells := by simp [v]
  refine ⟨pack Γ.bits v, ?_, ?_, ?_⟩
  · unfold sumCells
    dsimp only
    rw [mapM_some _ _ (fun i => (List.range Γ.perBlock).flatMap (padded Γ (cells i) (pad i))) fun i hi => by
      rw [(pf i hi).1, Setting.cells, ← (pf i hi).2.1, unpack_pack _ _ (pf i hi).2.2]]
    rfl
  · rw [pack_length, vl, Setting.cells, show Γ.perBlock * (Γ.k * 256) * Γ.bits = 8 * (Γ.perBlock * (Γ.k * 32 * Γ.bits)) by ring,
      show Γ.k * 256 * Γ.bits = 8 * (Γ.k * 32 * Γ.bits) by ring, Nat.mul_div_cancel_left _ (by norm_num : 0 < 8)]
    omega
  · unfold openSums
    rw [← vl, unpack_pack _ _ fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact Nat.mod_lt _ (by positivity)]
    simp only [Option.bind_eq_bind, Option.bind_some, List.length_map, guard, if_true, Option.pure_def]
    refine congrArg some (List.map_congr_left fun k hk => List.map_congr_left fun x hx => ?_)
    have hk := List.mem_range.1 hk
    have hx := List.mem_range.1 hx
    have hkx : k * Γ.cells + x < Γ.perBlock * Γ.cells := by nlinarith
    have e1 : v[k * Γ.cells + x]! = (set.map fun i => ((cells i k)[x]! + (pad i k)[x]!) % 2 ^ Γ.bits).sum % 2 ^ Γ.bits := by
      simp only [v, getElem!_pos, List.length_map, List.length_range, hkx, List.getElem_map, List.getElem_range, List.map_map]
      refine congrArg (fun z : List ℕ => z.sum % _) (List.map_congr_left fun i hi => ?_)
      have a := h i hi k hk
      have c : (pad i k).length = Γ.cells := cellPad_length ..
      simp only [Function.comp_def]
      rw [flat_get _ Γ.cells _ (fun k hk => (ok i hi k hk).1) hk hx]
      simp [padded, getElem!_pos, a, c, hx]
    have e2 : ∑ l ∈ Finset.range set.length, ((cellPad H id set[l]! b (set.map seed)[l]! k Γ.cells Γ.bits)[x]! : ℤ) =
        (set.map fun i => ((pad i k)[x]! : ℤ)).sum := by
      rw [← range_map (fun l => ((cellPad H id set[l]! b (set.map seed)[l]! k Γ.cells Γ.bits)[x]! : ℤ)) _
        fun l hl => by rw [map_at seed hl]]
      rfl
    rw [e1, e2]
    have (c r : ℕ → ℕ) : (((set.map fun i => (c i + r i) % 2 ^ Γ.bits).sum % 2 ^ Γ.bits : ℕ) - (set.map fun i => (r i : ℤ)).sum) % 2 ^ Γ.bits =
        (((set.map c).sum % 2 ^ Γ.bits : ℕ) : ℤ) := by
      have : ∀ set : List ℕ, (((set.map fun i => (c i + r i) % 2 ^ Γ.bits).sum : ℕ) : ℤ) ≡
          ((set.map c).sum : ℕ) + (set.map fun i => (r i : ℤ)).sum [ZMOD 2 ^ Γ.bits] := by
        intro set
        induction set with
        | nil => rfl
        | cons a set ih =>
          simp only [List.map_cons, List.sum_cons]
          push_cast at ih ⊢
          exact ((Int.mod_modEq _ _).add ih).trans (by rw [show ∀ a b c d : ℤ, a + b + (c + d) = a + c + (b + d) by intros; ring])
      push_cast
      have := ((Int.mod_modEq _ _).trans (this set)).sub_right (set.map fun i => (r i : ℤ)).sum
      push_cast at this
      rw [add_sub_cancel_right] at this
      exact this
    rw [this (fun i => (cells i k)[x]!) fun i => (pad i k)[x]!, Int.toNat_natCast]

/-! ## Commit to Answer -/
theorem head_app {id : Bytes} {b : ℕ} (hid : id.length = 32) (hb : b < 2 ^ 16) {f : Bytes → ℕ → Parse α} {s y}
    (h : f id b s = some (y, [])) : Parse.all (take 32 >>= fun id => num 2 >>= fun b => f id b) (id ++ two b ++ s) = .ok y :=
  Parse.all_ok.2 (bind_some.2 ⟨_, _, by rw [List.append_assoc]; exact take_app hid, bind_some.2 ⟨_, _, two_app hb, h⟩⟩)
theorem commit_err {b t seed e} (hid : p.id.length = 32) (hb : b < p.blocks) (h16 : b < 2 ^ 16) (hf : p.state[b]! = .fresh)
    (ht : p.toss = some t) : ¬ Refuses (p.commit O Γ κ (p.id ++ two b) seed) e := by
  have := head_app (f := fun id b => pure (id, b)) (s := []) hid h16 rfl
  rw [List.append_nil] at this
  unfold Pool.commit
  rw [this]
  simp only [lift_bind, Pool.names, need_true (⟨trivial, hb⟩ : _ ∧ _), hf, ht, orElse, Option.elim, err_bind, err_option, err_pure,
    and_false, exists_false, or_false, not_false_iff]
theorem blockIn_head {id s : Bytes} {b : ℕ} (hid : id.length = 32) (hb : b < 2 ^ 16) : blockIn (id ++ two b ++ s) = b := by
  rw [blockIn, List.append_assoc, List.drop_left' hid, List.take_left' (two_length b), two, number_le, Nat.mod_eq_of_lt (by omega)]
theorem reveal_eq {b t drawn padSeed} {M sums : Bytes} (cm : ℕ → Bytes) (hid : p.id.length = 32) (hb : b < p.blocks) (h16 : b < 2 ^ 16)
    (hM : M.length < 2 ^ 32) (hs : p.set = set) {i} (hi : i ∈ set) (hp : p.place = set.idxOf i) (ht : p.toss = some t)
    (hw : ∀ i ∈ set, (cm i).length = 64) (hl : sums.length = Γ.perBlock * (Γ.cells * Γ.bits / 8))
    (hc : p.state[b]! = .committed drawn padSeed (cm i)) :
    let mu := read (O.shake (Γ.tr ++ [0, 0] ++ M)) 0 64
    p.reveal O Γ (p.id ++ two b ++ le 4 M.length ++ M ++ (set.map cm).flatten ++ sums) M = .ok (padSeed, p.put b (.bound drawn
      ⟨digest O.H "glaze/content" ([p.id, t.seed, two b] ++ set.map two ++ [mu] ++ set.map cm ++ [sums]), mu, sums, set.map cm, [], []⟩)) := by
  have := head_app (f := fun id b => do
      pure (id, b, ← Parse.string, ← Parse.many 64 p.set.length, ← Parse.take (Γ.perBlock * (Γ.cells * Γ.bits / 8))))
    (s := le 4 M.length ++ M ++ ((set.map cm).flatten ++ sums)) (y := (p.id, b, M, set.map cm, sums)) hid h16 (by
      simp only [bind_some, pure_some]
      exact ⟨_, _, string_app hM, _, _, many_app (by simp [hs]) (by simpa using hw), _, _, by simpa using take_app (s := []) hl, rfl, rfl⟩)
  simp only [← List.append_assoc] at this
  unfold Pool.reveal
  rw [this]
  simp only [ok_bind, Pool.names, need_true (⟨trivial, hb⟩ : _ ∧ _), need_true trivial, hc, ht, orElse, Option.elim, hp,
    map_place _ hi, hs]
  rfl
theorem score_run {b drawn bd cells seed} (x : ℕ → Bytes) (hid : p.id.length = 32) (hb : b < p.blocks) (h16 : b < 2 ^ 16)
    (hs : p.set = set) (hw : ∀ i ∈ set, (x i).length = 32) (hc : p.state[b]! = .bound drawn bd) (h0 : bd.picks = [])
    (hm : bd.cms = set.map fun i => padCommit O.H p.id i b (x i)) (ho : openSums O.H Γ p.id set b bd.sums (set.map x) = some cells) :
    let picks := cells.map fun x => O.steer bd.mu x set.length
    p.score O Γ κ (p.id ++ two b ++ (set.map x).flatten) seed = (do
      let (scores, _) ← History.scoreFold O Γ κ p picks drawn (stream O.H "glaze/score" [seed, p.id, two κ.id, two b]) b Γ.perBlock
      pure (putF scores, p.put b (.bound drawn { bd with picks, scores }))) := by
  have := head_app (f := fun id b => do pure (id, b, ← Parse.many 32 p.set.length)) (s := (set.map x).flatten)
    (y := (p.id, b, set.map x)) hid h16 (by
      simp only [bind_some, pure_some]
      exact ⟨_, _, by simpa using many_app (s := []) (by simp [hs]) (by simpa using hw), rfl, rfl⟩)
  have op : p.opens ((List.range set.length).map fun l => padCommit O.H p.id set[l]! b (set.map x)[l]!) bd.cms = .ok () :=
    opens_ok p fun l _ => by rw [hm, range_map _ (fun i => padCommit O.H p.id i b (x i)) fun l hl => by rw [map_at x hl]]
  unfold Pool.score
  rw [this]
  simp only [lift_bind, Pool.names, need_true (⟨trivial, hb⟩ : _ ∧ _), hc, need_true h0, hs, op, ho, orElse, Option.elim]
  rfl
theorem scoreFold_err {picks drawn f b n e} (h : Refuses (History.scoreFold O Γ κ p picks drawn f b n) e) :
    e = .nobody ∧ ∃ k < n, ∃ pick, picks[k]! = some pick ∧ Γ.b ^ 2 < ((intProduct κ.kappa pick.c).toList.map (· ^ 2)).sum := by
  obtain ⟨k, hk, ⟨s, i⟩, h⟩ := err_foldlM h
  dsimp only at h
  split at h
  · exact (err_pure.1 h).elim
  · simp only [Pool.sentScore, err_bind, err_pure, err_option, err_except, err_need, and_false, exists_false, or_false] at h
    exact ⟨h.2.symm, k, List.mem_range.1 hk, _, ‹_›, not_le.1 h.1⟩
theorem called_eq {b k drawn bd} (sent : List F) (hid : p.id.length = 32) (hb : b < p.blocks) (h16 : b < 2 ^ 16)
    (hk : k < Γ.perBlock) (k16 : k < 2 ^ 16) (hl : sent.length = p.set.length) (hc : p.state[b]! = .bound drawn bd) (h0 : bd.picks ≠ []) :
    p.called Γ (p.id ++ two b ++ two k ++ putF sent) = .ok (b, k, sent, drawn, bd) := by
  have := head_app (f := fun id b => do pure (id, b, ← Parse.num 2, ← Parse.elements p.set.length)) (s := two k ++ putF sent)
    (y := (p.id, b, k, sent)) hid h16 (by
      simp only [bind_some, pure_some]
      exact ⟨_, _, two_app k16, _, _, by simpa using elements_app (s := []) hl, rfl, rfl⟩)
  simp only [← List.append_assoc] at this
  unfold Pool.called
  rw [this]
  simp only [ok_bind, Pool.names, need_true (⟨trivial, hb⟩ : _ ∧ _), need_true hk, hc, need_true h0]
  rfl
theorem replies_eq (x : ℕ → Bytes) (hs : p.set = set) (hn : set.Nodup) {i} (hi : i ∈ set) (hp : p.place = set.idxOf i)
    (hw : ∀ j ∈ set, (x j).length < 2 ^ 32) :
    p.replies.all (set.flatMap fun j => if j = i then [] else le 4 (x j).length ++ x j) =
      .ok (set.map fun j => if j = i then [] else x j) := by
  have key : ∀ (l : List ℕ) (g : ℕ → ℕ) (s : Bytes), (∀ a ∈ l, (x (g a)).length < 2 ^ 32 ∧ (a = p.place ↔ g a = i)) →
      (l.mapM fun a => if a = p.place then (pure [] : Parse Bytes) else Parse.string)
        ((l.flatMap fun a => if g a = i then [] else le 4 (x (g a)).length ++ x (g a)) ++ s) =
        some (l.map fun a => if g a = i then [] else x (g a), s) := by
    intro l g s h
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ih := ih fun b hb => h b (by simp [hb])
      obtain ⟨h1, h2⟩ := h a (by simp)
      rw [List.mapM_cons, List.flatMap_cons, List.map_cons]
      simp only [bind_some, pure_some]
      by_cases e : g a = i
      · exact ⟨[], _, by rw [if_pos (h2.2 e), if_pos e]; rfl, _, _, ih, by rw [if_pos e], rfl⟩
      · exact ⟨_, _, by rw [if_neg (mt h2.1 e), if_neg e, List.append_assoc]; exact string_app h1, _, _, ih, by rw [if_neg e], rfl⟩
  have := key (List.range set.length) (set[·]!) [] fun a ha =>
    ⟨hw _ (at_mem (List.mem_range.1 ha)), hp ▸ place_iff hn hi (List.mem_range.1 ha)⟩
  rw [List.append_nil, List.flatMap, range_map _ (fun j => if j = i then [] else le 4 (x j).length ++ x j) (fun _ _ => rfl),
    range_map _ (fun j => if j = i then [] else x j) fun _ _ => rfl] at this
  exact Parse.all_ok.2 (by rw [Pool.replies, hs]; exact this)

end Refine.Glaze.Honest
