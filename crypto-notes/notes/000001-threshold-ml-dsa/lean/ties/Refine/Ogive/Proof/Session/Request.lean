import Refine.Ogive.Statement.Session
import Refine.Ogive.Proof.Bytes.Std
import Refine.Ogive.Proof.Bytes.Wipe
/-! # A List request decodes to what it was made from -/
noncomputable section
namespace Refine.Ogive.Sess
open Classical Rust
open Common hiding fixed part
open Fips204 (part)

theorem part_mid {α : Type} (a b c : List α) {i n : ℕ} (hi : a.length = i) (hn : b.length = n) : part (a ++ b ++ c) i n = b := by
  rw [part, List.append_assoc, List.drop_left' hi, List.take_left' hn]
theorem num_mid (a c : Bytes) (n k : ℕ) {i : ℕ} (hi : a.length = i) (hk : k < 256 ^ n) : num (a ++ le n k ++ c) i n = k := by
  rw [num, part_mid _ _ _ hi (le_length n k), number_le, Nat.mod_eq_of_lt hk]
theorem part_inner {α : Type} (a b c : List α) {i j n : ℕ} (hi : a.length = i) (hn : j + n ≤ b.length) :
    part (a ++ b ++ c) (i + j) n = part b j n := by
  rw [part, part, List.append_assoc, ← List.drop_drop, List.drop_left' hi, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
theorem flat_length {α β : Type} (l : List α) (f : α → List β) {m : ℕ} (h : ∀ x ∈ l, (f x).length = m) :
    (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun x hx => h x (by simp [hx]), List.length_cons]; ring
theorem flat_part {α β : Type} [Inhabited α] (l : List α) (f : α → List β) {m : ℕ} (h : ∀ x ∈ l, (f x).length = m) {k : ℕ}
    (hk : k < l.length) {j n : ℕ} (hn : j + n ≤ m) : part (l.flatMap f) (m * k + j) n = part (f l[k]!) j n := by
  have e : l = l.take k ++ [l[k]] ++ l.drop (k + 1) := by simp
  have l1 : ((l.take k).flatMap f).length = m * k := by
    rw [flat_length _ f fun x hx => h x (List.mem_of_mem_take hx), List.length_take, Nat.min_eq_left hk.le]
  rw [getElem!_pos l k hk]
  conv_lhs => rw [e, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  exact part_inner _ _ _ l1 (by rw [h _ (List.getElem_mem hk)]; exact hn)

/-- One step of the list of names. -/
def addName (ps : List Bytes) (x : Opened) : List Bytes := if x.pool ∈ ps then ps else ps ++ [x.pool]
theorem names_grow (l : List Opened) (ps : List Bytes) : (∃ t, l.foldl addName ps = ps ++ t ∧ t.length ≤ l.length ∧
    ∀ p ∈ t, ∃ x ∈ l, p = x.pool) ∧ ∀ x ∈ l, x.pool ∈ l.foldl addName ps := by
  induction l generalizing ps with
  | nil => exact ⟨⟨[], by simp, by simp, by simp⟩, by simp⟩
  | cons a l ih =>
    obtain ⟨⟨t, e, lt, mt⟩, mem⟩ := ih (addName ps a)
    have ha : a.pool ∈ addName ps a := by unfold addName; split <;> simp [*]
    rw [List.foldl_cons]
    refine ⟨?_, fun x hx => ?_⟩
    · by_cases c : a.pool ∈ ps
      · refine ⟨t, by rw [e, addName, if_pos c], by simp; omega, fun p hp => ?_⟩
        obtain ⟨x, hx, r⟩ := mt p hp
        exact ⟨x, by simp [hx], r⟩
      · refine ⟨a.pool :: t, by rw [e, addName, if_neg c]; simp, by simp; omega, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨a, by simp, rfl⟩
        · obtain ⟨x, hx, r⟩ := mt p hp
          exact ⟨x, by simp [hx], r⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [e]; exact List.mem_append_left _ ha
      · exact mem x hx
theorem poolNames_eq (pool : Bytes) (l : List Opened) : poolNames pool l = l.foldl addName [pool] := rfl
theorem readList_request (pool : Bytes) (S approvers w : ℕ) (l : List Opened) (ctx msg : Bytes) (hp : pool.length = 16)
    (hS : S < 2 ^ 16) (ha : approvers < 2 ^ 16) (hw : w < 256) (hl : 1 ≤ l.length ∧ l.length ≤ 64)
    (ho : ∀ o ∈ l, o.pool.length = 16 ∧ o.j < 2 ^ 16) (hc : ctx.length ≤ 255) :
    readList (listRequest pool S approvers w l ctx msg) = .ok ⟨S, approvers, ctx, msg, pool, w, l.map fun o => (o.pool, o.j)⟩ := by
  obtain ⟨⟨t, et, lt, mt⟩, mem⟩ := names_grow l [pool]
  rw [← poolNames_eq] at et mem
  have t16 : ∀ p ∈ t, (id p).length = 16 := fun p hp => by obtain ⟨x, hx, rfl⟩ := mt p hp; exact (ho x hx).1
  have lf : (t.flatMap id).length = 16 * t.length := flat_length t id t16
  obtain ⟨ps, eps⟩ : ∃ ps, ps = pool :: t := ⟨_, rfl⟩
  have et' : poolNames pool l = ps := by rw [et, eps]; rfl
  rw [et'] at mem
  obtain ⟨F, eF⟩ : ∃ F : Opened → Bytes, F = fun x => le 1 (ps.idxOf x.pool) ++ le 2 x.j := ⟨_, rfl⟩
  have f3 : ∀ x ∈ l, (F x).length = 3 := fun x _ => by simp [eF]
  have lF : (l.flatMap F).length = 3 * l.length := flat_length l F f3
  obtain ⟨b, eb⟩ : ∃ b, b = pool ++ le 2 S ++ le 2 approvers ++ le 1 w ++ le 1 t.length ++ t.flatMap id ++ le 1 l.length ++ l.flatMap F ++
    le 1 ctx.length ++ ctx ++ msg := ⟨_, rfl⟩
  have e0 : listRequest pool S approvers w l ctx msg = b := by
    simp only [listRequest, et', eb, eF, eps, List.length_cons, Nat.add_sub_cancel, List.tail_cons, List.flatMap_id]
  have lb : b.length = 24 + 16 * t.length + 3 * l.length + ctx.length + msg.length := by
    simp only [eb, List.length_append, le_length, hp, lf, lF]; omega
  have n0 : b.take 16 = pool := by rw [eb]; simp only [List.append_assoc]; exact List.take_left' hp
  have n16 : num b 16 2 = S := by
    rw [← num_mid pool (le 2 approvers ++ le 1 w ++ le 1 t.length ++ t.flatMap id ++ le 1 l.length ++ l.flatMap F ++
      le 1 ctx.length ++ ctx ++ msg) 2 S hp hS, eb]; simp only [List.append_assoc]
  have n18 : num b 18 2 = approvers := by
    rw [← num_mid (pool ++ le 2 S) (le 1 w ++ le 1 t.length ++ t.flatMap id ++ le 1 l.length ++ l.flatMap F ++
      le 1 ctx.length ++ ctx ++ msg) 2 approvers (i := 18) (by simp [hp]) ha, eb]; simp only [List.append_assoc]
  have n20 : num b 20 1 = w := by
    rw [← num_mid (pool ++ le 2 S ++ le 2 approvers) (le 1 t.length ++ t.flatMap id ++ le 1 l.length ++ l.flatMap F ++
      le 1 ctx.length ++ ctx ++ msg) 1 w (i := 20) (by simp [hp]) hw, eb]; simp only [List.append_assoc]
  have n21 : num b 21 1 = t.length := by
    rw [← num_mid (pool ++ le 2 S ++ le 2 approvers ++ le 1 w) (t.flatMap id ++ le 1 l.length ++ l.flatMap F ++
      le 1 ctx.length ++ ctx ++ msg) 1 t.length (i := 21) (by simp [hp]) (by omega), eb]; simp only [List.append_assoc]
  have names : upTo t.length (fun n => part b (22 + 16 * n) 16) = t := by
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    have := part_inner (pool ++ le 2 S ++ le 2 approvers ++ le 1 w ++ le 1 t.length) (t.flatMap id) (le 1 l.length ++ l.flatMap F ++
      le 1 ctx.length ++ ctx ++ msg) (i := 22) (j := 16 * n + 0) (n := 16) (by simp [hp]) (by omega)
    rw [flat_part t id t16 h2 (by omega), getElem!_pos t n h2] at this
    simp only [upTo, List.getElem_map, List.getElem_range]
    rw [eb]
    simp only [List.append_assoc] at this ⊢
    rw [Nat.add_zero] at this
    rw [this, part, List.drop_zero, List.take_of_length_le (t16 _ (List.getElem_mem h2)).le]; rfl
  have la : (pool ++ le 2 S ++ le 2 approvers ++ le 1 w ++ le 1 t.length ++ t.flatMap id).length = 22 + 16 * t.length := by
    simp only [List.length_append, le_length, hp, lf]
  have nL : num b (22 + 16 * t.length) 1 = l.length := by
    rw [← num_mid _ (l.flatMap F ++ le 1 ctx.length ++ ctx ++ msg) 1 l.length la (by omega), eb]; simp only [List.append_assoc]
  have inner (k : ℕ) (hk : k < l.length) (j n : ℕ) (h : j + n ≤ 3) :
      part b (22 + 16 * t.length + 1 + (3 * k + j)) n = part (F l[k]!) j n := by
    rw [← flat_part l F f3 hk h, ← part_inner (pool ++ le 2 S ++ le 2 approvers ++ le 1 w ++ le 1 t.length ++ t.flatMap id ++
      le 1 l.length) (l.flatMap F) (le 1 ctx.length ++ ctx ++ msg) (i := 22 + 16 * t.length + 1)
      (by rw [List.length_append, la, le_length]) (by omega), eb]
    simp only [List.append_assoc]
  have memk (k : ℕ) (hk : k < l.length) : l[k]! ∈ l := by rw [getElem!_pos l k hk]; exact List.getElem_mem _
  have lps : ps.length = t.length + 1 := by rw [eps]; rfl
  have idx (k : ℕ) (hk : k < l.length) : num b (22 + 16 * t.length + 1 + 3 * k) 1 = ps.idxOf l[k]!.pool := by
    have := List.idxOf_lt_length_of_mem (mem _ (memk k hk))
    rw [num, show 3 * k = 3 * k + 0 from rfl, inner k hk 0 1 (by omega), eF]
    exact num_mid [] _ 1 _ rfl (by omega)
  have jk (k : ℕ) (hk : k < l.length) : num b (22 + 16 * t.length + 2 + 3 * k) 2 = l[k]!.j := by
    rw [num, show 22 + 16 * t.length + 2 + 3 * k = 22 + 16 * t.length + 1 + (3 * k + 1) by omega, inner k hk 1 2 (by omega), eF]
    have := num_mid (le 1 (ps.idxOf l[k]!.pool)) [] 2 l[k]!.j (i := 1) (by simp) (ho _ (memk k hk)).2
    rwa [List.append_nil] at this
  have le' : (pool ++ le 2 S ++ le 2 approvers ++ le 1 w ++ le 1 t.length ++ t.flatMap id ++ le 1 l.length ++ l.flatMap F).length =
      22 + 16 * t.length + 1 + 3 * l.length := by rw [List.length_append, List.length_append, la, le_length, lF]
  have nc : num b (22 + 16 * t.length + 1 + 3 * l.length) 1 = ctx.length := by
    rw [← num_mid _ (ctx ++ msg) 1 ctx.length le' (by omega), eb]; simp only [List.append_assoc]
  have pc : part b (22 + 16 * t.length + 1 + 3 * l.length + 1) ctx.length = ctx := by
    rw [eb]; exact part_mid _ _ _ (by rw [List.length_append, le', le_length]) rfl
  have pm : b.drop (22 + 16 * t.length + 1 + 3 * l.length + 1 + ctx.length) = msg := by
    rw [eb]; exact List.drop_left' (by rw [List.length_append, List.length_append, le', le_length])
  rw [e0, readList, need_pos (by omega), step_ok]
  simp only [n0, n16, n18, n20, n21, names, nL, nc, pc, pm, ← eps]
  rw [need_pos ⟨hl.1, hl.2, by omega, fun k hk => by rw [idx k hk]; exact List.idxOf_lt_length_of_mem (mem _ (memk k hk))⟩, step_ok,
    step_pure]
  congr 2
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < l.length := by simpa using h2
  have := List.idxOf_lt_length_of_mem (mem _ (memk k hk))
  simp only [upTo, List.getElem_map, List.getElem_range]
  rw [idx k hk, jk k hk, getElem!_pos ps _ this, List.getElem_idxOf, getElem!_pos l k hk]
end Refine.Ogive.Sess
