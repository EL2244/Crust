import LargeTables.Proof.Wire.Honest.All

/-! # Honest runs on messages: views of bodies, and steps of the book -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus Position lookUp firstAdmitted)
open MoulinCores (Chal commitment)
open LargeTables.Signer.Honest (Guide pickAt cAt plusAt Full viewAt law_digest law_each law_challenge law_mapM filterMap_picks enter enter_apply)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {C : Finset p.Party} {Q : ℕ} {key : Key} {G : Guide p} {V : Vault p} {l : Listing p}

/-! ## The view of a body -/
/-- The number of requests that were done before position i. -/
def done (c : List ℕ) (i : ℕ) : ℕ := #{k ∈ range c.length | (c.take (k + 1)).sum ≤ i}
theorem sum_take_le (c : List ℕ) (k : ℕ) : (c.take k).sum ≤ c.sum := (List.take_sublist k c).sum_le_sum fun _ _ => Nat.zero_le _
theorem done_lt {c : List ℕ} {i : ℕ} (h : i < c.sum) : done c i < c.length := by
  have ne : c ≠ [] := by rintro rfl; simp at h
  have l := List.length_pos_iff.2 ne
  refine (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun e => ?_⟩)).trans_eq (card_range _)
  have : c.length - 1 ∈ ({k ∈ range c.length | (c.take (k + 1)).sum ≤ i} : Finset ℕ) := e.symm ▸ mem_range.2 (by omega)
  rw [mem_filter, show c.length - 1 + 1 = c.length by omega, List.take_length] at this
  omega
theorem done_snoc (c : List ℕ) (a : ℕ) {i : ℕ} (h : i < c.sum + a) : done (c ++ [a]) i = done c i := by
  unfold done
  rw [List.length_append, List.length_singleton, range_add_one, filter_insert, if_neg (by rw [List.take_of_length_le (by simp)]; simp; omega)]
  exact congrArg _ (filter_congr fun k hk => by rw [List.take_append_of_le_length (mem_range.1 hk)])
theorem done_all {c : List ℕ} {i : ℕ} (h : c.sum ≤ i) : done c i = c.length := by
  rw [done, filter_true_of_mem fun k _ => (sum_take_le c _).trans h, card_range]
theorem home_snoc_old {v : View p} {c : List ℕ} {a i : ℕ} (h : i < c.sum) : home { v with counts := c ++ [a] } i = home { v with counts := c } i := by
  have := done_lt h
  show ({ v with counts := (c ++ [a]).take (done (c ++ [a]) i + 1) } : View p) = { v with counts := c.take (done c i + 1) }
  rw [done_snoc c a (by omega), List.take_append_of_le_length this]
theorem home_snoc_new {v : View p} {c : List ℕ} {a i : ℕ} (h : c.sum ≤ i) (h' : i < c.sum + a) :
    home { v with counts := c ++ [a] } i = { v with counts := c ++ [a] } := by
  show ({ v with counts := (c ++ [a]).take (done (c ++ [a]) i + 1) } : View p) = _
  rw [done_snoc c a h', done_all h, List.take_of_length_le (by simp)]
theorem home_length (v : View p) (i : ℕ) : (home v i).counts.length ≤ v.counts.length := List.length_take_le' _ _

/-! ## Picks -/
theorem law_hash (x : Bytes) (T : Shifts p) : lawWith (calm H) (hash (p := p) x) T = PMF.pure (H x, T) := lawWith_call ..
theorem pick_mem {i : ℕ} (hi : i < l.positions.length) {T : Shifts p} {r} (hr : r ∈ (lawWith (calm H) (pick key.pub l (V.coins l.coin) i) T).support)
    (h : Agrees G r.2) : r.1 = pickAt H key G V l i ∧ r.2 (V.coins l.coin, l, i) ≠ none := by
  have e := List.getElem?_eq_getElem hi
  simp only [pick, e] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [vault, lawWith_call] at hy
  obtain ⟨-, b⟩ := mem_lookUp.1 hy
  rw [lawWith_seq, law_digest law_hash, PMF.pure_bind, lawWith_map, law_each (a := chalAt H key l l.positions[i] y.1) fun j => by
    rw [lawWith_map, law_challenge law_hash, PMF.pure_map]; simp only [chalAt, hashAt, commitment, Key.pub], PMF.pure_map] at hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  have t : y.2 (V.coins l.coin, l, i) = some y.1 := by rw [b, enter_apply, if_pos rfl]
  exact ⟨by simp only [pickAt, e, Option.bind_some, plusAt, h _ _ t], by simp [t]⟩
theorem picks_mem (is : List ℕ) (hi : ∀ i ∈ is, i < l.positions.length) {T : Shifts p} {r}
    (hr : r ∈ (lawWith (calm H) (is.mapM (pick key.pub l (V.coins l.coin))) T).support) (h : Agrees G r.2) :
    r.1 = is.map (pickAt H key G V l) ∧ ∀ i ∈ is, r.2 (V.coins l.coin, l, i) ≠ none := by
  induction is generalizing T r with
  | nil => rw [List.mapM_nil] at hr; rw [mem_lawWith_pure.1 hr]; simp
  | cons i is ih =>
    rw [List.mapM_cons] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    have gr := calm_grows _ _ z hz
    obtain ⟨a, b⟩ := pick_mem (hi i (by simp)) hy (h.back gr)
    obtain ⟨c, d⟩ := ih (fun j h => hi j (by simp [h])) hz h
    refine ⟨by simp [a, c], fun j hj => (List.mem_cons.1 hj).elim (fun e => ?_) (d j)⟩
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 b
    rw [e, gr _ _ hw]; simp

/-- Only party j changes, and it holds the list o with the marks it had. -/
structure Sends (B B' : Book p) (j : p.Party) (n : Name) (o : Open p) : Prop where
  (key : B'.key = B.key) (took : B'.took = B.took) (mark : B'.mark = B.mark) (lists : B'.lists = update B.lists j (update (B.lists j) n (some o)))
variable (H key G V l) in
def chalsOf : List Chal := (List.range l.positions.length).map (cAt H key G V l)
theorem number_mem {B : Book p} {j : p.Party} (hk : B.key = some key.pub) (lj : B.lists j l.coin = some { view := { list := l } }) {T : Shifts p} {r}
    (hr : r ∈ (lawWith (calm H) (Book.step C Q (.number j l.coin (V.coins l.coin)) B) T).support) (h : Agrees G r.2) :
    if Full H key G V l then (∀ i < l.positions.length, r.2 (V.coins l.coin, l, i) ≠ none) ∧
      (∃ D, r.1.1 = some (⟨viewAt H key G V l [], chalsOf H key G V l⟩, D)) ∧ Sends B r.1.2 j l.coin ⟨viewAt H key G V l [], chalsOf H key G V l⟩
    else r.1 = (none, B.leave j l.coin fun _ => False) ∧ ∀ i < l.positions.length, r.2 (V.coins l.coin, l, i) ≠ none := by
  simp only [Book.step, hk, Book.act, lj, Option.elim_some, if_true] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  have gr := calm_grows _ _ r hr
  obtain ⟨e1, dr⟩ := picks_mem _ (fun i hi => List.mem_range.1 hi) hy (h.back gr)
  have full : Full H key G V l ↔ none ∉ (List.range l.positions.length).map (pickAt H key G V l) := by simp [Full]
  rw [e1] at hr
  split_ifs with f
  · rw [if_neg (full.1 f), filterMap_picks (full.1 f)] at hr
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (dr i (List.mem_range.2 hi))
      rw [gr _ _ hw]; simp
    cases e : (B.send j l.coin _).records l.coin with
    | none => rw [e] at hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩
    | some x =>
      rw [e, Option.elim_some] at hr
      split_ifs at hr
      · obtain ⟨z, -, hr⟩ := mem_lawWith_seq.1 hr
        obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩
      · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩
  · rw [if_pos (not_not.1 (mt full.2 f))] at hr
    rw [mem_lawWith_pure.1 hr]
    exact ⟨rfl, fun i hi => dr i (List.mem_range.2 hi)⟩
theorem still_release {B : Book p} {j n D c o k} (hk : B.key = some k) (nx : B.next j n D c = some o) : let B' := still C Q B (.release j n D c)
    (p.chain → Sends B B' j n o) ∧ B'.key = B.key ∧ B'.took = B.took ∧ ∀ i ≠ j, B'.mark i = B.mark i ∧ B'.lists i = B.lists i := by
  simp only [still, Book.step, hk, Book.act, nx, Option.elim_some, pure]
  cases (B.send j n o).records n <;> simp only [Option.elim_none, Option.elim_some] <;> split_ifs with a <;>
    refine ⟨fun c => by first | exact ⟨hk.symm ▸ rfl, rfl, rfl, rfl⟩ | contradiction, hk.symm ▸ rfl, rfl, fun i hi => ?_⟩ <;>
    simp [Book.send, Book.note, Book.leave, Book.setMarks, update_of_ne hi]

end LargeTables.Wire.Calm
