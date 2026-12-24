import Seed.Proof.SessionBase
/-! # Paths: the game as a tree, the book, later states, and the machine's honest values -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P}

section Machine
variable {τ : Types} {q : Plan p τ} {e : Env p τ} {m m' m'' : Member p τ} {x : Inbox p τ} {y : Post p τ}
theorem Member.Ext.refl (m : Member p τ) : m.Ext m :=
  ⟨le_rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem Member.Ext.trans (h : m.Ext m') (h' : m'.Ext m'') : m.Ext m'' :=
  ⟨h.rank.trans h'.rank, fun a => (h'.joins (a.trans h.rank)).trans (h.joins a),
    fun a => (h'.held (a.trans h.rank)).trans (h.held a), fun a => (h'.counted (a.trans h.rank)).trans (h.counted a),
    fun a => (h'.files (a.trans h.rank)).trans (h.files a), fun a => (h'.coin (a.trans h.rank)).trans (h.coin a),
    fun a => (h'.shown (a.trans h.rank)).trans (h.shown a), fun a => (h'.table (a.trans h.rank)).trans (h.table a)⟩
theorem settle_eq (h : settle q e m = some (m', y)) : ∃ c l, (l = .file ∨ l = .echo) ∧
    m' = { m with counted := c, last := some l } := by
  unfold settle plain at h
  dsimp only at h
  split_ifs at h <;> cases h
  · exact ⟨_, _, .inr rfl, rfl⟩
  · exact ⟨_, _, .inl rfl, rfl⟩
/-- A round keeps each field that the member has fixed, and moves on. -/
theorem round_ext (h : round q e m x = some (m', y)) : m.Ext m' ∧ m.rank < m'.rank := by
  unfold round at h
  split at h <;> rename_i hl
  · cases h
    refine ⟨by constructor <;> simp [Member.rank, hl], by simp [Member.rank, hl, Step.rank]⟩
  · unfold deal at h
    dsimp only at h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · cases h
    refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · obtain ⟨c, l, h1, rfl⟩ := settle_eq h
      rcases h1 with rfl | rfl <;>
        refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
    · cases h
      refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · obtain ⟨c, l, h1, rfl⟩ := settle_eq h
    rcases h1 with rfl | rfl <;>
      refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h
    refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · unfold coin at h
    split_ifs at h <;> cases h <;>
      refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · unfold spread at h
    obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · unfold gather at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · unfold «show» at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine ⟨by constructor <;> simp [Member.rank, hl, Step.rank], by simp [Member.rank, hl, Step.rank]⟩
  · cases h
theorem mem_dom {α : Type} {s : S} {x : F → Option α} {j : F} :
    j ∈ dom (p := p) s x ↔ j ∈ p.committee s ∧ (x j).isSome := mem_filter
end Machine

namespace Frame
variable {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

theorem law_both {Q St : Type} {R : Q → Type} (step : Q → St → St) (init : St) (reply : St → St → (x : Q) → R x)
    (E : α → St → Prop) (𝒜 : Prog Q R α) (xs : List Q) :
    ((lawWith (fun x s => .pure (reply s (step x s) x, step x s)) 𝒜 (xs.foldr step init)).map
      fun r => E r.1 r.2) True = Tree.val (fun xs x => reply (xs.foldr step init) ((x :: xs).foldr step init) x)
        (fun a ys => if E a (ys.foldr step init) then 1 else 0) 𝒜 xs := by
  induction 𝒜 generalizing xs with
  | ret a =>
    simp only [lawWith, Tree.val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (xs.foldr step init) <;> simp [hE]
  | draw q k ih => simp only [lawWith, Tree.val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [lawWith, Tree.val, PMF.pure_bind]
    exact ih _ (x :: xs)
theorem play_eq (real : Bool) (𝒜 : w.Adversary Y α) (E : α → w.Draws Y → w.State → Prop) :
    play rule real 𝒜 E = (Tree.prob (rep rule real) 𝒜 fun a z xs => E a z (after rule z xs)).toReal := by
  unfold play chance Tree.prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_both (fun x σ => step z σ rule x) {} (fun σ σ' => reply z σ real σ') (fun a s => E a z s) 𝒜 []

theorem calls_congr {𝒜 : w.Adversary Y α} {o o' : w.Call → Bool} {n : ℕ} (h : 𝒜.Calls o n) (e : ∀ x, o' x = o x) :
    𝒜.Calls o' n := funext e ▸ h
theorem after_cons (x : w.Call) : after rule z (x :: xs) = step z (after rule z xs) rule x := rfl
theorem Book.step_of_move {b : w.Book} {x : w.Call} (h : b.move x = b) : b.step rule x = b := by
  unfold Book.step
  split_ifs <;> simp [h]
theorem book_step (x : w.Call) : (step z σ rule x).book = σ.book.step rule x := by
  cases x
  case round π x =>
    rw [Book.step_of_move rfl]
    simp only [step]
    split <;> rfl
  case fix t =>
    rw [Book.step_of_move rfl]
    simp only [step]
    split_ifs <;> rfl
  all_goals rfl
theorem book_after : (after rule z xs).book = bookAfter rule xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [after_cons, book_step, ih]; rfl

theorem State.Le.refl (σ : w.State) : σ.Le σ := by
  constructor <;> first | exact Subset.refl _ | exact fun _ => .refl _ | exact fun _ _ h => h | exact List.Subset.refl _
theorem State.Le.trans {σ'' : w.State} (h : σ.Le σ') (h' : σ'.Le σ'') : σ.Le σ'' :=
  ⟨h.corrupt.trans h'.corrupt, h.exposed.trans h'.exposed, h.exposedTail.trans h'.exposedTail, h.votes.trans h'.votes,
    h.tails.trans h'.tails, h.seedTests.trans h'.seedTests, h.tailTests.trans h'.tailTests, h.asked.trans h'.asked,
    fun π => (h.mem π).trans (h'.mem π), List.Subset.trans h.log h'.log, fun r D a => h'.record r D (h.record r D a),
    List.Subset.trans h.fixed h'.fixed⟩
theorem le_move (x : w.Call) : σ.Le { σ with book := σ.book.move x } := by
  have h := State.Le.refl σ
  cases x
  case hashPad => exact { h with asked := subset_insert _ _ }
  case corrupt =>
    exact { h with corrupt := subset_insert _ _, exposed := subset_union_left, exposedTail := subset_union_left }
  case erase => exact { h with }
  case vote => exact { h with votes := subset_insert _ _ }
  case tail =>
    simp only [Book.move]
    split_ifs
    · exact h
    · exact { h with tails := subset_insert _ _ }
  case testSeed => exact { h with seedTests := subset_insert _ _ }
  case testTail =>
    simp only [Book.move]
    split_ifs
    · exact h
    · exact { h with tailTests := subset_insert _ _ }
  all_goals exact h
theorem le_book (x : w.Call) : σ.Le { σ with book := σ.book.step rule x } := by
  unfold Book.step
  split_ifs
  · exact le_move x
  · exact .refl σ
theorem out_ext {π : Pr} {x m y} (h : out z σ π x = some (m, y)) :
    (σ.mem π).Ext m ∧ (σ.mem π).rank < m.rank := by
  unfold out at h
  split_ifs at h
  exact round_ext h
theorem le_step (x : w.Call) : σ.Le (step z σ rule x) := by
  have h := State.Le.refl σ
  cases x
  case round π x =>
    simp only [step]
    split
    · rename_i m y ho
      refine { h with mem := fun ρ => ?_, log := List.subset_cons_self _ _, record := fun r D e => ?_ }
      · by_cases e : ρ = π
        · subst e
          simpa using (out_ext ho).1
        · simpa [Function.update_of_ne e] using Member.Ext.refl _
      · simp [e]
    · exact h
  case fix t =>
    simp only [step]
    split_ifs
    · exact { h with fixed := List.subset_cons_self _ _ }
    · exact h
  all_goals exact le_book _
theorem le_after (h : ys <:+ xs) : (after rule z ys).Le (after rule z xs) := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact .refl _
  | cons x t ih => exact ih.trans (le_step x)
theorem exposedIn_mono {X X' : Finset Pr} (h : X ⊆ X') : w.exposedIn X r ⊆ w.exposedIn X' r := fun j hj => by
  obtain ⟨h1, x, hx, h2⟩ := mem_filter.1 hj
  exact mem_filter.2 ⟨h1, x, hx, fun ⟨π, hπ, a⟩ => h2 ⟨π, fun b => hπ (h b), a⟩⟩
theorem book_aux : BookOk (bookAfter (w := w) rule xs) ∧ (bookAfter rule xs).cleared ⊆ (bookAfter rule xs).wiped := by
  induction xs with
  | nil => exact ⟨⟨Subset.refl _, by simp [bookAfter], by simp [bookAfter]⟩, Subset.refl _⟩
  | cons x xs ih =>
    change BookOk ((bookAfter rule xs).step rule x) ∧
      ((bookAfter rule xs).step rule x).cleared ⊆ ((bookAfter rule xs).step rule x).wiped
    generalize bookAfter rule xs = b at ih
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ih
    unfold Book.step
    split_ifs
    swap
    · exact ⟨⟨h1, h2, h3⟩, h4⟩
    cases x
    case corrupt a =>
      refine ⟨⟨union_subset_union h1 fun π hπ => ?_, fun π hπ => ?_, h3⟩, h4⟩
      · obtain ⟨a1, a2⟩ := mem_filter.1 hπ
        exact mem_filter.2 ⟨mem_compl.2 fun b => mem_compl.1 a1 (h4 b), a2⟩
      · rcases mem_union.1 hπ with a1 | a1
        · exact mem_insert_of_mem (h2 π a1)
        · exact mem_insert.2 (.inl (mem_filter.1 a1).2)
    case erase π all =>
      refine ⟨⟨h1, h2, h3⟩, ?_⟩
      simp only [Book.move]
      split_ifs
      · exact insert_subset_insert _ h4
      · exact h4.trans (subset_insert _ _)
    case tail r v =>
      simp only [Book.move]
      split_ifs with a
      · exact ⟨⟨h1, h2, h3⟩, h4⟩
      · refine ⟨⟨h1, h2, fun y hy => ?_⟩, h4⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact a
        · exact h3 y hy
    case testTail r v =>
      simp only [Book.move]
      split_ifs with a
      · exact ⟨⟨h1, h2, h3⟩, h4⟩
      · refine ⟨⟨h1, h2, fun y hy hy' => ?_⟩, h4⟩
        rcases mem_insert.1 hy' with rfl | hy'
        · exact a hy
        · exact h3 y hy hy'
    all_goals exact ⟨⟨h1, h2, h3⟩, h4⟩
theorem bookOk_after : BookOk (bookAfter rule xs) := book_aux.1
/-- Under the rule Safe each tested row is safe at the end. -/
theorem safe_after : (∀ y ∈ (bookAfter (w := w) Safe xs).seedTests, Safe (bookAfter Safe xs) y.1 (p.row y.2) false) ∧
    ∀ y ∈ (bookAfter (w := w) Safe xs).tailTests, Safe (bookAfter Safe xs) y.1 y.2 true := by
  induction xs with
  | nil => simp [bookAfter]
  | cons x xs ih =>
    change (∀ y ∈ ((bookAfter Safe xs).step Safe x).seedTests,
      Safe ((bookAfter Safe xs).step Safe x) y.1 (p.row y.2) false) ∧
      ∀ y ∈ ((bookAfter Safe xs).step Safe x).tailTests, Safe ((bookAfter Safe xs).step Safe x) y.1 y.2 true
    unfold Book.step
    split_ifs with h
    · exact h
    · exact ih

variable (π : Pr) (m : Member p w.τ)
theorem streamTo_eq (j : F) :
    streamTo w.plan (w.env z π) m j = hstream z (w.attempt π, m.joins) (w.point π) j := by
  rfl
theorem pairs_own : pairs w.plan (w.env z π) m (w.point π) 0 (w.env z π).own =
    truePairs z (w.attempt π, m.joins) (w.point π) 0 := by
  funext v
  simp only [truePairs, trueKey, secret, if_true]
  rfl
theorem pairs_file (h0 : w.point π ≠ 0) (j : F) :
    pairs w.plan (w.env z π) m j (w.point π) (w.filed (w.attempt π, m.joins) (w.point π) j).2 =
      truePairs z (w.attempt π, m.joins) j (w.point π) := by
  funext v
  simp only [truePairs, trueKey, secret, if_neg h0]
  rfl
theorem sharing_eq (x : F) :
    sharing w.plan (w.env z π) m x = hshare z (w.attempt π, m.joins) (w.point π) x := by
  unfold sharing hshare
  simp only [streamTo_eq, ← pairs_own]
  rfl
theorem parts_eq (j : F) : parts w.plan (w.env z π) m j = hparts z (w.attempt π, m.joins) (w.point π) j := by
  unfold parts hparts
  simp only [streamTo_eq, sharing_eq]
  rfl
theorem dealing_eq : dealing w.plan (w.env z π) m = hdealing z (w.attempt π, m.joins) (w.point π) := by
  unfold dealing hdealing
  simp only [parts_eq, sharing_eq]
  rfl
theorem checked_eq (i j : F) (d : Dealing (F := F) w.τ) (κ : w.τ.Key) (rest : Option (Point p w.τ)) :
    checked w.plan (w.env z π) m i j d κ rest = hchecked z (w.attempt π, m.joins) i j d κ rest := rfl
variable {π m}
theorem Ok.zero (hw : w.Ok N B ε η) (s : S) : (0 : F) ∉ p.committee s := (hw.setup.2.1 s).1
theorem Ok.lt (hw : w.Ok N B ε η) (s : S) : p.f s < p.T s := (hw.setup.2.1 s).2.2
theorem membersOf_subset : w.membersOf r ⊆ p.committee r.1 := filter_subset _ _
theorem card_nodes (hw : w.Ok N B ε η) {i : F} (hi : w.Live r i) : #(w.nodesOf r i) = p.f r.1 + 1 := by
  obtain ⟨h1, h2⟩ := hw.streamed r.1 (w.membersOf r) i hi.1 ((hw.lt _).trans_le hi.2)
  rw [nodesOf, card_insert_of_notMem fun a => hw.zero _ (membersOf_subset (mem_of_mem_erase (h1 a))), h2]
theorem poly_hshare (hw : w.Ok N B ε η) {i : F} (hi : w.Live r i) : Poly (p.f r.1 + 1) (hshare z r i) :=
  card_nodes hw hi ▸ poly_through _ _
theorem hshare_zero (i : F) : (hshare z r i 0).1 = (truePairs z r i 0, z.part r i) := by
  rw [hshare, through_node (show (0 : F) ∈ w.nodesOf r i from mem_insert_self _ _), if_pos rfl]
/-- An honest dealer's post passes each member's check under the key that it encapsulated, with the dealer's point. -/
theorem hchecked_honest (hz0 : (0 : F) ∉ p.committee r.1) {i j : F} (hj : j ∈ (w.membersOf r).erase i) {c}
    (hc : w.dealt r i j = some c) : ∃ o, hparts z r i j = some (c.1, o) ∧
      hchecked z r i j (hdealing z r i) c.2 o = some (hshare z r i j).1 := by
  have hm := mem_dom.1 (mem_of_mem_erase hj)
  have h0 : j ≠ 0 := fun e => hz0 (e ▸ hm.1)
  have hs : hstream z r i j = z.stream r i j c.2 := by rw [hstream, hc]; rfl
  have hy : z.stream r i j c.2 + (if j ∈ w.nodesOf r i then none else
      some (hshare z r i j - hstream z r i j)).getD 0 = hshare z r i j := by
    split_ifs with h
    · rw [hshare, through_node h, if_neg h0, hs, Option.getD_none, add_zero]
    · rw [Option.getD_some, hs, add_sub_cancel]
  have hp : Poly #(w.nodesOf r i) (hshare z r i) := poly_through _ _
  have hz : through (w.nodesOf r i) (hdealing z r i).2 j = (hshare z r i j).2 +
      w.base.check (z.weigh r i (hparts z r i)) (hshare z r i j).1 :=
    (through_congr (fun x hx => if_pos hx) j).trans (through_poly ((hp.map (LinearMap.snd F _ _)).add
      ((hp.map (LinearMap.fst F _ _)).map (w.base.check _))) le_rfl j)
  refine ⟨if j ∈ w.nodesOf r i then none else some (hshare z r i j - hstream z r i j),
    (if_pos hj).trans (by rw [hc]; rfl), ?_⟩
  simp only [hchecked, hy]
  rw [if_pos ⟨by split_ifs with h <;> simp [h], hz⟩]
theorem accepted_honest (hw : w.Ok N B ε η) {i j : F} (hi : w.Live r i) (hj : j ∈ (w.membersOf r).erase i) {ρ : Pr}
    (h1 : w.attempt ρ = r.1) (h2 : w.point ρ = j) (h3 : r.2 j = some (w.keys ρ)) :
    accepted z r i j (hdealing z r i) = some (hshare z r i j).1 := by
  obtain ⟨c, hc⟩ : ∃ c, w.dealt r i j = some c := ⟨_, by rw [dealt, h3]; rfl⟩
  obtain ⟨o, e, h⟩ := hchecked_honest (z := z) (hw.zero _) hj hc
  rw [accepted, show (hdealing z r i).1 j = _ from e, Option.bind_some, keyAt_keys r h3,
    (hw.exact r i j).1 ρ h1 h2 h3 c hc, h]
end Frame
end Seed.Session
