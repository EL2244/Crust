import MoulinHelped.Adaptive.Static.Proof.Findings.Deal
import MoulinHelped.Adaptive.Witness.Pads
import MoulinHelped.Adaptive.Witness.RoundWalk
/-! # A four-round session across a fall -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {g : Tables} {b : Session G} {o : Party G → OutputShares} {v : ℕ → Party G → Vals} {π : ℕ → Table G} {R n n' n'' : Party G → ℕ} {z : Stand G}
  {P : Party G → ℕ → Prop}

/-- The steps l lead from the counts n to the counts n', and each meets P. -/
inductive Leads (P : Party G → ℕ → Prop) : (Party G → ℕ) → List (Party G × ℕ) → (Party G → ℕ) → Prop
  | nil (n : Party G → ℕ) : Leads P n [] n
  | cons {n n' : Party G → ℕ} {i k l} : n i = k → P i k → Leads P (update n i (k + 1)) l n' → Leads P n ((i, k) :: l) n'
theorem Leads.append {l l'} (h : Leads P n l n') (h' : Leads P n' l' n'') : Leads P n (l ++ l') n'' := by
  induction h with
  | nil => exact h'
  | cons e p _ ih => exact .cons e p (ih h')
theorem Leads.grows {l} (h : Leads P n l n') : (∀ i, n i ≤ n' i) ∧ ∀ y ∈ l, n' y.1 ≠ 0 := by
  induction h with
  | nil => exact ⟨fun _ => le_rfl, nofun⟩
  | @cons n n' i k l e p _ ih =>
    have := ih.1 i
    rw [update_self] at this
    refine ⟨fun i' => le_trans ?_ (ih.1 i'), fun y m => (List.mem_cons.1 m).elim (by rintro rfl; show n' i ≠ 0; omega) (ih.2 y)⟩
    by_cases u : i' = i
    · subst u; rw [update_self]; omega
    · rw [update_of_ne u]
theorem Leads.length {l} (h : Leads P n l n') : ∑ i, n i + l.length = ∑ i, n' i := by
  induction h with
  | nil => rfl
  | @cons n _ i k l e _ _ ih =>
    rw [← ih, sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i), sdiff_singleton_eq_erase, e, List.length_cons]; omega
/-- Each party of T makes its step of round k. -/
def wave (T : Finset (Party G)) (k : ℕ) : List (Party G × ℕ) := T.toList.map (·, k)
theorem Leads.wave {T : Finset (Party G)} {k} (h : ∀ i ∈ T, n i = k ∧ P i k) : Leads P n (wave T k) fun i => if i ∈ T then k + 1 else n i := by
  have all : ∀ (l : List (Party G)) (n : Party G → ℕ), l.Nodup → (∀ i ∈ l, n i = k ∧ P i k) → Leads P n (l.map (·, k)) fun i => if i ∈ l then k + 1 else n i := by
    intro l
    induction l with
    | nil => exact fun n _ _ => by simpa using .nil n
    | cons j l ih =>
      intro n nd h
      have nd := List.nodup_cons.1 nd
      refine .cons (h j List.mem_cons_self).1 (h j List.mem_cons_self).2 ?_
      convert ih (update n j (k + 1)) nd.2 fun i m => by
        rw [update_of_ne (by rintro rfl; exact nd.1 m)]; exact h i (List.mem_cons_of_mem _ m) using 2 with i
      by_cases u : i = j
      · subst u; simp
      · simp [u]
  simpa [Witness.wave] using all T.toList n T.nodup_toList fun i m => h i (mem_toList.1 m)
theorem Leads.waves {T : Finset (Party G)} : ∀ (c a : ℕ) (n : Party G → ℕ), (∀ i ∈ T, n i = a) → (∀ i ∈ T, ∀ k, a ≤ k → k < a + c → P i k) →
    Leads P n ((List.range' a c).flatMap (Witness.wave T)) fun i => if i ∈ T then a + c else n i
  | 0, a, n, h, _ => by
    rw [show (fun i => if i ∈ T then a + 0 else n i) = n from funext fun i => by split_ifs with m; exacts [(h i m).symm, rfl]]
    exact .nil n
  | c + 1, a, n, h, p => by
    rw [List.range'_succ, List.flatMap_cons]
    convert (Leads.wave fun i m => ⟨h i m, p i m a le_rfl (by omega)⟩).append
      (Leads.waves c (a + 1) _ (fun i m => if_pos m) fun i m k u w => p i m k (by omega) (by omega)) using 2 with i
    split_ifs
    exacts [by omega, rfl]
theorem At.walk (fresh : b.pool.image b.τ ≠ none) (live : b.ch g b.τ ≠ none)
    (test : ∀ i ∈ b.batch.task.signers, (b.out g 3 i).holds (v 2 i)) {F} {x : Party G → ℕ → Vals} {l}
    (p : Leads (fun i k => i ∈ b.batch.task.signers ∧ i ∉ F ∧ k < 4 ∧
      v k i = term b.batch.task i (b.out g k i) (o i) + padAmong (π k) (b.batch.task.signers \ F) i + x i k) n l n') :
    ∀ {R z}, At g b o v π R n z → z.fallen = F → ∃ R' z', (∀ i, n i ≠ 0 → R' i = R i) ∧
      Path g z (l.map fun y => Session.send { b with run := R' } y.1 y.2 (x y.1 y.2)) z' ∧ At g b o v π R' n' z' ∧ Keeps z z' := by
  induction p with
  | nil => exact fun h _ => ⟨_, _, fun _ _ => rfl, .nil _, h, rfl, rfl, rfl, rfl⟩
  | @cons n n' i k l e p _ ih =>
    rintro R z h rfl
    obtain ⟨c, z₁, hc, p₁, h₁, k₁⟩ := h.step fresh live p.1 p.2.1 p.2.2.1 e p.2.2.2 (test i p.1)
    obtain ⟨R', z', hR, p₂, h₂, k₂⟩ := ih h₁ (congrArg List.toFinset k₁.2.1)
    have at' : R' i = update R i c i := hR i (by simp)
    refine ⟨R', z', fun i' u => ?_, Path.append (xs := [_]) ?_ p₂, h₂, k₂.1.trans k₁.1, k₂.2.1.trans k₁.2.1, k₂.2.2.1.trans k₁.2.2.1, k₂.2.2.2.trans k₁.2.2.2⟩
    · by_cases w : i' = i
      · subst w; rw [at', update_self, hc (e ▸ u)]
      · rw [hR i' (by rwa [update_of_ne w]), update_of_ne w]
    · convert p₁ using 2
      simp only [Session.send, at']
theorem among_sum [Bad] (T : Table G) (S : Finset (Party G)) : ∑ i ∈ S, padAmong T S i = 0 :=
  Find.pads_cancel_of (o := fun j => ⟨fun i => (T j i, T i j), 0, 0⟩) (fun _ _ _ _ _ => rfl) _
theorem among_split (T : Table G) {S : Finset (Party G)} {i j} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    padAmong T (S \ {j}) i + padOver i {i, j} (fun _ => (T i j, T j i)) .online = padAmong T S i := by
  simp only [padAmong, padOver, if_pos hi, if_pos (mem_insert_self i {j}), if_pos (show i ∈ S \ {j} by simp [hi, ne])]
  rw [erase_insert (by simpa using ne), sum_singleton, sdiff_singleton_eq_erase, erase_right_comm, sum_erase_add _ _ (mem_erase.2 ⟨ne.symm, hj⟩)]
theorem over_zero (i : Party G) (S : Finset (Party G)) : padOver i S 0 .online = 0 := by
  have : (nth (0 : Fin (2 ^ 21) → Twin)) = 0 := by funext k; simp [nth]
  simp [padOver, this]
/-- The streams of j that a fall shows for round k. -/
def rowAt (π : ℕ → Table G) (S : Finset (Party G)) (j : Party G) (n : ℕ) (B : Finset (Party G)) (k : ℕ) : Party G → PairStreams × PairStreams :=
  if j ∈ S ∧ (k < n ∨ k = n ∧ B.Nonempty) then fun i => (π k j i, π k i j) else 0
/-- All that is added to the term of signer i in round k. -/
def padAt (names : Bool) (π : ℕ → Table G) (S : Finset (Party G)) (j : Party G) (n : ℕ) (B : Finset (Party G)) (k : ℕ) (i : Party G) : Vals :=
  if i = j then padOver j S (rowAt π S j n B k) .online else padAmong (π k) (S \ {j}) i +
    if names ∨ k < n ∨ k = n ∧ i ∈ B then padOver i {i, j} (fun _ => (rowAt π S j n B k i).swap) .online else 0
/-- The fall of a helper changes no pad. -/
theorem padAt_helper {S B : Finset (Party G)} {j i} {n k : ℕ} {names : Bool} (hi : i ∈ S) (hj : j ∉ S) : padAt names π S j n B k i = padAmong (π k) S i := by
  rw [padAt, if_neg (ne_of_mem_of_not_mem hi hj), show rowAt π S j n B k = 0 from if_neg fun u => hj u.1, sdiff_singleton_eq_erase, erase_eq_of_notMem hj]
  split_ifs
  exacts [add_eq_left.2 (over_zero _ _), add_zero _]
theorem padAt_seen {S B : Finset (Party G)} {j i} {n k : ℕ} {names : Bool} (h : k < n ∨ k = n ∧ B.Nonempty) (h' : names ∨ k < n ∨ k = n ∧ i ∈ B) (hi : i ∈ S) :
    padAt names π S j n B k i = padAmong (π k) S i := by
  by_cases hj : j ∈ S
  swap; · exact padAt_helper hi hj
  simp only [padAt, rowAt, if_pos (And.intro hj h), if_pos h']
  split_ifs with u
  · subst u; rfl
  · exact among_split _ hi hj u
theorem padAt_sum {S B : Finset (Party G)} {j} {n : ℕ} {names : Bool} (k) (h' : names ∨ k < n) : ∑ i ∈ S, padAt names π S j n B k i = 0 := by
  let _ := Bad.of (G := G) ∅
  by_cases hj : j ∈ S
  swap; · rw [sum_congr rfl fun i hi => padAt_helper hi hj, among_sum]
  by_cases h : k < n ∨ k = n ∧ B.Nonempty
  · rw [sum_congr rfl fun i hi => padAt_seen h (h'.imp_right .inl) hi, among_sum]
  · rw [← add_sum_erase _ _ hj, ← among_sum (π k) (S.erase j), padAt, if_pos rfl, rowAt, if_neg fun u => h u.2, over_zero, zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [padAt, if_neg (mem_erase.1 hi).1, if_pos (h'.imp_right .inl), rowAt, if_neg fun u => h u.2, sdiff_singleton_eq_erase]
    exact add_eq_left.2 (over_zero _ _)
theorem wave_snd {T : Finset (Party G)} {k y} (h : y ∈ wave T k) : y.2 = k := by obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; rfl
theorem waves_snd {T : Finset (Party G)} {a c y} (h : y ∈ (List.range' a c).flatMap (wave T)) : a ≤ y.2 ∧ y.2 < a + c := by
  obtain ⟨k, m, u⟩ := List.mem_flatMap.1 h
  rw [wave_snd u]; exact List.mem_range'_1.1 m
theorem wave_sorted (T : Finset (Party G)) (k) : (wave T k).Pairwise (·.2 ≤ ·.2) := List.pairwise_of_forall_mem_list fun _ u _ w => by rw [wave_snd u, wave_snd w]
theorem waves_sorted (T : Finset (Party G)) (a c) : ((List.range' a c).flatMap (wave T)).Pairwise (·.2 ≤ ·.2) :=
  List.pairwise_flatMap.2 ⟨fun k _ => wave_sorted T k, (List.pairwise_lt_range' (s := a) (n := c)).imp fun h _ u _ w => by rw [wave_snd u, wave_snd w]; exact h.le⟩
theorem mem_keys {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} : a ∈ l.map (·.1) ↔ l.lookup a ≠ none := by
  simp only [ne_eq, List.lookup_eq_none_iff, List.mem_map, not_forall, bne_iff_ne, not_not]
  exact ⟨fun ⟨y, m, e⟩ => ⟨y, m, e.symm⟩, fun ⟨y, m, e⟩ => ⟨y, m, e.symm⟩⟩
/-- A signer whose test fails says zeros. -/
theorem says_zeros {c y x} {a : OnlineRun G} {k f k' u} (h₁ : z.s.runs[c]? = some a) (h₂ : z.s.fast.waits.lookup c = some k) (h₃ : k y 0 = .send f k')
    (h₄ : z.s.fast.marks.lookup (a.party, a.transcript) = some u) (h₅ : ¬ f.holds u) :
    ∀ r ∈ (fixed g (z.answer (roundMove c (.inr y) x))).support, roundSaid _ r.1 = .sent { sum := 0 } := by
  let _ := Bad.of z.fallen
  refine leaves_fixed (P := fun r : Response G × Stand G => r.1 = Response.sent { sum := 0 }) g ?_
  have lt := (List.getElem?_eq_some_iff.1 h₁).1
  simp only [roundMove, Sum.elim_inr, Stand.answer, Stand.move, State.answer, h₁, h₂, h₃, State.fastSettle, List.getElem?_set_self lt, Option.elim_some]
  refine leaves_map (P := fun r : (Response G × State G) × _ => r.1.1 = Response.sent { sum := 0 }) (fun _ e => e) ?_
  show Leaves _ ((Option.elim (z.links.lookup _) _ _ >>= _) >>= _)
  refine leaves_bind (P := fun r : (Vals × State G) × _ => r.1.1 = 0) (fun r e => ?_) (leaves_bind (fun r _ => ?_) (leaves_any _))
  · obtain ⟨⟨_, _⟩, _⟩ := r
    cases e; rfl
  · obtain ⟨_, _⟩ := r
    dsimp only
    rw [if_neg (by simp only [State.last, List.tail_cons]; rw [show (⟨a.transcript.task, a.transcript.past⟩ : Transcript G) = a.transcript from rfl, h₄]; exact h₅)]
    rfl
theorem across {z₀ : Stand G} {j : Party G} {n : ℕ} {B : Finset (Party G)} {names : Bool} (fresh : b.pool.image b.τ ≠ none)
    (live : b.ch g b.τ ≠ none) (f₀ : z₀.falls = []) (l₀ : z₀.links = []) (m₀ : z₀.s.fast.marks = []) (o₀ : z₀.opened = []) (q₀ : z₀.s.sessions = [])
    (ready : ∀ i ∈ b.batch.task.signers ∪ b.batch.task.holders, ∃ a ∈ z₀.s.runs[b.ready i]?, a.party = i ∧ a.transcript = b.batch ∧ a.own.2 = o i ∧ a.result = some (some b.pool))
    (hj : j ∈ b.batch.task.signers ∪ b.batch.task.holders) (may : G.Bears {j}) (hn : n < 4) (hB : B ⊆ b.batch.task.signers)
    (hv : ∀ k i, v k i = term b.batch.task i (b.out g k i) (o i) + padAt names π b.batch.task.signers j n B k i)
    (test : ∀ i ∈ b.batch.task.signers, (b.out g 3 i).holds (v 2 i))
    (sums : ∀ k < 3, ((b.replies 3).getD k {}).sum = ∑ i ∈ b.batch.task.signers, (b.out g k i).shown (v k i) + coordinatorTerm b.batch.task o (b.out g k j))
    (two : (b.batch.task.signers.erase j).Nonempty) :
    ∃ R z₁ z, Session.Across { b with run := R } names g z₀ o j n B π z₁ z (b.out g · j) (fun k i => (b.out g k i).shown (v k i)) ∧
      heads z.w = heads z₀.w ∧ z.s.stored = z₀.s.stored ∧ (b.pool.key.keyNo, b.round 0, b.msg, muAt g b.pool b.msg) ∈ z.s.sessions ∧
      (∀ i ∈ b.batch.task.signers.erase j, (i, b.round 0) ∈ z.s.fast.marks.map (·.1)) ∧ (z.opened.map (·.2.2)).sum ≤ 4 * G.n ∧
      z.s.tags = z₀.s.tags ∧ (∀ y ∈ z.s.sessions, y.2.1 = b.round 0) ∧ (n = 0 → j ∉ B → (j, b.round 0) ∉ z.s.fast.marks.map (·.1)) ∧
      (∀ k < 4, b.row (z₁.history j) k = rowAt π b.batch.task.signers j n B k) ∧ (∀ i ∈ B.erase j, ∃ a, (z₁.without j).s.runs[R i]? = some a ∧ (z₁.without j).s.fast.waits.lookup (R i) = some (b.next g n i) ∧
        (z₁.without j).s.fast.marks.lookup (a.party, a.transcript) = some (v n i)) ∧
      (∀ i ∈ b.batch.task.signers, ∀ k, k < n ∨ k = n ∧ i ∈ B →
        z₁.links.lookup (b.round k) = some (π k) ∧ z₁.s.fast.marks.lookup (i, b.round k) = some (v k i)) ∧
      ∃ xs ys, xs.length + ys.length ≤ 4 * G.n ∧ Path g z₀ xs z₁ ∧ Path g (z₁.without j) ys z ∧
        ∀ a ∈ xs ++ ys, ∃ i k s keys, a = Session.send { b with run := R } i k (padOver i s keys .online) := by
  let _ := Bad.of (G := G) ∅
  set S := b.batch.task.signers with hS
  have e₀ : z₀.fallen = ∅ := by rw [Stand.fallen, f₀]; rfl
  have h₀ : At g b o v π 0 0 z₀ := ⟨fun i hi _ _ => ready i hi, nofun,
    fun i k _ => by simp [m₀], fun k _ => by simp [l₀], fun ⟨_, u⟩ => absurd rfl u, by simp [q₀], by simp [o₀]⟩
  let n₁ (i : Party G) := if i ∈ B then n + 1 else if i ∈ S then 0 + n else 0
  have seen {i k} (hi : i ∈ S) (u : k < n ∨ k = n ∧ i ∈ B) : i ∈ S ∧ i ∉ (∅ : Finset (Party G)) ∧ k < 4 ∧
      v k i = term b.batch.task i (b.out g k i) (o i) + padAmong (π k) (S \ ∅) i + 0 :=
    ⟨hi, notMem_empty _, by omega, by rw [hv, padAt_seen (u.imp_right fun w => ⟨w.1, i, w.2⟩) (.inr u) hi, sdiff_empty, add_zero]⟩
  let P (F : Finset (Party G)) (x : Party G → ℕ → Vals) (i : Party G) (k : ℕ) := i ∈ S ∧ i ∉ F ∧ k < 4 ∧
    v k i = term b.batch.task i (b.out g k i) (o i) + padAmong (π k) (S \ F) i + x i k
  have p₁ := (Leads.waves (P := P ∅ fun _ _ => 0) (T := S) n 0 0 (fun _ _ => rfl) fun i hi k _ u => seen hi (.inl (by omega))).append
    (Leads.wave (T := B) (k := n) fun i hi => ⟨by simp [hB hi], seen (hB hi) (.inr ⟨rfl, hi⟩)⟩)
  obtain ⟨R₁, z₁, -, q₁, h₁, w₁, f₁, s₁, t₁⟩ := At.walk fresh live test (x := fun _ _ => 0) p₁ h₀ e₀
  replace h₁ : At g b o v π R₁ n₁ z₁ := h₁
  have e₁ : z₁.fallen = ∅ := by rw [Stand.fallen, f₁]; exact e₀
  have row (k) (hk : k < 4) : b.row (z₁.history j) k = rowAt π S j n B k := by
    by_cases hj : j ∈ S
    swap
    · rw [Session.row, rowAt, if_neg fun u => hj u.1, List.lookup_eq_none_iff.2 fun y m => ?_]
      · rfl
      · obtain ⟨u, mu, rfl⟩ := List.mem_map.1 m
        exact bne_iff_ne.2 fun e => hj (show j ∈ (b.round k).task.signers from (show b.round k = u.1 from e) ▸ of_decide_eq_true (List.mem_filter.1 mu).2)
    rw [Session.row, Pads.shown_row z₁ (d := b.round k) hj, h₁.links k hk, rowAt]
    have : (∃ i, k < n₁ i) ↔ k < n ∨ k = n ∧ B.Nonempty := by
      refine ⟨fun ⟨i, u⟩ => ?_, fun u => u.elim (fun u => ⟨j, by simp only [n₁, if_pos hj]; split_ifs <;> omega⟩) fun ⟨u, i, m⟩ => ⟨i, by simp [n₁, m, u]⟩⟩
      simp only [n₁] at u
      split_ifs at u with m
      exacts [(Nat.lt_succ_iff_lt_or_eq.1 u).imp_right fun w => ⟨w, i, m⟩, .inl (by omega), absurd u (Nat.not_lt_zero _)]
    simp only [this, hj, true_and]
    split_ifs <;> rfl
  let x (i : Party G) (k : ℕ) := if names then b.named (z₁.history j) j i k else 0
  have late {i k} (hi : i ∈ S.erase j) (hk : k < 4) (new : ¬ (k < n ∨ k = n ∧ i ∈ B)) : i ∈ S ∧ i ∉ ({j} : Finset (Party G)) ∧ k < 4 ∧
      v k i = term b.batch.task i (b.out g k i) (o i) + padAmong (π k) (S \ {j}) i + x i k :=
    ⟨(mem_erase.1 hi).2, by simpa using (mem_erase.1 hi).1, hk, by simp only [hv, padAt, if_neg (mem_erase.1 hi).1, x, Session.named, row k hk, add_assoc, new, or_false]⟩
  have p₂ := (Leads.wave (P := P {j} x) (n := n₁) (T := (S \ B).erase j) (k := n) fun i hi => ⟨by simp only [mem_erase, mem_sdiff] at hi; simp [n₁, hi],
      late (erase_subset_erase _ sdiff_subset hi) hn (by simp only [mem_erase, mem_sdiff] at hi; simp [hi])⟩).append
    (Leads.waves (T := S.erase j) (3 - n) (n + 1) _ (fun i hi => by
      simp only [mem_erase, mem_sdiff, n₁] at hi ⊢
      by_cases u : i ∈ B <;> simp [u, hi]) fun i hi k _ u => late hi (by omega) (by omega))
  obtain ⟨R₂, z, hR, q₂, h₂, w₂, f₂, s₂, t₂⟩ := At.walk fresh live test p₂ (h₁.fall j) (by rw [without_fallen, e₁]; rfl)
  have full {i} (hi : i ∈ S.erase j) : (if i ∈ S.erase j then n + 1 + (3 - n) else if i ∈ (S \ B).erase j then n + 1 else n₁ i) = 3 + 1 := by rw [if_pos hi]; omega
  have q₁' : Path g z₀ (((List.range' 0 n).flatMap (wave S) ++ wave B n).map fun y => Session.send { b with run := R₂ } y.1 y.2 0) z₁ := by
    refine (List.map_congr_left fun y m => ?_) ▸ q₁
    simp only [Session.send, hR y.1 (p₁.grows.2 y m)]
  have few : ∑ i, (if i ∈ S.erase j then n + 1 + (3 - n) else if i ∈ (S \ B).erase j then n + 1 else n₁ i) ≤ 4 * G.n := by
    refine (sum_le_card_nsmul _ _ 4 fun i _ => ?_).trans (by simp [mul_comm])
    simp only [n₁]
    split_ifs <;> omega
  refine ⟨R₂, z₁, z, ⟨fun i hi => ready i (mem_union_right _ hi), ⟨(List.range' 0 n).flatMap (wave S) ++ wave B n, _, z₁.history j, ?_, q₁', fun i hi k hk => ?_, answer_fall ⟨by simp [e₁], by rw [e₁]; exact may⟩, ?_, q₂, fun hj => ⟨fun k hk => ?_, fun u => ?_⟩⟩,
    by rw [f₂, without_falls, f₁, f₀]; rfl, fun k hk => ?_, says_out live j, fun i hi => ?_, sums⟩, by rw [w₂, heads, without_runs, w₁]; rfl, s₂.trans s₁,
    h₂.session (two.imp fun i hi => by rw [full hi]; omega), fun i hi => ?_, h₂.spent.trans few, t₂.trans t₁, h₂.only,
    fun u w => by rw [mem_keys, h₂.marks j 0 (by omega)]; simp [n₁, u, w], row, fun i hi => ?_, fun i hi k u => ?_, _, _, ?_, q₁', q₂, fun a m => ?_⟩
  rotate_left
  · rw [mem_keys, show Session.round { b with run := R₂ } k = b.round k from rfl, h₁.marks i k hk]
    simp only [n₁, if_pos (show i ∈ S from hi)]
    by_cases u : i ∈ B <;> simp [u] <;> omega
  · obtain ⟨a, m, rfl, r⟩ : ∃ a ∈ z₁.s.runs, a.party = j ∧ a.own.2 = o j := by
      rcases e : n₁ j with _ | k
      · obtain ⟨a, u₁, u₂, -, u₃, -⟩ := h₁.ready j hj e (by simp [e₁]); exact ⟨a, List.mem_of_getElem? u₁, u₂, u₃⟩
      · obtain ⟨a, u₁, u₂, -, u₃, -⟩ := h₁.going j k e; exact ⟨a, List.mem_of_getElem? u₁, u₂, u₃⟩
    exact ⟨_, (shows_any G z₁ _).2 a m rfl, r⟩
  · rw [hv, padAt, if_pos rfl, ← row k hk]; rfl
  · have e : n₁ j = if j ∈ B then n + 1 else n := by simp [n₁, show j ∈ S from hj]
    rw [← e] at u ⊢
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero u
    obtain ⟨a, u₁, u₂, -, -, u₃, -⟩ := h₁.going j k hk
    exact ⟨a, by show z₁.s.runs[R₂ j]? = _; rw [hR j u]; exact u₁, u₂, hk ▸ u₃⟩
  · exact (h₂.links k hk).trans (if_pos (two.imp fun i hi => by rw [full hi]; omega))
  · obtain ⟨a, u₁, u₂, u₃, -, u₄, -⟩ := h₂.going i 3 (full hi)
    exact ⟨a, u₁, u₂, u₃, u₄⟩
  · rw [mem_keys, h₂.marks i 0 (by omega), full hi]; simp
  · have e : n₁ i = n + 1 := if_pos (mem_erase.1 hi).2
    obtain ⟨a, u₁, u₂, u₃, -, -, u₄⟩ := (h₁.fall j).going i n e
    rw [hR i (by omega)]
    exact ⟨a, u₁, u₄ (by rw [without_fallen, e₁]; simpa using (mem_erase.1 hi).1), by rw [u₂, u₃, (h₁.fall j).marks i n hn, if_pos (by omega)]⟩
  · have lt : k < n₁ i := by simp only [n₁, if_pos (show i ∈ S from hi)]; split_ifs with w <;> simp only [w, and_true, and_false, or_false] at u <;> omega
    exact ⟨(h₁.links k (by omega)).trans (if_pos ⟨i, lt⟩), (h₁.marks i k (by omega)).trans (if_pos lt)⟩
  · have a := p₁.length; have c := p₂.length
    rw [List.length_map, List.length_map]
    exact (Nat.add_le_add_right ((Nat.le_add_left ..).trans a.le) _).trans (c.le.trans few)
  · obtain m | m := List.mem_append.1 m <;> obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
    · exact ⟨_, _, ∅, 0, by rw [over_zero]⟩
    · cases names
      exacts [⟨_, _, ∅, 0, by rw [over_zero]; rfl⟩, ⟨_, _, _, _, rfl⟩]
  · simp only [List.pairwise_append, wave_sorted, waves_sorted, true_and, List.mem_append]
    refine ⟨fun y u y' u' => ?_, fun y u y' u' => ?_, fun y u y' u' => ?_⟩
    · have := waves_snd u; have := wave_snd u'; omega
    · have := wave_snd u; have := waves_snd u'; omega
    · have : y.2 ≤ n := u.elim (fun u => by have := waves_snd u; omega) fun u => (wave_snd u).le
      have : n ≤ y'.2 := u'.elim (fun u => (wave_snd u).ge) fun u => by have := waves_snd u; omega
      omega
end MoulinHelped.Adaptive.Witness
