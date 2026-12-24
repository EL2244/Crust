import Ogive.Proof.Three.BareCalls
import Ogive.Proof.Three.BaseMixed
import Ogive.Proof.Three.TidyShapeStep
/-! # Cells of kits that are still unread -/
noncomputable section
namespace Ogive.Three.Proof.BareStep
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {β β' : Books Γ} {e e' : Extra Γ} {T T' : Drawn Γ}

/-- What a step keeps: pools, lists and stages stay, and counters do not fall. -/
structure Grows (β : Books Γ) (e : Extra Γ) (β' : Books Γ) (e' : Extra Γ) : Prop where
  pools : ∀ pid P, β.pools pid = some P → β'.pools pid = some P
  lists : ∀ y l, β.lists y = some l → β'.lists y = some l
  stages : ∀ y, ∀ z ∈ β.stages y, z ∈ β'.stages y
  kits : ∀ y, e.kits y ≤ e'.kits y
  next : ∀ y, e.next y ≤ e'.next y
theorem at_some {i d₁ l P} (h : β.at i d₁ = some (l, P)) : β.lists (i, d₁) = some l ∧ β.seat i l.pid = some P := by
  simp only [Books.at, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨l', a, P', b, rfl, rfl⟩ := h; exact ⟨a, b⟩
theorem seat_some {i pid P} (h : β.seat i pid = some P) : ∃ P₀, β.pools pid = some P₀ ∧ P.S = P₀.S ∧ P.toss = P₀.toss ∧ (Sits i P₀ → P.S P.p = i) := by
  obtain ⟨P₀, a, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨P₀, a, rfl, rfl, fun s => by simp only [dif_pos s.2]; exact s.2.choose_spec⟩
theorem update_keeps {κ α : Type} [DecidableEq κ] {f : κ → Option α} {k : κ} (h : f k = none) (v) (y l) (o : f y = some l) : update f k v y = some l := by
  rw [update_of_ne fun c : y = k => (by rw [c, h] at o; cases o), o]
theorem update_le {κ : Type} [DecidableEq κ] {f : κ → ℕ} {k : κ} {v : ℕ} (h : f k ≤ v) (y) : f y ≤ update f k v y := by
  by_cases c : y = k
  · rw [c, update_self]; exact h
  · rw [update_of_ne c]
theorem mem_noteStage {i d₁ y} (x) (z) (h : z ∈ β.stages x) : z ∈ (noteStage β i d₁ y).stages x := by
  by_cases c : x = (i, d₁)
  · subst c; simp [noteStage, h]
  · simpa [noteStage, update_of_ne c] using h
theorem next_grows {v a x₀ x r} (n : Next v a x₀ β e x r β' e') (f : e'.Fine) (p : Pre β e x) : Grows β e β' e' := by
  have kit {i d₁ rq l P n} (p : Pre β e (.score i d₁ rq)) (h : β.at i d₁ = some (l, P)) : ∀ y, e.kits y ≤ update e.kits (i, l.pid) (rq.sizes.2 + n) y := by
    obtain ⟨l', a, -, -, -, b, -⟩ := p
    rw [Option.mem_def, (at_some h).1, Option.some.injEq] at a; subst a
    exact update_le (b.trans (Nat.le_add_right ..))
  have nxt {i pid b K} (p : Pre β e (.commit i pid b K)) : ∀ y, e.next y ≤ update e.next (i, pid) (b + K) y := by
    obtain ⟨_, -, -, -, -, h, -⟩ := p; exact update_le (h.trans (Nat.le_add_right ..))
  cases n with
  | dead d => exact (d f).elim
  | toss => exact ⟨by dsimp only; exact update_keeps p.2.1 _, fun _ _ => id, fun _ _ => id, fun _ => le_rfl, fun _ => le_rfl⟩
  | commitNo | commit => exact ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ => le_rfl, nxt p⟩
  | list _ _ _ _ _ _ s | opening _ _ _ _ _ _ _ s => exact ⟨fun _ _ => id, update_keeps s.1 _, fun _ _ => id, fun _ => le_rfl, fun _ => le_rfl⟩
  | scoreDigest _ _ _ _ _ _ _ h | scoreName _ _ _ _ _ h | close _ _ _ _ _ _ _ h =>
    exact ⟨fun _ _ => id, fun _ _ => id, by (try dsimp only); exact mem_noteStage, by dsimp only; exact kit p h, fun _ => le_rfl⟩
  | _ => exact ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ => le_rfl, fun _ => le_rfl⟩

/-- A mask that was read lies under the counter of its leader, a number under the counters of all honest parties, and the number of a place in a stage of each of them. -/
structure Unread (β : Books Γ) (e : Extra Γ) (T : Drawn Γ) : Prop where
  mask : ∀ pid n g, T (.ora (ky (.mask pid n g))) ≠ none → ∃ P, β.pools pid = some P ∧ n < e.kits (P.S g, pid)
  number : ∀ pid n, T (.ora (ky (.number pid n))) ≠ none → ∃ P, β.pools pid = some P ∧ ∀ q, P.S q ≠ Γ.u → n < e.kits (P.S q, pid)
  num : ∀ d m, T (.num d m) ≠ none → ∃ i l, β.lists (i, d) = some l ∧ ∀ q, l.more.S q ≠ Γ.u → ∃ y ∈ β.stages (l.more.S q, d), m < y.done
theorem Unread.start : Unread β e fun _ => none := ⟨fun _ _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩
theorem Unread.grows (h : Unread β e T) (g : Grows β e β' e') : Unread β' e' T where
  mask pid n c r := let ⟨P, a, b⟩ := h.mask pid n c r; ⟨P, g.pools _ _ a, b.trans_le (g.kits _)⟩
  number pid n r := let ⟨P, a, b⟩ := h.number pid n r; ⟨P, g.pools _ _ a, fun q u => (b q u).trans_le (g.kits _)⟩
  num d m r := let ⟨i, l, a, b⟩ := h.num d m r; ⟨i, l, g.lists _ _ a, fun q u => let ⟨y, c, k⟩ := b q u; ⟨y, g.stages _ _ c, k⟩⟩
/-- The masks that a Score reads, and at a closing the numbers of its kits and of its places. -/
def readAt (P : Pool Γ) (pid d₁ : Hash) (kit : ℕ) (nums : List ℕ) (closes : Prop) : Set (Cell Γ) := {z |
  (∃ m < nums.length, z = .ora (ky (.mask pid (kit + m) P.p))) ∨ closes ∧ ((∃ m < nums.length, z = .ora (ky (.number pid (kit + m)))) ∨ ∃ k ∈ nums, z = .num d₁ k)}
variable {v : Way} {i : Γ.Party} {d₁ : Hash} {l : Listed (Ask .three Γ)} {P : Pool Γ}
theorem done_le (t : TidyLists v β e) (h : β.lists (i, d₁) = some l) {y} (m : y ∈ β.stages (i, d₁)) : y.done ≤ covered' β i d₁ := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 m
  have up (n : ℕ) : ∀ z, (β.stages (i, d₁))[k + n]? = some z → y.done ≤ z.done := by
    induction n with
    | zero => intro z hz; rw [Nat.add_zero, hk] at hz; cases hz; rfl
    | succ n ih =>
      intro z hz
      have lt : k + n < (β.stages (i, d₁)).length := by have := (List.getElem?_eq_some_iff.1 hz).1; omega
      have := (t.stage i d₁ l (k + n + 1) z h hz).2.2.2.1
      simp only [startOf, List.getElem?_eq_getElem lt, Option.elim] at this
      exact (ih _ (List.getElem?_eq_getElem lt)).trans (this ▸ Nat.le_add_right ..)
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  have := up ((β.stages (i, d₁)).length - 1 - k) _ (List.getElem?_eq_getElem (by omega))
  unfold covered'; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp only [show k + ((β.stages (i, d₁)).length - 1 - k) = (β.stages (i, d₁)).length - 1 by omega] at this; exact this
/-- The seat of a listed party. -/
theorem seated (t : Tidy v β e) (h : β.at i d₁ = some (l, P)) : ∃ P₀, β.pools l.pid = some P₀ ∧ P.S = P₀.S ∧ l.more.S = P.S ∧ P.S P.p = i ∧ i ≠ Γ.u ∧ Seated .three P.S := by
  obtain ⟨P₀, a, b, -, c⟩ := seat_some (at_some h).2
  obtain ⟨P₁, a', s, -, k, -⟩ := t.lists.lists i d₁ l (at_some h).1
  rw [Option.mem_def, a, Option.some.injEq] at a'; subst a'
  exact ⟨P₀, a, b, k.trans b.symm, c s, s.1, b ▸ (t.blocks.pools _ _ a).1⟩
/-- The cells that a Score reads are unread. -/
theorem Unread.fresh (u : Unread β e T) (t : Tidy v β e) (h : β.at i d₁ = some (l, P)) {kit nums closes} (k : e.kits (i, l.pid) ≤ kit)
    (n : ∀ m ∈ nums, covered' β i d₁ ≤ m) : ∀ z ∈ readAt P l.pid d₁ kit nums closes, T z = none := by
  obtain ⟨P₀, a, b, c, s, hu, -⟩ := seated t h
  rintro z (⟨m, -, rfl⟩ | ⟨-, ⟨m, -, rfl⟩ | ⟨m, hm, rfl⟩⟩) <;> by_contra r
  · obtain ⟨P₁, a', lt⟩ := u.mask _ _ _ r
    rw [a, Option.some.injEq] at a'; subst a'; rw [← b, s] at lt; omega
  · obtain ⟨P₁, a', lt⟩ := u.number _ _ r
    rw [a, Option.some.injEq] at a'; subst a'; have := lt P.p (by rw [← b, s]; exact hu); rw [← b, s] at this; omega
  · obtain ⟨i', l', a', lt⟩ := u.num _ _ r
    cases t.lists.same _ _ _ _ _ a' (at_some h).1
    obtain ⟨y, hy, lt⟩ := lt P.p (by rw [c, s]; exact hu)
    rw [c, s] at hy; have := done_le t.lists (at_some h).1 hy; have := n m hm; omega
/-- The Score closes its stage. -/
def Closing (β : Books Γ) (i : Γ.Party) (d₁ : Hash) (P : Pool Γ) (rq : Request Γ) : Prop :=
  ∃ y : Scored Γ, y.rq = rq ∧ (noteStage β i d₁ y).Closes P.S d₁ (β.stages (i, d₁)).length rq
theorem sizes_expected (c q) (rq : Request Γ) : (expected c q rq).sizes = rq.sizes := by cases rq <;> rfl
theorem Unread.after {a x₀ rq r} (u : Unread β e T) (t : Tidy v β e) (h : β.at i d₁ = some (l, P)) (named : v.named) (p : Pre β e (.score i d₁ rq))
    (n : Next v a x₀ β e (.score i d₁ rq) r β' e') (f : e'.Fine) (same : ∀ z ∉ readAt P l.pid d₁ rq.sizes.2 r.1 (Closing β i d₁ P rq), T' z = T z) : Unread β' e' T' := by
  have g := next_grows n f p; have u' := u.grows g
  obtain ⟨P₀, a₀, b, c, s, hu, st⟩ := seated t h
  have own : rq.sizes.2 + r.1.length ≤ e'.kits (i, l.pid) ∧ (Closing β i d₁ P rq → ∀ q, P.S q ≠ Γ.u → rq.sizes.2 + r.1.length ≤ e'.kits (P.S q, l.pid) ∧
      ∀ k ∈ r.1, ∃ y ∈ β'.stages (P.S q, d₁), k < y.done) := by
    cases n with
    | dead d => exact (d f).elim
    | idle d => rcases d with d | d; · have := (t.blocks.pools _ _ a₀).2.1; simp [d] at this
                · simp [d] at h
    | scoreDigest _ _ _ _ _ _ d => exact (d named).elim
    | scoreName done y o o' _ h' sc no =>
      cases h.symm.trans h'
      exact ⟨by simp, fun ⟨y', a, b⟩ => (no ((closes_congr (a.trans sc.same.symm) ..).1 b)).elim⟩
    | close done y o o' d first _ h' sc cl eq =>
      cases h.symm.trans h'
      refine ⟨by simp, fun _ q hq => ?_⟩
      by_cases c₁ : q = P.p
      · subst c₁; rw [s]
        refine ⟨by simp, fun k hk => ⟨y, by simp [noteStage], ?_⟩⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hk; rw [sc.ends]; exact (sc.picked.2 z hz).2.1
      · have ne : P.S q ≠ i := fun e => c₁ (StrictMono.injective st (e.trans s.symm))
        obtain ⟨y', hy, pl⟩ := Option.map_eq_some_iff.1 (eq q c₁ hq)
        have rq' := cl.2.2 q hq
        simp only [noteStage, update_of_ne (show (P.S q, d₁) ≠ (i, d₁) by simp [ne]), hy, Option.map_some, Option.some.injEq] at rq'
        cases l' : β.lists (P.S q, d₁) with
        | none => simp [(t.lists.empty _ l').1] at hy
        | some l' =>
          cases t.lists.same _ _ _ _ _ l' (at_some h).1
          obtain ⟨k₁, -, -, -, -, -, k₂, k₃, -⟩ := t.lists.stage _ _ _ _ _ l' hy
          rw [k₁, rq', sizes_expected, pl] at k₃
          refine ⟨by simpa [update_of_ne (show (P.S q, l.pid) ≠ (i, l.pid) by simp [ne])] using k₃, fun k hk => ⟨y', mem_noteStage _ _ (List.mem_of_getElem? hy), ?_⟩⟩
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hk; exact (k₂ z (pl ▸ hz)).2.1
  refine ⟨fun pid m g' r' => ?_, fun pid m r' => ?_, fun d m r' => ?_⟩
  · by_cases k : Cell.ora (ky (.mask pid m g')) ∈ readAt P l.pid d₁ rq.sizes.2 r.1 (Closing β i d₁ P rq)
    · obtain (⟨m, hm, k⟩ | ⟨-, ⟨_, -, k⟩ | ⟨_, -, k⟩⟩) := k <;> cases k
      exact ⟨P₀, g.pools _ _ a₀, by rw [← b, s]; omega⟩
    · exact u'.mask _ _ _ (same _ k ▸ r')
  · by_cases k : Cell.ora (ky (.number pid m)) ∈ readAt P l.pid d₁ rq.sizes.2 r.1 (Closing β i d₁ P rq)
    · obtain (⟨_, -, k⟩ | ⟨cl, ⟨m, hm, k⟩ | ⟨_, -, k⟩⟩) := k <;> cases k
      exact ⟨P₀, g.pools _ _ a₀, fun q hq => by have := (own.2 cl q (b ▸ hq)).1; rw [← b]; omega⟩
    · exact u'.number _ _ (same _ k ▸ r')
  · by_cases k : Cell.num d m ∈ readAt P l.pid d₁ rq.sizes.2 r.1 (Closing β i d₁ P rq)
    · obtain (⟨_, -, k⟩ | ⟨cl, ⟨_, -, k⟩ | ⟨m, hm, k⟩⟩) := k <;> cases k
      exact ⟨i, l, g.lists _ _ (at_some h).1, fun q hq => c ▸ (own.2 cl q (c ▸ hq)).2 _ hm⟩
    · exact u'.num _ _ (same _ k ▸ r')
end Ogive.Three.Proof.BareStep
