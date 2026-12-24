import Refine.Freshet.Proof.Progress
/-! # T true ballots open their lock -/
noncomputable section
namespace Refine.Freshet.View
open Common Rust Spec Progress Classical
open Refine.QuorumLock (get_set)

theorem fold_ok {σ ι ε : Type} {f : σ → ι → Except ε σ} {I : List ι → σ → Prop}
    (step : ∀ u i x, i ∉ u → I u x → ∃ y, f x i = .ok y ∧ I (u ++ [i]) y) {x : σ} (h : I [] x) {l : List ι} (hl : l.Nodup) :
    ∃ y, l.foldlM f x = .ok y ∧ I l y := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨x, rfl, h⟩
  | append_singleton l i ih =>
    obtain ⟨y, e, hy⟩ := ih (List.nodup_append.1 hl).1
    obtain ⟨z, e', hz⟩ := step l i y (fun c => (List.nodup_append.1 hl).2.2 i c i (List.mem_singleton_self i) rfl) hy
    exact ⟨z, by rw [List.foldlM_append, e]; simp only [bind, Except.bind, List.foldlM_cons, e']; rfl, hz⟩
theorem firstOf_all {p : ℕ → Prop} {n : ℕ} {l : List ℕ} (hl : l.Nodup) (hp : ∀ i ∈ l, p i) (hn : l.length ≤ n) :
    firstOf p n l = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    rw [List.length_append, List.length_singleton] at hn
    have e := ih (List.nodup_append.1 hl).1 (fun j hj => hp j (List.mem_append_left _ hj)) (by omega)
    unfold firstOf at e ⊢
    rw [List.foldl_concat, e, if_pos ⟨hn, hp i (by simp),
      fun c => (List.nodup_append.1 hl).2.2 i c i (List.mem_singleton_self i) rfl⟩]
/-- The numbers of distinct parties. -/
theorem order_ok {s : Setting} {who : List (Fin s.n)} (h : who.Nodup) :
    (who.map (·.val + 1)).Nodup ∧ who.map (·.val + 1) ⊆ s.parties := by
  refine ⟨h.map fun a b e => Fin.ext (Nat.succ_injective e), fun j hj => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
  exact mem_parties.2 ⟨by omega, i.isLt⟩

variable [Lock] (O : Oracles)
/-- The tally is closed, and holds the ballots that c gives the parties u, and no others. -/
structure Got (s : Setting) (c : Fin s.t → Fin (s.f + 1) → F) (lock : ℕ) (dig : Bytes) (u : List (Fin s.n)) (x : Tally) : Prop where
  (lock : x.lock = lock) (dig : x.dig = dig) (length : x.ballots.length = s.n) (compared : x.compared = []) (opened : x.opened = [])
  (alone : ∀ i : Fin s.n, x.Has (i + 1) → i ∈ u) (casts : ∀ i ∈ u, Casts O s x c (i + 1))
/-- The row of c for party i, and its column at the base. -/
def rowFor {s : Setting} (c : Fin s.t → Fin (s.f + 1) → F) (i : ℕ) : List F := .ofFn fun e => ∑ l, c l e * (i : F) ^ l.val
def columnFor (T : Table) (c : Fin T.s.t → Fin (T.s.f + 1) → F) (i : ℕ) : List F := T.base.map fun b => lockAt T.s c b i
variable {O} {lock : ℕ} {dig : Bytes}

theorem got_new {s : Setting} (c : Fin s.t → Fin (s.f + 1) → F) : Got O s c lock dig [] (.new s lock dig) :=
  ⟨rfl, rfl, List.length_replicate, rfl, rfl, fun i h => by simp [Tally.Has, Tally.ballot, Tally.new] at h, nofun⟩
theorem Got.add {T : Table} {c : Fin T.s.t → Fin (T.s.f + 1) → F} {u : List (Fin T.s.n)} {x : Tally} (g : Got O T.s c lock dig u x)
    (hs : T.s.Ok) (hT : T.Ok) (hl : lock ≤ 1) {i : Fin T.s.n} (hi : i ∉ u) {h : Holding} (me : h.me = i + 1) (rest : Bytes) :
    ∃ y, x.add T.s (i + 1) (h.ballot O T lock dig (rowFor c (i + 1)) (columnFor T c (i + 1)) ++ rest) = .ok y ∧
      Got O T.s c lock dig (u ++ [i]) y := by
  obtain ⟨y, e, cast⟩ := ballotsCast O h T c x rest hs hT (me ▸ mem_parties.2 ⟨by omega, i.isLt⟩) (g.lock ▸ hl) g.length
    (me ▸ fun c => hi (g.alone i c))
  rw [me, g.lock, g.dig] at e
  rw [me] at cast
  refine ⟨y, e, ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = { x with ballots := x.ballots.set i (some b) } := by
    rw [Tally.add, if_neg (by have := i.isLt; omega), if_neg fun c => hi (g.alone i c)] at e
    generalize readBallot _ _ _ = r at e
    rcases r with _ | b
    · cases e
    · exact ⟨b, (Except.ok.inj e).symm⟩
  have keep (j : Fin T.s.n) (hj : j ≠ i) : Tally.ballot { x with ballots := x.ballots.set i (some b) } (j + 1) = x.ballot (j + 1) := by
    simp only [Tally.ballot, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    rw [get_set (i.isLt.trans_eq g.length.symm), if_neg fun c => hj (Fin.ext c)]
  refine ⟨g.lock, g.dig, List.length_set.trans g.length, g.compared, g.opened, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases e : j = i
    · simp [e]
    · rw [Tally.Has, keep j e] at hj
      exact List.mem_append_left _ (g.alone j hj)
  · by_cases e : j = i
    · exact e ▸ cast
    · have := g.casts j ((List.mem_append.1 hj).resolve_right (by simpa using e))
      simp only [Casts, TrueRow, keep j e] at this ⊢
      exact this
/-- The call opens the polynomial at zero, and the check of each voter fits. -/
theorem Got.opens {s : Setting} {c : Fin s.t → Fin (s.f + 1) → F} {who : List (Fin s.n)} {x : Tally} (g : Got O s c lock dig who x)
    (hs : s.Ok) (nd : who.Nodup) (hl : who.length = s.t) :
    let order := who.map (·.val + 1); let y := x.open O s order
    y.opened.length = s.f + 1 ∧ (∀ a, valueAt y.opened a = lockAt s c 0 a) ∧ ∀ j ∈ order, y.Fits O j := by
  intro order y
  obtain ⟨o1, o2⟩ : order.Nodup ∧ order ⊆ s.parties := order_ok nd
  have len : order.length = s.t := (List.length_map _).trans hl
  have casts (j) (hj : j ∈ order) : Casts O s x c j := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact g.casts i hi
  have right := guess_true hs o1 o2 len.ge fun j hj => (casts j hj).1
  have pass (j) (hj : j ∈ order) : x.Passes O j (x.guess s order) := by
    obtain ⟨-, b, hb, e, -⟩ := casts j hj
    exact ⟨b, hb, by rw [right, e]⟩
  have many {p : ℕ → Bool} (h : ∀ j ∈ order, p j) : s.t ≤ (s.parties.filter p).length :=
    len.ge.trans (List.subperm_of_subset o1 fun j hj => List.mem_filter.2 ⟨o2 hj, h j hj⟩).length_le
  have e : y.opened = x.guess s order := by
    have first : firstOf x.Has s.t order = order := firstOf_all o1 (fun j hj => passes_has (pass j hj)) len.le
    have present : s.t ≤ (x.present s).length := many fun j hj => decide_eq_true (passes_has (pass j hj))
    have keeps : x.Keeps O s order := many fun j hj => decide_eq_true (pass j hj)
    simp only [y, Tally.open, first]
    rw [if_neg (not_or.2 ⟨not_not.2 g.opened, present.not_gt⟩), if_pos ⟨len, g.compared⟩, if_pos keeps]
  exact ⟨e ▸ guess_length .., e ▸ right, fun j hj => (open_fits e j).2 (pass j hj)⟩
/-- The column at the base carries to each point. -/
theorem across_column {T : Table} (hs : T.s.Ok) (hT : T.Ok) (c : Fin T.s.t → Fin (T.s.f + 1) → F) (i a : ℕ) :
    T.across (columnFor T c i) a = lockAt T.s c a i := by
  rw [Table.across, lockAt_column]
  exact carry_sum (hT.2.1.1.imp ne_of_lt) (fun i hi => (hT.2.1.2 i hi).2.trans hs.2) _ hT.2.2.1.ge _
    (fun k hk => by rw [← lockAt_column]; simp [columnFor, hk]) a

end Refine.Freshet.View
