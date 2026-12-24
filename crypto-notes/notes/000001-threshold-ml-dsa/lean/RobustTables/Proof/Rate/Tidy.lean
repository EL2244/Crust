import RobustTables.Proof.Rate.TidyBatch
import RobustTables.Proof.Rate.Paths

/-! # The books are tidy at each end -/
noncomputable section
namespace RobustTables.Rate
namespace Tidied
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open RobustTables.Sound.Session (mem_attempts nodup_attempts)
variable {p : Profile} (X : Firm p) (Q β n₁ : ℕ) (next : Books p → Turn p)

/-- What holds between two steps of the coordinator. -/
structure Inv (B : Books p) : Prop where
  tidy : Tidy Q β n₁ B
  tries : B.given.length ≤ B.tries ∧ B.tries ≤ Q
  begun : ∀ a ∈ B.given.map (·.attempt), X.batch (.attempt a) ∈ B.batches.map (·.1)
  coins : ∀ n, n ∈ B.coins ∨ n ∈ B.lists.map (·.1.coin) → X.batch (.coin n) ∈ B.batches.map (·.1)
  apart : ∀ n ∈ B.lists.map (·.1.coin), n ∉ B.coins
  left : ∀ σ, X.Starts next σ → B.attempts.length ≤ σ + β
  passed : ∀ c, (∀ n e, c n e ≤ 1) → ∀ s, (∀ B l plan, next B = .list l plan → B.count c < s) → B.count c ≤ s
theorem Inv.first : Inv X Q β n₁ next {} :=
  ⟨⟨List.nodup_nil, .nil, Nat.zero_le _, List.nodup_nil, nofun, rfl⟩, ⟨le_rfl, Nat.zero_le _⟩, nofun, fun _ h => h.elim nofun nofun, nofun, fun _ _ => Nat.zero_le _,
    fun _ _ _ _ => Nat.zero_le _⟩

variable {X Q β n₁ next} {B : Books p} {ε : ℝ}
/-- A batch that ends with an event. -/
theorem Inv.failed (i : Inv X Q β n₁ next B) {b size} (ad : B.Admits X Q (.batch b size)) (e : Event p) : Inv X Q β n₁ next (B.afterBatch X b (.error e)) := by
  have ev : (B.afterBatch X b (.error e)).events = B.events + 1 := rfl
  have fl : Rate.failed (B.afterBatch X b (.error e)) = Rate.failed B + 1 := List.countP_cons_of_pos rfl
  have st : struck (B.afterBatch X b (.error e)) = struck B := rfl
  exact ⟨⟨i.tidy.nodup, i.tidy.split, i.tidy.cap, i.tidy.coins, i.tidy.sizes, by rw [ev, fl, st, i.tidy.events]; omega⟩,
    ⟨i.tries.1.trans (Nat.le_add_right ..), ad.2.2.2⟩, fun a h => List.mem_cons_of_mem _ (i.begun a h), fun n h => List.mem_cons_of_mem _ (i.coins n h),
    i.apart, i.left, i.passed⟩
/-- A batch with no event. -/
theorem Inv.made (ok : X.Ok ε) (sz : X.Sized next β n₁) (i : Inv X Q β n₁ next B) {b size} (nx : next B = .batch b size) (ad : B.Admits X Q (.batch b size))
    {x : List Stock} {K : Finset Name} (sub : K ⊆ (X.attempts b).toFinset) (hK : #K = size) (hx : x.map (·.attempt) = (X.attempts b).filter (· ∉ K)) :
    Inv X Q β n₁ next (B.afterBatch X b (.ok x)) := by
  obtain ⟨new, -, -, cap⟩ := ad
  have len : x.length + size = (X.attempts b).length := by
    rw [← List.length_map (·.attempt), hx, ← hK]; exact length_outside (nodup_attempts ok b) sub
  have giv : (B.afterBatch X b (.ok x)).given = x ++ B.given := rfl
  have att : (B.afterBatch X b (.ok x)).attempts = B.attempts ++ x := rfl
  have tr : (B.afterBatch X b (.ok x)).tries = B.tries + (X.attempts b).length := rfl
  have own {a} (h : a ∈ x.map (·.attempt)) : X.batch (.attempt a) = b := (mem_attempts ok).1 (List.mem_of_mem_filter (hx ▸ h))
  have coin {n} (h : n ∈ (X.items b).filterMap fun | .coin n => some n | _ => none) : X.batch (.coin n) = b := by
    obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 h
    cases z <;> cases e
    exact ((ok.items b).2 _).1 hz
  have t : (B.afterBatch X b (.ok x)).given.length ≤ (B.afterBatch X b (.ok x)).tries := by
    have := i.tries.1
    rw [giv, tr, List.length_append]; omega
  refine ⟨⟨?_, ?_, t.trans cap, i.tidy.coins, i.tidy.sizes, i.tidy.events.trans (congrArg (· + _) (List.countP_cons_of_neg Bool.false_ne_true).symm)⟩, ⟨t, cap⟩,
    fun a h => ?_, fun n h => ?_, fun n h c => ?_, fun σ h => ?_, i.passed⟩
  · rw [giv, List.map_append]
    exact (hx ▸ (nodup_attempts ok b).filter _ : (x.map (·.attempt)).Nodup).append i.tidy.nodup fun a u v => new (own u ▸ i.begun a v)
  · rw [giv, att, List.map_append, List.map_append, ← List.append_assoc]
    exact List.perm_append_comm.trans (i.tidy.split.append_right _)
  · rw [giv, List.map_append] at h
    exact (List.mem_append.1 h).elim (fun h => own h ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (i.begun a h)
  · rcases h with h | h
    · exact (List.mem_append.1 h).elim (fun h => List.mem_cons_of_mem _ (i.coins n (.inl h))) fun h => coin h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (i.coins n (.inr h))
  · exact (List.mem_append.1 c).elim (i.apart n h) fun c => new (coin c ▸ i.coins n (.inr h))
  · have a := sz.1 B b size nx
    have c := i.left σ h
    rw [att, List.length_append]
    by_cases e : size < (X.attempts b).length
    · have := h B b size nx e; omega
    · omega

/-- The attempts of a list are distinct. -/
theorem nodup_positions {l : Listing p} (h : l.items.Nodup) : (l.positions.map (·.attempt)).Nodup :=
  List.pairwise_map.2 ((List.nodup_flatMap.1 h).2.imp fun {x y} d e => d (a := .attempt x.attempt) (by simp) (by simp [e]))
/-- The stock after a list lacks the attempts that the list has taken. -/
theorem after_attempts (l : Listing p) (r : Ending p) (h : l.positions.length ≤ 16) :
    (B.afterList l r).attempts = B.attempts.filter fun y => y.attempt ∉ taken (l, B.sum, r) := by
  have all (n : ℕ) (hn : l.positions.length ≤ n) : l.positions.take n = l.positions.take l.positions.length := by
    rw [List.take_of_length_le hn, List.take_length]
  have cut (n : ℕ) : l.positions.take n = l.positions.take (min n l.positions.length) := List.take_eq_take_min
  cases r <;> simp only [taken, Ending.spent, ← cut, ← all 16 h] <;> rfl
/-- One list. -/
theorem Inv.listed (sz : X.Sized next β n₁) (i : Inv X Q β n₁ next B) {l plan} (nx : next B = .list l plan) (ad : B.Admits X Q (.list l plan)) (r : Ending p) :
    Inv X Q β n₁ next (B.afterList l r) := by
  obtain ⟨-, -, -, nd, ne, le, coin, stock, -⟩ := ad
  have bat : (B.afterList l r).batches = B.batches := by cases r <;> rfl
  have giv : (B.afterList l r).given = B.given := by rw [Books.given, bat]; rfl
  have tr : (B.afterList l r).tries = B.tries := by cases r <;> rfl
  have lst : (B.afterList l r).lists = (l, B.sum, r) :: B.lists := by cases r <;> rfl
  have cns : (B.afterList l r).coins = B.coins.filter (· ≠ l.coin) := by cases r <;> rfl
  have att := after_attempts (B := B) l r le
  have one : (B.attempts.map (·.attempt)).Nodup := (List.nodup_append.1 (i.tidy.split.nodup_iff.1 i.tidy.nodup)).2.1
  have sub : (taken (l, B.sum, r)).Sublist (l.positions.map (·.attempt)) := (List.take_sublist ..).map _
  refine ⟨⟨giv ▸ i.tidy.nodup, ?_, giv ▸ i.tidy.cap, ?_, fun y hy => ?_, ?_⟩, by rw [giv, tr]; exact i.tries, by rw [giv, bat]; exact i.begun, fun n h => ?_,
    fun n h c => ?_, fun σ h => ?_, fun c hc s h => ?_⟩
  · rw [giv, lst, att, List.flatMap_cons]
    set R := taken (l, B.sum, r)
    have e : (B.attempts.filter fun y => y.attempt ∉ R).map (·.attempt) = (B.attempts.map (·.attempt)).filter (· ∉ R) := by rw [List.filter_map]; rfl
    have a : (B.attempts.map (·.attempt)).Perm (R ++ (B.attempts.map (·.attempt)).filter (· ∉ R)) := by
      refine (List.perm_ext_iff_of_nodup one (((nodup_positions nd).sublist sub).append (one.filter _) fun a u v => ?_)).2 fun a => ?_
      · simpa [u] using (List.mem_filter.1 v).2
      · rw [List.mem_append, List.mem_filter, decide_eq_true_iff]
        refine ⟨fun h => (Classical.em _).imp id fun n => ⟨h, n⟩, fun h => h.elim (fun h => ?_) (·.1)⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (sub.subset h)
        obtain ⟨y, hy, e, -⟩ := (stock x hx).2
        exact List.mem_map.2 ⟨y, hy, e⟩
    rw [e, List.append_assoc]
    exact i.tidy.split.trans ((a.append_left _).trans (List.perm_append_comm_assoc ..))
  · rw [lst, List.map_cons]
    exact List.nodup_cons.2 ⟨fun h => i.apart _ h coin, i.tidy.coins⟩
  · rw [lst] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨List.length_pos_iff.2 ne, le_min (sz.2 B l plan nx) le, nd⟩
    · exact i.tidy.sizes y hy
  · have := i.tidy.events
    have f : Rate.failed (B.afterList l r) = Rate.failed B := by rw [Rate.failed, bat]; rfl
    rw [f, struck, lst, List.countP_cons]
    cases r
    case event => exact (congrArg (· + 1) this).trans (Nat.add_assoc ..)
    all_goals exact this
  · rw [bat]
    rw [cns, lst, List.map_cons, List.mem_cons] at h
    rcases h with h | rfl | h
    exacts [i.coins n (.inl (List.mem_of_mem_filter h)), i.coins _ (.inl coin), i.coins n (.inr h)]
  · rw [cns, List.mem_filter] at c
    rw [lst, List.map_cons, List.mem_cons] at h
    exact h.elim (by simpa using c.2) fun h => i.apart n h c.1
  · rw [att]; exact (List.length_filter_le ..).trans (i.left σ h)
  · have a := h B l plan nx
    have c := hc l.positions.length r
    rw [Books.count] at a
    rw [Books.count, lst, List.map_cons, List.sum_cons]
    dsimp only
    omega

/-- All steps. -/
theorem Inv.session {σ : Type} {step : (x : Bytes ⊕ X.Order) → σ → Two (fun _ => Out) Order.Reply x → σ → Prop} (ok : X.Ok ε) (sz : X.Sized next β n₁) {k n B' s t}
    (i : Inv X Q β n₁ next B) (h : Path step (session k Q next n B) s B' t) : Inv X Q β n₁ next B' := by
  induction n generalizing B s with
  | zero => obtain ⟨rfl, -⟩ := h; exact i
  | succ n ih =>
    rw [Firm.session] at h
    by_cases ad : B.Admits X Q (next B)
    · rw [if_pos ad] at h
      cases nx : next B with
      | batch b size =>
        simp only [nx, path_bind, path_map] at h ad
        obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := h
        refine ih ?_ h2
        cases r with
        | error e => exact i.failed ad e
        | ok x =>
          obtain ⟨K, a, c, d⟩ := prepare_ok (by rw [List.toFinset_card_of_nodup (nodup_attempts ok b)]; exact ad.2.2.1) h1
          exact i.made ok sz nx ad a c d
      | list l plan =>
        simp only [nx, path_bind, path_map] at h ad
        obtain ⟨_, w, ⟨r, -, rfl⟩, h2⟩ := h
        exact ih (i.listed sz nx ad r) h2
      | rest => rw [nx] at ad; exact ad.elim
    · rw [if_neg ad] at h
      exact ih i h
/-- Each step gives or drops at most `β` attempts outside its audit. -/
theorem session_made {σ : Type} {step : (x : Bytes ⊕ X.Order) → σ → Two (fun _ => Out) Order.Reply x → σ → Prop} (ok : X.Ok ε) (sz : X.Sized next β n₁) {k n B' s t c}
    (i : B.given.length + β * Rate.failed B ≤ c) (h : Path step (session k Q next n B) s B' t) : B'.given.length + β * Rate.failed B' ≤ c + β * n := by
  induction n generalizing B s c with
  | zero => obtain ⟨rfl, -⟩ := h; exact i
  | succ n ih =>
    rw [Firm.session] at h
    rw [Nat.mul_succ, Nat.add_comm _ β, ← Nat.add_assoc]
    by_cases ad : B.Admits X Q (next B)
    · rw [if_pos ad] at h
      cases nx : next B with
      | batch b size =>
        simp only [nx, path_bind, path_map] at h ad
        obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := h
        refine ih ?_ h2
        cases r with
        | error e =>
          rw [show Rate.failed (B.afterBatch X b (.error e)) = Rate.failed B + 1 from List.countP_cons_of_pos rfl, Nat.mul_succ, ← Nat.add_assoc]
          exact Nat.add_le_add_right i β
        | ok x =>
          obtain ⟨K, a, c, d⟩ := prepare_ok (by rw [List.toFinset_card_of_nodup (nodup_attempts ok b)]; exact ad.2.2.1) h1
          have len : x.length + size = (X.attempts b).length := by
            rw [← List.length_map (·.attempt), d, ← c]; exact length_outside (nodup_attempts ok b) a
          have := sz.1 B b size nx
          rw [show Rate.failed (B.afterBatch X b (.ok x)) = Rate.failed B from List.countP_cons_of_neg Bool.false_ne_true,
            show (B.afterBatch X b (.ok x)).given = x ++ B.given from rfl, List.length_append]
          omega
      | list l plan =>
        simp only [nx, path_bind, path_map] at h ad
        obtain ⟨_, w, ⟨r, -, rfl⟩, h2⟩ := h
        exact ih (by cases r <;> exact i.trans (Nat.le_add_right ..)) h2
      | rest => rw [nx] at ad; exact ad.elim
    · rw [if_neg ad] at h
      exact ih (i.trans (Nat.le_add_right ..)) h

/-- Under a key that fails its test the order for the key gives nothing. -/
theorem no_key {C C' : Finset p.Party} {key : Key} {g : X.Fixed} {Z : X.Cheats} {r u} (t : ¬ KeyTest key.2)
    (h : Carried C C' Q key g Z (order .key) ({ own := Z.start }, {}, {}, {}) r u) : r = none := by
  replace h := path_call.1 h
  simp only [Carries, network, aloud, naming, signers, path_bind, path_pure] at h
  obtain ⟨_, _, ⟨a, s₁, h1, x, s₂, -, rfl, rfl⟩, y, _, -, e, -⟩ := h
  obtain ⟨-, h1⟩ := (plays_late (by simp) (by simp)).1 h1
  obtain ⟨a', Bk, V', h5, h6⟩ := (mem_step_call (by exact ⟨trivial, trivial⟩)).1 h1
  simp only [Book.step, if_false, path_map, vault, path_call, Vaults, Wire.Stays, if_true, Vault.answer, PMF.mem_support_pure_iff, Prod.mk.injEq, pure] at h5
  obtain ⟨_, ⟨rfl, rfl⟩, rfl, rfl⟩ := h5
  have h6 : (a, s₁.2) = _ := h6
  rw [(Prod.mk.inj e).1, (Prod.mk.inj h6).1]
  exact if_neg t
end Tidied
open Tidied

theorem tidies : Tidies := by
  intro p X C C' Z Q ε H ν key next n β n₁ ok sz r hr
  obtain ⟨g, -, h⟩ := ends_path hr
  obtain ⟨k, u, h₁, h₂⟩ := path_bind.1 h
  cases k with
  | none =>
    have i := Inv.first X Q β n₁ next
    rw [← (path_pure.1 h₂).1] at i
    exact ⟨i.tidy, i.left, i.passed, fun _ => by rw [(path_pure.1 h₂).1], by rw [(path_pure.1 h₂).1]; exact Nat.zero_le _⟩
  | some k =>
    have i := (Inv.first X Q β n₁ next).session ok sz h₂
    exact ⟨i.tidy, i.left, i.passed, fun t => (by cases no_key t h₁), (session_made ok sz (c := 0) le_rfl h₂).trans_eq (Nat.zero_add _)⟩

end RobustTables.Rate
