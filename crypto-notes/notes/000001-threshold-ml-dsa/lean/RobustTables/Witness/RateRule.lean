import RobustTables.Statement.Rate
import RobustTables.Witness.Rows

/-! # The rule against the premises on the rate

The written rule meets the premise on sizes. It does not meet the rule on starts on all books, since kits or coins may run out while attempts are left. A capped form of it does. With lists of
three positions the cap never acts along a run, and at most 37 attempts are in stock. With longer lists the capped form can halt when kits run out. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
variable {p : Profile} {X : Firm p}

/-- **A batch of the rule gives at most 35 attempts, and a list has at most `3 k` positions.** -/
theorem rule_sized (h : Laid X) (k : ℕ) (msg : Books p → Bytes) : X.Sized (rule X k msg) 35 (3 * k) := by
  refine ⟨fun B b a e => ?_, fun B l plan e => ?_⟩
  · obtain ⟨-, rfl, -, n, -⟩ := rule_batches h msg B b a e
    exact n
  · unfold rule at e
    split_ifs at e
    cases e
    simp only [oldest, List.length_map]
    exact List.length_take_le ..
/-- **The rule does not meet the rule on starts on all books.** With no coin in stock it starts a batch, however many attempts are left. -/
theorem rule_not_starts (h : Laid X) (k σ : ℕ) (msg : Books p → Bytes) : ¬ X.Starts (rule X k msg) σ := fun s => by
  have := s { attempts := List.replicate (σ + 1) ⟨0, 0, 0⟩ } _ 1 (if_neg fun e => e.2.2 rfl) (by simp [h.attempts])
  simp at this
/-- The rule, which rests from `s` passes on, and where it would start a batch with more than `σ` attempts in stock. -/
def cappedRule (X : Firm p) (k σ s : ℕ) (msg : Books p → Bytes) (B : Books p) : Turn p :=
  if s ≤ B.count Ending.passed ∨ (¬ Enough X B k ∧ σ < B.attempts.length) then .rest else rule X k msg B
theorem capped_or (k σ s : ℕ) (msg : Books p → Bytes) (B : Books p) : cappedRule X k σ s msg B = rule X k msg B ∨ cappedRule X k σ s msg B = .rest := by
  unfold cappedRule; split_ifs
  exacts [.inr rfl, .inl rfl]
/-- **The capped rule meets the premises on sizes, on starts and on the number of passes,** and its batches have 200 items. -/
theorem capped_meets (h : Laid X) (k σ s : ℕ) (msg : Books p → Bytes) : X.Sized (cappedRule X k σ s msg) 35 (3 * k) ∧ X.Starts (cappedRule X k σ s msg) σ ∧
    (∀ B l plan, cappedRule X k σ s msg B = .list l plan → B.count Ending.passed < s) ∧ ∀ B b a, cappedRule X k σ s msg B = .batch b a → (X.items b).length ≤ 200 := by
  have open' {B t} (e : cappedRule X k σ s msg B = t) (n : t ≠ .rest) :
      rule X k msg B = t ∧ B.count Ending.passed < s ∧ (¬ Enough X B k → B.attempts.length ≤ σ) := by
    unfold cappedRule at e
    split_ifs at e with c
    · exact (n e.symm).elim
    · exact ⟨e, by omega, fun a => by_contra fun b => c (.inr ⟨a, by omega⟩)⟩
  refine ⟨⟨fun B b a e => (rule_sized h k msg).1 B b a (open' e nofun).1, fun B l plan e => (rule_sized h k msg).2 B l plan (open' e nofun).1⟩,
    fun B b a e _ => (open' e nofun).2.2 fun c => ?_, fun B l plan e => (open' e nofun).2.1, fun B b a e => (rule_batches h msg B b a (open' e nofun).1).1.le⟩
  have := (open' e nofun).1
  rw [rule, if_pos c] at this; cases this
/-- **The capped rule can halt with no event.** It rests on all books with fewer than `3 k` kits and more than `σ` attempts, and a step of rest leaves the books as they are. -/
theorem capped_halts (X : Firm p) (k σ s : ℕ) (msg : Books p → Bytes) (B : Books p) (kits : B.kits.length < 3 * k) (left : σ < B.attempts.length) :
    cappedRule X k σ s msg B = .rest := by
  refine if_pos (.inr ⟨fun e => ?_, left⟩)
  have := e.2.1
  have l : (serving X B .kit B.kits).length ≤ B.kits.length := (List.dedup_sublist _).length_le.trans (List.length_filter_le ..)
  omega

namespace Rows
attribute [local irreducible] Holds in
/-- A property of the number of steps and the books that each step keeps. -/
theorem session_keeps (h : Laid X) {I : ℕ → Books p → Prop} {Q : ℕ} {next : Books p → Turn p} (skip : ∀ t B, ¬ B.Admits X Q (next B) → I t B → I (t + 1) B)
    (batch : ∀ t B b size r, next B = .batch b size → B.Admits X Q (.batch b size) → I t B → (∀ x, r = .ok x → ∃ K ⊆ (X.attempts b).toFinset, #K = size ∧
      x.map (·.attempt) = (X.attempts b).filter (· ∉ K)) → I (t + 1) (B.afterBatch X b r))
    (list : ∀ t B l plan r, next B = .list l plan → B.Admits X Q (.list l plan) → I t B → I (t + 1) (B.afterList l r)) (key : Public) (n : ℕ) {t B} (i : I t B) :
    Holds free (I (t + n)) (session (X := X) key Q next n B) := by
  induction n generalizing t B with
  | zero => exact Holds.pure i
  | succ n ih =>
    rw [show t + (n + 1) = t + 1 + n by omega]
    unfold session
    dsimp only
    split
    · next a =>
      split
      · next b size e =>
        rw [e] at a
        have sz : size ≤ #(X.attempts b).toFinset := by rw [List.toFinset_card_of_nodup (h.apart b).1]; exact a.2.2.1
        refine (Holds.map (P' := I (t + 1)) (Holds.mono (prepare_gives _ sz) ?_)).bind fun _ => ih
        rintro (y | x) hx
        exacts [batch t B b size _ e a i nofun, batch t B b size _ e a i fun _ z => by cases z; exact hx]
      · next l plan e =>
        rw [e] at a
        exact (Holds.map (P' := I (t + 1)) (Holds.any _ fun r => list t B l plan r e a i)).bind fun _ => ih
      · next e => rw [e] at a; exact a.elim
    · next a => exact (Holds.pure (skip t B a i)).bind fun _ => ih
/-- What holds on all answers holds under a random oracle. -/
theorem holds_law {α : Type} {P : α → Prop} {c : Common.P α} (hc : Holds free P c) (T) : ∀ a ∈ (law c T).support, P a := by
  induction c generalizing T with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff _ _).1 hb]; exact hc
  | draw l k ih => intro a ha; obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b (hc b hb) T a ha
  | ask x k ih =>
    intro a ha
    rw [law] at ha
    split at ha
    · exact ih _ (hc _ trivial) _ a ha
    · obtain ⟨b, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha; exact ih b (hc _ trivial) _ a ha
/-- A property of the empty books and of the end of each session holds at each end of a run. -/
theorem ran_holds {P : Books p → Prop} {Q n : ℕ} {next : Books p → Turn p} (start : P {}) (h : ∀ k, Holds free P (session (X := X) k Q next n {}))
    (C C' : Finset p.Party) (Z : X.Cheats) (ν : Shares → PMF Pair) (key : Key) : ∀ B ∈ (ran C Z C' Q ν key next n).support, P B := by
  have office : Holds free P (coordinator X Q next n) := Holds.seq _ fun | Option.none => Holds.pure start | Option.some k => h k
  have both : Holds free (fun r => P r.1) (together C Z Q next n) := Holds.served _ office _
  have run : Holds free (fun r => P r.1.1) (played C C' Q key (together C Z Q next n)) := Holds.served _ both _
  exact holds_law (Holds.map (Holds.aside _ (Holds.aside _ (Holds.aside _ run)))) _

theorem length_gives (h : Laid X) {b : Name} {x : List Stock} {K : Finset Name} (sub : K ⊆ (X.attempts b).toFinset) (one : #K = 1)
    (e : x.map (·.attempt) = (X.attempts b).filter (· ∉ K)) : (x.map (·.attempt)).Nodup ∧ (∀ y ∈ x, y.attempt ∈ X.attempts b) ∧ x.length = 35 := by
  have d : (x.map (·.attempt)).Nodup := e ▸ (h.apart b).1.filter _
  refine ⟨d, fun y hy => (List.mem_filter.1 (e ▸ List.mem_map_of_mem hy)).1, ?_⟩
  rw [← List.length_map (·.attempt), ← List.toFinset_card_of_nodup d, e, List.toFinset_filter, show ({a ∈ _ | decide (a ∉ K) = true} : Finset ℕ) =
    (X.attempts b).toFinset \ K by ext; simp, card_sdiff_of_subset sub, (h.apart b).2, one]
/-- A batch of all active parties keeps the stock served. -/
theorem Stocked.afterBatch {ε : ℝ} (h : Laid X) (ok : X.Ok ε) {B : Books p} (hB : Stocked X B) {b : Name} (new : b ∉ B.batches.map (·.1)) (all : B.active ⊆ X.crew b)
    {r} (hr : ∀ x, r = .ok x → ∃ K : Finset Name, x.map (·.attempt) = (X.attempts b).filter (· ∉ K)) : Stocked X (B.afterBatch X b r) := by
  have own {y} (hy : y ∈ X.items b) := ((ok.items b).2 y).1 hy
  rcases r with e | x
  · have c : B.batches ⊆ (B.afterBatch X b (.error e)).batches := List.subset_cons_self ..
    exact ⟨hB.1.less (.refl _) (suffer_active B e) c, hB.2.1.less (.refl _) (suffer_active B e) c, hB.2.2.less (.refl _) (suffer_active B e) c⟩
  · obtain ⟨K, e⟩ := hr x rfl
    refine ⟨?_, hB.2.1.more rfl rfl new all ?_ fun n hn => own ?_, hB.2.2.more rfl rfl new all ?_ fun n hn => own ?_⟩
    · rw [show (B.afterBatch X b (.ok x)).attempts = B.attempts ++ x from rfl, List.map_append, e]
      refine hB.1.more rfl rfl new all ((h.apart b).1.filter _) fun n hn => own ?_
      simpa [h.items, h.attempts] using (List.mem_filter.1 hn).1
    all_goals first | simpa [h.items, List.filterMap_map, comp_def] using hn | simp [h.items, List.filterMap_map, List.nodup_range']
/-- A filter against a short list takes few of distinct names. -/
theorem length_le_filter {l : List Name} (nd : l.Nodup) (L : List Name) : l.length ≤ (l.filter (· ∉ L)).length + L.length := by
  have a := List.length_eq_length_filter_add (l := l) fun n => decide (n ∉ L)
  have b : (l.filter fun n => !decide (n ∉ L)).length ≤ L.length :=
    ((nd.filter _).subperm fun n hn => by simpa using (List.mem_filter.1 hn).2).length_le
  omega

/-- The stock is served, and holds three kits and a coin for each of at most 37 attempts. -/
def Ample (X : Firm p) (B : Books p) : Prop := Stocked X B ∧ 3 * B.attempts.length ≤ B.kits.length ∧ B.attempts.length ≤ B.coins.length ∧ B.attempts.length ≤ 37
theorem Ample.few {B : Books p} (h : Ample X B) (e : ¬ Enough X B 1) : B.attempts.length ≤ 2 := by
  obtain ⟨s, a, b, -⟩ := h
  by_contra n
  refine e ⟨by rw [s.1.serving, List.length_map]; omega, by rw [s.2.1.serving]; omega, ?_⟩
  rw [s.2.2.serving]; intro z; rw [z] at b; simp at b; simp [b] at n
theorem Ample.afterList {B : Books p} (h : Ample X B) {Q l plan} (a : B.Admits X Q (.list l plan)) (three : l.positions.length ≤ 3) (r) : Ample X (B.afterList l r) := by
  obtain ⟨s, h₁, h₂, h₃⟩ := h
  have one (n : ℕ) : (B.attempts.filter fun y => y.attempt ∉ (l.positions.take (n + 1)).map (·.attempt)).length < B.attempts.length := by
    obtain ⟨x, rest, e⟩ := List.exists_cons_of_ne_nil a.2.2.2.2.1
    obtain ⟨-, y, hy, z, -⟩ := a.2.2.2.2.2.2.2.1 x (e ▸ List.mem_cons_self)
    exact List.length_filter_lt_length_iff_exists.2 ⟨y, hy, by simp [e, z]⟩
  have two (n : ℕ) : B.kits.length ≤ (B.kits.filter (· ∉ (l.positions.take n).map (·.kit))).length + 3 :=
    (length_le_filter s.2.1.1 _).trans (Nat.add_le_add_left (by rw [List.length_map]; exact (List.length_take_le' ..).trans three) _)
  have coin : B.coins.length ≤ (B.coins.filter (· ≠ l.coin)).length + 1 := by simpa using length_le_filter s.2.2.1 [l.coin]
  refine ⟨s.afterList l r, ?_⟩
  cases r with
  | signed i n | missed i n => have := one i; have := two n; simp only [Books.afterList]; omega
  | _ => have := one 15; rw [show 15 + 1 = 16 from rfl] at this; have := two 16; simp only [Books.afterList, Books.suffer]; omega
theorem session_ample {ε : ℝ} (h : Laid X) (ok : X.Ok ε) {msg : Books p → Bytes} {next : Books p → Turn p} (hn : ∀ B, next B = rule X 1 msg B ∨ next B = .rest)
    (key : Public) (Q n : ℕ) : Holds free (Ample X) (session (X := X) key Q next n {}) := by
  refine session_keeps h (I := fun _ => Ample X) (fun _ _ _ i => i) (fun _ B b size r e a i hr => ?_) (fun _ B l plan r e a i => ?_) key n (t := 0)
    ⟨⟨⟨List.nodup_nil, nofun⟩, ⟨List.nodup_nil, nofun⟩, List.nodup_nil, nofun⟩, le_rfl, le_rfl, Nat.zero_le _⟩
  · replace e : rule X 1 msg B = .batch b size := (hn B).elim (fun z => z ▸ e) fun z => by rw [z] at e; cases e
    obtain ⟨-, rfl, all, -⟩ := rule_batches h msg B b size e
    have few := i.few fun c => by rw [rule, if_pos c] at e; cases e
    refine ⟨i.1.afterBatch h ok a.1 (all ((ok.crews b).trans (card_le_card a.2.1))).ge fun x z => let ⟨K, _, _, y⟩ := hr x z; ⟨K, y⟩, ?_⟩
    rcases r with y | x
    · exact i.2
    · obtain ⟨K, sub, one, y⟩ := hr x rfl
      have := (length_gives h sub one y).2.2
      obtain ⟨-, h₁, h₂, -⟩ := i
      simp [Books.afterBatch, h.items, List.filterMap_append, List.filterMap_map, this]
      omega
  · replace e : rule X 1 msg B = .list l plan := (hn B).elim (fun z => z ▸ e) fun z => by rw [z] at e; cases e
    exact i.afterList a ((rule_sized h 1 msg).2 B l plan e) r
end Rows

/-- **With lists of three positions at most 37 attempts are in stock** at each end of a run, under the rule and under each form of it that rests at times. A batch is then due only while at
most two attempts are left, so the cap on the stock does not act. -/
theorem stock_small {ε : ℝ} (h : Laid X) (ok : X.Ok ε) {msg : Books p → Bytes} {next : Books p → Turn p} (hn : ∀ B, next B = rule X 1 msg B ∨ next B = .rest)
    (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) (n : ℕ) : ∀ B ∈ (ran C Z C' Q ν key next n).support,
    B.attempts.length ≤ 37 ∧ ∀ s, B.count Ending.passed < s → cappedRule X 1 2 s msg B = rule X 1 msg B := fun B hB =>
  have i : Ample X B := ran_holds ⟨⟨⟨List.nodup_nil, nofun⟩, ⟨List.nodup_nil, nofun⟩, List.nodup_nil, nofun⟩, le_rfl, le_rfl, Nat.zero_le _⟩
    (fun k => session_ample h ok hn k Q n) C C' Z ν key B hB
  ⟨i.2.2.2, fun _ lt => if_neg fun c => c.elim (not_le.2 lt) fun c => not_lt.2 (i.few c.1) c.2⟩

end RobustTables.Witness
