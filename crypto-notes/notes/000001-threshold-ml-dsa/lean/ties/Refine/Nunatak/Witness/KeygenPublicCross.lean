import Refine.Nunatak.Witness.KeygenPublicPlay
/-!
# Instances of two runs pass checked together

The test of a digest pairs an instance with one instance of the other honest party, and not with the one of its own run. The
courier starts two runs and carries all messages between party c + 1 of run 0 and party c + 2 of run 1. Both pass checked on the
reply of the other run, and keep shares of one key. So the test does not give links that are bound to their run.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen Function Game
open _root_.Nunatak.Engine.Keygen.Bind (Note pair)
open Wire (world)

variable {B : Hashes} {Yb : Type} (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- Two runs, with m rounds carried between party c + 1 of run 0 and party c + 2 of run 1. -/
def crossRun (m : ℕ) : Bound.Adversary B Yb Bytes := do
  call (R := Bound.Move.Reply) (.start ρ)
  call (R := Bound.Move.Reply) (.start ρ)
  bears (fun r i x last => call (R := Bound.Move.Reply)
      (.deliver (pair c 0 1 i) i (if r = 2 then last else x) (some (pair c 0 1 (third i c)))))
    (thinks cs fun z => call (R := Bound.Move.Reply) (.oracle z)) c ρ m 0 (.init c ρ n) [[], [], []] []
def crossCourier : Bound.Adversary B Yb Prop := do
  let _ ← crossRun c ρ n cs 10
  let x ← call (R := Bound.Move.Reply) (.share 0 (c + 1))
  let y ← call (R := Bound.Move.Reply) (.share 1 (c + 2))
  pure (OneKey x y)
/-- **A crossed pair passes.** Each passes checked on the reply of the other run, and both keep shares with one public key and
one t₀. -/
def CrossPasses : Prop := Words64 → ∀ (B : Hashes) (C : Linked.Outside B) (T : Game.Tables B) (Yb : Type)
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party) (keys : Linked.Identity) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins),
  Game.Points B T → Takes B → Correct B → Linked.Keyed keys →
  Leaves (fun r => r.1 ∧ r.2.broke = false ∧ ∃ t₀ t₁, r.2.runs = [t₀, t₁] ∧ t₀.note.passed (c + 1) = some 1 ∧
    t₁.note.passed (c + 2) = some 0) (Bound.play c C T F keys (crossCourier c ρ n cs))

/-- Party c + 1 of a, and the others of b. -/
def mix (a b : Linked.Table B) : Linked.Table B :=
  let pick {α : Type} (x y : Party → α) (j : Party) := if j = c + 1 then x j else y j
  ⟨⟨a.roles, pick a.fresh b.fresh, pick a.coins b.coins, pick a.phase b.phase, fun s => pick (a.sent s) (b.sent s)⟩, pick a.bound b.bound⟩
variable {c ρ n cs} {C : Linked.Outside B} {T : Game.Tables B} (F : Str32 → Name → Rec Yb × KRec field) {keys : Linked.Identity}
theorem pick_left {α : Type} (x y : Party → α) (v : α) : update (fun j => if j = c + 1 then x j else y j) (c + 1) v =
    fun j => if j = c + 1 then update x (c + 1) v j else y j := funext fun j => by by_cases e : j = c + 1 <;> simp [e]
theorem pick_right {α : Type} (x y : Party → α) {i : Party} (h : i ≠ c + 1) (v : α) :
    update (fun j => if j = c + 1 then x j else y j) i v = fun j => if j = c + 1 then x j else update y i v j :=
  funext fun j => by
    by_cases e : j = i
    · simp [e, h]
    · simp [update_of_ne e]
theorem sent_update {α : Type} (f g : ℕ → Party → α) (φ : (Party → α) → (Party → α) → Party → α) (s v) :
    update (fun r => φ (f r) (g r)) s (φ v (g s)) = (fun r => φ (update f s v r) (g r)) ∧
    update (fun r => φ (g r) (f r)) s (φ (g s) v) = fun r => φ (g r) (update f s v r) := by
  constructor <;> funext r <;> by_cases e : r = s <;> simp [e]
theorem called_left (a b : Linked.Table B) (x z y) : Linked.called c C T keys (mix c a b) (c + 1) x z y =
    (Linked.called c C T keys a (c + 1) x z y).map fun r => (r.1, mix c r.2 b) := by
  have S (s v) := (sent_update a.sent b.sent (fun x y j => if j = c + 1 then x j else y j) s v).1
  have I : C.X T ((mix c a b).fresh (c + 1)) ((mix c a b).coins (c + 1)) = C.X T (a.fresh (c + 1)) (a.coins (c + 1)) := by
    simp only [mix, if_true]
  unfold Linked.called
  rw [I]
  simp only [mix, if_true, pick_left, S, Option.map_bind, comp_def, apply_ite (Option.map _), Option.map_map]
  refine Option.bind_congr fun z _ => ?_
  split_ifs
  all_goals repeat' first
    | refine Option.bind_congr fun _ _ => ?_
    | (congr 1; funext r; rcases r with r | r <;> rfl)
theorem called_right (a b : Linked.Table B) {i} (h : i ≠ c + 1) (x z y) : Linked.called c C T keys (mix c a b) i x z y =
    (Linked.called c C T keys b i x z y).map fun r => (r.1, mix c a r.2) := by
  have S (s v) := (sent_update b.sent a.sent (fun x y j => if j = c + 1 then x j else y j) s v).2
  have I : C.X T ((mix c a b).fresh i) ((mix c a b).coins i) = C.X T (b.fresh i) (b.coins i) := by simp only [mix, if_neg h]
  unfold Linked.called
  rw [I]
  simp only [mix, if_neg h, pick_right _ _ h, S, Option.map_bind, comp_def, apply_ite (Option.map _), Option.map_map]
  refine Option.bind_congr fun z _ => ?_
  split_ifs
  all_goals repeat' first
    | refine Option.bind_congr fun _ _ => ?_
    | (congr 1; funext r; rcases r with r | r <;> rfl)
variable (b : Keygen.Bound) (W : Words64) (P : Game.Points B T) (t : Takes B) (k : Correct B) (Y : Linked.Keyed keys)
  {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins}
variable (C T c ρ keys fresh coins n cs) in
/-- The digest and the pass in the note of party i, whose pair lies in run a. -/
def Marked (sg : Party → ℕ) (i : Party) (a : ℕ) (m : Note (kem B)) : Prop :=
  (2 ≤ sg i → m.digest i = some (read64 (runDigest C T c ρ keys fresh coins n cs))) ∧ (3 ≤ sg i → m.passed i = some a)
theorem Marked.next {sg i a m} (h : Marked c ρ n cs C T keys fresh coins sg i a m) {N : List (Note (kem B))} {m' z o}
    (there : N[a]? = some m') (peer : sg i = 2 → m'.digest (third i c) = some (read64 (runDigest C T c ρ keys fresh coins n cs)))
    (l : sg i = 1 ∨ sg i = 2 → (runDigest C T c ρ keys fresh coins n cs).length = 64)
    (hz : sg i = 2 → z = shown C T c ρ keys fresh coins n cs 1 c) (ho : sg i = 1 → o = shown C T c ρ keys fresh coins n cs 1 i) :
    Marked c ρ n cs C T keys fresh coins (update sg i (sg i + 1)) i a (Bound.noted c N m i (sg i) z (some a) (some o)) := by
  unfold Marked Bound.noted
  rw [update_self]
  split <;> rename_i zero
  · exact ⟨by omega, by omega⟩
  split <;> rename_i one
  · exact ⟨fun _ => by simp only [update_self, ho one, Option.map_some, read_shown (l (.inl one))], by omega⟩
  by_cases two : sg i = 2
  · have r : read64 (z.drop 21) = read64 (runDigest C T c ρ keys fresh coins n cs) := by rw [hz two]; exact read_shown (l (.inr two)) c
    rw [if_pos ⟨two, by rw [r]; exact h.1 two.ge, by rw [r, Option.bind_some, there]; exact peer two⟩]
    exact ⟨fun _ => h.1 two.ge, fun _ => update_self ..⟩
  · rw [if_neg fun x => two x.1]
    exact ⟨fun _ => h.1 (by omega), fun _ => h.2 (by omega)⟩
variable (C T c ρ keys fresh coins n cs) in
/-- The honest run, on party c + 1 of the first table and party c + 2 of the second. -/
def Across (sg : Party → ℕ) (w : Bound.World B) : Prop := ∃ u₀ u₁, w = ⟨[u₀, u₁], false⟩ ∧
  Reached C T c ρ keys fresh coins n cs sg (mix c u₀.toLinked u₁.toLinked) ∧
  Marked c ρ n cs C T keys fresh coins sg (c + 1) 1 u₀.note ∧ Marked c ρ n cs C T keys fresh coins sg (c + 2) 0 u₁.note
include b W P t k Y in
theorem cross_send (sg : Party → ℕ) (w : Bound.World B) (i : Party) (hi : i ≠ c)
    (h : Across c ρ n cs C T keys fresh coins sg w) (l : sg i ≤ 9) (m : sg i ≤ sg (third i c)) : ∃ o w',
    (call (R := Bound.Move.Reply) (.deliver (pair c 0 1 i) i (if sg i = 2 then before C T c ρ keys fresh coins n cs (sg i)
      else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i) (some (pair c 0 1 (third i c))))).serve
        (Bound.host c C T F keys) w = pure (some o, w') ∧ Across c ρ n cs C T keys fresh coins (update sg i (sg i + 1)) w' ∧
      (sg i < 9 → o = shown C T c ρ keys fresh coins n cs (sg i) i) ∧ (sg i = 1 → (runDigest C T c ρ keys fresh coins n cs).length = 64) := by
  obtain ⟨u₀, u₁, rfl, h, a₀, a₁⟩ := h
  obtain ⟨x, ph, e, go⟩ := call_met b W P t (agrees k) Y h hi l
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 ∧ third (c + 1) c = c + 2 ∧ third (c + 2) c = c + 1 := by
    clear * -; revert c; decide
  obtain ⟨-, n₂, -⟩ := Game.third_ne hi
  generalize hz : (if sg i = 2 then before C T c ρ keys fresh coins n cs (sg i)
    else Honest.inputOf (wires C.toOutside T c ρ fresh coins n cs) (sg i) i) = z
  have short : ¬ (i = c ∨ 2 ^ 30 ≤ z.length) := by
    refine not_or.2 ⟨hi, not_le.2 ?_⟩
    rw [← hz]
    split <;> rename_i two
    · rw [two]; exact shown_short (agrees k) Nat.one_lt_two (fun _ => h.long hi two) c
    · exact input_short (agrees k) _ l i
  obtain ⟨o, u', eo, h', ho⟩ := go z (((mix c u₀.toLinked u₁.toLinked).sent 1 (third i c)).getD []) (fun _ => by
      rw [← hz]
      split <;> rename_i two
      · rw [two]; rfl
      · rfl) fun two => by rw [h.sent _ n₂ _ Nat.one_lt_two (by omega)]; rfl
  have long (one : sg i = 1) := h'.long hi (by rw [update_self, one])
  have wide (x : sg i = 1 ∨ sg i = 2) := x.elim long (h.long hi)
  have z₂ (two : sg i = 2) : z = shown C T c ρ keys fresh coins n cs 1 c := by rw [← hz, if_pos two, two]; rfl
  have o₁ (one : sg i = 1) : o = shown C T c ρ keys fresh coins n cs 1 i := by rw [ho (by omega), one]
  have two : i = c + 1 ∨ i = c + 2 := by clear * - hi; revert i c; decide
  rcases two with rfl | rfl
  · rw [c₄] at eo m
    rw [called_left] at eo
    obtain ⟨⟨_, v⟩, ev, g⟩ := Option.map_eq_some_iff.1 eo
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj g
    refine ⟨o, _, ?_, ⟨⟨v, Bound.noted c [u₀.note, u₁.note] u₀.note (c + 1) (sg (c + 1)) z (some 1) (some o)⟩, u₁, rfl, h', a₀.next (N := [u₀.note, u₁.note]) rfl (fun two => c₄ ▸ a₁.1 (by omega)) wide z₂ o₁, ?_⟩,
      ho, long⟩
    · simp only [mix, if_true, if_neg c₃] at ph ev
      rw [serve_call]
      simp only [Bound.host, pair, if_true, c₄, if_neg c₃, List.getElem?_cons_zero, List.getElem?_cons_succ, ph, short, if_false, e,
        Option.bind_some, ev]
      rfl
    · unfold Marked; rw [update_of_ne c₃]; exact a₁
  · rw [c₅] at eo m
    rw [called_right _ _ c₃] at eo
    obtain ⟨⟨_, v⟩, ev, g⟩ := Option.map_eq_some_iff.1 eo
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj g
    refine ⟨o, _, ?_, ⟨u₀, ⟨v, Bound.noted c [u₀.note, u₁.note] u₁.note (c + 2) (sg (c + 2)) z (some 0) (some o)⟩, rfl, h', ?_,
      a₁.next (N := [u₀.note, u₁.note]) rfl (fun two => c₅ ▸ a₀.1 (by omega)) wide z₂ o₁⟩,
      ho, long⟩
    · simp only [mix, if_true, if_neg c₃] at ph ev
      rw [serve_call]
      simp only [Bound.host, pair, if_true, c₅, if_neg c₃, List.getElem?_cons_zero, List.getElem?_cons_succ, ph, short, if_false, e,
        Option.bind_some, ev]
      rfl
    · unfold Marked; rw [update_of_ne c₃.symm]; exact a₀
theorem share_at (w : Bound.World B) (j : ℕ) (i : Party) {u : Bound.Table B} {v : Game.Table B} (e : w.runs[j]? = some u)
    (p : u.phase i = v.phase i) {x} (h : Game.host C.toOutside T F c (.share 0 i) ⟨[v], false⟩ = pure (x, ⟨[v], false⟩)) :
    Bound.host c C T F keys (.share j i) w = pure (x, w) := by
  obtain rfl : _ = x := congrArg Prod.fst (Prog.ret.inj h)
  simp only [Bound.host, Game.host, Bound.World.plain, List.getElem?_map, e, Option.map_some, Option.bind_some, List.getElem?_cons_zero, p]
  rfl
include b W P t k Y in
theorem cross_run (m : ℕ) (hm : m ≤ 10) : Leaves (fun r => ∃ fresh coins sg, Across c ρ n cs C T keys fresh coins sg r.2 ∧
    ∀ i ≠ c, sg i = m) ((crossRun c ρ n cs m).serve (Bound.host c C T F keys) ⟨[], false⟩) := by
  obtain ⟨x, e, h⟩ := started W C.toOutside T F c ρ P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  let first (f k) : Bound.Table B := ⟨⟨⟨ρ, f, k, fun i => .live (x f k i), fun _ _ => none⟩, fun _ => none⟩, ρ, fun _ => none,
    fun _ => none, fun _ _ => default, fun _ => none, fun _ => none, fun _ => false⟩
  have start (pre) : Leaves (fun r => ∃ f k, r.2 = ⟨pre ++ [first f k], false⟩) (Bound.host c C T F keys (.start ρ) ⟨pre, false⟩) := by
    rw [Bound.host, e]
    exact fun f k => ⟨f, k, rfl⟩
  unfold crossRun
  rw [serve_seq, serve_call]
  refine Game.leaves_bind (start []) ?_
  rintro ⟨_, _⟩ ⟨f₀, k₀, rfl⟩
  dsimp only
  rw [serve_seq, serve_call]
  refine Game.leaves_bind (start _) ?_
  rintro ⟨_, _⟩ ⟨f₁, k₁, rfl⟩
  let fresh (j : Party) := if j = c + 1 then f₀ j else f₁ j
  let coins (j : Party) := if j = c + 1 then k₀ j else k₁ j
  have begun : Across c ρ n cs C T keys fresh coins (fun _ => 0) ⟨[first f₀ k₀, first f₁ k₁], false⟩ := by
    refine ⟨_, _, rfl, ⟨⟨rfl, rfl, rfl⟩, fun i hi => ⟨.init i ρ (fresh i), by
      show _ = PState.init i ρ (update fresh c n i); rw [update_of_ne hi], fit_init .., ?_⟩,
      fun _ _ _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ e => nomatch e⟩, ⟨nofun, nofun⟩, nofun, nofun⟩
    rw [if_pos (Nat.zero_le 9)]
    by_cases y : i = c + 1
    · rw [show fresh i = f₀ i from if_pos y, show coins i = k₀ i from if_pos y]; exact ⟨_, if_pos y, h f₀ k₀ i⟩
    · rw [show fresh i = f₁ i from if_neg y, show coins i = k₁ i from if_neg y]; exact ⟨_, if_neg y, h f₁ k₁ i⟩
  obtain ⟨sg, w, last, r, g, s, -⟩ := bears_run (agrees k) (unrefused cs C.toOutside T c n P t fresh coins)
    (Bound.host c C T F keys) (fun z => call (R := Bound.Move.Reply) (.oracle z)) (fun _ _ => serve_call ..)
    (fun r i x last => call (R := Bound.Move.Reply) (.deliver (pair c 0 1 i) i (if r = 2 then last else x) (some (pair c 0 1 (third i c)))))
    _ (cross_send F b W P t k Y) m 0 (by omega) (fun _ => 0) _ (.init c ρ n) begun (fun _ _ => rfl)
    (by show _ = PState.init c ρ (update fresh c n c); rw [update_self]) (fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩
  rw [Nat.zero_add] at s
  exact (congrArg (Leaves _) r).mpr ⟨fresh, coins, sg, g, s⟩
theorem crossPasses_of (b : Keygen.Bound) : CrossPasses := fun W B C T Yb F c keys ρ n cs P t k Y => by
  obtain ⟨c₁, c₂, c₃⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 := by clear * -; revert c; decide
  unfold Bound.play crossCourier
  rw [serve_seq]
  refine Game.leaves_bind (cross_run F b W P t k Y 10 le_rfl) ?_
  rintro ⟨_, _⟩ ⟨fresh, coins, sg, ⟨u₀, u₁, rfl, g, a₀, a₁⟩, s⟩
  obtain ⟨y₀, y₁, e₀, e₁, one⟩ := one_key F g s
  dsimp only
  rw [serve_seq, serve_call, share_at F ⟨[u₀, u₁], false⟩ 0 _ rfl (if_pos rfl).symm e₀, pure_bind, serve_seq, serve_call,
    share_at F ⟨[u₀, u₁], false⟩ 1 _ rfl (if_neg c₃).symm e₁]
  exact ⟨one, rfl, u₀, u₁, rfl, a₀.2 (by rw [s _ c₁]; omega), a₁.2 (by rw [s _ c₂]; omega)⟩

end Refine.Nunatak.Keygen.Witness
