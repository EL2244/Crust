import Refine.OutsideTables.Proof.Signer.Store
/-! # What an entry does to a list, and what List finds -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)

/-- What an entry of a kind does to the list o at the position x with number i, for the told byte b. -/
inductive Acts (o : Opened) (i : ℕ) (x : Place) (b : ℕ) : ℕ → Opened → Prop
  | seeds v : i = 0 → o.seeds = none → Acts o i x b 1 { o with seeds := some v }
  | mask c d : o.seeds ≠ none → x.step = .Listed → (i = 0 ∨ ∀ y ∈ o.places[i - 1]?, y.step ≠ .Listed) →
      Acts o i x b 2 (o.put i { x with step := .Masked, pick := some c, view := d })
  | opens d : x.step = .Masked → Acts o i x b 3 (o.put i { x with step := .Opened, view := d })
  | answer : x.step = .Opened → (i = 0 ∨ ∀ y ∈ o.places[i - 1]?, y.shown = some 0) → Acts o i x b 4 (o.put i { x with step := .Answered })
  | respond : x.step = .Answered → x.pick ≠ none → Acts o i x b 5 o
  | shows : x.step = .Answered → x.shown = none → b ≤ 1 → Acts o i x b 6 (o.put i { x with shown := some b })
  | close k : k = 0 ∨ 7 ≤ k → Acts o i x b k o

theorem run_map {α β : Type} (f : α → β) (x : Try α) : (f <$> x).run = x.run.map (Except.map f) := by
  rcases x with _ | _ | _ <;> rfl
theorem elim_ok {α β : Type} {x : Option α} {e} {f : α → Option (Except Abort β)} {y} (h : x.elim (some (.error e)) f = some (.ok y)) :
    ∃ a, x = some a ∧ f a = some (.ok y) := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩
theorem ite_ok {β : Type} {c : Prop} {_ : Decidable c} {a : Option (Except Abort β)} {e y} (h : (if c then a else some (.error e)) = some (.ok y)) :
    c ∧ a = some (.ok y) := by split at h; exacts [⟨‹_›, h⟩, nomatch h]
theorem map_ok {α β : Type} {f : α → β} {x : Option (Except Abort α)} {y} (h : x.map (Except.map f) = some (.ok y)) : ∃ a, x = some (.ok a) ∧ f a = y := by
  rcases x with _ | _ | _ <;> cases h; exact ⟨_, rfl, rfl⟩

theorem bind_ok {α β : Type} {x : Try α} {f : α → Try β} {y} (h : (x >>= f).run = some (.ok y)) : ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok y) := by
  rcases x with _ | _ | a
  · cases h
  · cases h
  · exact ⟨a, rfl, h⟩

theorem onList_acts {s o kind i told y} (h : (Memory.onList s o kind i told).run = some (.ok y)) :
    ∃ x, o.places[i]? = some x ∧ Acts o i x (told.getD 0 0).val kind y.1 := by
  simp only [Memory.onList, run_must] at h
  obtain ⟨x, ex, h⟩ := elim_ok h
  refine ⟨x, ex, ?_⟩
  split at h
  · simp only [run_need, run_map, Opened.seeded, run_pure] at h
    obtain ⟨c, h⟩ := ite_ok h
    obtain ⟨a, h, q⟩ := map_ok h
    rw [← q]
    obtain ⟨c', h⟩ := ite_ok h
    obtain ⟨-, h⟩ := ite_ok h
    cases h; exact .seeds _ c c'
  · simp only [Opened.mask, run_must, run_need, run_drawn, run_pure] at h
    obtain ⟨v, ev, h⟩ := elim_ok h
    obtain ⟨c, h⟩ := ite_ok h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := elim_ok h
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h
    exact .mask _ _ (by simp [ev]) c.1 c.2
  · simp only [Opened.opens, run_must, run_need, run_drawn, run_pure] at h
    obtain ⟨_, -, h⟩ := elim_ok h
    obtain ⟨_, -, h⟩ := elim_ok h
    obtain ⟨c, h⟩ := ite_ok h
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := h
    exact .opens _ c
  · simp only [Opened.answer, run_must, run_need, run_drawn, run_pure] at h
    obtain ⟨_, -, h⟩ := elim_ok h
    obtain ⟨c, h⟩ := ite_ok h
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h
    exact .answer c.1 c.2
  · simp only [Opened.respond, run_map, run_must, run_need] at h
    obtain ⟨a, h, q⟩ := map_ok h
    rw [← q]
    obtain ⟨_, e, h⟩ := elim_ok h
    exact .respond (ite_ok h).1 (by simp [e])
  · simp only [Opened.shows, run_map, run_need, run_pure] at h
    obtain ⟨a, h, q⟩ := map_ok h
    rw [← q]
    obtain ⟨c, h⟩ := ite_ok h
    obtain ⟨-, h⟩ := ite_ok h
    cases h; exact .shows c.1 c.2.1 c.2.2
  · simp only [run_need, run_pure] at h
    obtain ⟨-, h⟩ := ite_ok h
    cases h
    refine .close _ ?_
    rcases kind with _ | _ | _ | _ | _ | _ | _ | k <;> simp_all

theorem items_put {o : Opened} {i x x'} (e : o.places[i]? = some x) (a : x'.attempt = x.attempt) (k : x'.kit = x.kit) : (o.put i x').items = o.items := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  simp only [Opened.items, Opened.put, List.flatMap_def, List.map_set, a, k]
  rw [show [o.places[i].attempt, o.places[i].kit] = (o.places.map fun x => [x.attempt, x.kit])[i]'(by simpa using hi) by simp, List.set_getElem_self]
/-- A list in shape whose items have their kinds. -/
def Good (p : Profile) (o : Opened) : Prop := FitList p o ∧ o.coin.kind = 2 ∧ ∀ x ∈ o.places, x.attempt.kind = 0 ∧ x.kit.kind = 1
theorem good_put {p o i x x'} (h : Good p o) (e : o.places[i]? = some x) (f : FitPlace p x') (a : x'.attempt = x.attempt) (k : x'.kit = x.kit) :
    Good p (o.put i x') := ⟨fit_put h.1 f, h.2.1, fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h.2.2 y) fun q =>
      by rw [q, a, k]; exact h.2.2 x (List.mem_of_getElem? e)⟩
theorem Acts.keeps {p o i x b k o'} (h : Acts o i x b k o') (e : o.places[i]? = some x) :
    o'.coin = o.coin ∧ o'.items = o.items ∧ o'.S = o.S ∧ o'.mu = o.mu ∧ (Good p o → Good p o') := by
  have f (g : Good p o) := g.1.places.2.2 x (List.mem_of_getElem? e)
  cases h with
  | seeds => exact ⟨rfl, rfl, rfl, rfl, fun g => ⟨⟨g.1.coin, g.1.places⟩, g.2⟩⟩
  | mask => exact ⟨rfl, items_put e rfl rfl, rfl, rfl, fun g => good_put g e ⟨(f g).small, (f g).took, by simp⟩ rfl rfl⟩
  | opens _ c => exact ⟨rfl, items_put e rfl rfl, rfl, rfl, fun g => good_put g e ⟨(f g).small, (f g).took, by simpa [c] using (f g).pick⟩ rfl rfl⟩
  | answer c => exact ⟨rfl, items_put e rfl rfl, rfl, rfl, fun g => good_put g e ⟨(f g).small, (f g).took, by simpa [c] using (f g).pick⟩ rfl rfl⟩
  | shows => exact ⟨rfl, items_put e rfl rfl, rfl, rfl, fun g => good_put g e ⟨(f g).small, (f g).took, (f g).pick⟩ rfl rfl⟩
  | respond | close => exact ⟨rfl, rfl, rfl, rfl, id⟩

/-! ## The items of a List -/
def kindAt (i : ℕ) : ℕ := if i = 0 then 2 else (i + 1) % 2
/-- One more item. -/
def more (m : Memory) (A : Approval) (b : Bytes) (l : List (Item × Held)) (i : ℕ) : Except Abort (List (Item × Held)) :=
  match (m.stock.find (piece b (2 + 10 * i) 10)).bind (m.stock[·]?) with
  | none => .error .Used
  | some h => let x : Item := ⟨ridOf h, kindAt i, number ((piece b (2 + 10 * i) 10).drop 8)⟩
    if Free h x.kind x.index ∧ x ∉ l.map (·.1) then if h.order.signers = A.signers then .ok (l ++ [(x, h)]) else .error .Order else .error .Used
def upto (m : Memory) (A : Approval) (b : Bytes) : ℕ → Except Abort (List (Item × Held))
  | 0 => .ok []
  | n + 1 => (upto m A b n).bind (more m A b · n)
theorem named_eq (m : Memory) (A b c) : (m.named A b c).run = some (upto m A b (2 * c + 1)) := by
  unfold Memory.named
  generalize 2 * c + 1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append, upto]
    generalize List.foldlM (m := Try) _ _ (List.range n) = t at ih ⊢
    obtain rfl : t = some _ := ih
    cases upto m A b n with
    | error e => rfl
    | ok l =>
      refine (run_drawn (some l) _).trans ?_
      simp only [Option.bind_some, Except.bind, List.foldlM_cons, List.foldlM_nil, bind_pure, run_must, run_need, run_pure, more, kindAt]
      cases (m.stock.find (piece b (2 + 10 * n) 10)).bind (m.stock[·]?) with
      | none => rfl
      | some h => simp only [Option.elim_some]; split_ifs <;> rfl
/-- The item is free in this held batch. -/
def Found (m : Store) (S : U64) (x : Item × Held) : Prop := x.2 ∈ m ∧ ridOf x.2 = x.1.rid ∧ Free x.2 x.1.kind x.1.index ∧ x.2.order.signers = S
theorem upto_ok {m A b n l} (h : upto m A b n = .ok l) : l.length = n ∧ (l.map (·.1)).Nodup ∧ (∀ x ∈ l, Found m.stock A.signers x) ∧
    ∀ j, ∀ x ∈ l[j]?, x.1.kind = kindAt j := by
  induction n generalizing l with
  | zero => cases h; simp
  | succ n ih =>
    rw [upto] at h
    cases e : upto m A b n with
    | error _ => rw [e] at h; cases h
    | ok l₀ =>
      obtain ⟨a1, a2, a3, a4⟩ := ih e
      simp only [e, Except.bind, more] at h
      split at h
      · cases h
      rename_i y ey
      split_ifs at h with c d
      cases h
      obtain ⟨_, -, ey⟩ := Option.bind_eq_some_iff.1 ey
      refine ⟨by simp [a1], by rw [List.map_append, List.map_singleton, List.nodup_append_comm]; exact List.nodup_cons.2 ⟨c.2, a2⟩, fun x hx => ?_, fun j x hx => ?_⟩
      · exact (List.mem_append.1 hx).elim (a3 x) fun q => List.mem_singleton.1 q ▸ ⟨List.mem_of_getElem? ey, rfl, c.1, d⟩
      · by_cases q : j < l₀.length
        · exact a4 j x (by rwa [Option.mem_def, List.getElem?_append_left q] at hx)
        · rw [Option.mem_def, List.getElem?_append_right (by omega), List.getElem?_singleton] at hx
          split at hx <;> cases hx
          rw [show j = n by omega]

/-- A new position. -/
def Fresh (x : Place) : Prop := x.step = .Listed ∧ x.shown = none ∧ x.pick = none ∧ x.view = zeros 64
theorem free_lt {p h k i} (f : FitHeld p h) (k3 : k < 3) (c : Free h k i) : i < count h.order k := by
  obtain ⟨a, b, d⟩ := f.counts
  by_contra n
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · simp [Free, List.getElem?_eq_none (show h.attempts.val.length ≤ i by omega)] at c
  · simp [Free, List.getElem?_eq_none (show h.kits.val.length ≤ i by omega)] at c
  · simp [Free, List.getElem?_eq_none (show h.coins.val.length ≤ i by omega)] at c
theorem places_ok {p : Profile} {m S} (fit : ∀ h ∈ m, FitHeld p h) : ∀ (c : ℕ) (l : List (Item × Held)), l.length = 2 * c → (∀ x ∈ l, Found m S x) →
    (∀ j, ∀ x ∈ l[j]?, x.1.kind = j % 2) → (Memory.places l).length = c ∧ (Memory.places l).flatMap (fun x => [x.attempt, x.kit]) = l.map (·.1) ∧
      ∀ x ∈ Memory.places l, Fresh x ∧ FitPlace p x ∧ x.attempt.kind = 0 ∧ x.kit.kind = 1
  | 0, [], _, _, _ => by simp [Memory.places]
  | c + 1, a :: k :: l, len, f, kinds => by
    obtain ⟨h1, h2, h3⟩ := places_ok fit c l (by simp at len; omega) (fun x hx => f x (by simp [hx])) fun j x hx =>
      (kinds (j + 2) x hx).trans (by omega)
    have ka : a.1.kind = 0 := kinds 0 a rfl
    have kk : k.1.kind = 1 := kinds 1 k rfl
    obtain ⟨a1, -, a3, -⟩ := f a (by simp)
    obtain ⟨k1, -, k3, -⟩ := f k (by simp)
    have la := free_lt (fit _ a1) (by omega) a3
    have lk := free_lt (fit _ k1) (by omega) k3
    rw [ka] at a3 la; rw [kk] at lk
    obtain ⟨t, et⟩ := Option.isSome_iff_exists.1 a3
    have oa := (fit _ a1).order; have ok := (fit _ k1).order
    simp only [Memory.places, et, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons,
      List.flatMap_cons, h1, h2, List.forall_mem_cons]
    exact ⟨trivial, trivial, ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨⟨la.trans_le oa.1, lk.trans_le ok.2.1, oa.2.2.2.2.2.1, ok.2.2.2.2.2.1⟩,
      (fit _ a1).items.1 t (List.mem_of_getElem? (Option.join_eq_some_iff.1 et)), by simp⟩, ka, kk⟩, h3⟩

end Refine.OutsideTables.Proof.Sign
