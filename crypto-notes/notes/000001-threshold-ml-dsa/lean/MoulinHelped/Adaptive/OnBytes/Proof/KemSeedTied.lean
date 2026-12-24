import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedLaw
/-! # The box of late bytes, read from the unseeded safe -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed.Fresh
open Classical Function Shared.Games Common
variable {G : Setup} {β γ : Type}

def clear (x : Source G) : Source G := { x with items := [] }
def up (s : Safe G) : Safe G := { s with sources := s.sources.map clear, opened := [] }
def coinsAt (r : Ring G) (n : ℕ) : Bytes := r.made[n]?.elim [] (·.coins)
def entry (r : Ring G) (x : Source G) : Bytes × Option Bytes × Bytes := (encode x.rest, x.coin, x.items.flatMap (·.elim (coinsAt r) id))
structure Tied (s : Safe G) (r : Ring G) (b : Late) : Prop where
  calls : b.calls = s.sources.map (entry r)
  opened : b.opened = s.opened
  items : ∀ x ∈ s.sources, ∀ n, .inl n ∈ x.items → ∃ c ∈ r.made[n]?, x.owner = some c.sender
def Live (s : Safe G) (b : Late) : Prop := s.pos < 2 ^ 25 → b.live ∧ b.pos = s.pos ∧ ∃ l x, s.sources = l ++ [x] ∧ x.owner = s.owner
variable {s s' : Safe G} {r r' : Ring G} {b : Late}

theorem modify_last (l : List β) (x : β) (f : β → β) : (l ++ [x]).modify ((l ++ [x]).length - 1) f = l ++ [f x] := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih
theorem flat_congr {l : List (ℕ ⊕ Bytes)} {f f' : ℕ → Bytes} (h : ∀ n, .inl n ∈ l → f n = f' n) :
    l.flatMap (·.elim f id) = l.flatMap (·.elim f' id) :=
  List.flatMap_congr fun | .inl n, m => h n m | .inr _, _ => rfl
theorem Tied.grow (h : Tied s r b) (p : r.made <+: r'.made) : Tied s r' b := by
  have at' {n : ℕ} {c} (e : r.made[n]? = some c) : r'.made[n]? = some c := by
    obtain ⟨m, q⟩ := p; rw [← q, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  refine ⟨h.calls.trans (List.map_congr_left fun x m => ?_), h.opened, fun x m n i => let ⟨c, e, o⟩ := h.items x m n i; ⟨c, at' e, o⟩⟩
  refine congrArg (fun y => (encode x.rest, x.coin, y)) (flat_congr fun n i => ?_)
  obtain ⟨c, e, -⟩ := h.items x m n i
  simp only [coinsAt, Option.mem_def.1 e, at' e]
theorem Tied.same (h : Tied s r b) (e : s'.sources = s.sources) (e' : s'.opened = s.opened) : Tied s' r b :=
  ⟨e ▸ h.calls, e' ▸ h.opened, e ▸ h.items⟩
theorem Live.same (h : Live s b) (e : s'.sources = s.sources) (p : s'.pos = s.pos) (o : s'.owner = s.owner) : Live s' b := by
  unfold Live; rw [e, p, o]; exact h

def started (s : Safe G) : Safe G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), pos := 0, sources := s.sources ++ [⟨s.owner, s.hedge, none, []⟩] }
def startedB (s : Safe G) (b : Late) : Late :=
  { b with calls := b.calls ++ [(encode (Source.rest (⟨s.owner, s.hedge, none, []⟩ : Source G)), none, [])], pos := 0, live := true }
theorem Tied.start (h : Tied s r b) : Tied (started s) r (startedB s b) ∧ Live (started s) (startedB s b) := by
  refine ⟨⟨by simp [started, startedB, h.calls, entry], h.opened, fun x m n i => ?_⟩, fun _ => ⟨rfl, rfl, _, _, rfl, rfl⟩⟩
  rcases List.mem_append.1 m with m | m
  · exact h.items x m n i
  · rw [List.mem_singleton.1 m] at i; cases i
theorem up_started (s : Safe G) : up (started s) = started (up s) := by simp [up, started, clear]
def roomed (s : Safe G) (n : ℕ) : Safe G := if 2 ^ 25 < s.pos + n then started s else s
def roomedB (s : Safe G) (n : ℕ) (b : Late) : Late := if 2 ^ 25 < s.pos + n then startedB s b else b
theorem roomed_le {n : ℕ} (hn : n ≤ 2 ^ 25) : (roomed s n).pos + n ≤ 2 ^ 25 := by
  unfold roomed; split_ifs with c
  · simpa [started] using hn
  · omega
theorem roomed_owner (n : ℕ) : (roomed s n).owner = s.owner := by unfold roomed; split_ifs <;> rfl
theorem Tied.room (h : Tied s r b) (l : Live s b) (n : ℕ) : Tied (roomed s n) r (roomedB s n b) ∧ Live (roomed s n) (roomedB s n b) := by
  unfold roomed roomedB; split_ifs
  exacts [h.start, ⟨h, l⟩]
def readB (b : Late) (n : ℕ) (x : Bytes) : Late :=
  { b with pos := b.pos + n, calls := b.calls.modify (b.calls.length - 1) fun y => (y.1, y.2.1, y.2.2 ++ x) }
theorem Tied.note (h : Tied s r b) (l : Live s b) (p : s.pos < 2 ^ 25) (n : ℕ) (i : ℕ ⊕ Bytes)
    (ok : ∀ m, i = .inl m → ∃ c ∈ r.made[m]?, s.owner = some c.sender) :
    Tied (s.note n i) r (readB b n (i.elim (coinsAt r) id)) ∧ Live (s.note n i) (readB b n (i.elim (coinsAt r) id)) := by
  obtain ⟨live, pos, L, x, e, o⟩ := l p
  have e' : (s.note n i).sources = L ++ [{ x with items := x.items ++ [i] }] := by rw [Safe.note]; dsimp only; rw [e, modify_last]
  refine ⟨⟨?_, h.opened, fun y m k j => ?_⟩, fun _ => ⟨live, congrArg (· + n) pos, _, _, e', o⟩⟩
  · rw [e', readB]; dsimp only
    rw [h.calls, e, List.map_append, List.map_singleton, modify_last]
    simp [entry, Source.rest]
  · rw [e'] at m
    rcases List.mem_append.1 m with m | m
    · exact h.items y (e ▸ List.mem_append_left _ m) k j
    · obtain rfl := List.mem_singleton.1 m
      rcases List.mem_append.1 j with j | j
      · exact h.items x (e ▸ List.mem_append_right _ (List.mem_singleton_self _)) k j
      · exact o ▸ ok k (List.mem_singleton.1 j).symm
theorem up_note (n : ℕ) (i : ℕ ⊕ Bytes) : up (s.note n i) = { up s with pos := s.pos + n } := by
  have : (s.sources.modify (s.sources.length - 1) fun y => { y with items := y.items ++ [i] }).map clear = s.sources.map clear := by
    apply List.ext_getElem?; intro m
    simp only [List.getElem?_map, List.getElem?_modify]
    cases s.sources[m]? with
    | none => rfl
    | some y => simp only [Option.map_eq_map, Option.map_some]; split_ifs <;> rfl
  simp only [up, Safe.note, this]
theorem coinsOf_up (h : Party G) : coinsOf (up s).sources h = coinsOf s.sources h := by
  simp only [coinsOf, up, List.filter_map, List.map_map]; rfl
def shown (s : Safe G) (n : ℕ) (x : Source G) (c head : Bytes) : Safe G :=
  { s with sources := s.sources.set n { x with coin := some c }, opened := s.opened ++ [(c, n, encode x.rest, head)] }
theorem Tied.show (h : Tied s r b) {n : ℕ} {x : Source G} (e : s.sources[n]? = some x) (c : Bytes) :
    Tied (shown s n x c (entry r x).2.2) r { b with
      live := false, calls := b.calls.set n ((entry r x).1, some c, (entry r x).2.2), opened := b.opened ++ [(c, n, (entry r x).1, (entry r x).2.2)] } := by
  refine ⟨by simp only [shown, h.calls, List.map_set]; rfl, by simp only [shown, h.opened]; rfl, fun y m k j => ?_⟩
  rcases List.mem_or_eq_of_mem_set m with m | rfl
  exacts [h.items y m k j, h.items x (List.mem_of_getElem? e) k j]
theorem up_shown (n : ℕ) (x : Source G) (c head : Bytes) :
    up (shown s n x c head) = { up s with sources := (up s).sources.set n { clear x with coin := some c } } := by
  simp only [up, shown, List.map_set]; rfl
end MoulinHelped.Adaptive.OnBytes.KemSeed.Fresh
