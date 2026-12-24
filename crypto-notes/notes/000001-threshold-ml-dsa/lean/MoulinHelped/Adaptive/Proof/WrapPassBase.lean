import MoulinHelped.Adaptive.Proof.WrapPassDefs
/-! # A pass of the commit point: what the passing run keeps -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
  {w' : World G} {slots : List ℕ} {h : Held G}
variable {w v : World G} {a' b : PrepRun G}

theorem sid_cons {t : Task G} {l : List (Broadcast G)} (h : l ≠ []) : Transcript.sid ⟨t, r :: l⟩ = Transcript.sid ⟨t, l⟩ := by
  simp only [Transcript.sid, List.getLast?_cons_of_ne_nil h]
theorem passed_party : (passed F a r p κ).party = a.party := rfl
theorem passed_transcript : (passed F a r p κ).transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ := rfl
theorem passed_wait : (passed F a r p κ).wait = none := rfl
theorem passed_result : (passed F a r p κ).result = some κ := rfl
theorem passed_dither : (passed F a r p κ).own.2 = a.own.2 := rfl
theorem passed_sid (h : a.transcript.past ≠ []) : (passed F a r p κ).transcript.sid = a.transcript.sid := sid_cons h
theorem passed_named (h : a.transcript.past ≠ []) : (passed F a r p κ).own.1.named = a.own.1.named :=
  if_neg fun e => h (List.length_eq_zero_iff.1 e)
/-- A late reply hands no values to a run. -/
def Late (d : Transcript G) : Prop := 2 ≤ d.past.length ∧ (d.task.slots ≠ 0 → 10 ≤ d.past.length)
theorem Late.ne {d : Transcript G} (h : Late d) : d.past ≠ [] := List.ne_nil_of_length_pos (by have := h.1; omega)
theorem passed_received (h : Late a.transcript) : (passed F a r p κ).own.1.received = a.own.1.received := by
  let _ := Bad.of F
  show a.transcript.task.receives _ _ _ = _
  by_cases hk : a.transcript.task.slots = 0
  · have := h.1
    rw [Task.receives, if_pos hk, if_neg (by omega)]
  · funext b j x
    have := h.2 hk
    simp only [Task.receives, if_neg hk, Packed.place_late _ b (show 11 ≤ a.transcript.past.length + 1 by omega),
      Packed.place_late _ b (show 11 ≤ a.transcript.past.length + 2 by omega)]
    exact if_neg (by omega)
theorem own_tables₂ (e : v.tables = w.tables) : ownAt F v a = ownAt F w a := by simp only [World.own, e]
theorem freeze_tables₂ (e : v.tables = w.tables) : v.freeze F C a = w.freeze F C a := by simp only [World.freeze, World.own, e]
theorem own_parts (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid) (e1 : a'.own.1.named = a.own.1.named)
    (e2 : a'.own.1.received = a.own.1.received) (e3 : a'.own.2 = a.own.2) : ownAt F w a' = ownAt F w a := by
  simp only [World.own, e, e', e1, e2, e3]
theorem freeze_named (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid) (e1 : a'.own.1.named = a.own.1.named)
    (n : a.transcript.past ≠ []) (n' : a'.transcript.past ≠ []) : (w.freeze F C a').own.1.named = (w.freeze F C a).own.1.named := by
  simp only [World.freeze, World.own, e, e', e1, n, n', ne_eq, not_false_eq_true]
theorem Near.parts (N : Near C F w w' slots) (s : F ⊆ C) (ha : a.party ∉ C) (rd : ∀ I ∈ a.transcript.sid, Read C w I) (past : a.transcript.past ≠ [])
    (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid) (e1 : a'.own.1.named = (w.freeze F C a).own.1.named)
    (e2 : a'.own.1.received = a.own.1.received) (e3 : a'.own.2 = a.own.2) : ownAt C w' a' = ownAt F w a :=
  (own_parts (a' := a') (a := { a' with own := (w.freeze F C a).own }) rfl rfl e1 e2 e3).trans (N.own s ha rd past e e' rfl)
theorem mem_set_of_ne {α : Type} {l : List α} {x y u : α} (hx : x ∈ l) (hc : l[c]? = some y) (ne : x ≠ y) : x ∈ l.set c u := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  have : c ≠ n := fun e => ne (Option.some.inj ((e ▸ hn).symm.trans hc))
  exact List.mem_iff_getElem?.2 ⟨n, by rw [List.getElem?_set_ne this, hn]⟩
theorem get_set_self {α : Type} {l : List α} {y u : α} (hc : l[c]? = some y) : (l.set c u)[c]? = some u :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1
theorem read_set₂ (hc : w.runs[c]? = some a) (e : a'.party = a.party) (e' : a'.transcript.sid = a.transcript.sid) (hv : v.runs = w.runs.set c a') (J) :
    Read C v J ↔ Read C w J := by
  simp only [Read, hv]
  constructor
  · rintro ⟨x, hx, u⟩
    rcases List.mem_or_eq_of_mem_set hx with m | rfl
    exacts [⟨x, m, u⟩, ⟨a, List.mem_of_getElem? hc, e ▸ u.1, e' ▸ u.2⟩]
  · rintro ⟨x, hx, u⟩
    by_cases q : x = a
    · exact ⟨a', List.mem_of_getElem? (get_set_self hc), by rw [e, ← q]; exact u.1, by rw [e', ← q]; exact u.2⟩
    · exact ⟨x, mem_set_of_ne hx hc q, u⟩
theorem lookup_some {α β : Type} [BEq α] [LawfulBEq α] {x : α} : ∀ {l : List (α × β)}, (l.lookup x).isSome ↔ x ∈ l.map (·.1)
  | [] => by simp
  | (y, u) :: l => by
    by_cases e : x = y
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, e, lookup_some (l := l)]
/-- An entry stays as it is when other sessions pass. -/
theorem entry_grow {J} {L} (e : v.tables = w.tables) (e' : v.committed = w.committed ++ L) (hJ : J ∈ w.committed.map (·.1)) :
    @World.entryAt (Bad.of F) G v J a κ = @World.entryAt (Bad.of F) G w J a κ := by
  have e1 : (v.committed.map (·.1)).idxOf J = (w.committed.map (·.1)).idxOf J := by rw [e', List.map_append, List.idxOf_append_of_mem hJ]
  have e2 : (w.committed.map (·.1)).idxOf J < w.committed.length := by simpa using List.idxOf_lt_length_of_mem hJ
  have e3 : v.committed.lookup J = w.committed.lookup J := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (lookup_some.2 hJ)
    rw [e', List.lookup_append, hx]; rfl
  have e4 : @World.own (Bad.of F) G v a = @World.own (Bad.of F) G w a := own_tables₂ e
  simp only [World.entryAt, e1, e3, e4]
  rw [e', List.take_append_of_le_length e2.le]
theorem marked_grows : ∃ L, (marked w c a I).committed = w.committed ++ L := by
  unfold marked; dsimp only; split_ifs
  exacts [⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩]
theorem mem_marked {J} (m : J ∈ (marked w c a I).committed.map (·.1)) : J ∈ w.committed.map (·.1) ∨ J = I := by
  unfold marked at m; dsimp only at m; split_ifs at m
  · exact .inl m
  · simpa only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] using m

namespace Passing
variable (P : Passing z c r p a κ I)
include P
theorem waits : a.wait.isSome := by
  obtain ⟨a₀, hc₀, ht, -⟩ := (@hears_inr (Bad.of z.fallen) G _ _ _ _ _).1 P.hears
  obtain rfl : a₀ = a := Option.some.inj (hc₀.symm.trans P.run)
  obtain ⟨k, u, m, hk, -⟩ := (@take_inr (Bad.of z.fallen) G _ _ _ _ _ _ _ _ _ _ _).1 ht
  simp [hk]
theorem open' : a.result = none := by
  let _ := Bad.of z.fallen
  have f := P.sane.tidy.runs c a P.run
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 P.waits
  obtain ⟨s, hs⟩ := f.wait k hk
  rcases e : a.result with _ | x
  · rfl
  · have := (f.kept x).1 e
    rw [hs] at this; cases this
theorem now : (marked z.w c (passed z.fallen a r p κ) I).runs[c]? = some (passed z.fallen a r p κ) := get_set_self P.run
theorem late (fit : G.Fit) : Late a.transcript := by
  let _ := Bad.of z.fallen
  have := (Fallen.kept_long (P.sane.toTidy.ok fit) (P.after.tidy.runs c _ P.now) passed_result).2.2
  refine ⟨P.long, fun hk => ?_⟩
  have := this hk
  rw [passed_transcript, List.length_cons] at this
  omega
theorem ne : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by have := P.long; omega)
/-- A run that has passed before stays in the list. -/
theorem keeps (hb : b ∈ z.w.runs) (k : b.result.isSome) : b ∈ (marked z.w c (passed z.fallen a r p κ) I).runs :=
  mem_set_of_ne hb P.run fun e => by simp [e, P.open'] at k
theorem sids (n : ℕ) : (marked z.w c (passed z.fallen a r p κ) I).runs[n]?.bind (·.transcript.sid) = z.w.runs[n]?.bind (·.transcript.sid) := by
  by_cases e : c = n
  · subst e; rw [P.now, P.run]; exact passed_sid P.ne
  · exact congrArg (Option.bind · _) (List.getElem?_set_ne e)
end Passing
end MoulinHelped.Adaptive.Wrap
