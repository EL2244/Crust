import Shared.Gauss.Hints.HintRing
import Moulin.Engine.Ring
import Moulin.Model.Window.Defs
import MoulinUnaided.Whole.Steps
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {s s' : State G} {a b : Request G} {r c : ℕ} {j : Party G} {u : Run G} {L : Seen G}

def Calm (L : Seen G) : Prop := ∀ ts m, .request ts m ∉ L
theorem Calm.cons {x : Item G} (h : Calm L) (hx : ∀ ts m, x ≠ .request ts m) : Calm (x :: L) := fun ts m hm =>
  (List.mem_cons.1 hm).elim (fun e => hx _ _ e.symm) (h ts m)
def root : Seen G → Seen G | [] => [] | .request ts m :: L => .request ts m :: L | _ :: L => root L
def outs (a : Request G) : List (Seen G × Msg) := (a.out2.map fun v => (a.start, .digits v)).toList ++
  (a.out3.map fun v => (v.1, .values v.2)).toList ++ (a.out4.map fun v => (v.1, .values v.2)).toList
def keys (a : Request G) : List (Seen G) := (outs a).map (·.1)
def steps (a : Request G) : List (Seen G) := keys a ++ match a.seen with | .four _ :: _ => [a.seen] | _ => []
inductive Form (a : Request G) : Prop
  | two {x v} : a.attempts = .two x → a.seen = a.start → a.out2 = some v → a.out3 = none → a.out4 = none → Form a
  | ended {y v} : a.attempts = .done → a.seen = .two y :: a.start → a.out2 = some v → a.out3 = none → a.out4 = none → Form a
  | three {x y v v3} : a.attempts = .three x → a.seen = .two y :: a.start → a.out2 = some v → a.out3 = some (a.seen, v3) →
      a.out4 = none → Form a
  | four {x y y' v v3 v4} : a.attempts = .four x → a.seen = .three y' :: .two y :: a.start → a.out2 = some v →
      a.out3 = some (.two y :: a.start, v3) → a.out4 = some (a.seen, v4) → Form a
  | done {y y' y'' v v3 v4} : a.attempts = .done → a.seen = .four y'' :: .three y' :: .two y :: a.start → a.out2 = some v →
      a.out3 = some (.two y :: a.start, v3) → a.out4 = some (.three y' :: .two y :: a.start, v4) → Form a
structure Shape (s : State G) (a : Request G) : Prop where
  run : ∃ P key, s.runs[a.run]? = some (.batch P key) ∧ a.party ∈ P \ G.C
  start : ∃ ts m L d dw pool, a.start = .request ts m :: L ∧ ts.Nonempty ∧ (s.place a.run a.party).stage = .serving d dw pool ∧
    ∀ i ∈ ts, pool.attempts i = none
  form : Form a
  tail : ∀ ts m L, a.start = .request ts m :: L → Calm L
structure Good (s : State G) : Prop where
  calm : ∀ r j, Calm (s.place r j).seen
  live : ∀ r j, (s.place r j).stage ≠ .idle → j ∉ G.C ∧ ∃ u, s.runs[r]? = some u ∧ ∀ P key, u = .batch P key → j ∈ P
  small : ∀ P key, .batch P key ∈ s.runs → #P ≤ 128
  shape : ∀ a ∈ s.requests, Shape s a
  apart : s.requests.Pairwise fun a b => a.party = b.party → a.run = b.run → a.start ≠ b.start
  tags : ∀ j r L x, ¬ Calm L → ((j, r, L, x) ∈ s.tags ↔ x = none ∧ ∃ a ∈ s.requests, a.party = j ∧ a.run = r ∧ L ∈ keys a)
theorem good_init : Good (.init : State G) :=
  ⟨fun _ _ _ _ => nofun, fun _ _ h => absurd rfl h, nofun, nofun, .nil, fun _ _ _ _ _ => by simp [State.init]⟩
theorem Shape.root_start (S : Shape s a) : root a.start = a.start ∧ ¬ Calm a.start := by
  obtain ⟨ts, m, L, -, -, -, e, -⟩ := S.start
  rw [e]; exact ⟨rfl, fun h => h ts m (.head _)⟩
theorem Shape.of_step (S : Shape s a) (h : L ∈ steps a) : root L = a.start ∧ L <:+ a.seen ∧ a.start <:+ L := by
  have e := S.root_start.1
  have n {l : Seen G} : l <:+ l := List.suffix_refl _
  have t {x : Item G} {l l' : Seen G} (h : l <:+ l') : l <:+ x :: l' := h.trans (List.suffix_cons _ _)
  cases S.form <;> rename_i h1 h2 h3 h4 <;>
    simp only [steps, keys, outs, h1, h2, h3, h4, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none,
      List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  · obtain ⟨ts, m, L', -, -, -, e', -⟩ := S.start
    simp only [e', List.not_mem_nil, or_false] at h ⊢
    subst h; exact ⟨rfl, n, n⟩
  · subst h; exact ⟨e, t (n), n⟩
  · rcases h with rfl | rfl
    exacts [⟨e, t (n), n⟩, ⟨e, n, t (n)⟩]
  · rcases h with (rfl | rfl) | rfl
    exacts [⟨e, t (t (n)), n⟩, ⟨e, t (n), t (n)⟩, ⟨e, n, t (t (n))⟩]
  · rcases h with ((rfl | rfl) | rfl) | rfl
    exacts [⟨e, t (t (t (n))), n⟩, ⟨e, t (t (n)), t (n)⟩, ⟨e, t (n), t (t (n))⟩,
      ⟨e, n, t (t (t (n)))⟩]
theorem key_step (h : L ∈ keys a) : L ∈ steps a := List.mem_append_left _ h
theorem Shape.not_calm (S : Shape s a) (h : a.start <:+ L) : ¬ Calm L := fun hc =>
  S.root_start.2 fun ts m hm => hc ts m (h.subset hm)
theorem Good.same (I : Good s) {c' : ℕ} (ha : s.requests[c]? = some a) (hb : s.requests[c']? = some b) (e₁ : a.party = b.party)
    (e₂ : a.run = b.run) (e₃ : a.start = b.start) : c = c' := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  rcases lt_trichotomy c c' with h | h | h
  exacts [absurd e₃ (List.pairwise_iff_getElem.1 I.apart _ _ h1 h2 h e₁ e₂), h,
    absurd e₃.symm (List.pairwise_iff_getElem.1 I.apart _ _ h2 h1 h e₁.symm e₂.symm)]

structure Put (s s' : State G) : Prop where
  (runs : s'.runs = s.runs) (waves : s'.requests = s.requests)
  member : s'.place = s.place ∨ ∃ r j m, s'.place = update s.place r (update (s.place r) j m) ∧ Calm m.seen ∧
    (s.place r j).stage ≠ .idle ∧ ∀ d dw pool, (s.place r j).stage ≠ .serving d dw pool
  tags : ∀ j r L x, ¬ Calm L → ((j, r, L, x) ∈ s'.tags ↔ (j, r, L, x) ∈ s.tags)
theorem Put.refl : Put s s := ⟨rfl, rfl, .inl rfl, fun _ _ _ _ _ => .rfl⟩
theorem member_at {M : ℕ → Party G → PartyRun G} {m : PartyRun G} (r' j') :
    update M r (update (M r) j m) r' j' = if r' = r ∧ j' = j then m else M r' j' := by
  by_cases h : r' = r
  · subst h; by_cases h' : j' = j <;> simp [h']
  · simp [h]
theorem Good.put (I : Good s) (h : Put s s') : Good s' := by
  rcases h.member with e | ⟨r, j, m, e, hc, hi, hs⟩
  · exact ⟨e ▸ I.calm, e ▸ h.runs ▸ I.live, h.runs ▸ I.small, fun a ha => let S := I.shape a (h.waves ▸ ha)
      ⟨h.runs ▸ S.run, e ▸ S.start, S.form, S.tail⟩, h.waves ▸ I.apart,
      fun j r L x hL => (h.tags j r L x hL).trans (h.waves ▸ I.tags j r L x hL)⟩
  refine ⟨fun r' j' => ?_, fun r' j' hn => ?_, h.runs ▸ I.small, fun a ha => ?_, h.waves ▸ I.apart,
    fun j r L x hL => (h.tags j r L x hL).trans (h.waves ▸ I.tags j r L x hL)⟩
  · rw [e, member_at]; split_ifs; exacts [hc, I.calm _ _]
  · rw [e, member_at] at hn; rw [h.runs]
    split_ifs at hn with h'
    exacts [h'.1 ▸ h'.2 ▸ I.live r j hi, I.live _ _ hn]
  · have S := I.shape a (h.waves ▸ ha)
    obtain ⟨ts, m', L, d, dw, pool, h1, h2, h3, h4⟩ := S.start
    refine ⟨h.runs ▸ S.run, ⟨ts, m', L, d, dw, pool, h1, h2, ?_, h4⟩, S.form, S.tail⟩
    rw [e, member_at, if_neg fun h' : a.run = r ∧ a.party = j => hs d dw pool (h'.1 ▸ h'.2 ▸ h3), h3]
theorem Good.start (I : Good s) {st : Party G → Stage G} (hr : s'.runs = s.runs ++ [u]) (hw : s'.requests = s.requests)
    (ht : s'.tags = s.tags) (hm : s'.place = update s.place s.runs.length fun j => ⟨[], if j ∈ G.C then .idle else st j⟩)
    (hu : ∀ P key, u = .batch P key → #P ≤ 128 ∧ ∀ j ∉ P, st j = .idle) : Good s' := by
  have old {r u'} (h : s.runs[r]? = some u') : s'.runs[r]? = some u' ∧ s'.place r = s.place r := by
    have l := (List.getElem?_eq_some_iff.1 h).1
    exact ⟨by rw [hr, List.getElem?_append_left l, h], by rw [hm, update_of_ne l.ne]⟩
  refine ⟨fun r j => ?_, fun r j hn => ?_, fun P key h => ?_, fun a ha => ?_, hw ▸ I.apart, ht ▸ hw ▸ I.tags⟩
  · rw [hm]; rcases eq_or_ne r s.runs.length with rfl | h
    exacts [by rw [update_self]; exact fun _ _ => nofun, by rw [update_of_ne h]; exact I.calm r j]
  · rw [hm] at hn; rcases eq_or_ne r s.runs.length with rfl | h
    · rw [update_self] at hn
      have hj : j ∉ G.C := fun h => hn (if_pos h)
      exact ⟨hj, u, by simp [hr], fun P key e => by_contra fun h => hn ((if_neg hj).trans ((hu P key e).2 j h))⟩
    · rw [update_of_ne h] at hn
      obtain ⟨h1, u', h2, h3⟩ := I.live r j hn
      exact ⟨h1, u', (old h2).1, h3⟩
  · rw [hr, List.mem_append, List.mem_singleton] at h
    exact h.elim (I.small P key) fun e => (hu P key e.symm).1
  · have S := I.shape a (hw ▸ ha)
    obtain ⟨P, key, h1, h2⟩ := S.run
    exact ⟨⟨P, key, (old h1).1, h2⟩, (old h1).2 ▸ S.start, S.form, S.tail⟩
theorem Good.begin (I : Good s) {ts m d dw pool P key} (hu : s.runs[b.run]? = some (.batch P key))
    (hs : (s.place b.run b.party).stage = .serving d dw pool) (h1 : ts.Nonempty) (h2 : ∀ i ∈ ts, (pool.attempts i).isSome)
    (hb : b.start = .request ts m :: (s.place b.run b.party).seen) (hf : Form b) (hk : keys b = [b.start])
    (hr : s'.runs = s.runs) (hw : s'.requests = s.requests ++ [b]) (ht : s'.tags = (b.party, b.run, b.start, none) :: s.tags)
    (hm : s'.place = update s.place b.run (update (s.place b.run) b.party ⟨(s.place b.run b.party).seen,
      .serving d dw { pool with attempts := fun i => if i ∈ ts then none else pool.attempts i }⟩)) :
    Good s' ∧ b.party ∈ P \ G.C ∧ ∀ a ∈ s.requests, a.party = b.party → a.run = b.run → a.start ≠ b.start := by
  obtain ⟨hC, u, hu', hP⟩ := I.live b.run b.party (by rw [hs]; nofun)
  have hj : b.party ∈ P \ G.C := mem_sdiff.2 ⟨hP P key (Option.some.inj (hu'.symm.trans hu)), hC⟩
  have new (a) (ha : a ∈ s.requests) (e₁ : a.party = b.party) (e₂ : a.run = b.run) : a.start ≠ b.start := fun e => by
    obtain ⟨ts', m', L, d', dw', pool', h3, ⟨i, hi⟩, h5, h6⟩ := (I.shape a ha).start
    rw [e₁, e₂, hs] at h5
    cases h5; cases (h3.symm.trans (e.trans hb))
    exact absurd (h2 i hi) (by rw [h6 i hi]; nofun)
  refine ⟨⟨fun r j => ?_, fun r j hn => ?_, hr ▸ I.small, fun a ha => ?_, ?_, fun j r L x hL => ?_⟩, hj, new⟩
  · rw [hm, member_at]; split_ifs <;> exact I.calm _ _
  · rw [hm, member_at] at hn; rw [hr]
    split_ifs at hn with h'
    exacts [h'.1 ▸ h'.2 ▸ ⟨hC, u, hu', hP⟩, I.live _ _ hn]
  · rw [hw, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have S := I.shape a ha
      obtain ⟨ts', m', L, d', dw', pool', h3, h4, h5, h6⟩ := S.start
      refine ⟨hr ▸ S.run, ?_, S.form, S.tail⟩
      rw [hm, member_at]
      split_ifs with h'
      · rw [h'.1, h'.2, hs] at h5; cases h5
        exact ⟨ts', m', L, _, _, _, h3, h4, rfl, fun i hi => by dsimp only; split_ifs; exacts [rfl, h6 i hi]⟩
      · exact ⟨ts', m', L, d', dw', pool', h3, h4, h5, h6⟩
    · exact ⟨⟨P, key, hr ▸ hu, hj⟩, ⟨ts, m, _, d, dw, _, hb, h1, by rw [hm, member_at, if_pos ⟨rfl, rfl⟩],
        fun i hi => if_pos hi⟩, hf, fun _ _ _ e => by cases hb.symm.trans e; exact I.calm _ _⟩
  · rw [hw]; exact List.pairwise_append.2 ⟨I.apart, List.pairwise_singleton _ _, fun a ha _ h => List.mem_singleton.1 h ▸ new a ha⟩
  · simp only [ht, hw, List.mem_cons, I.tags j r L x hL, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨h, a, ha, h'⟩)
      exacts [⟨rfl, b, .inr rfl, rfl, rfl, by simp [hk]⟩, ⟨h, a, .inl ha, h'⟩]
    · rintro ⟨rfl, a, ha | rfl, rfl, rfl, h⟩
      exacts [.inr ⟨rfl, a, ha, rfl, rfl, h⟩, .inl ⟨rfl, rfl, by simpa [hk] using h, rfl⟩]
theorem Good.turn (I : Good s) (ha : s.requests[c]? = some a) (e₁ : b.party = a.party) (e₂ : b.run = a.run) (e₃ : b.start = a.start)
    (hf : Form b) {l : List (Seen G)} (hk : keys b = keys a ++ l) (hr : s'.runs = s.runs) (hm : s'.place = s.place)
    (hw : s'.requests = s.requests.set c b) (ht : s'.tags = l.map (fun L => (a.party, a.run, L, none)) ++ s.tags) : Good s' := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have mem {x} (h : x ∈ s'.requests) : x = b ∨ x ∈ s.requests := (List.mem_or_eq_of_mem_set (hw ▸ h)).symm
  have mem' {x} (h : x ∈ s.requests) : x = a ∨ x ∈ s'.requests := by
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 h
    by_cases e : c = c'
    · exact .inl (Option.some.inj (hc'.symm.trans (e ▸ ha)))
    · exact .inr (List.mem_of_getElem? (i := c') (by rw [hw, List.getElem?_set_ne e, hc']))
  have hb : b ∈ s'.requests := hw ▸ List.mem_set lt b
  have S := I.shape a (List.mem_of_getElem? ha)
  refine ⟨hm ▸ I.calm, hm ▸ hr ▸ I.live, hr ▸ I.small, fun x hx => ?_, ?_, fun j r L x hL => ?_⟩
  · rcases mem hx with rfl | hx
    · exact ⟨by rw [hr, e₁, e₂]; exact S.run, by rw [hm, e₁, e₂, e₃]; exact S.start, hf, e₃ ▸ S.tail⟩
    · exact let S := I.shape x hx; ⟨hr ▸ S.run, hm ▸ S.start, S.form, S.tail⟩
  · have := I.apart
    rw [← List.pairwise_map (f := fun a : Request G => (a.party, a.run, a.start))
      (R := fun a b => a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 ≠ b.2.2)] at this ⊢
    rw [hw, List.map_set, e₁, e₂, e₃]
    rwa [show (s.requests.map fun a => (a.party, a.run, a.start)).set c (a.party, a.run, a.start) =
        s.requests.map fun a => (a.party, a.run, a.start) from List.ext_getElem? fun i => by
      by_cases e : c = i
      · subst e; simp [lt, (List.getElem?_eq_some_iff.1 ha).2]
      · rw [List.getElem?_set_ne e]]
  · simp only [ht, List.mem_append, List.mem_map, I.tags j r L x hL, Prod.mk.injEq]
    constructor
    · rintro (⟨L, h, rfl, rfl, rfl, rfl⟩ | ⟨rfl, x, hx, rfl, rfl, h⟩)
      · exact ⟨rfl, b, hb, e₁, e₂, hk ▸ List.mem_append_right _ h⟩
      · rcases mem' hx with rfl | hx
        exacts [⟨rfl, b, hb, e₁, e₂, hk ▸ List.mem_append_left _ h⟩, ⟨rfl, x, hx, rfl, rfl, h⟩]
    · rintro ⟨rfl, x, hx, rfl, rfl, h⟩
      rcases mem hx with rfl | hx
      · rw [hk, List.mem_append] at h
        exact h.elim (fun h => .inr ⟨rfl, a, List.mem_of_getElem? ha, e₁.symm, e₂.symm, h⟩)
          fun h => .inl ⟨L, h, e₁.symm, e₂.symm, rfl, rfl⟩
      · exact .inr ⟨rfl, x, hx, rfl, rfl, h⟩
end MoulinUnaided.Whole.PadLayer
