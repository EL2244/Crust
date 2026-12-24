import MoulinMajority.Adaptive.Proof.AheadLaw
import MoulinMajority.Adaptive.Proof.AheadPar
import MoulinMajority.Adaptive.Static.Proof.EarlyRid
/-! # The relation between late draws and one draw for each session -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open MoulinMajority.Check (back back_cons back_lt back_none)
variable {G : Setup} {w w' : World G} {n n' : Notes G} {ν : PMF (List (Coins G))} {κ : ℕ → ℕ} {I I' : SessionId G} {k c : ℕ}
  {a b : PrepRun G} {p : DrawPart G}

theorem ahead_lookup {K V : Type} [BEq K] [LawfulBEq K] (l : List (K × V)) (x : K) : (l.lookup x).isSome ↔ x ∈ l.map (·.1) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨u, v⟩ := y
    by_cases h : x = u
    · simp [h]
    · simp [List.lookup_cons, beq_false_of_ne h, h, ih]
theorem ahead_back {K V : Type} [BEq K] [LawfulBEq K] {l : List (K × V)} {x y : K} (e : back l x = some k) (e' : back l y = some k) : x = y := by
  obtain ⟨_, a, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  obtain ⟨_, b, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e'
  exact (beq_iff_eq.1 a).symm.trans (beq_iff_eq.1 b)
/-- What holds of run number c. -/
structure World.NoncedRun (w : World G) (c : ℕ) (a : PrepRun G) : Prop where
  task : a.transcript.task.Ok ∧ a.party ∈ a.transcript.task.parties ∪ a.transcript.task.receivers
  nonce : ∀ r ∈ a.transcript.past.getLast?, r.nonces a.party = .inl c
  table : ∀ I ∈ a.transcript.sid, I ∈ w.tables.map (·.1)
  wait : a.wait.isSome → a.result = none
def World.Nonced (w : World G) : Prop := ∀ c a, w.runs[c]? = some a → w.NoncedRun c a
/-- A party has one run in a session. -/
theorem World.Nonced.one (h : w.Nonced) {c' : ℕ} (ha : w.runs[c]? = some a) (hb : w.runs[c']? = some b) (e : b.party = a.party)
    (sa : a.transcript.sid = some I) (sb : b.transcript.sid = some I) : b = a := by
  obtain ⟨r, hr, e1⟩ := Option.map_eq_some_iff.1 sa
  obtain ⟨r', hr', e2⟩ := Option.map_eq_some_iff.1 sb
  have e3 := congrFun (congrArg (·.2.1) (e1.trans e2.symm)) a.party
  have t := (h c' b hb).task.2
  rw [e] at t
  simp only [if_pos (h c a ha).task.2, if_pos t, (h c a ha).nonce r hr, e ▸ (h c' b hb).nonce r' hr'] at e3
  cases e3
  exact Option.some.inj (hb.symm.trans ha)
/-- Part p of the draws of session I has been read. -/
def World.HasRead (w : World G) (I : SessionId G) : DrawPart G → Prop
  | .table => True
  | .dith j => ∃ a ∈ w.runs, a.party = j ∧ a.transcript.sid = some I ∧ 2 ≤ a.transcript.past.length
  | .wide j => ∃ a ∈ w.runs, a.party = j ∧ a.transcript.sid = some I ∧ a.result.isSome
  | .late => I ∈ w.committed.map (·.1)
/-- The notes n of late draws beside the distribution ν of the draws of all sessions. κ gives the number of each committed session. -/
structure LateUnread (w : World G) (n : Notes G) (ν : PMF (List (Coins G))) (κ : ℕ → ℕ) : Prop where
  fair : w.Nonced
  ks : n.moved.map (·.k) = List.range w.committed.length
  cs : n.coins.length = w.committed.length
  len : ∀ c ∈ ν.support, c.length = w.tables.length
  link : ∀ i y, w.committed[i]? = some y → back w.tables y.1 = some (κ i) ∧
    ∃ ω, n.coins[i]? = some ω ∧ ω.wide = 0 ∧ ∀ c ∈ ν.support, ∃ ω', (c)[κ i]? = some ω' ∧ ω'.π = ω.π
  fresh : ∀ I k p, back w.tables I = some k → ¬ w.HasRead I p → PartRedrawn ν k p
/-- Run b continues run a. -/
def Run.GoesOn (a b : PrepRun G) : Prop := b.party = a.party ∧ b.transcript.task = a.transcript.task ∧ a.transcript.past <:+ b.transcript.past ∧
  (a.result.isSome → b.result.isSome)
theorem Run.GoesOn.sid (h : Run.GoesOn a b) (e : a.transcript.sid = some I) : b.transcript.sid = some I := by
  have : Bad := ⟨fun _ => False⟩
  exact (rid_stays h.2.1 h.2.2.1 fun z => by simp [Transcript.sid, z] at e).trans e
theorem spent_goes (hc : w'.committed = w.committed) (go : ∀ a ∈ w.runs, ∃ b ∈ w'.runs, Run.GoesOn a b) (h : w.HasRead I p) : w'.HasRead I p := by
  cases p with
  | table => trivial
  | late => exact (hc ▸ h : I ∈ w'.committed.map (·.1))
  | dith j =>
    obtain ⟨a, ha, e, s, l⟩ := h
    obtain ⟨b, hb, g⟩ := go a ha
    exact ⟨b, hb, g.1.trans e, g.sid s, l.trans g.2.2.1.length_le⟩
  | wide j =>
    obtain ⟨a, ha, e, s, l⟩ := h
    obtain ⟨b, hb, g⟩ := go a ha
    exact ⟨b, hb, g.1.trans e, g.sid s, g.2.2.2 l⟩
theorem LateUnread.goes (h : LateUnread w n ν κ) (f : w'.Nonced) (ht : w'.tables = w.tables) (hc : w'.committed = w.committed)
    (go : ∀ a ∈ w.runs, ∃ b ∈ w'.runs, Run.GoesOn a b) : LateUnread w' n ν κ :=
  ⟨f, hc ▸ h.ks, hc ▸ h.cs, ht ▸ h.len, ht ▸ hc ▸ h.link, fun I k p e s => h.fresh I k p (ht ▸ e) fun t => s (spent_goes hc go t)⟩
theorem LateUnread.alike (h : LateUnread w n ν κ) (e : n.Alike n') : LateUnread w n' ν κ :=
  ⟨h.fair, e.2.trans h.ks, e.1 ▸ h.cs, h.len, e.1 ▸ h.link, h.fresh⟩
theorem LateUnread.set (h : LateUnread w n ν κ) (ha : w.runs[c]? = some a) (g : Run.GoesOn a b) (f : w.NoncedRun c b) (τ) :
    LateUnread { w with runs := w.runs.set c b, tags := τ } n ν κ := by
  have hc : c < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  refine h.goes (fun i x hx => ?_) rfl rfl fun x hx => ?_
  · by_cases e : c = i
    · subst e
      obtain rfl : b = x := by simpa [hc] using hx
      exact ⟨f.1, f.2, f.3, f.4⟩
    · have := h.fair i x (by rwa [List.getElem?_set_ne e] at hx)
      exact ⟨this.1, this.2, this.3, this.4⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    by_cases e : c = i
    · subst e
      obtain rfl : a = x := Option.some.inj (ha.symm.trans hi)
      exact ⟨b, List.mem_of_getElem? (i := c) (by simp [hc]), g⟩
    · exact ⟨x, List.mem_of_getElem? (i := i) (by rwa [List.getElem?_set_ne e]), rfl, rfl, List.suffix_rfl, id⟩
theorem DrawPart.mem_put {u : Coins G} {x : List (Coins G)} (h : x ∈ (ν.map (p.put k u)).support) : ∃ c ∈ ν.support, x = p.put k u c := by
  obtain ⟨c, hc, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨c, hc, e.symm⟩
/-- A part that has been read is fixed. -/
theorem LateUnread.read (h : LateUnread w n ν κ) (e : back w.tables I = some k) (s : w.HasRead I p) (hp : p ≠ .late) (u : Coins G) :
    LateUnread w n (ν.map (p.put k u)) κ := by
  refine ⟨h.fair, h.ks, h.cs, fun x hx => ?_, fun i y hy => ?_, fun I' k' p' e' s' => (h.fresh I' k' p' e' s').put ?_ u⟩
  · obtain ⟨c, hc, rfl⟩ := DrawPart.mem_put hx
    rw [DrawPart.put, List.length_modify, h.len c hc]
  · obtain ⟨l1, ω, l2, l3, l4⟩ := h.link i y hy
    refine ⟨l1, ω, l2, l3, fun x hx => ?_⟩
    obtain ⟨c, hc, rfl⟩ := DrawPart.mem_put hx
    obtain ⟨ω', m1, m2⟩ := l4 c hc
    rw [DrawPart.put, List.getElem?_modify, m1]
    refine ⟨_, rfl, ?_⟩
    split_ifs
    · cases p <;> first | exact m2 | exact absurd rfl hp
    · exact m2
  · rintro ⟨rfl, rfl⟩
    exact s' (ahead_back e e' ▸ s)
/-- A new session. -/
theorem LateUnread.table (h : LateUnread w n ν κ) (T : Table G) (u : Coins G) :
    LateUnread { w with tables := (I, T) :: w.tables } n (drawsGrown ν u) κ := by
  refine ⟨fun c a ha => ?_, h.ks, h.cs, fun x hx => ?_, fun i y hy => ?_, fun I' k p e s => ?_⟩
  · have f := h.fair c a ha
    exact ⟨f.1, f.2, fun J hJ => List.mem_cons_of_mem _ (f.3 J hJ), f.4⟩
  · obtain ⟨c, hc, ω, rfl⟩ := ahead_mem_grown hx
    simp [h.len c hc]
  · obtain ⟨l1, ω, l2, l3, l4⟩ := h.link i y hy
    refine ⟨by show back (_ :: _) _ = _; rw [back_cons, l1]; rfl, ω, l2, l3, fun x hx => ?_⟩
    obtain ⟨c, hc, ω₁, rfl⟩ := ahead_mem_grown hx
    obtain ⟨ω', m1, m2⟩ := l4 c hc
    exact ⟨ω', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 m1).1, m1], m2⟩
  · have e' : back ((I, T) :: w.tables) I' = some k := e
    rw [back_cons] at e'
    rcases hb : back w.tables I' with _ | m
    · rw [hb, Option.none_or] at e'
      split_ifs at e'
      cases e'
      exact ahead_redrawn_new h.len (fun z => s (by subst z; trivial)) u
    · rw [hb, Option.some_or] at e'
      cases e'
      exact (h.fresh I' _ p hb fun t => s (by cases p <;> exact t)).grown h.len (back_lt hb) u
/-- The first commit in a session. -/
theorem LateUnread.commit (h : LateUnread w n ν κ) (e : back w.tables I = some k) (new : I ∉ w.committed.map (·.1)) (v) (u : Coins G) (y : Moved G)
    (hy : y.k = n.coins.length) : LateUnread { w with committed := w.committed ++ [(I, v)] }
      ⟨n.coins ++ [{ u with T := 0, dith := 0, wide := 0 }], n.moved ++ [y]⟩ (ν.map (DrawPart.late.put k u)) (update κ n.coins.length k) := by
  refine ⟨fun c a ha => ?_, ?_, ?_, fun x hx => ?_, fun i z hz => ?_, fun I' k' p e' s => ?_⟩
  · have f := h.fair c a ha
    exact ⟨f.1, f.2, f.3, f.4⟩
  · simp [h.ks, hy, h.cs, List.range_succ]
  · simp [h.cs]
  · obtain ⟨c, hc, rfl⟩ := DrawPart.mem_put hx
    rw [DrawPart.put, List.length_modify, h.len c hc]
  · by_cases hi : i < w.committed.length
    · have hz' : w.committed[i]? = some z := by rwa [List.getElem?_append_left hi] at hz
      obtain ⟨l1, ω, l2, l3, l4⟩ := h.link i z hz'
      rw [update_of_ne (h.cs ▸ hi.ne)]
      refine ⟨l1, ω, by rwa [List.getElem?_append_left (h.cs ▸ hi)], l3, fun x hx => ?_⟩
      obtain ⟨c, hc, rfl⟩ := DrawPart.mem_put hx
      obtain ⟨ω', m1, m2⟩ := l4 c hc
      have ne : k ≠ κ i := fun q => new (ahead_back e (q ▸ l1) ▸ List.mem_map_of_mem (List.mem_of_getElem? hz'))
      exact ⟨ω', by rw [DrawPart.put, List.getElem?_modify_ne _ _ ne, m1], m2⟩
    · have hl := (List.getElem?_eq_some_iff.1 hz).1
      obtain rfl : i = w.committed.length := by simp at hl; omega
      obtain rfl : (I, v) = z := by simpa using hz
      rw [← h.cs, update_self]
      refine ⟨e, { u with T := 0, dith := 0, wide := 0 }, by simp, rfl, fun x hx => ?_⟩
      obtain ⟨c, hc, rfl⟩ := DrawPart.mem_put hx
      have lt : k < c.length := h.len c hc ▸ back_lt e
      exact ⟨DrawPart.late.take u (c)[k], by simp [DrawPart.put, lt], rfl⟩
  · refine (h.fresh I' k' p e' fun t => s ?_).put ?_ u
    · cases p <;> first | exact t | (simp only [World.HasRead, List.map_append] at t ⊢; exact List.mem_append_left _ t)
    · rintro ⟨rfl, rfl⟩
      exact s (ahead_back e e' ▸ by simp [World.HasRead])
end MoulinMajority.Adaptive
