import MoulinHelped.Adaptive.Proof.AheadPar
import MoulinHelped.Adaptive.Proof.AheadSpare
/-! # The relation between late draws and one draw for each session -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open MoulinMajority.Check (back back_cons back_lt back_none)
/-- What the relation keeps beside the states: the final set of fallen parties, the transcripts that have streams for pads, and the
places that have been used. -/
structure Traces (G : Setup) where (C : Finset (Party G)) (links : List (Transcript G)) (R : Set (RoundPlace G))
variable {G : Setup} {w w' : World G} {n n' : Notes G} {ν : PMF (AllDraws G)} {κ : ℕ → ℕ} {I I' : SessionId G} {k c : ℕ}
  {a b : PrepRun G} {p : DrawPart G} {γ : Traces G} {s s' : State G} {M M' : List (Party G × Transcript G)} {R : Set (RoundPlace G)}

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
def World.HasRead (w : World G) (R : Set (RoundPlace G)) (I : SessionId G) : DrawPart G → Prop
  | .table => True
  | .dith j => ∃ a ∈ w.runs, a.party = j ∧ a.transcript.sid = some I ∧ 2 ≤ a.transcript.past.length
  | .wide j => ∃ a ∈ w.runs, a.party = j ∧ a.transcript.sid = some I ∧ a.result.isSome
  | .late => I ∈ w.committed.map (·.1)
  | .link x | .word x => ∃ no y, w.committed[no]? = some y ∧ y.1 = I ∧ (no, x.1, x.2.1.val, x.2.2.val) ∈ R
/-- The notes n of late draws beside the distribution ν of the draws of all sessions. κ gives the number of each committed session, and M
lists the messages under pads. -/
structure LateCore (γ : Traces G) (w : World G) (M : List (Party G × Transcript G)) (n : Notes G) (ν : PMF (AllDraws G)) (κ : ℕ → ℕ) : Prop where
  fair : w.Nonced
  ks : n.moved.map (·.k) = List.range w.committed.length
  cs : n.coins.length = w.committed.length
  len : ∀ c ∈ ν.support, c.1.length = w.tables.length
  link : ∀ i y, w.committed[i]? = some y → back w.tables y.1 = some (κ i) ∧
    ∃ ω, n.coins[i]? = some ω ∧ ω.wide = 0 ∧ ∀ c ∈ ν.support, ∃ ω', c.1[κ i]? = some ω' ∧ ω'.π = ω.π
  fresh : ∀ I k p, back w.tables I = some k → ¬ w.HasRead γ.R I p → PartRedrawn ν k p
  nodup : (w.committed.map (·.1)).Nodup
  masks : ∀ d ∈ γ.links, ¬ (∀ j ∈ d.task.signers \ γ.C, (j, d) ∈ M) → MaskRedrawn ν d
/-- The same on the state s, in which no place is used twice. -/
structure LateUnread (γ : Traces G) (w : World G) (s : State G) (n : Notes G) (ν : PMF (AllDraws G)) (κ : ℕ → ℕ) : Prop
    extends LateCore γ w (s.fast.marks.map (·.1)) n ν κ where
  spare : Unspent γ.R w s
theorem spent_goes (hc : w'.committed = w.committed) (go : ∀ a ∈ w.runs, ∃ b ∈ w'.runs, Run.GoesOn a b) (h : w.HasRead R I p) : w'.HasRead R I p := by
  cases p with
  | link x => simpa only [World.HasRead, hc] using h
  | word x => simpa only [World.HasRead, hc] using h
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
theorem LateUnread.goes (h : LateUnread γ w s n ν κ) (f : w'.Nonced) (ht : w'.tables = w.tables) (hc : w'.committed = w.committed)
    (go : ∀ a ∈ w.runs, ∃ b ∈ w'.runs, Run.GoesOn a b) : LateUnread γ w' s n ν κ :=
  ⟨⟨f, hc ▸ h.ks, hc ▸ h.cs, ht ▸ h.len, ht ▸ hc ▸ h.link, fun I k p e s => h.fresh I k p (ht ▸ e) fun t => s (spent_goes hc go t),
    hc ▸ h.nodup, h.masks⟩, h.spare.world go (hc ▸ List.prefix_rfl)⟩
theorem LateCore.alike (h : LateCore γ w M n ν κ) (e : n.Alike n') : LateCore γ w M n' ν κ :=
  ⟨h.fair, e.2.trans h.ks, e.1 ▸ h.cs, h.len, e.1 ▸ h.link, h.fresh, h.nodup, h.masks⟩
theorem LateCore.marks (h : LateCore γ w M n ν κ) (e : M ⊆ M') : LateCore γ w M' n ν κ :=
  ⟨h.fair, h.ks, h.cs, h.len, h.link, h.fresh, h.nodup, fun d hd q => h.masks d hd fun z => q fun j hj => e (z j hj)⟩
theorem LateUnread.alike (h : LateUnread γ w s n ν κ) (e : n.Alike n') (e' : Unspent γ.R w s' ∧ s'.fast.marks = s.fast.marks) :
    LateUnread γ w s' n' ν κ := ⟨e'.2 ▸ h.toLateCore.alike e, e'.1⟩
theorem LateUnread.set (h : LateUnread γ w s n ν κ) (ha : w.runs[c]? = some a) (g : Run.GoesOn a b) (f : w.NoncedRun c b) (τ) :
    LateUnread γ { w with runs := w.runs.set c b, tags := τ } s n ν κ := by
  have hc : c < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  refine h.goes (fun i x hx => ?_) rfl rfl fun x hx => ?_
  · by_cases e : c = i
    · subst e
      obtain rfl : b = x := by simpa [hc] using hx
      exact ⟨f.1, f.2, f.3, f.4, f.5⟩
    · have := h.fair i x (by rwa [List.getElem?_set_ne e] at hx)
      exact ⟨this.1, this.2, this.3, this.4, this.5⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    by_cases e : c = i
    · subst e
      obtain rfl : a = x := Option.some.inj (ha.symm.trans hi)
      exact ⟨b, List.mem_of_getElem? (i := c) (by simp [hc]), g⟩
    · exact ⟨x, List.mem_of_getElem? (i := i) (by rwa [List.getElem?_set_ne e]), rfl, rfl, List.suffix_rfl, id⟩
theorem DrawPart.mem_put {u : Coins G} {x : AllDraws G} (h : x ∈ (ν.map (p.put k u)).support) : ∃ c ∈ ν.support, x = p.put k u c := by
  obtain ⟨c, hc, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨c, hc, e.symm⟩
/-- A part that has been read is fixed. -/
theorem LateCore.read (h : LateCore γ w M n ν κ) (e : back w.tables I = some k) (s : w.HasRead γ.R I p) (hp : p ≠ .late) (u : Coins G) :
    LateCore γ w M n (ν.map (p.put k u)) κ := by
  refine ⟨h.fair, h.ks, h.cs, fun x hx => ?_, fun i y hy => ?_, fun I' k' p' e' s' => (h.fresh I' k' p' e' s').put ?_ u, h.nodup,
    fun d hd q => (h.masks d hd q).put p k u⟩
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
theorem LateUnread.read (h : LateUnread γ w s n ν κ) (e : back w.tables I = some k) (q : w.HasRead γ.R I p) (hp : p ≠ .late) (u : Coins G) :
    LateUnread γ w s n (ν.map (p.put k u)) κ := ⟨h.toLateCore.read e q hp u, h.spare⟩
/-- A new session. -/
theorem LateUnread.table (h : LateUnread γ w s n ν κ) (T : Table G) (u : Coins G) :
    LateUnread γ { w with tables := (I, T) :: w.tables } s n (drawsGrown ν u) κ := by
  refine ⟨⟨fun c a ha => ?_, h.ks, h.cs, fun x hx => ?_, fun i y hy => ?_, fun I' k p e s => ?_, h.nodup, fun d hd q => (h.masks d hd q).grown u⟩,
    h.spare.world (fun a ha => ⟨a, ha, rfl, rfl, List.suffix_rfl, id⟩) List.prefix_rfl⟩
  · have f := h.fair c a ha
    exact ⟨f.1, f.2, fun J hJ => List.mem_cons_of_mem _ (f.3 J hJ), f.4, f.5⟩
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
theorem LateUnread.commit (h : LateUnread γ w s n ν κ) (e : back w.tables I = some k) (new : I ∉ w.committed.map (·.1)) (v) (u : Coins G) (y : Moved G)
    (hy : y.k = n.coins.length) : LateUnread γ { w with committed := w.committed ++ [(I, v)] } s
      { n with coins := n.coins ++ [{ u with T := 0, dith := 0, wide := 0, round := 0 }], moved := n.moved ++ [y] }
      (ν.map (DrawPart.late.put k u)) (update κ n.coins.length k) := by
  refine ⟨⟨fun c a ha => ?_, ?_, ?_, fun x hx => ?_, fun i z hz => ?_, fun I' k' p' e' s => ?_, ?_, fun d hd q => (h.masks d hd q).put _ k u⟩,
    h.spare.world (fun a ha => ⟨a, ha, rfl, rfl, List.suffix_rfl, id⟩) (List.prefix_append ..)⟩
  · have f := h.fair c a ha
    exact ⟨f.1, f.2, f.3, f.4, f.5⟩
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
      refine ⟨e, { u with T := 0, dith := 0, wide := 0, round := 0 }, by simp, rfl, fun x hx => ?_⟩
      obtain ⟨c, hc, rfl⟩ := DrawPart.mem_put hx
      have lt : k < c.1.length := h.len c hc ▸ back_lt e
      exact ⟨DrawPart.late.take u c.1[k], by simp [DrawPart.put, lt], rfl⟩
  · refine (h.fresh I' k' p' e' fun t => s ?_).put ?_ u
    · have up {no : ℕ} {y} (z : w.committed[no]? = some y) : (w.committed ++ [(I, v)])[no]? = some y := by
        rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 z).1]
      cases p' with
      | late => simp only [World.HasRead, List.map_append] at t ⊢; exact List.mem_append_left _ t
      | link x => obtain ⟨no, y, z, q⟩ := t; exact ⟨no, y, up z, q⟩
      | word x => obtain ⟨no, y, z, q⟩ := t; exact ⟨no, y, up z, q⟩
      | _ => exact t
    · rintro ⟨rfl, rfl⟩
      exact s (ahead_back e e' ▸ by simp [World.HasRead])
  · rw [List.map_append]
    exact List.Nodup.append h.nodup (List.nodup_singleton _) fun _ q z => new (by rwa [List.mem_singleton.1 z] at q)
/-- More places count as used, and there may be fewer transcripts. -/
theorem LateCore.more {γ' : Traces G} (h : LateCore γ w M n ν κ) (C : γ'.C = γ.C) (l : γ'.links ⊆ γ.links) (r : γ.R ⊆ γ'.R) : LateCore γ' w M n ν κ := by
  refine ⟨h.fair, h.ks, h.cs, h.len, h.link, fun I k p e q => h.fresh I k p e fun t => q ?_, h.nodup, fun d hd q => h.masks d (l hd) (C ▸ q)⟩
  cases p with
  | link x => obtain ⟨no, y, z, q, m⟩ := t; exact ⟨no, y, z, q, r m⟩
  | word x => obtain ⟨no, y, z, q, m⟩ := t; exact ⟨no, y, z, q, r m⟩
  | _ => exact t
/-- The mask of d is fixed as its round closes. -/
theorem LateCore.shut {d : Transcript G} (h : LateCore γ w M n ν κ) (all : ∀ j ∈ d.task.signers \ γ.C, (j, d) ∈ M) (m : OneStream) :
    LateCore γ w M n (ν.map (AllDraws.mask d m)) κ := by
  refine ⟨h.fair, h.ks, h.cs, fun x hx => ?_, fun i y hy => ?_, fun I k p e q => (h.fresh I k p e q).mask d m, h.nodup,
    fun d' hd q => (h.masks d' hd q).mask (fun z => q (z ▸ all)) m⟩
  · obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact h.len c hc
  · obtain ⟨l1, ω, l2, l3, l4⟩ := h.link i y hy
    refine ⟨l1, ω, l2, l3, fun x hx => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact l4 c hc
/-- A new transcript gets its mask. -/
theorem LateCore.linked (h : LateCore γ w M n ν κ) (d : Transcript G) : LateCore { γ with links := γ.links ++ [d] } w M n (maskGrown ν d) κ := by
  have mem {x} (hx : x ∈ (maskGrown ν d).support) : ∃ c ∈ ν.support, x.1 = c.1 := by
    obtain ⟨m, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact ⟨c, hc, rfl⟩
  refine ⟨h.fair, h.ks, h.cs, fun x hx => ?_, fun i y hy => ?_, fun I k p e q => (h.fresh I k p e q).maskGrown d, h.nodup,
    fun d' hd q => MaskRedrawn.maskGrown ?_⟩
  · obtain ⟨c, hc, e⟩ := mem hx
    exact e ▸ h.len c hc
  · obtain ⟨l1, ω, l2, l3, l4⟩ := h.link i y hy
    refine ⟨l1, ω, l2, l3, fun x hx => ?_⟩
    obtain ⟨c, hc, e⟩ := mem hx
    exact e ▸ l4 c hc
  · exact (List.mem_append.1 hd).symm.imp (fun z => (List.mem_singleton.1 z).symm) fun z => h.masks d' z q
end MoulinHelped.Adaptive
