import Refine.Seed.Statement.Batch
import Refine.Seed.Proof.Session.CountCode
import Refine.Seed.Proof.Session.Join

/-! # What holds of each state that a batch reaches -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}

/-! ## Parties and sizes -/

theorem mem_committee' (hn : st.n.val ≤ 128) {j : F} : j ∈ committee st ↔ 1 ≤ j.val ∧ j.val ≤ st.n.val := by
  rw [committee, List.mem_toFinset, mem_parties hn, mem_committee hn]
theorem committee_eq (hn : st.n.val ≤ 128) : committee st = (Session.model st).committee () := by
  ext j; rw [mem_committee' hn, mem_committee hn]
theorem active_eq (m : Member F (types st)) (a w : ℕ) : active (plan H st γ a w) m = activeOf st m := by
  ext j; simp only [active, activeOf, mem_sdiff]; rfl
theorem active_planOf (m m' : Member F (types st)) : active (planOf H st γ m') m = activeOf st m := active_eq ..
theorem active_sub (m : Member F (types st)) : activeOf st m ⊆ committee st := sdiff_subset

/-- The active parties number n - f or more. -/
def Many (st : setup.Setup) (A : Finset F) : Prop := A ⊆ committee st ∧ st.n.val ≤ #A + st.f.val

theorem Many.sizes {A : Finset F} (h : Many st A) (hs : SetupOk st) :
    2 * st.f.val + 1 ≤ #A ∧ #A ≤ st.n.val ∧ st.n.val ≤ 128 ∧ 1 ≤ st.f.val ∧ yield st #A = #A - st.f.val := by
  obtain ⟨a, b, c, d, -⟩ := hs
  have := card_le_card h.1
  rw [committee_eq b, card_committee b] at this
  have := h.2
  unfold yield; omega

/-- The joins of all active parties, each a valid key. -/
def Joined (H : Calls) (A : Finset F) (J : F → Option (List ℕ)) : Prop :=
  (∀ j, (J j).isSome ↔ j ∈ A) ∧ ∀ j, ∀ k ∈ J j, k.length = 1568 ∧ H.S.kemValid k

/-! ## Heads -/

/-- A head names no part or n parts, and holds their digests. -/
def Formed (n : ℕ) (h : List ℕ) : Prop := 2 ≤ h.length ∧ (h.getD 1 0 = 0 ∨ h.getD 1 0 = n) ∧ 2 + 48 * h.getD 1 0 ≤ h.length
/-- The post x of party j for the step s under the context k follows from a head that came in bs. -/
def Noted (H : Calls) (st : setup.Setup) (bs : List (List ℕ)) (s : Step) (k : Ctx (types st)) (j : F) (x : Log.Message) : Prop :=
  ∃ h, Came bs j h ∧ (∀ y ∈ h, y < 256) ∧ h.head? = some (number s) ∧ x.id = H.S.post (contextOf st k) j.val h ∧
    x.parts = (if Formed st.n.val h then Log.digestsIn h (h.getD 1 0) else [0]) ∧
    x.body = if Formed st.n.val h ∧ (number s ∈ [18, 20, 25] ∨ h.getD 1 0 = 0) then h.drop (2 + 48 * h.getD 1 0) else []

/-- The context under which a step is noted. -/
def Under (H : Calls) (γ : Ground) (m : Member F (types st)) (s : Step) (k : Ctx (types st)) : Prop := match s with
  | .join | .decide => k = .name (nameOf (planOf H st γ m) m)
  | .deal | .state => m.joins.isSome ∧ k = .run (runOf (planOf H st γ m) m)
  | .spread | .gather => m.joins.isSome ∧ ∃ d, k = .counted d
  | _ => False

/-- What holds of each state of a batch apart from its notes, with p the last post before a seed left. -/
structure Core (H : Calls) (st : setup.Setup) (γ : Ground) (c : session.Carry) (m : Member F (types st))
    (p : Option Step) : Prop where
  batch : m.batch = (start st c).batch
  out : m.out = (start st c).out
  joins : ∀ J ∈ m.joins, Joined H (activeOf st m) J
  posted : m.last ≠ some .reveal → p = m.last
  early : last st m ≤ 17 → m.joins = none
  framed : p = some .deal ∨ p = some .state ∨ m.values.isSome → m.joins.isSome
  went : m.went = decide (24 ≤ last st m)
  unvalued : last st m ≤ 19 → m.values = none
  valued : last st m = 20 ∨ last st m = 21 ∨ 24 ≤ last st m → m.values.isSome
  values : ∀ a ∈ m.values, a = _root_.Seed.Phase.valuesOf (plan H st γ 0 0) (activeOf st m) m.shares ∧
    p ≠ some .deal ∧ p ≠ some .state
  squares : m.squares.isSome → m.values.isSome
  squared : 24 ≤ last st m → m.squares.isSome
  held : ∀ i, ((m.held i).isSome → i ∈ activeOf st m) ∧ ((m.shares i).isSome → (m.held i).isSome)

/-- What holds of each state of a batch. -/
structure Inv (H : Calls) (st : setup.Setup) (γ : Ground) (π : Process) (c : session.Carry) (m : Member F (types st))
    (t : Trail) : Prop extends Core H st γ c m t.posted where
  first : ∀ s j, ∀ x ∈ t.first s j, j ∈ activeOf st m ∧ ∃ k, m.seen s j = some (k, (bodyOf H st π m s j x).1) ∧
    Noted H st t.read s k j x ∧ Under H γ m s k
  unseen : ∀ s j, t.first s j = none → m.seen s j = none
  twice : m.twice ⊆ activeOf st m

theorem pts_mem {l : List U16} {j : F} : j ∈ pts l ↔ ∃ x ∈ l, pt x = j := by simp [pts]

theorem many_of (hs : SetupOk st) (ha : Admits st γ π c) (h : m.out = (start st c).out) : Many st (activeOf st m) := by
  refine ⟨active_sub m, ?_⟩
  have h1 := le_card_sdiff m.out (committee st)
  have h2 : #m.out ≤ c.faulty.length := by
    rw [h]; exact (List.toFinset_card_le _).trans (by simp)
  have h3 : #(committee st) = st.n.val := by rw [committee_eq hs.2.1, card_committee hs.2.1]
  have := ha.2.2.2.1
  unfold activeOf; omega

theorem me_active (hs : SetupOk st) (ha : Admits st γ π c) (h : m.out = (start st c).out) : (π.me : F) ∈ activeOf st m := by
  obtain ⟨-, -, -, -, a1, a2, a3, a4, -⟩ := ha
  have := hs.2.1
  have v : (π.me : F).val = π.me := val_cast (by omega)
  rw [activeOf, mem_sdiff, mem_committee' this, v, h]
  refine ⟨⟨a2, a3⟩, fun k => a4 ?_⟩
  obtain ⟨x, hx, e⟩ := pts_mem.1 k
  have := a1 x hx
  exact List.mem_map.2 ⟨x, hx, by rw [← v, ← e]; exact (val_cast (by omega)).symm⟩

/-- The posts that a member reads follow from heads in the delivery. -/
theorem postOf_noted {b : List ℕ} (hb : ∀ y ∈ b, y < 256) {k s j x} (h : postOf H st π m c b k s j = some x) :
    j ∈ activeOf st m ∧ Noted H st [b] s k j x := by
  unfold postOf at h
  split_ifs at h with a
  refine ⟨a, ?_⟩
  obtain ⟨x0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨ps, hp, h1⟩ := Option.bind_eq_some_iff.1 h0
  obtain ⟨es, he, -⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨p, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  have mem := List.mem_of_find?_eq_some h2
  have ej : (p.sender : F) = j := by simpa using List.find?_some h2
  have lt := ((log_claim.2.2.2.1 H.S.toCalls _ c.keys _ _ π.me b hb ps hp).2.1 p mem).2.2.1
  have jv : j.val = p.sender := by rw [← ej]; exact val_cast (by omega)
  obtain ⟨e, em, q, hq, ep⟩ := (log_claim.2.2.2.2.1 H.S.toCalls _ c.keys _ _ π.me b es he ps hp).2.2.2 p mem
  have e1 : p.sender = q.sender := by rw [ep]
  have e2 : p.id = q.id := by rw [ep]
  have e3 : p.parts = q.parts := by rw [ep]
  have e4 : p.body = q.body := by rw [ep]
  simp only [Option.mem_def, Log.accept] at hq
  generalize hh : Log.within b e.head = hd at hq
  have dl : ∀ n, (Log.digestsIn hd n = [] ↔ n = 0) := fun n => by simp [Log.digestsIn]
  split_ifs at hq with c1 c2 c3
  all_goals
    obtain rfl := Option.some.inj hq
    dsimp only at e1 e2 e3 e4
    refine ⟨hd, ⟨b, List.mem_singleton_self _, es, he, e, em, by omega, hh⟩, fun y hy => hb y (by
      rw [← hh] at hy; exact List.mem_of_mem_take (List.mem_of_mem_drop hy)), by
      obtain ⟨c4, c5, -⟩ := c1
      cases hd with
      | nil => exact absurd rfl c4
      | cons u l => simpa using c5, ?_, ?_, ?_⟩
  all_goals try (split <;> (dsimp only; rw [e2, jv, e1, Nat.mod_eq_of_lt (by omega)]))
  all_goals try (split <;> (dsimp only; rw [e3]; first | exact (if_pos c2).symm | exact (if_neg c2).symm))
  iterate 2
    have bd : Log.within b p.body = hd.drop (2 + 48 * hd.getD 1 0) := by
      rw [e4, ← hh]; simp only [Log.within, List.drop_drop]; congr 1; omega
    split
    · rename_i c4
      rw [e3, ne_eq, dl] at c4
      rw [if_neg fun c5 => c5.2.elim c4.1 c4.2]
    · rename_i c4
      rw [e3, ne_eq, dl, not_and_or, not_not, not_not] at c4
      rw [if_pos ⟨c2, c4⟩]; exact bd
  · rw [if_neg fun c5 : Formed _ _ ∧ _ => c2 c5.1]
    split
    · rfl
    · show Log.within b p.body = []
      rw [e4]; simp [Log.within]

theorem active_congr {m m' : Member F (types st)} (h : m.out = m'.out) : activeOf st m = activeOf st m' := by
  rw [activeOf, h, activeOf]

/-- What a noted post says does not change in a batch. -/
theorem bodyOf_congr {m m' : Member F (types st)} (h : m.out = m'.out) {s : Step} (hs : s.noted) (j x) :
    bodyOf H st π m s j x = bodyOf H st π m' s j x := by
  unfold bodyOf
  rw [active_congr h]
  cases s <;> first | exact absurd hs (by decide) | rfl

theorem postOf_congr {m m' : Member F (types st)} (h : m.out = m'.out) (b k s j) :
    postOf H st π m c b k s j = postOf H st π m' c b k s j := by
  unfold postOf; rw [active_congr h]

theorem Under.noted {s k} (h : Under H γ m s k) : s.noted := by cases s <;> first | rfl | exact h.elim

theorem Under.keep {m' : Member F (types st)} {s k} (h : Under H γ m s k) (h1 : m'.batch = m.batch) (h2 : m'.out = m.out)
    (h3 : m.joins.isSome → m'.joins = m.joins) : Under H γ m' s k := by
  have e1 : nameOf (planOf H st γ m') m' = nameOf (planOf H st γ m) m := by
    simp only [nameOf, h1, h2]; rfl
  have e2 : m.joins.isSome → runOf (planOf H st γ m') m' = runOf (planOf H st γ m) m := fun a => by
    simp only [runOf, _root_.Seed.Phase.Frame.run, frameOf, e1, h3 a]; rfl
  cases s <;> simp only [Under] at h ⊢
  exacts [e1 ▸ h, ⟨h3 h.1 ▸ h.1, e2 h.1 ▸ h.2⟩, ⟨h3 h.1 ▸ h.1, e2 h.1 ▸ h.2⟩, ⟨h3 h.1 ▸ h.1, h.2⟩, ⟨h3 h.1 ▸ h.1, h.2⟩, e1 ▸ h]

theorem Noted.more {bs s k j x} (h : Noted H st bs s k j x) {bs'} (hb : ∀ y ∈ bs, y ∈ bs') : Noted H st bs' s k j x := by
  obtain ⟨hd, ⟨y, hy, e⟩, r⟩ := h
  exact ⟨hd, ⟨y, hb y hy, e⟩, r⟩

/-! ## Notes -/

section Notes
open _root_.Seed.Phase (note late under catchUp joinsIn)
variable (H π c) in
/-- From m to n the notes grow by posts that the state m₀ reads in b under the contexts K, which suit the state u. -/
structure Grows (m₀ : Member F (types st)) (γ : Ground) (b : List ℕ) (K : Step → Ctx (types st)) (u m n : Member F (types st)) : Prop where
  seen : ∀ s j, n.seen s j = m.seen s j ∨ m.seen s j = none ∧ Under H γ u s (K s) ∧
    ∃ x, postOf H st π m₀ c b (K s) s j = some x ∧ n.seen s j = some (K s, (bodyOf H st π m₀ s j x).1)
  twice : m.twice ⊆ activeOf st m₀ → n.twice ⊆ activeOf st m₀

variable {m₀ u n n' : Member F (types st)} {b : List ℕ} {K : Step → Ctx (types st)}

theorem Grows.refl : Grows H π c m₀ γ b K u m m := ⟨fun _ _ => .inl rfl, id⟩
theorem Grows.trans (h : Grows H π c m₀ γ b K u m n) (g : Grows H π c m₀ γ b K u n n') : Grows H π c m₀ γ b K u m n' := by
  refine ⟨fun s j => ?_, fun a => g.twice (h.twice a)⟩
  rcases h.seen s j with a | ⟨a1, a2, x, a3, a4⟩ <;> rcases g.seen s j with d | ⟨d1, d2, y, d3, d4⟩
  · exact .inl (d.trans a)
  · exact .inr ⟨a ▸ d1, d2, y, d3, d4⟩
  · exact .inr ⟨a1, a2, x, a3, d.trans a4⟩
  · rw [d1] at a4; cases a4

theorem under_inbox {k s j g} (h : (under (inboxAt H st π m₀ c t b K) k).1 s j = some g) :
    K s = k ∧ ∃ x, postOf H st π m₀ c b (K s) s j = some x ∧ g = bodyOf H st π m₀ s j x := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨by simpa using h2, x, hx, rfl⟩

theorem grows_note {q} (hq : active q m = activeOf st m₀) {k s} (h : Under H γ u s k) :
    Grows H π c m₀ γ b K u m (note q m (inboxAt H st π m₀ c t b K) k s) := by
  refine ⟨fun s' j => ?_, fun a j hj => ?_⟩
  · by_cases e : s' = s
    · subst e
      simp only [note, Function.update_self]
      cases hs : m.seen s' j with
      | some y => exact .inl rfl
      | none =>
        cases hg : (under (inboxAt H st π m₀ c t b K) k).1 s' j with
        | none => left; simp
        | some g =>
          obtain ⟨rfl, x, hx, rfl⟩ := under_inbox hg
          by_cases a : j ∈ active q m
          · exact .inr ⟨rfl, h, x, hx, by simp [a]⟩
          · left; simp [a]
    · left; simp only [note, Function.update_of_ne e]
  · simp only [note, mem_union, mem_filter] at hj
    exact hj.elim (a ·) fun d => hq ▸ d.1

theorem grows_late {q} (hq : active q m = activeOf st m₀) {k s} (h : Under H γ u s k) :
    Grows H π c m₀ γ b K u m (late q m (inboxAt H st π m₀ c t b K) k s) := by
  unfold late; split
  exacts [grows_note hq h, .refl]

/-- A late note changes the notes alone. -/
theorem late_eq (q) (m : Member F (types st)) (x k s) :
    late q m x k s = { m with seen := (late q m x k s).seen, twice := (late q m x k s).twice } := by
  unfold late; split <;> rfl

/-- The invariant after a round whose notes grow. -/
theorem Inv.grow (h : Inv H st γ π c m t) (hb : ∀ y ∈ b, y < 256)
    (g : Grows H π c m γ b (contexts H st γ π m c t b) n m n') (e1 : n.seen = n'.seen) (e2 : n.twice = n'.twice)
    (hj : m.joins.isSome → n.joins = m.joins)
    (k : Core H st γ c n (if n.last = some .reveal then t.posted else n.last)) :
    Inv H st γ π c n (trailTo H st γ π m c t b n) := by
  have eo : n.out = m.out := k.out.trans h.out.symm
  have ea := active_congr eo
  refine ⟨k, fun s j x hx => ?_, fun s j hx => ?_, by rw [e2, ea]; exact g.twice h.twice⟩
  · simp only [trailTo, Option.mem_def] at hx ⊢
    rw [ea, e1]
    cases hf : t.first s j with
    | some y =>
      rw [hf] at hx
      obtain rfl : y = x := Option.some.inj hx
      obtain ⟨a1, k', a2, a3, a4⟩ := h.first s j y hf
      refine ⟨a1, k', ?_, a3.more fun _ => List.mem_cons_of_mem _, a4.keep (k.batch.trans h.batch.symm) eo hj⟩
      rw [bodyOf_congr eo a4.noted, ← a2]
      exact (g.seen s j).elim id fun d => by rw [d.1] at a2; cases a2
    | none =>
      have a0 := h.unseen s j hf
      rw [hf, e1] at hx
      rcases g.seen s j with d | ⟨-, d2, y, d3, d4⟩
      · simp [d, a0] at hx
      · obtain rfl : y = x := by simpa [d4, d3] using hx
        obtain ⟨a1, a2⟩ := postOf_noted hb d3
        exact ⟨a1, _, by rw [bodyOf_congr eo d2.noted, d4], a2.more (by simp), d2⟩
  · simp only [trailTo] at hx
    cases hf : t.first s j with
    | some y => simp [hf] at hx
    | none =>
      rw [e1] at hx ⊢
      rcases g.seen s j with d | ⟨-, d2, y, d3, d4⟩
      · rw [d, h.unseen s j hf]
      · simp [hf, d4, d3] at hx

end Notes

/-! ## Steps -/

section Steps
open _root_.Seed.Phase hiding Tables
variable {p : Option Step} {m' : Member F (types st)} {y : Option (Post F (types st))}

/-- The step to m' leaves the notes and the joins, and keeps the invariant. -/
structure Moves (H : Calls) (γ : Ground) (c : session.Carry) (m : Member F (types st)) (p : Option Step)
    (m' : Member F (types st)) : Prop where
  core : Core H st γ c m' (if m'.last = some .reveal then p else m'.last)
  seen : m'.seen = m.seen
  twice : m'.twice = m.twice
  joins : m.joins.isSome → m'.joins = m.joins

theorem last_some {s} (h : m.last = some s) : last st m = number s := by rw [last, h]; rfl

theorem Moves.to {s} (hl : m'.last = some s) (hs : s ≠ .reveal) (k : Core H st γ c m' (some s)) (h1 : m'.seen = m.seen)
    (h2 : m'.twice = m.twice) (h3 : m.joins.isSome → m'.joins = m.joins) : Moves H γ c m p m' :=
  ⟨by rw [if_neg (by rw [hl]; simpa using hs), hl]; exact k, h1, h2, h3⟩

theorem Core.stay (h : Core H st γ c m p) : Moves H γ c m p m := by
  refine ⟨?_, rfl, rfl, fun _ => rfl⟩
  split
  · exact h
  · exact h.posted ‹_› ▸ h

theorem Core.void (h : Core H st γ c m p) (hn : last st m ≤ 22) : Moves H γ c m p { m with last := some .decide } := by
  have w := h.went
  rw [decide_eq_false (by omega)] at w
  exact .to rfl (by simp) ⟨h.batch, h.out, h.joins, fun _ => rfl, by simp [last, number], fun a => h.framed (.inr (.inr (by simpa using a))),
    w, by simp [last, number], by simp [last, number], fun a ha => ⟨(h.values a ha).1, by simp, by simp⟩, h.squares,
    by simp [last, number], h.held⟩ rfl rfl (fun _ => rfl)

theorem Core.squares' (h : Core H st γ c m p) (hn : last st m ≤ 22) (hv : m.values.isSome) (z) :
    Core H st γ c { m with squares := some z } p :=
  ⟨h.batch, h.out, h.joins, h.posted, h.early, h.framed, h.went, h.unvalued, h.valued,
    h.values, fun _ => hv, fun _ => rfl, h.held⟩

theorem Core.follow (h : Core H st γ c m p) (hn : last st m ≤ 22) {q e x} (hf : follow q e m x = some (m', y)) :
    Moves H γ c m p m' := by
  have w := h.went
  rw [decide_eq_false (by omega)] at w
  unfold _root_.Seed.Phase.follow at hf
  split at hf
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    exact ⟨(if_pos rfl).symm ▸ ⟨h.batch, h.out, h.joins, fun a => absurd rfl a, by simp [last, number], h.framed, w,
      by simp [last, number], by simp [last, number], h.values, h.squares, by simp [last, number], h.held⟩, rfl, rfl, fun _ => rfl⟩
  split at hf
  · rename_i a z ea ez
    have hv : m.values.isSome := by rw [ea]; rfl
    split at hf <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    · exact .to rfl (by simp) ⟨h.batch, h.out, h.joins, fun _ => rfl, by simp [last, number], fun _ => h.framed (.inr (.inr hv)),
        rfl, by simp [last, number], fun _ => hv, fun a ha => ⟨(h.values a ha).1, by simp, by simp⟩, fun _ => hv,
        fun _ => rfl, h.held⟩ rfl rfl (fun _ => rfl)
    · exact ⟨(h.squares' hn hv z).stay.core, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    exact h.stay

theorem joinsIn_some {m₀ : Member F (types st)} {b K k q j ek}
    (h : joinsIn q m (under (inboxAt H st π m₀ c t b K) k).1 j = some ek) :
    j ∈ active q m ∧ ek.length = 1568 ∧ H.S.kemValid ek := by
  unfold joinsIn at h
  split_ifs at h with a
  split at h
  · rename_i e' w hw
    obtain rfl := Option.some.inj h
    obtain ⟨-, x, -, e⟩ := under_inbox hw
    simp only [bodyOf] at e
    split_ifs at e with d <;> cases e
    exact ⟨a, d⟩
  · cases h

theorem joined_of {m₀ : Member F (types st)} {b K k q} (hq : active q m = activeOf st m)
    (h : ¬ ∃ j ∈ active q m, joinsIn q m (under (inboxAt H st π m₀ c t b K) k).1 j = none) :
    Joined H (activeOf st m) (joinsIn q m (under (inboxAt H st π m₀ c t b K) k).1) :=
  ⟨fun j => ⟨fun a => by
    obtain ⟨ek, e⟩ := Option.isSome_iff_exists.1 a; exact hq ▸ (joinsIn_some e).1, fun a => by
    by_contra d; exact h ⟨j, hq ▸ a, by simpa using d⟩⟩, fun j ek e => (joinsIn_some e).2⟩

theorem joinsIn_view (q) (m n : Member F (types st)) (x) :
    joinsIn q m (view q n x).1 = joinsIn q m (under x (context q n .join)).1 := rfl

theorem under_context (h : Core H st γ c m p) {s} (hl : m.last = some s) (hs : s.noted) {u} (k : Moves H γ c m p u) :
    Under H γ u s (context (planOf H st γ m) m s) := by
  have hp := h.posted (by rw [hl]; rintro ⟨⟩; cases hs)
  have n := last_some hl
  refine Under.keep (m := m) ?_ (k.core.batch.trans h.batch.symm) (k.core.out.trans h.out.symm) k.joins
  cases s <;> first | exact absurd hs (by decide) | skip
  exacts [rfl, ⟨h.framed (.inl (hp.trans hl)), rfl⟩, ⟨h.framed (.inr (.inl (hp.trans hl))), rfl⟩,
    ⟨h.framed (.inr (.inr (h.valued (.inl n)))), _, rfl⟩, ⟨h.framed (.inr (.inr (h.valued (.inr (.inl n))))), _, rfl⟩, rfl]

/-- The state that has noted the posts of the last step. -/
noncomputable abbrev noted (q : Plan F (types st)) (m : Member F (types st)) (x : Inbox F (types st)) (s : Step) :
    Member F (types st) := if s.noted then note q m x (context q m s) s else m

theorem Core.noted (h : Core H st γ c m p) (q x s) : Core H st γ c (noted q m x s) p := by
  unfold Proof.noted; split
  · exact ⟨h.batch, h.out, h.joins, h.posted, h.early, h.framed, h.went, h.unvalued, h.valued, h.values, h.squares,
      h.squared, h.held⟩
  · exact h

/-- The step after the notes. -/
noncomputable def stepOf (q : Plan F (types st)) (T : _root_.Seed.Phase.Tables F (types st)) (e : Env F (types st))
    (m : Member F (types st)) (x : Step → F → Option (Got F (types st))) (x' : Inbox F (types st)) (s : Step) :
    Out F (types st) :=
  if ¬ q.timely ∧ s.early ∧ Lacking q e m x s then follow q e m x else match s with
  | .join => deal q T e m x | .deal => state q T e m x | .state => spread q m x | .spread => gather q e m x
  | .gather => decide q e m x | .decide => follow q e m x | .reveal => blame q T m x'
  | .digits => spreadKeys q e m x | .spreadKeys => gatherKeys q e m x | .gatherKeys => «show» q m x
  | .show => none

theorem round_eq {s} (hl : m.last = some s) (q T e x) :
    _root_.Seed.Phase.round q T e m x = stepOf q T e (noted q m x s) (view q m x).1 x s := by
  unfold _root_.Seed.Phase.round; simp only [hl]; rfl

/-- Each step after the notes keeps the invariant. -/
theorem Core.step (h : Core H st γ c m p) {s} (hl : m.last = some s) (hr : s ≠ .reveal) {m₀ b K} (ho : m.out = m₀.out)
    (q : Plan F (types st)) (hq : q = planOf H st γ m₀) {x} (hx : x = (view q m₀ (inboxAt H st π m₀ c t b K)).1) {T e x'}
    (hf : stepOf q T e m x x' s = some (m', y)) : Moves H γ c m p m' := by
  have n := last_some hl
  have hp := (h.posted (by rw [hl]; simpa using hr)).trans hl
  have ha : ∀ u, active q u = activeOf st u := fun u => hq ▸ active_planOf ..
  have w := h.went
  unfold stepOf at hf
  split at hf
  · rename_i k
    exact h.follow (by cases s <;> simp_all [number, Step.early]) hf
  cases s <;> simp only [number] at n <;> rw [n] at w <;> dsimp only at hf
  · unfold deal at hf
    split_ifs at hf with a d <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    · exact h.void (by omega)
    · exact h.stay
    · have v := h.unvalued (by omega)
      refine .to rfl (by simp) ⟨h.batch, h.out, fun J hJ => ?_, fun _ => rfl, by simp [last, number], fun _ => rfl, w, fun _ => v,
        by simp [last, number], by simp [v], h.squares, by simp [last, number], h.held⟩ rfl rfl (fun a => ?_)
      · obtain rfl := Option.some.inj hJ
        subst hx
        exact joined_of (ha m) a
      · rw [h.early (by omega)] at a; cases a
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    have v := h.unvalued (by omega)
    refine .to rfl (by simp) ⟨h.batch, h.out, h.joins, fun _ => rfl, by simp [last, number], fun _ => h.framed (.inl hp), w, fun _ => v,
      by simp [last, number], by simp [v], h.squares, by simp [last, number], fun i => ⟨fun a => ?_, fun a => ?_⟩⟩ rfl rfl (fun _ => rfl)
    · by_contra k
      simp only [receive, Option.isSome_map] at a
      rw [if_pos (ha m ▸ k)] at a; cases a
    · dsimp only at a ⊢
      cases e : receive q T e m x i <;> simp_all
  · unfold spread at hf
    split at hf <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    · refine .to rfl (by simp) ⟨h.batch, h.out, h.joins, fun _ => rfl, by simp [last, number], fun _ => h.framed (.inr (.inl hp)), w,
        by simp [last, number], fun _ => rfl, fun a e => ⟨?_, by simp, by simp⟩, fun _ => rfl, by simp [last, number], h.held⟩ rfl rfl (fun _ => rfl)
      obtain rfl := Option.some.inj e
      rw [ha, hq]; rfl
    · exact h.void (by omega)
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    have v := h.valued (.inl n)
    exact .to rfl (by simp) ⟨h.batch, h.out, h.joins, fun _ => rfl, by simp [last, number], fun _ => h.framed (.inr (.inr v)), w,
      by simp [last, number], fun _ => v, fun a e => ⟨(h.values a e).1, by simp, by simp⟩, h.squares, by simp [last, number],
      h.held⟩ rfl rfl (fun _ => rfl)
  · simp only [_root_.Seed.Phase.decide] at hf
    split at hf
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
      exact ⟨((h.squares' (by omega) (h.valued (.inr (.inl n))) _).void (by exact n.le.trans (by omega))).core, rfl, rfl, fun _ => rfl⟩
    · split at hf
      · exact h.follow (by omega) hf
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
        exact h.void (by omega)
  · exact h.follow (by omega) hf
  · exact absurd rfl hr
  · simp only [spreadKeys, Option.bind_eq_some_iff] at hf
    obtain ⟨W, -, a, ea, z, ez, hf⟩ := hf
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    have v := h.valued (.inr (.inr n.ge))
    exact .to rfl (by simp) ⟨h.batch, h.out, h.joins, fun _ => rfl, by simp [last, number], fun _ => h.framed (.inr (.inr v)), w,
      by simp [last, number], fun _ => v, fun a e => ⟨(h.values a e).1, by simp, by simp⟩, h.squares, fun _ => h.squared n.ge,
      h.held⟩ rfl rfl (fun _ => rfl)
  · simp only [gatherKeys] at hf
    split at hf
    · cases hf
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    have v := h.valued (by omega)
    exact .to rfl (by simp) ⟨h.batch, h.out, h.joins, fun _ => rfl, by simp [last, number], fun _ => h.framed (.inr (.inr v)), w,
      by simp [last, number], fun _ => v, fun a e => ⟨(h.values a e).1, by simp, by simp⟩, h.squares,
      fun _ => h.squared (by omega), h.held⟩ rfl rfl (fun _ => rfl)
  · simp only [«show», Option.bind_eq_some_iff] at hf
    obtain ⟨W, -, a, ea, z, ez, hf⟩ := hf
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
    have v := h.valued (by omega)
    exact .to rfl (by simp) ⟨h.batch, h.out, h.joins, fun _ => rfl, by simp [last, number], fun _ => h.framed (.inr (.inr v)), w,
      by simp [last, number], fun _ => v, fun a e => ⟨(h.values a e).1, by simp, by simp⟩, h.squares,
      fun _ => h.squared (by omega), h.held⟩ rfl rfl (fun _ => rfl)
  · cases hf

/-- Late notes change the notes, and the joins if there were none. -/
theorem catchUp_grows (h : Core H st γ c m p) (hl : m.last = some .reveal) {b K} :
    let n := catchUp (planOf H st γ m) m (inboxAt H st π m c t b K)
    Grows H π c m γ b K n m n ∧ n = { m with joins := n.joins, seen := n.seen, twice := n.twice } ∧
      (m.joins.isSome → n.joins = m.joins) ∧ ∀ J ∈ n.joins, Joined H (activeOf st m) J := by
  have sh : ∀ (u : Member F (types st)) k s, ∃ a d, late (planOf H st γ m) u (inboxAt H st π m c t b K) k s =
      { u with seen := a, twice := d } := fun u k s => ⟨_, _, late_eq ..⟩
  have gl : ∀ (u v : Member F (types st)) k s, v.out = m.out → Under H γ u s k →
      Grows H π c m γ b K u v (late (planOf H st γ m) v (inboxAt H st π m c t b K) k s) := fun u v k s e =>
    grows_late ((active_planOf ..).trans (active_congr e))
  have sn : ∀ (u : Member F (types st)) k s, ∃ a d, note (planOf H st γ m) u (inboxAt H st π m c t b K) k s =
      { u with seen := a, twice := d } := fun u k s => ⟨_, _, rfl⟩
  have gn : ∀ (u v : Member F (types st)) k s, v.out = m.out → Under H γ u s k →
      Grows H π c m γ b K u v (note (planOf H st γ m) v (inboxAt H st π m c t b K) k s) := fun u v k s e =>
    grows_note ((active_planOf ..).trans (active_congr e))
  unfold catchUp
  dsimp only
  have g1 := fun u => gl u m (.name (nameOf (planOf H st γ m) m)) .join rfl
  obtain ⟨a1, d1, e1⟩ := sh m (.name (nameOf (planOf H st γ m) m)) .join
  rw [e1] at g1 ⊢
  have g2 := fun u => gn u { m with seen := a1, twice := d1 } (.name (nameOf (planOf H st γ m) m)) .decide rfl
  obtain ⟨a2, d2, e2⟩ := sn { m with seen := a1, twice := d1 } (.name (nameOf (planOf H st γ m) m)) .decide
  rw [e2] at g2 ⊢
  split
  · exact ⟨(g1 { m with seen := a2, twice := d2 } rfl).trans (g2 _ rfl), rfl, fun _ => rfl, h.joins⟩
  rename_i k
  dsimp only at k ⊢
  generalize hJ : (m.joins <|> some (joinsIn (planOf H st γ m) _ _)) = J
  have j1 : J.isSome := by rw [← hJ]; cases m.joins <;> rfl
  have j2 : m.joins.isSome → J = m.joins := fun a => by rw [← hJ]; revert a; cases m.joins <;> simp
  have j3 : ∀ y ∈ J, Joined H (activeOf st m) y := fun y hy => by
    cases e : m.joins with
    | some z => exact h.joins y (j2 (by rw [e]; rfl) ▸ hy)
    | none =>
      rw [← hJ, e] at hy
      obtain rfl := Option.some.inj hy
      exact joined_of (m := { m with seen := a2, twice := d2 }) (active_planOf ..) fun a => k ⟨e, .inr a⟩
  generalize hv : ({ m with joins := J, seen := a2, twice := d2 } : Member F (types st)) = v
  have g3 := fun u => gl u v (.run (runOf (planOf H st γ m) v)) .deal (by rw [← hv])
  obtain ⟨a3, d3, e3⟩ := sh v (.run (runOf (planOf H st γ m) v)) .deal
  rw [e3] at g3 ⊢
  have g4 := fun u => gl u { v with seen := a3, twice := d3 } (.run (runOf (planOf H st γ m) v)) .state (by rw [← hv])
  obtain ⟨a4, d4, e4⟩ := sh { v with seen := a3, twice := d3 } (.run (runOf (planOf H st γ m) v)) .state
  rw [e4] at g4 ⊢
  generalize recorded (planOf H st γ m) _ = R
  have g5 := fun u => gl u { v with seen := a4, twice := d4 } (.counted R) .spread (by rw [← hv])
  obtain ⟨a5, d5, e5⟩ := sh { v with seen := a4, twice := d4 } (.counted R) .spread
  rw [e5] at g5 ⊢
  have g6 := fun u => gn u { v with seen := a5, twice := d5 } (.counted R) .gather (by rw [← hv])
  obtain ⟨a6, d6, e6⟩ := sn { v with seen := a5, twice := d5 } (.counted R) .gather
  rw [e6] at g6 ⊢
  subst hv
  have g := (g1 { m with joins := J, seen := a6, twice := d6 } rfl).trans (g2 _ rfl)
  have g' : Grows H π c m γ b K { m with joins := J, seen := a6, twice := d6 } m { m with joins := J, seen := a2, twice := d2 } :=
    ⟨g.seen, g.twice⟩
  exact ⟨(((g'.trans (g3 _ ⟨j1, rfl⟩)).trans (g4 _ ⟨j1, rfl⟩)).trans (g5 _ ⟨j1, _, rfl⟩)).trans
    (g6 _ ⟨j1, _, rfl⟩), rfl, j2, j3⟩

end Steps

/-- The state that has noted the late posts. -/
theorem Inv.catchUp (h : Inv H st γ π c m t) (hl : m.last = some .reveal) {b : List ℕ} (hb : ∀ y ∈ b, y < 256) :
    let n := _root_.Seed.Phase.catchUp (planOf H st γ m) m (inboxOf H st γ π m c t b)
    Inv H st γ π c n (trailTo H st γ π m c t b n) := by
  intro n
  obtain ⟨a1, a2, a3, a4⟩ := catchUp_grows (t := t) (π := π) h.toCore hl (b := b) (K := contexts H st γ π m c t b)
  refine h.grow hb a1 rfl rfl a3 ?_
  have l : n.last = some .reveal := by rw [show n = _ from a2]; exact hl
  rw [if_pos l, show n = _ from a2]
  exact ⟨h.batch, h.out, a4, h.posted, fun a => absurd ((last_some hl).symm.trans_le a) (by decide),
    fun a => by have := h.framed a; exact a3 this ▸ this, h.went, h.unvalued, h.valued, h.values, h.squares, h.squared, h.held⟩

theorem inv_start : Inv H st γ π c (start st c) {} := by
  exact ⟨⟨rfl, rfl, by simp [start], fun _ => rfl, fun _ => rfl, by simp [start], rfl, fun _ => rfl,
      by simp [start, last], by simp [start], by simp [start], by simp [start, last], by simp [start]⟩,
      fun _ _ _ h => (by cases h), fun _ _ _ => rfl, empty_subset _⟩

/-- One step of the machine keeps the invariant. -/
theorem Inv.step (h : Inv H st γ π c m t) {m' y} (b : Slice U8) (e : next H st γ π m c t (Rust.nats b.val) = some (m', y))
    (hn : m'.last ≠ none) : Inv H st γ π c m' (trailTo H st γ π m c t (Rust.nats b.val) m') := by
  have hb := nats_lt b.val
  unfold next at e
  rcases hl : m.last with _ | s
  · simp only [_root_.Seed.Phase.round, hl, _root_.Seed.Phase.join] at e
    split at e
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
      have n : last st m = 0 := by rw [last, hl]; rfl
      have w := h.went
      have v := h.unvalued (by omega)
      rw [n] at w
      exact h.grow hb .refl rfl rfl (fun _ => rfl) (Moves.to (m := m) (m' := { m with last := some .join }) (s := .join) rfl (by simp) ⟨h.batch, h.out, h.joins,
        fun _ => rfl, fun _ => h.early (by omega), by simp [v], w, fun _ => v, by simp [last, number], by simp [v], h.squares,
        by simp [last, number], h.held⟩ rfl rfl fun _ => rfl).core
    · cases e
  rw [round_eq hl] at e
  by_cases r : s = .reveal
  · subst r
    rw [stepOf, if_neg (by simp [Step.early])] at e
    simp only [noted, Step.noted, Bool.false_eq_true, if_false, _root_.Seed.Phase.blame] at e
    split at e <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    · exact h.catchUp hl hb
    · exact absurd rfl hn
  have k := (h.toCore.noted (planOf H st γ m) (inboxOf H st γ π m c t (nats b.val)) s).step (π := π) (t := t) (m₀ := m)
    (by unfold noted; split <;> exact hl) r (by unfold noted; split <;> rfl) _ rfl rfl e
  have k' : Moves H γ c m t.posted { m' with seen := m.seen, twice := m.twice } :=
    ⟨⟨k.core.batch, k.core.out, k.core.joins, k.core.posted, k.core.early, k.core.framed, k.core.went,
      k.core.unvalued, k.core.valued, k.core.values, k.core.squares, k.core.squared, k.core.held⟩, rfl, rfl,
      fun a => by have := k.joins; revert this; unfold noted; split <;> exact fun g => g a⟩
  refine h.grow hb ?_ k.seen k.twice k'.joins k.core
  unfold noted; split
  · exact grows_note (active_planOf ..) ((under_context h.toCore hl ‹_› k').keep rfl rfl fun _ => rfl)
  · exact .refl

theorem Reached.inv (h : Reached H st γ π c m t) : Inv H st γ π c m t := by
  induction h with
  | start => exact inv_start
  | step b _ _ e hn h => exact h.step b e hn

end Refine.Seed.Batch.Proof
