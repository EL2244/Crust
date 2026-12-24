import MoulinCores.Proof.Engine.Relation

/-! # A signer takes a pass: its memory -/
noncomputable section
namespace MoulinCores.Run.Over.Collect
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}
variable {s : F.Home C C'} {f : (F.setting C C').Func} {name : ℕ → Option F.Dg} {T : Tab (ZV F C C')} {s₁ : Vec 5 ℤ}
variable {j : p.Party} {m n : ℕ} {o : F.Order} {rid : F.Dg} {B : (F.setting C C').Record} {r : MoulinCores.Request p}
variable {out : (F.setting C C').Result} {y : (F.setting C C').Outs}

theorem at_unique {n o o' rid rid' B B'} (a : At s f name n o rid B) (b : At s f name n o' rid' B') : o = o' ∧ rid = rid' ∧ B = B' := by
  obtain rfl : o = o' := Option.some.inj (a.1.symm.trans b.1)
  obtain rfl : rid = rid' := Option.some.inj (a.2.1.symm.trans b.2.1)
  exact ⟨rfl, rfl, Option.some.inj (a.2.2.1.symm.trans b.2.2.1)⟩
theorem at_number (h : s.orders.Nodup) {n n' o o' rid B B'} (a : At s f name n o rid B) (b : At s f name n' o' rid B') : n = n' := by
  obtain rfl : B = B' := Option.some.inj (a.2.2.1.symm.trans b.2.2.1)
  obtain rfl : o = o' := Sum.inl.inj (a.2.2.2.symm.trans b.2.2.2)
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 a.1
  obtain ⟨l', e'⟩ := List.getElem?_eq_some_iff.1 b.1
  exact (List.Nodup.getElem_inj_iff h).1 (e.trans e'.symm)
/-- One last digest names one batch. -/
theorem at_digest (hs : Sound X s₁ f T) (h : s.orders.Nodup) {n n' o o' rid rid' B B' g y y'} (a : At s f name n o rid B)
    (b : At s f name n' o' rid' B') (e : B.first = some (g, y)) (e' : B'.first = some (g, y')) : n = n' := by
  obtain rfl := (hs.first rid B o g y a.2.2.1 a.2.2.2 e).2.2 rid' B' y' b.2.2.1 e'
  exact at_number h a b
theorem new_batch {r : MoulinCores.Request p} {n y} (h : r.New n y) : y.batch = n := by
  obtain ⟨i, -, h⟩ := h
  split at h
  · obtain ⟨b, -, rfl⟩ := h; rfl
  · subst h; rfl
  · subst h; rfl

/-- The facts on the run whose result is taken. -/
structure Takes (s : F.Home C C') (f : (F.setting C C').Func) (name : ℕ → Option F.Dg) (j : p.Party) (m n : ℕ) (o : F.Order) (rid : F.Dg)
    (B : (F.setting C C').Record) (r : MoulinCores.Request p) (out : (F.setting C C').Result) (y : (F.setting C C').Outs) : Prop where
  at' : At s f name n o rid B
  request : s.desk.book.requests[n]? = some r
  joined : s.desk.book.status j n = .joined
  runs : s.runs j m = some n
  stand : f.stand j m = .passed out
  first : B.first = some (out.digest, y)
theorem takes (h : Names N s f name) (e : s.runs j m = some n) (q : s.desk.book.requests[n]? = some r)
    (z : s.desk.book.status j n = .joined) (st : f.stand j m = .passed out) : ∃ o rid B y, Takes s f name j m n o rid B r out y := by
  obtain ⟨-, -, o, rid, B, a, -, u⟩ := h.runs.1 j m n e
  rcases u with u | u | ⟨_, u⟩ | ⟨out', B', y, u, v, w⟩
  iterate 3 (rw [st] at u; cases u)
  obtain rfl : out = out' := by rw [st] at u; cases u; rfl
  obtain rfl : B = B' := Option.some.inj (a.2.2.1.symm.trans v)
  exact ⟨o, rid, B, y, a, q, z, e, st, w⟩

variable (s j n r out) in
/-- The memory after the pass. -/
abbrev home : F.Home C C' := { s with toFront := s.pass j n r out.digest, results := update s.results j (update (s.results j) n (some out)) }
theorem status_home (l k) : (home s j n r out).desk.book.status l k = if l = j ∧ k = n then .passed else s.desk.book.status l k := by
  show (s.desk.book.setStatus j n .passed).status l k = _
  by_cases e : l = j <;> simp [Book.setStatus, e, update_apply]
theorem passed_home {l k} (e : s.desk.book.status l k = .passed) : (home s j n r out).desk.book.status l k = .passed := by
  rw [status_home]; split_ifs <;> simp [e]
theorem batch_home {g k} (e : s.batch g = some k) : (home s j n r out).batch g = some k := by
  show update s.batch out.digest _ g = _
  rw [update_apply]; split_ifs with z
  · rw [← z, e]; rfl
  · exact e
theorem rounded_home (a) : a ∈ (home s j n r out).desk.book.rounded ↔
    a ∈ s.desk.book.rounded ∨ a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size := Iff.rfl

theorem names (hs : Sound X s₁ f T) (h : Names N s f name) (t : Takes s f name j m n o rid B r out y) : Names N (home s j n r out) f name := by
  have busy (l k) : (home s j n r out).desk.book.status l k ≠ .idle ↔ s.desk.book.status l k ≠ .idle := by
    rw [status_home]; split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; simp [t.joined]
    · rfl
  have here : (home s j n r out).desk.book.status j n = .passed := by rw [status_home, if_pos ⟨rfl, rfl⟩]
  have dig : (home s j n r out).batch out.digest = some n := by
    show update s.batch out.digest _ out.digest = _
    rw [update_self]
    rcases e : s.batch out.digest with _ | k
    · rfl
    · obtain ⟨o', rid', B', y', a, b, -⟩ := h.batch _ _ e
      rw [at_digest hs h.orders.1 t.at' a t.first b]; rfl
  have shape := h.request n o r t.at'.1 t.request
  refine { h with
    request := fun k o' r' a b => ?_, status := ⟨fun k o' rid' B' a l => (busy l k).trans (h.status.1 k o' rid' B' a l), fun l k e => ?_⟩
    batch := fun g k e => ?_, results := fun l k => ?_, held := fun l z e => ?_, carried := fun l k r' z a b c => ?_
    phase := fun l a s' v e => ?_, rounded := fun a => ?_ }
  · obtain ⟨u₁, u₂, u₃, u⟩ := h.request k o' r' a b
    refine ⟨u₁, u₂, u₃, fun i hi => ?_⟩
    obtain ⟨⟨n', v, w⟩, u'⟩ := u i hi
    refine ⟨⟨n', batch_home v, w⟩, fun b => ⟨(u' b).1, fun z hz => ?_⟩⟩
    obtain ⟨n', v, w⟩ := (u' b).2 z hz
    exact ⟨n', batch_home v, w⟩
  · by_contra z
    exact (busy l k).1 z (h.status.2 l k e)
  · by_cases z : g = out.digest
    · subst z
      obtain rfl : n = k := Option.some.inj (dig.symm.trans e)
      exact ⟨o, rid, B, y, t.at', t.first, j, here⟩
    · obtain ⟨o', rid', B', y', a, b, l, c⟩ := h.batch g k ((update_of_ne z _ _).symm.trans e)
      exact ⟨o', rid', B', y', a, b, l, passed_home c⟩
  · have res : (home s j n r out).results l k = if l = j ∧ k = n then some out else s.results l k := by
      show update s.results j _ l k = _
      by_cases e : l = j <;> simp [e, update_apply]
    rw [res, status_home]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      refine ⟨by simp, fun out' z => ?_⟩
      obtain rfl := Option.some.inj z
      exact ⟨dig, m, t.runs, t.stand⟩
    · exact ⟨(h.results l k).1, fun out' z => ⟨batch_home ((h.results l k).2 out' z).1, ((h.results l k).2 out' z).2⟩⟩
  · have old (e : s.desk.book.held l z ≠ none) := (h.held l z e).imp_left (passed_home (j := j) (n := n) (r := r) (out := out))
    by_cases e' : l = j
    · subst e'
      by_cases w : r.New n z
      · rw [new_batch w]; exact ⟨here, r, t.request, w⟩
      · refine old fun u => e ?_
        show update s.desk.book.held l _ l z = none
        rw [update_self, dif_neg, if_neg, u]
        · rw [u]; simp [w]
        · rintro ⟨i, ⟨-, -, a⟩, b⟩
          rcases a z b with c | c
          · exact w c
          · rw [u] at c; cases c
    · exact old fun u => e ((congrFun (update_of_ne e' _ _) z).trans u)
  · exact (h.carried l k r' z a ((busy l k).1 b) c).imp_left passed_home
  · have old (e : s.desk.book.phase l a = some (s', v)) := h.phase l a s' v e
    have : s.desk.book.phase l a = some (s', v) ∨ l = j ∧ a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size ∧ s' = .ready := by
      by_cases e' : l = j
      · subst e'
        have e : update s.desk.book.phase l _ l a = some (s', v) := e
        rw [update_self] at e
        split_ifs at e with w
        · exact .inr ⟨rfl, w.1, w.2.1, w.2.2.1, by cases e; rfl⟩
        · exact .inl e
      · exact .inl ((congrFun (update_of_ne e' _ _) a).symm.trans e)
    rcases this with e | ⟨rfl, rfl, u, w, rfl⟩
    · obtain ⟨a₁, a₂, a₃⟩ := old e
      exact ⟨passed_home a₁, .inl a₂, fun z => (a₃ z).imp_left passed_home⟩
    · exact ⟨here, .inr ⟨rfl, u, w⟩, by simp⟩
  · rw [rounded_home, h.rounded]
    constructor
    · rintro (⟨a₁, l, a₂⟩ | ⟨rfl, u, w⟩)
      · exact ⟨a₁, l, passed_home a₂⟩
      · exact ⟨⟨o, t.at'.1, shape.1 ▸ u, shape.2.2.1 ▸ w⟩, j, here⟩
    · rintro ⟨a₁, l, a₂⟩
      rw [status_home] at a₂
      split_ifs at a₂ with e
      · obtain ⟨o', b₁, b₂, b₃⟩ := a₁
        obtain rfl : o = o' := Option.some.inj (t.at'.1.symm.trans (e.2 ▸ b₁))
        exact .inr ⟨e.2, shape.1.trans b₂, shape.2.2.1 ▸ b₃⟩
      · exact .inl ⟨a₁, l, a₂⟩

end MoulinCores.Run.Over.Collect
