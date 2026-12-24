import Sylvanite.Proof.Math.Uc.QIdealDefs
/-! The invariant of the wrapper in the ideal world, and how each call changes it. -/
namespace Sylvanite.Final.Uc.Wrap
variable {Q Leak : Type} {R : Q → Type} {S : Scheme Q R Leak}

abbrev Sess (S : Scheme Q R Leak) := List (ℕ × Own S.St)

def keyOf (e : ℕ × Own S.St) : Triple := (e.2.i, e.2.tag, S.reqId e.2.req)
def pts (e : ℕ × Own S.St) : List Triple := e.2.xs.map fun x => (e.2.i, e.2.tag, x)
def Srvd (S : Scheme Q R Leak) (fa : List (Triple × Bytes)) (p : Triple) : Prop :=
  ∃ a ∈ fa, (a.1.1, a.1.2.1, S.reqId a.1.2.2) = p
def putS (cs : Sess S) (j : ℕ) (w : Own S.St) : Sess S := (j, w) :: cs.filter (·.1 ≠ j)

structure Fits (fk : List (Option Bytes)) (e : Session) (w : Own S.St) : Prop where
  own : fk.idxOf? (some e.ref) = some w.i
  tag : w.tag = e.tag
  req : w.req = e.req
  lens : w.lens = e.inputs.map List.length
  len : e.inputs.length = S.nOut

structure J (fk : List (Option Bytes)) (fc : List ℕ) (fs : List (Option Session))
    (fa : List (Triple × Bytes)) (cs : Sess S) (hid : List Triple) (b : Book) (fn : Final.Fn) : Prop where
  nkeys : b.keys = fk.length
  corrupt : ∀ i, i ∈ b.corrupt ↔ i ∈ fc
  own : ∀ i r, fk[i]?.join = some r → fk.idxOf? (some r) = some i
  nodup : (cs.map Prod.fst).Nodup
  sess : ∀ j e, fs[j]?.join = some e → ∃ w, (j, w) ∈ cs ∧ Fits fk e w ∧
    (e.isOpen → w.reply.isSome → Srvd S fa (keyOf (j, w)))
  back : ∀ e ∈ cs, ∃ e', fs[e.1]?.join = some e'
  uniq : ∀ e ∈ cs, ∀ e' ∈ cs, keyOf e = keyOf e' → e.1 = e'.1
  seen : ∀ p, (∀ e ∈ cs, keyOf e ≠ p) → (Srvd S fa p ↔ p ∈ b.seen)
  unseen : ∀ e ∈ cs, e.2.reply = none → keyOf e ∉ b.seen ∧ ¬ Srvd S fa (keyOf e)
  paid : S.Paid b fn
  xs : ∀ e ∈ cs, e.2.xs.Nodup ∧ e.2.xs.length = S.nOut ∧ pts e ⊆ hid
  disj : ∀ e ∈ cs, ∀ e' ∈ cs, e.1 ≠ e'.1 → ∀ p ∈ pts e, p ∉ pts e'
  used : ∀ e ∈ cs, e.2.reply.isSome → e.2.i ∉ b.corrupt → pts e ⊆ fn.used
  fresh : ∀ e ∈ cs, e.2.reply = none → e.2.i ∉ b.corrupt → ∀ p ∈ pts e, p ∉ b.given ∧ p ∉ b.tested

theorem mem_putS {cs : Sess S} {j w e} : e ∈ putS cs j w ↔ e = (j, w) ∨ (e ∈ cs ∧ e.1 ≠ j) := by
  simp [putS]

theorem nodup_putS {cs : Sess S} (h : (cs.map Prod.fst).Nodup) (j w) :
    ((putS cs j w).map Prod.fst).Nodup := by
  simp only [putS, List.map_cons, List.nodup_cons]
  exact ⟨by simp, h.sublist (List.filter_sublist.map _)⟩

theorem same_of_nodup {cs : Sess S} (h : (cs.map Prod.fst).Nodup) {e e'} (he : e ∈ cs) (he' : e' ∈ cs)
    (hh : e.1 = e'.1) : e = e' := List.inj_on_of_nodup_map h he he' hh

theorem lookup_of_mem {cs : Sess S} (h : (cs.map Prod.fst).Nodup) {j w} (he : (j, w) ∈ cs) :
    cs.lookup j = some w := by
  induction cs with
  | nil => cases he
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨k, u⟩ := a
    rcases List.mem_cons.1 he with e | e
    · cases e; simp
    · have : j ≠ k := fun c => h.1 (List.mem_map.2 ⟨_, e, c⟩)
      rw [List.lookup_cons, show (j == k) = false by simpa using this]; exact ih h.2 e

theorem join_append {α} {l : List (Option α)} {x : Option α} {j e} (h : (l ++ [x])[j]?.join = some e) :
    l[j]?.join = some e ∨ (j = l.length ∧ x = some e) := by
  rcases lt_trichotomy j l.length with c | c | c
  · rw [List.getElem?_append_left c] at h; exact .inl h
  · subst c; simp at h; exact .inr ⟨rfl, h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem join_lt {α} {l : List (Option α)} {j e} (h : l[j]?.join = some e) : j < l.length := by
  by_contra c; rw [List.getElem?_eq_none (by omega)] at h; cases h

theorem join_left {α} {l l' : List (Option α)} {j : ℕ} {e} (h : l[j]?.join = some e) :
    (l ++ l')[j]?.join = some e := by rwa [List.getElem?_append_left (join_lt h)]

theorem idx_left {l l' : List (Option Bytes)} {a i} (h : l.idxOf? a = some i) :
    (l ++ l').idxOf? a = some i := by
  simp only [List.idxOf?] at h ⊢; rw [List.findIdx?_append, h]; rfl

theorem idx_get {l : List (Option Bytes)} {r i} (h : l.idxOf? (some r) = some i) :
    l[i]?.join = some r := by
  obtain ⟨c, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  rw [List.getElem?_eq_getElem c]; simpa using e

namespace J
variable {fk fc fs fa} {cs : Sess S} {hid b fn} (h : J fk fc fs fa cs hid b fn)
include h

theorem book {b' fn'} (hk : b'.keys = b.keys) (hc : b'.corrupt = b.corrupt) (hs : b'.seen = b.seen)
    (hu : fn.used ⊆ fn'.used) (hp : S.Paid b' fn')
    (hg : ∀ p ∈ hid, (p ∈ b'.given → p ∈ b.given) ∧ (p ∈ b'.tested → p ∈ b.tested)) :
    J fk fc fs fa cs hid b' fn' :=
  { h with
    nkeys := hk ▸ h.nkeys, corrupt := hc ▸ h.corrupt, seen := hs ▸ h.seen, unseen := hs ▸ h.unseen
    paid := hp, used := fun e he a c => List.Subset.trans (h.used e he a (hc ▸ c)) hu
    fresh := fun e he a c p m =>
      have := h.fresh e he a (hc ▸ c) p m
      have g := hg p ((h.xs e he).2.2 m)
      ⟨this.1 ∘ g.1, this.2 ∘ g.2⟩ }

theorem key {r : Option Bytes} (hr : ∀ k, r = some k → some k ∉ fk) :
    J (fk ++ [r]) fc fs fa cs hid { b with keys := b.keys + 1 } fn :=
  { h with
    nkeys := by simp [h.nkeys]
    own := fun i k e => by
      rcases join_append e with e | ⟨c, e⟩
      · exact idx_left (h.own i k e)
      · have := hr k e
        subst e c
        simp only [List.idxOf?]
        rw [List.findIdx?_append, List.findIdx?_eq_none_iff.2 fun x hx => by
          simpa using fun c : x = some k => this (c ▸ hx)]
        simp [List.findIdx?_cons]
    sess := fun j e he => by
      obtain ⟨w, a, c, d⟩ := h.sess j e he
      exact ⟨w, a, { c with own := idx_left c.own }, d⟩ }

theorem corrupt' (i : ℕ) : J fk (i :: fc) fs fa cs hid { b with corrupt := i :: b.corrupt } fn :=
  { h with
    corrupt := fun k => by simp [h.corrupt]
    used := fun e he a c => h.used e he a fun m => c (.tail _ m)
    fresh := fun e he a c => h.fresh e he a fun m => c (.tail _ m) }

theorem skip : J fk fc (fs ++ [none]) fa cs hid b fn :=
  { h with
    sess := fun j e he => (join_append he).elim (h.sess j e) fun c => nomatch c.2
    back := fun e he => (h.back e he).imp fun _ => join_left }

theorem hide {hid'} (hh : hid ⊆ hid') : J fk fc fs fa cs hid' b fn :=
  { h with xs := fun e he => ⟨(h.xs e he).1, (h.xs e he).2.1, List.Subset.trans (h.xs e he).2.2 hh⟩ }

theorem fits {e : ℕ × Own S.St} (he : e ∈ cs) : ∃ e', fs[e.1]?.join = some e' ∧ Fits fk e' e.2 := by
  obtain ⟨e', c⟩ := h.back e he
  obtain ⟨w, a, d, -⟩ := h.sess _ _ c
  obtain ⟨j, u⟩ := e
  cases same_of_nodup h.nodup he a rfl
  exact ⟨e', c, d⟩

/-- A new session. -/
theorem start {e : Session} {w : Own S.St} (hf : Fits fk e w) (hr : w.reply = none)
    (hs : ∀ e', some e' ∈ fs → (e'.ref, e'.tag, S.reqId e'.req) ≠ (e.ref, e.tag, S.reqId e.req))
    (hn : ¬ Srvd S fa (keyOf (fs.length, w))) (hx : w.xs.Nodup ∧ w.xs.length = S.nOut)
    {hid'} (hh : hid ⊆ hid') (hp : ∀ p ∈ pts (fs.length, w), p ∈ hid' ∧ p ∉ hid ∧
      (w.i ∉ b.corrupt → p ∉ b.given ∧ p ∉ b.tested)) :
    J fk fc (fs ++ [some e]) fa (putS cs fs.length w) hid' b fn := by
  have lt : ∀ x ∈ cs, x.1 ≠ fs.length := fun x hx => by
    obtain ⟨_, c⟩ := h.back x hx; exact (join_lt c).ne
  have mem : ∀ x, x ∈ putS cs fs.length w ↔ x = (fs.length, w) ∨ x ∈ cs := fun x => by
    rw [mem_putS]; exact or_congr_right ⟨And.left, fun c => ⟨c, lt x c⟩⟩
  have ne : ∀ x ∈ cs, keyOf x ≠ keyOf (fs.length, w) := fun x hx c => by
    obtain ⟨e', a, d⟩ := h.fits hx
    simp only [keyOf, Prod.mk.injEq] at c
    have r1 := idx_get d.own
    have r2 := idx_get hf.own
    rw [c.1, r2] at r1
    refine hs e' (List.mem_of_getElem? (i := x.1) (Option.join_eq_some_iff.1 a)) ?_
    rw [← d.tag, ← d.req, ← hf.tag, ← hf.req, c.2.1, c.2.2, Option.some.inj r1]
  have old : ∀ x ∈ cs, ∀ p ∈ pts x, p ∉ pts (fs.length, w) := fun x hx p m m' =>
    (hp p m').2.1 ((h.xs x hx).2.2 m)
  refine { h with
    nodup := nodup_putS h.nodup .., sess := ?_, back := ?_, uniq := ?_, seen := ?_, unseen := ?_
    xs := ?_, disj := ?_, used := ?_, fresh := ?_ }
  · intro j x hx
    rcases join_append hx with c | ⟨rfl, c⟩
    · obtain ⟨u, a, d⟩ := h.sess j x c
      exact ⟨u, (mem _).2 (.inr a), d⟩
    · cases c; exact ⟨w, (mem _).2 (.inl rfl), hf, by simp [hr]⟩
  · intro x hx
    rcases (mem x).1 hx with rfl | c
    · exact ⟨e, by simp⟩
    · exact (h.back x c).imp fun _ => join_left
  · intro x hx y hy c
    rcases (mem x).1 hx with rfl | hx <;> rcases (mem y).1 hy with rfl | hy
    exacts [rfl, (ne y hy c.symm).elim, (ne x hx c).elim, h.uniq x hx y hy c]
  · exact fun p c => h.seen p fun x hx => c x ((mem x).2 (.inr hx))
  · intro x hx c
    rcases (mem x).1 hx with rfl | hx
    · exact ⟨fun m => hn ((h.seen _ ne).2 m), hn⟩
    · exact h.unseen x hx c
  · intro x hx'
    rcases (mem x).1 hx' with rfl | c
    · exact ⟨hx.1, hx.2, fun p m => (hp p m).1⟩
    · exact (h.hide hh).xs x c
  · intro x hx y hy c p m m'
    rcases (mem x).1 hx with rfl | hx <;> rcases (mem y).1 hy with rfl | hy
    exacts [c rfl, old y hy p m' m, old x hx p m m', h.disj x hx y hy c p m m']
  · intro x hx c
    rcases (mem x).1 hx with rfl | hx
    · simp [hr] at c
    · exact h.used x hx c
  · intro x hx c d
    rcases (mem x).1 hx with rfl | hx
    · exact fun p m => (hp p m).2.2 d
    · exact h.fresh x hx c d

/-- An answer to a request with the prefix of no session, or of one whose response is known. -/
theorem answer {i t req a b'} (hb : b' = b.answer (i, t, S.reqId req) ∨
      (b' = b ∧ ∃ e ∈ cs, keyOf e = (i, t, S.reqId req)))
    (hn : ∀ e ∈ cs, keyOf e = (i, t, S.reqId req) → e.2.reply.isSome) {fn'} (hu : fn.used ⊆ fn'.used)
    (hp : S.Paid b' fn') : J fk fc fs (((i, t, req), a) :: fa) cs hid b' fn' := by
  have sv : ∀ p, Srvd S (((i, t, req), a) :: fa) p ↔ (i, t, S.reqId req) = p ∨ Srvd S fa p := by
    simp [Srvd]
  have sn : ∀ p, p ∈ (b.answer (i, t, S.reqId req)).seen ↔ (i, t, S.reqId req) = p ∨ p ∈ b.seen := by
    intro p; unfold Book.answer; split_ifs with c
    · exact ⟨.inr, fun m => m.elim (· ▸ c) id⟩
    · simp [eq_comm]
  have e4 : b'.keys = b.keys ∧ b'.corrupt = b.corrupt ∧ b'.given = b.given ∧ b'.tested = b.tested := by
    rcases hb with rfl | ⟨rfl, -⟩
    · unfold Book.answer; split_ifs <;> simp
    · simp
  refine { h with
    nkeys := e4.1 ▸ h.nkeys, corrupt := e4.2.1 ▸ h.corrupt, sess := ?_, seen := ?_, unseen := ?_
    paid := hp, used := fun e he a c => List.Subset.trans (h.used e he a (e4.2.1 ▸ c)) hu
    fresh := by rw [e4.2.1, e4.2.2.1, e4.2.2.2]; exact h.fresh }
  · intro j e he
    obtain ⟨w, x, y, z⟩ := h.sess j e he
    exact ⟨w, x, y, fun c d => (sv _).2 (.inr (z c d))⟩
  · intro p c
    rcases hb with rfl | ⟨rfl, e, he, k⟩
    · rw [sv, sn, h.seen p c]
    · rw [sv, h.seen p c, or_iff_right (k ▸ c e he)]
  · intro e he c
    have ne : (i, t, S.reqId req) ≠ keyOf e := fun k => by simpa [c] using hn e he k.symm
    have := h.unseen e he c
    refine ⟨?_, fun m => ((sv _).1 m).elim ne this.2⟩
    rcases hb with rfl | ⟨rfl, -⟩
    · exact fun m => ((sn _).1 m).elim ne this.1
    · exact this.1

/-- A session is rewritten: closed or not, and with its response known or not. -/
theorem update {j w w'} (he : (j, w) ∈ cs) (e1 : w'.i = w.i) (e2 : w'.tag = w.tag) (e3 : w'.req = w.req)
    (e4 : w'.lens = w.lens) (e5 : w'.xs = w.xs) {fs' : List (Option Session)} {fa'}
    (hs : ∀ (k : ℕ) e, fs'[k]?.join = some e → (k ≠ j ∧ fs[k]?.join = some e) ∨
      (k = j ∧ ∃ e₀, fs[k]?.join = some e₀ ∧ e = { e₀ with isOpen := e.isOpen } ∧
        (e.isOpen → w'.reply.isSome → Srvd S fa' (keyOf (j, w)))))
    (hs' : ∀ (k : ℕ) e, fs[k]?.join = some e → ∃ e', fs'[k]?.join = some e')
    {b' fn'} (hk : b'.keys = b.keys) (hc : b'.corrupt = b.corrupt)
    (hm : ∀ p, Srvd S fa p → Srvd S fa' p) (hb : ∀ p, (p = keyOf (j, w) → w'.reply = none) →
      (Srvd S fa' p ↔ Srvd S fa p) ∧ (p ∈ b'.seen ↔ p ∈ b.seen))
    (hu : fn.used ⊆ fn'.used) (hp : S.Paid b' fn') (hg : ∀ p ∈ b'.given, p ∈ b.given)
    (ht : ∀ p ∈ b'.tested, p ∈ b.tested ∨ (p ∈ pts (j, w) ∧ w'.reply.isSome))
    (hr : w'.reply = none → w.reply = none)
    (hw : w'.reply.isSome → w.i ∉ b.corrupt → pts (j, w) ⊆ fn'.used) :
    J fk fc fs' fa' (putS cs j w') hid b' fn' := by
  have kk : keyOf (j, w') = keyOf (j, w) := by simp [keyOf, e1, e2, e3]
  have pp : pts (j, w') = pts (j, w) := by simp [pts, e1, e2, e5]
  have orig : ∀ x ∈ putS cs j w', ∃ y ∈ cs, y.1 = x.1 ∧ keyOf y = keyOf x ∧ pts y = pts x ∧
      y.2.xs = x.2.xs ∧ y.2.i = x.2.i ∧ (x.2.reply = none → y.2.reply = none) := fun x hx => by
    rcases mem_putS.1 hx with rfl | c
    exacts [⟨_, he, rfl, kk.symm, pp.symm, e5.symm, e1.symm, hr⟩, ⟨x, c.1, rfl, rfl, rfl, rfl, rfl, id⟩]
  refine { h with
    nkeys := hk ▸ h.nkeys, corrupt := hc ▸ h.corrupt, paid := hp
    nodup := nodup_putS h.nodup .., sess := ?_, back := ?_, uniq := ?_, seen := ?_, unseen := ?_
    xs := ?_, disj := ?_, used := ?_, fresh := ?_ }
  · intro k e hk
    rcases hs k e hk with ⟨c, d⟩ | ⟨rfl, e₀, c, d, o⟩
    · obtain ⟨u, a, z⟩ := h.sess k e d
      exact ⟨u, mem_putS.2 (.inr ⟨a, c⟩), z.1, fun x y => hm _ (z.2 x y)⟩
    · obtain ⟨u, a, z, -⟩ := h.sess k e₀ c
      cases same_of_nodup h.nodup he a rfl
      refine ⟨w', mem_putS.2 (.inl rfl), ?_, kk ▸ o⟩
      rw [d]
      exact ⟨e1 ▸ z.own, e2 ▸ z.tag, e3 ▸ z.req, e4 ▸ z.lens, z.len⟩
  · intro x hx
    obtain ⟨y, hy, a, -⟩ := orig x hx
    obtain ⟨e, c⟩ := h.back y hy
    exact a ▸ hs' _ _ c
  · intro x hx y hy c
    obtain ⟨x', hx', a, a', -⟩ := orig x hx
    obtain ⟨y', hy', d, d', -⟩ := orig y hy
    rw [← a, ← d]; exact h.uniq _ hx' _ hy' (by rw [a', d', c])
  · intro p c
    have := hb p fun d => (c _ (mem_putS.2 (.inl rfl)) (kk.trans d.symm)).elim
    rw [this.1, this.2]
    refine h.seen p fun x hx => ?_
    by_cases d : x.1 = j
    · cases same_of_nodup h.nodup hx he d; exact kk ▸ c _ (mem_putS.2 (.inl rfl))
    · exact c x (mem_putS.2 (.inr ⟨hx, d⟩))
  · intro x hx c
    obtain ⟨y, hy, a', a, -, -, -, d⟩ := orig x hx
    have := hb (keyOf x) fun z => by
      rcases mem_putS.1 hx with rfl | m
      exacts [c, (m.2 (h.uniq x m.1 _ he z)).elim]
    rw [this.1, this.2, ← a]; exact h.unseen y hy (d c)
  · intro x hx
    obtain ⟨y, hy, -, -, a, d, -⟩ := orig x hx
    rw [← a, ← d]; exact h.xs y hy
  · intro x hx y hy c
    obtain ⟨x', hx', a, -, a', -⟩ := orig x hx
    obtain ⟨y', hy', d, -, d', -⟩ := orig y hy
    rw [← a', ← d']; exact h.disj _ hx' _ hy' (by rwa [a, d])
  · intro x hx c d
    rcases mem_putS.1 hx with rfl | m
    · exact pp ▸ hw c (by rwa [← e1, ← hc])
    · exact List.Subset.trans (h.used x m.1 c (hc ▸ d)) hu
  · intro x hx c d p m
    obtain ⟨y, hy, a, -, a', -, a'', z⟩ := orig x hx
    have := h.fresh y hy (z c) (by rwa [a'', ← hc]) p (a' ▸ m)
    refine ⟨this.1 ∘ hg p, fun t => (ht p t).elim this.2 fun u => ?_⟩
    rcases mem_putS.1 hx with rfl | n
    · simp [show w'.reply = none from c] at u
    · exact h.disj x n.1 _ he n.2 p m u.1

theorem spent (i : ℕ) (hi : i ∉ b.corrupt) (t : Bytes) :
    S.nOut * cs.countP (fun e => (e.2.i, e.2.tag) = (i, t) ∧ e.2.reply.isSome) ≤
      fn.used.countP fun p => (p.1, p.2.1) = (i, t) ∧ p ∈ hid := by
  set l := cs.filter fun e => (e.2.i, e.2.tag) = (i, t) ∧ e.2.reply.isSome with hl
  have ml : ∀ e ∈ l, e ∈ cs ∧ (e.2.i, e.2.tag) = (i, t) ∧ e.2.reply.isSome := by simp [hl]
  have nd : (l.flatMap pts).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun e he => (h.xs e (ml e he).1).1.map fun _ _ c => by simpa using c, ?_⟩
    have : l.Pairwise fun a b => a.1 ≠ b.1 :=
      (List.pairwise_map.1 h.nodup).sublist List.filter_sublist
    exact this.imp_of_mem fun ha hb c => h.disj _ (ml _ ha).1 _ (ml _ hb).1 c
  have len : (l.flatMap pts).length = S.nOut * l.length := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => S.nOut) fun e he => by
      simpa [pts] using (h.xs e (ml e he).1).2.1]
    simp [mul_comm]
  have sub : l.flatMap pts ⊆ fn.used.filter fun p => (p.1, p.2.1) = (i, t) ∧ p ∈ hid := by
    intro p hp
    obtain ⟨e, he, m⟩ := List.mem_flatMap.1 hp
    obtain ⟨c, d, z⟩ := ml e he
    have u := h.used e c z (by rwa [(Prod.mk.inj d).1]) m
    have v := (h.xs e c).2.2 m
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
    simpa [u, v] using d
  have le := (nd.subperm sub).length_le
  rw [len, ← List.countP_eq_length_filter (l := fn.used)] at le
  rwa [List.countP_eq_length_filter, ← hl]

theorem safe (i : ℕ) (hi : i ∉ b.corrupt) (t : Bytes) : cntU fn.used hid i t +
    S.nOut * cs.countP (fun e => (e.2.i, e.2.tag) = (i, t) ∧ e.2.reply.isSome) ≤ S.nOut * b.cnt i t := by
  have le := h.spent i hi t
  have tot : ∀ u : List Triple, cntU u hid i t + u.countP (fun p => (p.1, p.2.1) = (i, t) ∧ p ∈ hid) =
      u.countP fun p => (p.1, p.2.1) = (i, t) := by
    intro u
    induction u with
    | nil => rfl
    | cons p u ih =>
      simp only [cntU, List.countP_cons] at ih ⊢
      by_cases a : (p.1, p.2.1) = (i, t) <;> by_cases c : p ∈ hid <;> simp [a, c] at ih ⊢ <;> omega
  have := h.paid i t
  rw [← tot, mul_comm] at this
  omega
end J

end Sylvanite.Final.Uc.Wrap
