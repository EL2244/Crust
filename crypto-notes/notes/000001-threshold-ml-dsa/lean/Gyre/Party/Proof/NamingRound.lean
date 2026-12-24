import Gyre.Party.Proof.NamingAside
import Gyre.Party.Proof.NamingStart
import Gyre.Party.Proof.NamingSums
import Gyre.Party.Proof.NamingUse
/-! # Naming: a round keeps the invariant -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

variable {xs xs' : ℕ → Member} {A : ℕ → Member → Prop} {r : List (ℕ × Option Bytes)}
abbrev World.incoming (w : World) (c : Lead) (r) := c.incoming w.O w.H w.E w.Ends w.dec w.assemble r
abbrev World.dispatch (w : World) (d : Lead) (a : Answers) := Party.dispatch w.H w.E w.O w.Ends w.dec w.assemble d a
/-- The honest members after the replies are sorted. -/
def World.Mid (w : World) (d : Lead) (xs : ℕ → Member) (M : Plan Two) (A : ℕ → Member → Prop) : Prop :=
  ∀ i ∈ d.members, i ∉ w.C → d.behind.getD (d.place i) false = false → w.Trail d M A i (xs i) ∧ d.seen.getD (d.place i) 0 ≤ (xs i).seen ∧
    (d.away.getD (d.place i) false = true → (xs i).seen ≤ d.sent.getD (d.place i) 0) ∧ d.sent.getD (d.place i) 0 ≤ d.log.length ∧
    (Asked d → ((xs i).seen = d.log.length → d.sent.getD (d.place i) 0 = d.log.length) ∧ (i ∈ d.lacking → (xs i).seen < d.log.length))
def Short (d : Lead) (n : ℕ) : Prop := (n < d.task.who.T ∨ d.mode matches .seeds ∨ (d.mode matches .running ∧ ¬ d.locked ∧ d.plan matches .show ..)) ∧
  d.lacking ≠ [] ∧ d.vouched.1 + 1 = d.log.length
theorem incoming_eq (c : Lead) (r) : w.incoming c r =
    if Waits c then (.ready, c) else if c.mode = .over then (.failed, c) else if c.side = .attest then c.attested w.O (arranged c r) else
    let s := c.sort w.O (arranged c r)
    if s.2.side = .again then w.dispatch { s.2.name s.2.lacking with held := [], side := .none } (s.2.held.merge s.1 fun x y => x.1 < y.1)
    else if s.2.side = .none ∧ Short s.2 s.1.length then (.next, { s.2 with held := s.1, side := .attest }) else w.dispatch s.2 s.1 := by
  unfold World.incoming Lead.incoming
  refine if_congr (and_congr (by cases c.mode <;> simp) (and_congr_right' (by cases c.plan <;> simp [tagOf]))) rfl
    (if_congr (by cases c.mode <;> simp) rfl (if_congr (by cases c.side <;> simp) rfl ?_))
  unfold arranged
  dsimp only
  generalize c.sort w.O _ = s
  obtain ⟨a, y⟩ := s
  dsimp only
  by_cases q : y.side = .again
  · rw [if_neg (by rw [q]; simp), if_pos q, if_pos (by rw [q])]; rfl
  rw [if_neg q]
  by_cases q' : y.side = .none ∧ Short y a.length
  · rw [if_pos q', if_pos (by exact ⟨by rw [q'.1], q'.2⟩)]
  · rw [if_neg q', if_neg (by exact fun h => q' ⟨by have := h.1; revert this; cases y.side <;> simp, h.2⟩),
      if_neg (by revert q; cases y.side <;> simp)]; rfl
/-- A round changes nothing, or it is a round aside, or a handler takes the sorted answers. -/
theorem round_cases (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') :
    (c.side = .attest ∧ (w.incoming c r).2.mode = .over ∧ (w.incoming c r).2.book.Fair w.C w.x) ∨
    (w.Inv (w.incoming c r).2 xs' M A ∧ (w.incoming c r).2.mode = c.mode ∧ (Waits c ∨ c.side = .attest ∨ c.side = .none ∧
      w.incoming c r = (.next, { (c.sort w.O (arranged c r)).2 with held := (c.sort w.O (arranged c r)).1, side := .attest }))) ∨
    ∃ d a, ¬ Waits c ∧ c.side ≠ .attest ∧
      w.incoming c r = w.dispatch d a ∧ w.Takes d M a ∧ w.Mid d xs' M A ∧ Noted c { d with held := c.held, side := c.side } ∧
      let s := c.sort w.O (arranged c r)
      if c.side = .again then d = { s.2.name s.2.lacking with held := [], side := .none } ∧ a = s.2.held.merge s.1 fun x y => x.1 < y.1
      else d = s.2 ∧ a = s.1 := by
  have h' := deliver_inv hw h hr.framed hr.moves
  have hT := h.shape.tidy
  have hF := hT.toFirm
  rw [incoming_eq]
  by_cases nw : Waits c
  · rw [if_pos nw]; exact .inr (.inl ⟨h', rfl, .inl nw⟩)
  rw [if_neg nw, if_neg h.shape.live]
  by_cases hs : c.side = .attest
  · rw [if_pos hs]
    exact (attested_inv hw h hr nw hs _ rfl).imp (⟨hs, ·⟩) fun q => .inl ⟨q.1, q.2, .inr (.inl hs)⟩
  rw [if_neg hs]
  refine .inr ?_
  obtain ⟨f1, f2⟩ := sorted_fair hw h hr nw hs
  have sm (i) (hi : i ∈ c.members) := sorted_member hw h hr nw hs (hF.entry (hF.members.2 i hi)).1
  have sb := sorted_by (O := w.O) c (arranged c r)
  have n := sb.noted
  dsimp only at sm ⊢
  have takes {d a} (n : Noted c { d with held := c.held, side := c.side }) (s : Sorted w.O d a False (Asked c) (c.locked = true))
      (f : d.book.Fair w.C w.x) (g : ∀ y ∈ a, y.1 ∉ w.C → w.Good c M y.1 y.2) : w.Takes d M a := by
    have t : Twin c d := ⟨congrArg (fun e : Lead => { e with held := d.held, side := d.side }) n.twin.rest, n.length⟩
    have e1 : d.mode = c.mode := by rw [t.rest]
    have e2 : d.locked = c.locked := by rw [t.rest]
    exact ⟨by rw [t.rest]; exact h.shape.task, t.asked ▸ e2 ▸ s, f, fun m => t.node (h.shape.node (e1 ▸ m)), e1 ▸ e2 ▸ h.shape.free,
      by rw [t.rest]; exact h.shape.blank, by rw [t.rest]; exact h.shape.statements, t.good ▸ g⟩
  have mid : w.Mid (c.sort w.O (arranged c r)).2 xs' M A := fun i hi hC hb => by
    rw [n.twin.members] at hi
    obtain ⟨-, -, -, q⟩ := sm i hi hC
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := q hi hb
    refine ⟨(h'.member i hi hC q1).1.twin n.twin (n.msg · i), q2, q3, n.length ▸ q4, fun a => n.length ▸ ⟨q5 (by_contra fun sd => ?_),
      fun l => by have := (q6 l).2.2; omega⟩⟩
    obtain ⟨-, -, -, -, -, a1, -, a2⟩ := hT.live h.shape.live
    have := (a1 (n.twin.asked ▸ a)).2; have := (a2 sd).2.2.1; omega
  have s1 : (c.sort w.O (arranged c r)).2.side = c.side := by rw [n.rest]
  have s2 : (c.sort w.O (arranged c r)).2.held = c.held := by rw [n.rest]
  by_cases ag : c.side = .again
  · rw [if_pos (s1.trans ag)]
    obtain ⟨-, -, a3, a4⟩ := hT.rejoined h.shape.live ag (r := r)
    have n' := n.trans (noted_name _ (c.sort w.O (arranged c r)).2.lacking)
    have n'' : Noted c { (c.sort w.O (arranged c r)).2.name (c.sort w.O (arranged c r)).2.lacking with held := c.held, side := c.side } := by
      rw [← s1, ← s2]; exact n'
    refine .inr ⟨_, _, nw, hs, rfl, takes n'' a4 (fair_named a3 f1 fun j hj => ?_) fun y hy => ?_, mid, n'', by rw [if_pos ag]; exact ⟨rfl, rfl⟩⟩
    · have m := a3.lacking.2 j hj
      refine ⟨a3.members.2 j m, by_contra fun hC => ?_⟩
      have := (sm j (n.twin.members ▸ m) hC).2.2.1 hj
      rw [ag] at this; cases this
    · exact (List.mem_merge.1 hy).elim (fun m => h.held (by rw [ag]; nofun) y (s2 ▸ m)) (f2 y)
  have no : c.side = .none := by revert hs ag; cases c.side <;> simp
  rw [if_neg (s1 ▸ ag)]
  obtain ⟨a1, a2⟩ := hT.sorted h.shape.live no (r := r) fun m l k e => nw ⟨m, l, by rw [e]; simp [tagOf]⟩
  split <;> rename_i q
  swap
  · have n' : Noted c { (c.sort w.O (arranged c r)).2 with held := c.held, side := c.side } := by rw [← s1, ← s2]; exact n
    exact .inr ⟨_, _, nw, hs, rfl, takes n' a1 f1 f2, mid, n', rfl, rfl⟩
  have t : Twin c { (c.sort w.O (arranged c r)).2 with held := (c.sort w.O (arranged c r)).1, side := .attest } := ⟨by rw [n.rest], n.length⟩
  refine .inl ⟨⟨f1, h.shape.twin t (a2 q.2.2.1 q.2.2.2) (n.last _), fun _ => t.good ▸ f2, fun i hi hC hb => ?_⟩, by rw [t.rest], .inr (.inr ⟨no, rfl⟩)⟩
  obtain ⟨m1, m2, m3, m4, -⟩ := mid i hi hC hb
  obtain ⟨-, -, -, q⟩ := sm i (t.members ▸ hi) hC
  obtain ⟨-, -, -, -, -, q6⟩ := q (t.members ▸ hi) hb
  exact ⟨m1.twin ⟨rfl, rfl⟩ fun _ => rfl, m2, m3, m4, nofun, fun _ l => ⟨(q6 l).1, n.length ▸ (q6 l).2.1, fun _ => n.length ▸ (q6 l).2.2, nofun⟩⟩
/-- After a handler, the invariant holds again. -/
theorem moves_inv {d' : Lead} (hm : w.Mid d xs M A) (h : w.Moves d M d') (hK : ∀ i b, ¬ w.Certifies d M i b) (hl : 1 ≤ d.log.length) :
    d'.mode = .over ∨ ∃ M' A', w.Inv d' xs M' A' := by
  obtain ⟨f, h⟩ := h
  refine h.imp id fun ⟨M', k, h⟩ => ⟨M', ?_⟩
  have pl (i) : d'.place i = d.place i := by unfold Lead.place; rw [k.batch]
  have cn {A' i} (hi : i ∈ d'.members) (hC : i ∉ w.C) (hb : d'.behind.getD (d'.place i) false = false) (q : Waits d' ∨ d.log.length < d'.log.length)
      (le : d.log.length ≤ d'.log.length) : w.Trail d M A i (xs i) ∧ w.Counts d' A' i (xs i) := by
    obtain ⟨t, m2, m3, m4, -⟩ := hm i (k.members.subset hi) hC (by rwa [pl, k.behind] at hb)
    have : (xs i).seen ≤ d.log.length := let ⟨_, _, q, _⟩ := t; q
    exact ⟨t, by rwa [pl, k.seen], by rwa [pl, k.away, k.sent], by rw [pl, k.sent]; omega,
      fun nw _ _ => by have := q.resolve_left nw; rw [pl, k.seen]; omega, fun s => absurd k.side s⟩
  rcases h with ⟨l, sh, st⟩ | ⟨l, wt, sh, st⟩
  · refine ⟨_, f, sh, fun s => absurd k.side s, fun i hi hC hb => ?_⟩
    obtain ⟨⟨S, t1, t2, t3, t4, t5, -⟩, c⟩ := cn hi hC hb (.inr (by omega)) (by omega)
    refine ⟨⟨fun n => if n = d.log.length + 1 then w.At d' M' i else S n, by beta_reduce; rwa [if_neg (by omega)], by omega, fun n hn => ?_, ?_, ?_, ?_⟩, c⟩ <;>
      beta_reduce <;> rw [l] at *
    · rw [if_neg (by omega), if_neg (by omega), k.old n (by omega)]
      by_cases q : n + 1 < d.log.length
      · exact t3 n q
      · obtain rfl : n = d.log.length - 1 := by omega
        rw [Nat.sub_add_cancel hl]
        exact t4.mono (fun _ => id) (fun _ => id) (fun _ _ => trivial) (hK i)
    · rw [Nat.add_sub_cancel, if_neg (by omega), if_pos rfl]
      exact (st i hi hC).mono t5 (fun _ => id) (fun _ q _ => q) fun _ => id
    · rewrite [if_pos rfl]; exact fun _ => id
    · rwa [Nat.add_sub_cancel, if_neg (by omega)]
  · refine ⟨_, f, sh, fun s => absurd k.side s, fun i hi hC hb => ?_⟩
    obtain ⟨⟨S, t1, t2, t3, t4, t5, -⟩, c⟩ := cn hi hC hb (.inl wt) l.ge
    refine ⟨⟨S, t1, l ▸ t2, fun n hn => k.old n (by omega) i ▸ t3 n (l ▸ hn), ?_, fun z s => st i hi hC z (t5 z (l ▸ s)), fun _ _ => trivial⟩, c⟩
    rw [l, k.old _ (by omega)]
    exact t4.mono (fun _ => id) (fun _ => id) (fun _ _ q => absurd wt q) fun b q => absurd q (hK i b)
def strikeStep (d : Lead) (i : ℕ) : Lead := if d.sent.getD (d.place i) 0 = d.log.length then { d with
  sent := d.sent.set (d.place i) (d.log.length - 1), behind := d.behind.set (d.place i) (d.behind.getD (d.place i) false || i ∉ d.lacking) } else d
theorem strike_at (hf : Firm w.O d) : ∀ l : List ℕ, Among l d.batch.listed → ∀ e, e = { d with sent := e.sent, behind := e.behind } →
    e.sent.length = d.sent.length → e.behind.length = d.behind.length → let e' := l.foldl strikeStep e
    e' = { d with sent := e'.sent, behind := e'.behind } ∧ e'.sent.length = d.sent.length ∧ e'.behind.length = d.behind.length ∧ ∀ i,
      (e'.sent.getD (d.place i) 0, e'.behind.getD (d.place i) false) = if i ∈ l ∧ e.sent.getD (d.place i) 0 = d.log.length then
        (d.log.length - 1, e.behind.getD (d.place i) false || i ∉ d.lacking) else (e.sent.getD (d.place i) 0, e.behind.getD (d.place i) false)
  | [], _, e, a, b, c => ⟨a, b, c, fun _ => by simp⟩
  | j :: l, hl, e, a, b, c => by
    have hj := hl.2 j (List.mem_cons_self ..)
    have pj := hf.place hj
    have nd := (List.nodup_cons.1 hl.nodup).1
    have es : strikeStep e j = if e.sent.getD (d.place j) 0 = d.log.length then { d with
        sent := e.sent.set (d.place j) (d.log.length - 1)
        behind := e.behind.set (d.place j) (e.behind.getD (d.place j) false || j ∉ d.lacking) } else e := by rw [a]; rfl
    obtain ⟨i1, i2, i3, i4⟩ := strike_at hf l (hl.sub (List.sublist_cons_self ..)) (strikeStep e j) (by rw [es]; split; exacts [rfl, a])
      (by rw [es]; split; exacts [List.length_set.trans b, b]) (by rw [es]; split; exacts [List.length_set.trans c, c])
    refine ⟨i1, i2, i3, fun i => (i4 i).trans ?_⟩
    by_cases q : i = j
    · subst q
      rw [if_neg (fun h => nd h.1), es]
      simp only [List.mem_cons_self, true_and]
      split
      · rw [getD_set_self _ (by rw [b, hf.sent]; exact pj), getD_set_self _ (by rw [c, hf.behind]; exact pj)]
      · rfl
    · have ne : d.place j ≠ d.place i := fun e => q ((List.idxOf_inj hj).1 e).symm
      have : (strikeStep e j).sent.getD (d.place i) 0 = e.sent.getD (d.place i) 0 ∧
          (strikeStep e j).behind.getD (d.place i) false = e.behind.getD (d.place i) false := by
        rw [es]; split
        exacts [⟨getD_set_ne _ ne .., getD_set_ne _ ne ..⟩, ⟨rfl, rfl⟩]
      simp only [this.1, this.2, List.mem_cons, q, false_or]
theorem strike_inv (ht : w.Takes d M a) (hm : w.Mid d xs M A) (ha : Asked d) {M₀} (h1 : w.Node (struck d) M₀) (h2 : Waits (struck d))
    (h3 : ∀ i ∈ d.members, i ∉ w.C → ∀ z, A i z → w.At (struck d) M₀ i z) :
    d.strike.2.book = d.book ∧ (d.strike.2.mode = .over ∨ w.Inv d.strike.2 xs M₀ fun _ _ => True) := by
  have hF := ht.sorted.toFirm
  obtain ⟨e1, e2, e3, e4⟩ := strike_at hF d.members hF.members d rfl rfl rfl
  obtain ⟨l1, l2⟩ := ht.sorted.asked ha
  rw [show d.strike = (let e := d.members.foldl strikeStep d
    if (e.members.filter fun i => ¬ e.behind.getD (e.place i) false ∧ ¬ e.book.lied.getD (i - 1) false).length < e.task.who.T then e.fail
    else (.declined, struck e)) from rfl]
  generalize d.members.foldl strikeStep d = e at e1 e2 e3 e4
  dsimp only
  split
  · exact ⟨by rw [e1]; rfl, .inl rfl⟩
  dsimp only
  have md : (struck e).mode = .running := by rw [e1]; exact ha.1
  have sd : (struck e).side = .none := by rw [e1]; exact ht.sorted.side
  have ln : (struck e).log.length = d.log.length - 1 := by rw [e1]; simp [struck]
  have tw : Twin (struck d) (struck e) := ⟨by rw [e1]; rfl, by rw [e1]; rfl⟩
  have old (k) (hk : k < d.log.length - 1) : (struck e).log[k]? = d.log[k]? := by
    rw [e1]; exact (List.getElem?_dropLast ..).trans (if_pos hk)
  have ts := ht.sorted.toOpen.tested (by rw [ha.1]; nofun)
  have nA : ¬ Asked (struck e) := fun q => by have := (tw.waits ▸ h2).2.2; rw [q.2.2.2] at this; simp at this
  refine ⟨by rw [e1]; rfl, .inr ⟨by rw [e1]; exact ht.fair, ⟨by rw [e1]; exact ht.task, ⟨?_, fun _ => ⟨by rw [e1]; exact ht.sorted.noGifts, ?_,
    fun q => by omega, ⟨fun q => (nomatch md.symm.trans q), fun _ => ⟨by omega, by rw [e1]; exact ts.2⟩⟩, nofun, fun q => absurd q nA,
    fun _ => by omega, fun q => absurd sd q⟩⟩, fun q => (nomatch md.symm.trans q),
    fun _ => tw.node h1, fun q => absurd md q, fun q => (nomatch md.symm.trans q),
    by rw [e1]; exact ht.statements, fun _ q => absurd (tw.waits ▸ h2) q, fun q => absurd q nA⟩,
    fun q => absurd sd q, fun i hi hC hb => ?_⟩⟩
  · have st := old 0 (by omega)
    rw [e1] at st ⊢
    exact { hF with sent := e2.trans hF.sent, behind := e3.trans hF.behind, log := fun y hy => hF.log y (List.mem_of_mem_dropLast hy)
                    start := let ⟨y, hy, q⟩ := hF.start; ⟨y, st.trans hy, q⟩ }
  · have st := old d.vouched.1 (by omega)
    rw [e1] at st ⊢
    exact ht.sorted.tagged.imp id fun ⟨y, hy, q⟩ => ⟨y, st.trans hy, q⟩
  have pl : (struck e).place i = d.place i := by rw [e1]; rfl
  have mm : (struck e).members = d.members := by rw [e1]; rfl
  have q := e4 i
  rw [mm] at hi
  rw [pl, show (struck e).behind = e.behind from rfl] at hb
  have ms (k) (hk : k < d.log.length - 1) : msg (struck e) k i = msg d k i := by unfold msg; rw [old k hk, mm]
  have bh : d.behind.getD (d.place i) false = false := by
    split at q <;> have := hb.symm.trans (Prod.mk.inj q).2
    exacts [(Bool.or_eq_false_iff.1 this.symm).1, this.symm]
  obtain ⟨⟨S, t1, t2, t3, -, -, t6⟩, m2, m3, m4, m5⟩ := hm i hi hC bh
  have lt : (xs i).seen < d.log.length ∧ e.sent.getD (d.place i) 0 < d.log.length ∧
      ((xs i).seen ≤ d.sent.getD (d.place i) 0 → (xs i).seen ≤ e.sent.getD (d.place i) 0) := by
    split at q <;> rename_i z <;> obtain ⟨q1, q2⟩ := Prod.mk.inj q
    · have := (m5 ha).2 (by simpa using (Bool.or_eq_false_iff.1 (q2.symm.trans hb)).2); omega
    · have := (m5 ha).1; simp only [hi, true_and] at z; omega
  refine ⟨⟨S, t1, by omega, fun k hk => ms k (by omega) ▸ t3 k (by omega), ?_, fun z s => tw.at ▸ h3 i hi hC z (t6 z (ln ▸ s)), fun _ _ => trivial⟩,
    by rw [pl, e1]; exact m2, fun aw => pl ▸ lt.2.2 (m3 (by rwa [pl, e1] at aw)), by rw [pl, ln]; show e.sent.getD _ _ ≤ _; omega,
    fun q => absurd (tw.waits ▸ h2) q, fun q => absurd sd q⟩
  rw [ln, ms _ (by omega)]
  have := t3 (d.log.length - 1 - 1) (by omega)
  rw [show d.log.length - 1 - 1 + 1 = d.log.length - 1 by omega] at this
  exact this.mono (fun _ => id) (fun _ => id) (fun _ _ q => absurd (tw.waits ▸ h2) q) nofun
/-- One round, apart from the replay. -/
theorem collect_inv (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (hs : c.mode = .dealing → (w.incoming c r).2.Straight w.O w.C) :
    (c.mode ≠ .seeds → (w.incoming c r).2.book.Fair w.C w.x) ∧ ((w.incoming c r).2.mode = .over ∨ ∃ M A, w.Inv (w.incoming c r).2 xs' M A) := by
  rcases round_cases hw h hr with ⟨-, q1, q2⟩ | ⟨q, -⟩ | ⟨d, a, nw, -, e, t, m, n, -⟩
  · exact ⟨fun _ => q2, .inl q1⟩
  · exact ⟨fun _ => q.fair, .inr ⟨_, _, q⟩⟩
  have tw : Twin c d := ⟨congrArg (fun e : Lead => { e with held := d.held, side := d.side }) n.twin.rest, n.length⟩
  have md : d.mode = c.mode := by rw [tw.rest]
  have fin {d'} (hK : d.mode = .running → tagOf M ≠ 7) (q : w.Moves d M d') : (c.mode ≠ .seeds → d'.book.Fair w.C w.x) ∧
      (d'.mode = .over ∨ ∃ M A, w.Inv d' xs' M A) :=
    ⟨fun _ => q.1, moves_inv m q (fun _ _ ⟨r, _, _, _, e, _⟩ => hK r (by rw [e]; rfl)) t.sorted.some_log⟩
  rw [e, ← md] at hs
  rw [e]
  unfold World.dispatch Party.dispatch at hs ⊢
  cases hm : d.mode with
  | dealing => rw [hm] at hs; exact fin (by rw [hm]; nofun) (dealt_moves hw t hm (hs rfl))
  | answers => exact fin (by rw [hm]; nofun) (answered_moves hw t hm)
  | votes => exact fin (by rw [hm]; nofun) (votes_moves hw t hm)
  | seeds => exact ⟨fun q => absurd (md ▸ hm) q, .inl (by unfold Lead.replay; dsimp only; split <;> rfl)⟩
  | «over» => exact absurd (md ▸ hm) h.shape.live
  | running =>
    have pl := (t.node (.inl hm)).plan
    rw [pl]
    cases M with
    | sum v k => exact fin nofun (parts_moves hw t hm)
    | echo k =>
      dsimp only [Plan.map]
      split <;> rename_i q
      · have ha : Asked d := ⟨hm, q.1, q.2.1, by rw [pl]; rfl⟩
        obtain ⟨M₀, a1, a2, a3⟩ := h.shape.idle (tw.asked ▸ ha)
        obtain ⟨b1, b2⟩ := strike_inv t m ha (tw.struck.node a1) (tw.struck.waits ▸ a2) (tw.struck.at ▸ tw.members ▸ a3)
        exact ⟨fun _ => b1 ▸ t.fair, b2.imp id fun q => ⟨_, _, q⟩⟩
      · exact fin nofun (echo_moves hw t hm)
    | «show» v note k => have := shares_moves hw t hm; exact fin nofun this
    | tell v k => exact fin nofun (tell_moves hw t hm)
    | store rho u s1 =>
      refine ⟨fun _ => (store_moves hw t hm).1, .inl ?_⟩
      dsimp only [Plan.map]; unfold Lead.stored; split <;> rfl
    | _ => exact ⟨fun _ => t.fair, .inl rfl⟩
theorem World.Inv.mid (h : w.Inv c xs M A) (hA : ¬ Asked c) : w.Mid c xs M A := fun i hi hC hb =>
  let ⟨t, k⟩ := h.member i hi hC hb; ⟨t, k.low, k.high, k.sent, fun q => absurd q hA⟩
theorem over_stays (hm : c.mode = .over) (r) : (w.incoming c r).2 = c := by
  rw [incoming_eq]; split
  exacts [rfl, rfl]
theorem meets_live (hw : Whole w.O) (hC : w.C.length ≤ w.x.who.f) (hl : Connects w.O w.C w.x w.link)
    (hd : ∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 → Decodes f n l (w.dec f n l))
    (h : w.Meets c xs) : ∃ P, { w with P }.Fine ∧ (c.mode = .over ∨ ∃ M A, { w with P }.Inv c xs M A) := by
  induction h with
  | start held P book hellos c xs h1 h2 h3 h4 h5 =>
    have f : { w with P }.Fine := ⟨hw, hC, hl, h3, hd⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := start_shape f h1 h2 h4 h5
    refine ⟨P, f, .inr ⟨_, _, a1 ▸ h2, a2, fun s => absurd a4 s, fun i hi hC _ => ?_⟩⟩
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a6 i hi hC
    refine ⟨⟨fun k => if k = 0 then World.Joined { w with P } c.batch i else World.At { w with P } c .stop i, by rw [b4]; exact b5, by omega, fun k hk => by omega, ?_, ?_, ?_⟩,
      by omega, fun q => (nomatch b3.symm.trans q), by omega, fun _ _ _ => by omega, fun s => absurd a4 s⟩ <;> rw [a3]
    exacts [b6.mono (fun _ => id) (fun _ => id) (fun _ q _ => q) fun _ => id, fun _ => id, fun _ => id]
  | deliver i b _ hf hi hb ih =>
    obtain ⟨P, f, ih⟩ := ih
    refine ⟨P, f, ih.imp id fun ⟨M, A, q⟩ => ⟨M, A, deliver_inv f q hf fun j _ => ?_⟩⟩
    by_cases e : j = i
    · subst e; exact .inr ⟨b, hb, Function.update_self ..⟩
    · exact .inl (Function.update_of_ne e ..)
  | collect r xs' _ h1 h3 h4 _ ih =>
    obtain ⟨P, f, ih | ⟨M, A, q⟩⟩ := ih
    · exact ⟨P, f, .inl ((congrArg Lead.mode (over_stays (w := w) ih r)).trans ih)⟩
    · exact ⟨P, f, (collect_inv f q ⟨h1, h3⟩ h4).2⟩
  | @sign c xs m parties approvals _ ih =>
    obtain ⟨P, f, ih | ⟨M, A, q⟩⟩ := ih
    · exact ⟨P, f, .inl (by unfold Lead.sign; rw [ih]; exact ih)⟩
    refine ⟨P, f, ?_⟩
    rcases sign_moves f q.shape q.fair m parties approvals with e | ⟨wt, -, mv, -⟩
    · exact .inr ⟨M, A, e.symm ▸ q⟩
    · have tg := wt.2.2
      refine moves_inv (q.mid fun a => by rw [a.2.2.2] at tg; simp at tg) mv (fun _ _ ⟨r, _, _, _, e, _⟩ => ?_) q.shape.tidy.some_log
      rw [(q.shape.node (.inl r)).plan, e] at tg; simp [Plan.map, tagOf] at tg
  | @approve c xs i ctx m _ ih =>
    obtain ⟨P, f, ih⟩ := ih
    refine ⟨P, f, ih.imp id fun ⟨M, A, q⟩ => ⟨M, A, { q with member := fun j hj hC hb => ?_ }⟩⟩
    obtain ⟨t, k⟩ := q.member j hj hC hb
    by_cases e : j = i
    · subst e; rw [Function.update_self]; exact ⟨t.same rfl rfl, { k with }⟩
    · rw [Function.update_of_ne e]; exact ⟨t, k⟩
  | @rebook c xs book _ hb ih =>
    obtain ⟨P, f, ih⟩ := ih
    refine ⟨P, f, ih.imp id fun ⟨M, A, q⟩ => ⟨M, A, hb, q.shape.twin ⟨rfl, rfl⟩ ⟨{ q.shape.tidy.toFirm with fits := q.shape.task ▸ hb.1 },
      q.shape.tidy.live⟩ fun e he => ⟨e, he, rfl, fun _ => rfl⟩, q.held, fun j hj hC hb => ?_⟩⟩
    obtain ⟨t, k⟩ := q.member j hj hC hb
    exact ⟨t.twin ⟨rfl, rfl⟩ fun _ => rfl, { k with }⟩
end Gyre.Party.Naming
