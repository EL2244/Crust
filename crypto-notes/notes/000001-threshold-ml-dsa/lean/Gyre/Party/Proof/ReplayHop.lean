import Gyre.Party.Proof.ReplayTest
import Gyre.Party.Proof.ReplayGrow
import Gyre.Party.Proof.NamingWalk
import Gyre.Party.Proof.NamingTest
/-! # Naming: the replay follows an honest member, message by message -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical
open Gyre.Engine (Plan)
variable {w : World} {c : Lead} {i : ℕ} {y z : Member} {got : List Bytes}

namespace World
variable (w)
def spare (i : ℕ) : Bytes := w.O.spareSeed (w.link i) (w.fresh i) (w.x.name w.O)
/-- The keys toward `i` have the names in its parcels, and those of honest dealers are the dealt ones. -/
def Keys (c : Lead) (i : ℕ) (got : List Bytes) : Prop := got.length = c.members.length ∧ ∀ j ∈ c.members, j ≠ i →
  let k := got.getD (c.members.idxOf j) []
  k.length = 32 ∧ w.O.keyName k c.batch.sid j i = cut (c.brought j i) sealBytes 64 ∧ (j ∉ w.C → k = (w.cast c.batch).key w.O j i)
def OpensAt (c : Lead) (j i : ℕ) : Prop := let opens (s : Bytes) :=
    (c.batch.unseal w.O true j i (w.spare i) s (cut (c.brought j i) sealBytes 64)).isSome
  ((i, j) ∈ c.batch.objections → opens ((c.brought j i).take sealBytes)) ∧ (4 ≤ c.log.length → (i, j) ∈ c.objections → opens (c.resealed j i))
def Opens (c : Lead) (i : ℕ) : Prop := ∀ j ∈ c.members, j ∈ w.C → w.OpensAt c j i
/-- The replay of `i` after `n` messages. -/
def again (c : Lead) (i : ℕ) (got : List Bytes) (n : ℕ) : Member := (List.range' 1 n).foldl (fun z k => (z.step w.O w.H w.E w.Ends none (c.frame k i)).2)
  (replayed w.x i c.batch ((w.cast c.batch).seed w.O i) ((w.cast c.batch).deal w.O i) got)
def Sim (c : Lead) (i : ℕ) (got : List Bytes) (n : ℕ) (y z : Member) : Prop :=
  (n = 1 ∧ Alter y z ∧ ∃ h own, y.phase = .dealt h own [] ∧ z.phase = .dealt h own got) ∨ Both (w.x.kind = .reshare) y z ∨
    Waiting w.O w.H w.E w.C y z got c.members (msg c 1 i).tail
/-- What never changes in a member after its start. -/
structure Fixed (B : Batch) (i : ℕ) (y : Member) : Prop where
  (task : y.task = w.x) (me : y.me = i) (link : y.link = w.link i) (batch : y.batch = B) (spare : y.spareSeed = w.spare i)
  (begun : ∀ s, y.phase ≠ .hello s)
/-- The form of the log of a batch that has sent its test and is not locked. -/
structure Logged (c : Lead) : Prop where
  test : ∃ e ∈ c.log[1]?, ∃ body, e.common = 2 :: (putParties c.members ++ body) ∧ body.length = c.members.length * (c.batch.headerLen + sigBytes)
  kinds : ∀ e ∈ c.log, e.common.head? ≠ some 6 ∧ (w.x.kind = .reshare → e.common.head? ≠ some 5)
  twelve : ∀ (k : ℕ) (e : Entry), c.log[k]? = some e → e.common.head? = some 12 → k = 3 ∧ c.objections ≠ [] ∧ e.common = [12] ∧
    ∀ i ∈ c.members, ∃ rest, e.own.getD (c.members.idxOf i) [] = putParties (mine c i) ++ rest
  honest : ∀ j ∈ c.members, j ∉ w.C → c.headers.getD (c.members.idxOf j) [] = ((w.cast c.batch).deal w.O j).header ∧
    (∀ l ∈ c.batch.listed, l ≠ j → cut (c.seals.getD (c.members.idxOf j) []) (c.place l * sealBytes) sealBytes = sealOf w.O (w.cast c.batch) j l) ∧
    ∀ i ∈ c.members, i ≠ j → c.brought j i = parcelOf w.O (w.cast c.batch) j i
  straight : c.Straight w.O w.C
end World
theorem bare_facts {u y : Member} (h : bare u = bare y) : Alter y u ∧ u.phase = y.phase ∧ u.link = y.link ∧ u.spareSeed = y.spareSeed ∧ u.s1 = y.s1 :=
  ⟨⟨(congrArg Member.task h :), (congrArg Member.me h :), (congrArg Member.seed h :), (congrArg Member.batch h :)⟩, (congrArg Member.phase h :),
    (congrArg Member.link h :), (congrArg Member.spareSeed h :), (congrArg Member.s1 h :)⟩
theorem Alter.trans {a b c : Member} (h : Alter a b) (h' : Alter b c) : Alter a c :=
  ⟨h'.task.trans h.task, h'.me.trans h.me, h'.seed.trans h.seed, h'.batch.trans h.batch⟩
theorem Alter.symm {a b : Member} (h : Alter a b) : Alter b a := ⟨h.task.symm, h.me.symm, h.seed.symm, h.batch.symm⟩
theorem World.Fixed.congr {B u} (h : w.Fixed B i y) (e : bare u = bare y) : w.Fixed B i u :=
  let ⟨t, p, l, s, _⟩ := bare_facts e
  ⟨t.task.trans h.task, t.me.trans h.me, l.trans h.link, t.batch.trans h.batch, s.trans h.spare, p ▸ h.begun⟩
theorem World.Sim.congr {n u v} (h : w.Sim c i got n y z) (e : bare u = bare y) (e' : bare v = bare z) : w.Sim c i got n u v := by
  obtain ⟨t, p, -⟩ := bare_facts e
  obtain ⟨t', p', -, -, s'⟩ := bare_facts e'
  rcases h with ⟨a, b, h, o, e1, e2⟩ | ⟨b, r, r', e1, e2, g⟩ | ⟨b, own, g, m, e1, e2, h⟩
  · exact .inl ⟨a, (t.symm.trans b).trans t', h, o, p ▸ e1, p' ▸ e2⟩
  · exact .inr (.inl ⟨(t.symm.trans b).trans t', r, r', p ▸ e1, p' ▸ e2, t.me ▸ g⟩)
  · refine .inr (.inr ⟨(t.symm.trans b).trans t', own, g, m, p ▸ e1, t.batch ▸ e2, ?_⟩)
    rwa [first_congr t' s', t.me, p', t'.task, t'.batch]
section
variable {O : Oracles} {H E Ends} {x : Member} {me : Option Identity}
def kept (y : Member) := (y.task, y.me, y.link, y.batch, y.spareSeed)
theorem enter_kept (req) (P : Plan Fq) : ∀ r, kept (x.enter O E Ends me req r P).2 = kept x ∧ ∃ r', (x.enter O E Ends me req r P).2.phase = .running r' := by
  induction P with
  | coin k ih => exact fun r => ih _ _
  | lock k ih => exact fun r => ih _
  | tell v k => intro r; unfold Member.enter; split <;> exact ⟨rfl, _, rfl⟩
  | _ => exact fun r => ⟨rfl, _, rfl⟩
theorem handle_kept {kind b rep y} (h : x.handle O H E Ends me kind b = .ok (rep, y)) (hs : ∀ s, x.phase ≠ .hello s) :
    kept y = kept x ∧ ∀ s, y.phase ≠ .hello s := by
  have en {z : Member} {req r P} (e : z.enter O E Ends me req r P = (rep, y)) (s : kept z = kept x) : kept y = kept x ∧ ∀ s, y.phase ≠ .hello s := by
    obtain ⟨a, r', b⟩ := enter_kept (O := O) (E := E) (Ends := Ends) (x := z) (me := me) req P r
    rw [e] at a b
    exact ⟨a.trans s, fun _ q => nomatch b.symm.trans q⟩
  have ok {a b : Bytes × Member} (e : (pure a : Reply) = .ok b) : a = b := Except.ok.inj e
  unfold Member.handle at h
  split at h
  · exact absurd ‹_› (hs _)
  · unfold Member.test at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | exact en (ok h) rfl | (cases ok h; exact ⟨rfl, nofun⟩) | cases h
  · unfold Member.answer at h
    split at h
    all_goals first | (cases ok h; exact ⟨rfl, hs⟩) | cases h
  · unfold Member.answered at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | exact en (ok h) rfl | cases h
  · split at h
    · unfold Member.run Member.answer at h
      simp only [bind, Except.bind, Option.elim] at h
      repeat' split at h
      all_goals first | exact en (ok h) rfl | (cases ok h; exact ⟨rfl, hs⟩) | (cases ok h; exact ⟨rfl, nofun⟩) | cases h
    · repeat' split at h
      all_goals first | (cases ok h; exact ⟨rfl, nofun⟩) | cases h
    · cases h
  · cases h
theorem step_take {k : ℕ} {m : Bytes} (hs : x.seen = k) (hk : k < 2 ^ 32 - 2) (h0 : m ≠ []) (hm : m.length < 2 ^ 32) {rep v}
    (h : { x with calls := (x.calls + 1) % 2 ^ 64, last := true }.handle O H E Ends none (m.headD 0).val m.tail = .ok (rep, v)) :
    x.step O H E Ends none (framed k m) = (.ok rep, { v with seen := v.seen + 1 }) := by
  have hl : (framed k m).length = (7 + m.length) + 1 := by rw [length_framed]; omega
  have ne : framed k m ≠ [] := fun e => by simp [e] at hl
  have := frames_frame (O := O) (H := H) (E := E) (Ends := Ends) (x := { x with calls := (x.calls + 1) % 2 ^ 64 }) (me := none) (7 + m.length)
    (throw .outOfTurn) [] hk h0 hm
  rw [List.append_nil, if_neg (by simp [hs]), if_neg (by simp [hs])] at this
  simp only [decide_true, h, frames_nil] at this
  simp only [Member.step, Option.map_none, if_neg ne, hl, this]
  rfl
end
theorem again_succ (n : ℕ) : w.again c i got (n + 1) = ((w.again c i got n).step w.O w.H w.E w.Ends none (c.frame (n + 1) i)).2 := by
  rw [World.again, List.range'_concat, List.foldl_append, add_comm 1, one_mul]; rfl
theorem cut_append (a b : Bytes) {s n : ℕ} : cut (a ++ b) (a.length + s) n = cut b s n := by rw [cut, cut, ← List.drop_drop, List.drop_left]
theorem pinned (l : w.Logged c) (hi : i ∈ c.members) (hC : i ∉ w.C) (k : w.Keys c i got) {j} (hj : j ∈ c.members) (jC : j ∈ w.C) {sp s} {x key : Bytes}
    (hx : sealBytes ≤ x.length) (hO : Sound w.O) (h : c.batch.unseal w.O sp j i s (x.take sealBytes) (cut (c.brought j i) sealBytes 64) = some key) :
    key = got.getD (c.members.idxOf j) [] := by
  obtain ⟨k1, k2, -⟩ := k.2 j hj fun e => hC (e ▸ jC)
  obtain ⟨P, -, p⟩ := l.straight j hj jC
  have n : w.O.keyName key c.batch.sid j i = cut (c.brought j i) sealBytes 64 := by
    simp only [Batch.unseal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    assumption
  exact (p i hi hC _ ⟨k1, k2⟩).1 key ⟨unseal_short hO hx h, n⟩
theorem test_reads (l : w.Logged c) (f : Firm w.O c) (hi : i ∈ c.members) : (msg c 1 i).headD 0 = 2 ∧
    parties (msg c 1 i).tail 0 c.batch.listed = some c.members ∧ ∀ u : Member, u.batch = c.batch → u.me = i → ∀ k < c.members.length,
      u.parcel c.members (msg c 1 i).tail k = c.brought (c.members.getD k 0) i := by
  obtain ⟨e, he, body, e1, e2⟩ := l.test
  simp only [msg, Lead.brought, Option.mem_def.1 he, Option.elim_some, e1, List.cons_append, List.headD_cons, List.tail_cons, true_and]
  refine ⟨by
    rw [List.append_assoc]
    exact parties_putParties [] _ (by have := f.small; omega) f.members.1 fun j hj =>
      have := f.entry (f.members.2 j hj); ⟨this.1, by omega, f.members.2 j hj⟩, fun u h1 h2 k hk => ?_⟩
  rw [Member.parcel, Member.parcelAt, h1, h2, List.getD_eq_getElem _ _ hk, f.members.nodup.idxOf_getElem]
  refine (congrArg (cut _ · _) ?_).trans (cut_append ..)
  rw [List.length_append, length_putParties, e2]; ring
/-- One message: the replay takes it too, and gives the same reply unless the member objects. -/
theorem sim_hop (hw : w.Fine) (l : w.Logged c) (f : Firm w.O c) (ht : c.task = w.x) (hf : c.Framed) (hi : i ∈ c.members) (hC : i ∉ w.C)
    (sp : ∀ j, (i, j) ∈ c.batch.objections → j ∈ w.C) (k : w.Keys c i got) (o : w.Opens c i) (x : w.Fixed c.batch i y) {ζ rep last}
    (s : w.Sim c i got y.seen y ζ) (hs : ζ.seen = y.seen) (h : w.Hop c i y rep last z) : let r := ζ.step w.O w.H w.E w.Ends none (c.frame y.seen i)
    w.Sim c i got z.seen z r.2 ∧ r.2.seen = z.seen ∧ (last = true → r.1 = .ok rep ∨ y.seen = 1 ∧ rep.head? = some 11) := by
  obtain ⟨h1, h2, u, coins, v, e1, e2, e3, e4⟩ := h
  obtain ⟨e, he⟩ : ∃ e, c.log[y.seen]? = some e := ⟨_, List.getElem?_eq_getElem h1⟩
  have em : msg c y.seen i = e.common ++ e.own.getD (c.members.idxOf i) [] := by simp [msg, he]
  have c0 := (f.log e (List.mem_of_getElem? he)).1
  have hd : ∀ n : Fin 256, ((msg c y.seen i).headD 0).val = n.val → e.common.head? = some n := fun n q => by
    obtain ⟨a, t, q'⟩ := List.exists_cons_of_ne_nil c0
    rw [em, q'] at q; rw [q']; exact congrArg some (Fin.ext q)
  replace x := x.congr e1
  obtain ⟨e0, -, -, -, hB⟩ := f.start
  have F : Fit w.O (w.cast c.batch) := fit_of hw (ht ▸ f.valid) (ht ▸ hB)
  set ζ' : Member := { ζ with calls := (ζ.calls + 1) % 2 ^ 64, last := true }
  suffices q : ∃ rep' v', ζ'.handle w.O w.H w.E w.Ends none ((msg c y.seen i).headD 0).val (msg c y.seen i).tail = .ok (rep', v') ∧
      (Both (w.x.kind = .reshare) v v' ∨ Waiting w.O w.H w.E w.C v v' got c.members (msg c 1 i).tail) ∧
      (last = true → rep' = rep ∨ y.seen = 1 ∧ rep.head? = some 11) by
    obtain ⟨rep', v', q1, q2, q3⟩ := q
    intro r
    have : r = (.ok rep', { v' with seen := v'.seen + 1 }) := by
      rw [show r = ζ.step _ _ _ _ none (c.frame y.seen i) from rfl, frame_eq h1]
      exact step_take hs (by have := hf.1; omega) (by rw [em]; simp [c0]) (em ▸ hf.2 e (List.mem_of_getElem? he) _) q1
    rw [this]
    exact ⟨World.Sim.congr (y := v) (z := v') (.inr q2) e4 rfl, by rw [h2, ← hs, ← show v'.seen = ζ.seen from (handle_seen q1 :)],
      fun q => (q3 q).imp (congrArg _) id⟩
  obtain ⟨t1, t2, t3⟩ := test_reads l f hi
  unfold World.take at e3
  rcases s.congr (v := ζ') e1 rfl with ⟨n1, t, h, own, p1, p2⟩ | b | b
  · rw [n1, t1] at e3 ⊢
    obtain ⟨rep', v', q1, q2⟩ := test_take (bad := w.C) t rfl p1 p2 (x.batch ▸ t2) k.1
      (fun n fit s τ => by rw [x.task] at fit ⊢; exact program_first (ht ▸ f.valid) fit s τ) (fun n hn ne len => by
        have hj : c.members.getD n 0 ∈ c.members := by rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn
        have ix : c.members.idxOf (c.members.getD n 0) = n := by rw [List.getD_eq_getElem _ _ hn, f.members.nodup.idxOf_getElem]
        rw [keyAt, t3 u x.batch x.me n hn, x.batch, x.me, x.link, x.spare] at *
        generalize c.members.getD n 0 = j at *
        by_cases jC : j ∈ w.C
        · refine ⟨fun key hk => ix ▸ pinned l hi hC k hj jC ?_ hw.whole.toSound hk, fun q => ?_⟩
          · rw [len, Batch.parcelLen, if_neg ne]; split <;> simp [parcelHead, sealBytes] <;> omega
          · have q := q.resolve_right (not_not.2 jC)
            have := (o j hj jC).1 q
            simp only [q, decide_true, if_true]
            exact Option.isSome_iff_ne_none.1 this
        · have no : (i, j) ∉ c.batch.objections := fun q => jC (sp j q)
          have := F.opens (i := j) (l := i) (f.members.2 i hi) ne.symm no (hw.links j (ht ▸ f.within j (f.members.2 j hj)) i
            (ht ▸ f.within i (f.members.2 i hi)) jC hC ne)
          rw [← (l.honest j hj jC).2.2 i hi ne.symm] at this
          simp only [no, decide_false, if_false]
          rw [show c.batch.unseal w.O false j i (w.O.linkKemSeed (w.link i)) _ _ = _ from this]
          exact ⟨fun key hk => by rw [← Option.some.inj hk, ← ix, ((k.2 j hj ne).2.2 jC)], fun _ => nofun⟩) e3
    rw [x.task] at q2
    exact ⟨_, _, q1, q2.imp (·.1) (·.1), fun q => q2.imp (·.2 (e2.trans q)) (⟨rfl, ·.2⟩)⟩
  · have kd := l.kinds e (List.mem_of_getElem? he)
    obtain ⟨rep', v', q1, q2, q3⟩ := both_take b rfl (fun q => kd.1 (hd 6 q)) (fun r q => kd.2 r (hd 5 q)) e3
    exact ⟨_, _, q1, .inl q2, fun q => .inl (q3 (e2.trans q))⟩
  obtain ⟨rep', v', q1, q2, q3⟩ := wait_take b rfl (fun q L req p1 p2 j hj ⟨jm, jC⟩ => by
    obtain ⟨n3, -, c12, ow⟩ := l.twelve _ e he (hd 12 q)
    obtain ⟨rest, ow⟩ := ow i hi
    have tl : (msg c y.seen i).tail = e.own.getD (c.members.idxOf i) [] := by rw [em, c12]; rfl
    have rise : (mine c i).Pairwise (· < ·) := List.pairwise_map.2 (((List.pairwise_map.1 f.objections.1).filter _).imp_of_mem fun ha hb h => by
      have := of_decide_eq_true (List.mem_filter.1 ha).2; have := of_decide_eq_true (List.mem_filter.1 hb).2
      unfold codeOf at h; omega)
    have sub : ∀ j ∈ mine c i, (i, j) ∈ c.objections := fun j hj => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
      obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
      rwa [← of_decide_eq_true a2]
    have am : Among (mine c i) c.members := ⟨rise, fun j hj => (f.objections.2 _ (sub j hj)).2⟩
    rw [tl, x.batch] at p1 p2
    obtain rfl : L = mine c i := Option.some.inj (p1.symm.trans (by
      rw [ow]
      exact parties_putParties [] _ (by have := am.length_le; have := f.small; omega) rise fun j hj =>
        have := f.entry (f.members.2 j (am.2 j hj)); ⟨this.1, by omega, f.members.2 j (am.2 j hj)⟩))
    have ji := List.idxOf_lt_length_of_mem jm
    have pj := t3 u x.batch x.me _ ji
    rw [List.getD_eq_getElem _ _ ji, List.getElem_idxOf] at pj
    rw [pj, tl, x.batch, x.me, x.spare]
    have rs : c.resealed j i = cut (e.own.getD (c.members.idxOf i) []) (1 + (mine c i).length + (mine c i).idxOf j * sealBytes) sealBytes := by
      rw [Lead.resealed, ← n3, he]; rfl
    obtain ⟨key, hk⟩ := Option.isSome_iff_exists.1 ((o j jm jC).2 (by omega) (sub j hj))
    rw [← rs, hk]
    have lj := List.idxOf_lt_length_of_mem hj
    have ll := (request_some p2).2.2.2
    rw [rs, cut] at hk
    refine congrArg some (pinned l hi hC k jm jC ?_ hw.whole.toSound hk)
    have : ((mine c i).idxOf j + 1) * sealBytes ≤ (mine c i).length * sealBytes := Nat.mul_le_mul_right _ lj
    rw [List.length_drop, ll]
    simp only [sealBytes] at *
    omega) e3
  rw [x.task] at q2
  exact ⟨_, _, q1, q2, fun q => .inl (q3 (e2.trans q))⟩
end Gyre.Party.Naming
