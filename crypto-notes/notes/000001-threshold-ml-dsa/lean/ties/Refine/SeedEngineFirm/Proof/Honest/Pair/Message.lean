import Refine.SeedEngineFirm.Proof.Honest.Pair.Shapes
import Refine.SeedEngine.Proof.Run
/-! # The message of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Pair
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Safe (Good At now_eq)
variable {x z : Member} {y : Party} {P : Plan} {aes : Cipher} {k : keys.Keys}

theorem loop_keeps {α β : Type} {f : α → β → Halts α} (I : α → Prop) (h : ∀ a i b, f a i = .ok b → I a → I b) :
    ∀ (l : List β) {a b}, l.foldlM f a = .ok b → I a → I b
  | [], _, _, e, i => halts_pure.1 e ▸ i
  | c :: l, a, _, e, i => by
    rw [List.foldlM_cons] at e
    obtain ⟨u, e1, e⟩ := halts_bind.1 e
    exact loop_keeps I h l e (h a c u e1 i)

/-! ## Before the message -/
/-- What no step of send changes. -/
def Along (x y : Member) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.rid = x.rid ∧ y.g = x.g ∧ y.done = x.done ∧ y.views = x.views ∧
  y.key = x.key ∧ y.setup = x.setup ∧ y.print = x.print ∧ y.mem.publics = x.mem.publics
theorem Along.trans {u : Member} (a : Along x z) (b : Along z u) : Along x u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := b
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10⟩
theorem form_handed (y : Party) : y.form.mem.handed = y.mem.handed := by
  refine List.foldlRecOn (motive := fun a : Mem × List ℕ => a.1.handed = y.mem.handed) _ _ rfl fun a h w _ => ?_
  split
  · rw [← h]; unfold formed; dsimp only; split <;> rfl
  · exact h
theorem engine_handed (C : Safe.Core y) (d : y.done = 0) {u} (e : y.prepare = .ok (.ok (), u)) : u.mem.handed = y.mem.handed := by
  have idle : (if y.form.Prepares then y.form.linkStep else pure (.ok (), y.form)) = .ok (.ok (), y.form) := by
    have no (i) (p : 0 < i) : ¬ AtLink y.form.plan i y.form.done := fun ⟨_, _, c⟩ => by
      have : y.form.done = 0 := d
      omega
    unfold Party.linkStep
    split
    · split
      · rfl
      · rw [if_neg (no 1 (by omega)), if_neg (no 3 (by omega)), if_neg (no 4 (by omega))]; rfl
    · rfl
  simp only [Party.prepare, ite_bind, idle] at e
  split at e
  · cases halts_pure.1 e
  split at e
  · cases halts_pure.1 e
  obtain ⟨_, c, e⟩ := halts_bind.1 e
  cases c
  rw [if_neg (by simp)] at e
  split at e
  · cases halts_pure.1 e
  obtain ⟨v, c, e⟩ := halts_bind.1 e
  obtain rfl : v = y.form := by
    have n : y.form.coins = none := C.2.2.2.2
    split at c <;> simp only [Party.weighRows, n, halts_pure] at c <;> exact c.symm
  have := halts_pure.1 (need_bind.1 e).2
  rw [show y.form.claims = [] from C.2.2.2.1, List.zip_nil_right, List.foldl_nil] at this
  cases this
  exact form_handed y
theorem handIn_publics {m m' u} (e : x.handIn m u = .ok m') : m'.publics = m.publics := by
  unfold Member.handIn at e
  replace e := (need_bind.1 e).2
  extract_lets rest at e
  have last {a} (e : rest a = .ok m') : m'.publics = a.publics := loop_keeps (·.publics = a.publics) (fun _ _ _ e i => by
    split at e
    · rw [← halts_pure.1 (need_bind.1 e).2]; exact i
    · exact halts_pure.1 e ▸ i) _ e rfl
  split at e
  exacts [by have := last (need_bind.1 e).2; exact this, last e]
theorem prepared (G : Good x) (n : x.now = .Working) (e : x.prepare = .ok (.ok (), z)) :
    Along x z ∧ z.phase = x.phase ∧ z.tally = x.tally ∧ (x.plan.run = false → x.done = 0 → z.mem.handed = x.mem.handed) := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have A := ((G.2 ns).2.2 ph).2.1
  have D := (((Safe.prepare_fine G.1 A).2 _ e).2 rfl).works
  simp only [Member.prepare] at e
  obtain ⟨⟨o, u⟩, e1, e⟩ := halts_bind.1 e
  split at e
  · rename_i c; exact absurd (Prod.mk.inj (halts_pure.1 e)).1 c
  obtain rfl : o = .ok () := not_not.1 ‹_›
  obtain ⟨m, w, o, st, eu, q⟩ := (Safe.engine_fine G.1 fun s => ⟨(A s).mems, (A s).waits, (A s).links⟩).2 _ e1
  have st' := (prepare_keeps e1).2.2.2.2.1
  have hh := fun d => engine_handed G.1 d e1
  dsimp only at eu
  subst eu
  obtain rfl : st = .Prepared := st'
  obtain ⟨v, e2, e⟩ := halts_bind.1 e
  obtain ⟨m', e3, e⟩ := halts_bind.1 e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain ⟨l, rfl⟩ : ∃ l, v = { x with mem := m, waiting := w, link := o, stage := .Prepared, works := l } :=
    loop_keeps (fun a => ∃ l, a = { x with mem := m, waiting := w, link := o, stage := .Prepared, works := l }) (fun _ _ _ e i =>
      loop_keeps (fun a => ∃ l, a = { x with mem := m, waiting := w, link := o, stage := .Prepared, works := l })
        (fun _ _ b e ⟨_, i⟩ => ⟨b.works, by rw [weigh_keeps e, i]⟩) _ e i) _ e2 ⟨_, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (loop_keeps (·.publics = m.publics) (fun _ _ _ e i => (handIn_publics e).trans i)
    _ e3 rfl).trans (q rfl).2.1.2⟩, rfl, rfl, fun b d => ?_⟩
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
    obtain ⟨r, t, -⟩ := D.has ha
    have := congrArg (·.val) ((r.test G.1.1).weighed.2 b)
    have := (G.1.1.batch b).flow.weighed.1
    dsimp only at *
    omega
  exact halts_pure.1 e3 ▸ hh d

/-! ## The places -/
/-- The own lists in the message b of holder j. -/
def ownIn (P : Plan) (r j : ℕ) (b : Bytes) : Bytes := (List.range (loads P r).length).flatMap fun i =>
  if (∃ p, (loads P r)[i]!.carry = .list p) ∧ (loads P r)[i]!.senders.testBit j then piece b (loadAt (loads P r) i j) (loads P r)[i]!.bytes else []
/-- The bytes of vector i in the message b of holder j, and those after all vectors. -/
def cutAt (P : Plan) (r j i : ℕ) (b : Bytes) : Bytes := piece b (loadAt (loads P r) i j) (loads P r)[i]!.bytes
def tailOf (P : Plan) (r j : ℕ) (b : Bytes) : Bytes := b.drop (loadAt (loads P r) (loads P r).length j)
theorem prefix_length {all : List Load} {j : ℕ} {f : ℕ → Bytes}
    (h : ∀ i < all.length, (f i).length = if all[i]!.senders.testBit j then all[i]!.bytes else 0) :
    ∀ n ≤ all.length, ((List.range n).flatMap f).length = loadAt all n j
  | 0, _ => rfl
  | n + 1, le => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, prefix_length h n (by omega), Desk.loadAt_succ le, h n le]
theorem cut_eq {all : List Load} {j : ℕ} {f : ℕ → Bytes} (h : ∀ i < all.length, (f i).length = if all[i]!.senders.testBit j then all[i]!.bytes else 0)
    (rest : Bytes) {i : ℕ} (hi : i < all.length) (s : all[i]!.senders.testBit j) :
    piece ((List.range all.length).flatMap f ++ rest) (loadAt all i j) all[i]!.bytes = f i := by
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_lt hi
  rw [e, Nat.add_right_comm, List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
    List.append_assoc, piece, List.drop_left' (prefix_length h i hi.le), List.take_left' ((h i hi).trans (if_pos s))]
theorem vectors_are (W : Words64) (B : Proof.Below) (h : FirmOk x.plan) {r} (R : Acts r x) (hd : x.done < rounds x.plan) {d ws}
    (H : HoldWords x.plan (x.done + 1) d ws) {body} (e : x.vectors ws = .ok (.ok body, z)) (rest : Bytes) : let all := loads x.plan (x.done + 1)
    (Along x z ∧ z.phase = x.phase ∧ z.tally = x.tally ∧ z.works = x.works ∧ z.lists = ownIn x.plan (x.done + 1) x.me (body ++ rest)) ∧
      body.length = loadAt all all.length x.me ∧ ∀ i < all.length, all[i]!.senders.testBit x.me →
        cutAt x.plan (x.done + 1) x.me i (body ++ rest) = x.vector ws all i ∧ Reads x.plan all[i]! (x.vector ws all i) := by
  intro all
  simp only [Member.vectors] at e
  obtain ⟨⟨need, lt⟩, e⟩ := need_bind.1 e
  split at e
  · cases halts_pure.1 e
  rename_i ow
  obtain ⟨eb, ev⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain rfl := Except.ok.inj eb
  have rd := fun i hi => vector_reads (i := i) W B h R hd need lt (fun p hp => not_not.1 fun c => ow ⟨p, hp, c⟩) H hi rfl
  have off (i) (s : ¬ all[i]!.senders.testBit x.me) : x.vector ws all i = [] := by unfold Member.vector; exact if_neg s
  have len : ∀ i < all.length, (x.vector ws all i).length = if all[i]!.senders.testBit x.me then all[i]!.bytes else 0 := fun i hi => by
    split <;> rename_i s
    exacts [(rd i hi s).1, by rw [off i s]; rfl]
  subst ev
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, List.flatMap_congr fun i hi => ?_⟩, prefix_length len _ le_rfl,
    fun i hi s => ⟨cut_eq len rest hi s, rd i hi s⟩⟩
  by_cases s : all[i]!.senders.testBit x.me
  · exact if_congr (and_iff_left s).symm (cut_eq len rest (List.mem_range.1 hi) s).symm rfl
  · exact ((ite_eq_right_iff.2 fun _ => off i s).trans (if_neg fun c => s c.2).symm)

/-! ## The tail -/
theorem forall₂_flat {α β : Type} {Q : α → β → Prop} (l : List α) (f : ℕ → List β) (h : ∀ i (hi : i < l.length), ∃ b, f i = [b] ∧ Q l[i] b) :
    List.Forall₂ Q l ((List.range l.length).flatMap f) := by
  induction l generalizing f with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨b, e, q⟩ := h 0 (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, e]
    exact .cons q (ih _ fun i hi => h (i + 1) (by simpa using hi))
theorem total_has {t l b σ} (H : Spread.Held P t l b σ) (m j gap word) : (σ.total P t m j gap word).Has t.ring 1 := by
  cases σ with
  | wide σ =>
    obtain ⟨n, σ⟩ := σ
    cases b <;> first | exact H.elim | skip
    obtain ⟨⟨a, e, rfl⟩, -⟩ := H
    rw [e]
    exact two_has _ rfl
  | _ => cases b <;> first | exact H.elim | (rw [H.1]; exact ⟨rfl, rfl⟩)
theorem sums_each (h : FirmOk x.plan) (held : ∀ u ∈ x.works, ∃ a, IsWork x.plan a u) {c w s} (hc : c < (tallies x.plan).length)
    (e : x.sums aes k c w = .ok s) : Each (ringsOf x.plan c) s.1 := by
  simp only [Member.sums] at e
  obtain ⟨⟨-, g⟩, e⟩ := need_bind.1 e
  rw [← halts_pure.1 e]
  refine forall₂_flat _ _ fun i hi => ?_
  obtain ⟨⟨u, eu, -⟩, -⟩ := g i hi
  obtain ⟨hu, q⟩ := List.mem_filter.1 (eu ▸ List.mem_singleton_self u)
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true q
  obtain ⟨a, -, -, -, -, H⟩ := held u hu
  refine ⟨_, by rw [eu]; rfl, tally_free (tally_rings h hc) (List.getElem_mem hi), ?_⟩
  rw [ring_at hi]
  exact total_has H ..
theorem secret_length (x : Member) (n : ℕ) : (x.secret n).length = 32 := by simp [Member.secret, short]
/-- The name of check c in the batch or run with this name. -/
def labelAt (P : Plan) (rid : Bytes) (c : ℕ) : Bytes := tallyName rid (tallies P)[c]!.«name».val c
/-- What follows the places of round r, and the open tally before and after it. -/
def Tails (P : Plan) (rid g : Bytes) (me r : ℕ) (rest : Bytes) (old t : Option Tally) : Prop :=
  (∀ c ∈ commitIn P r, ∃ entry, entryOf (ringsOf P c) entry ≠ none ∧ rest = commitOf (labelAt P rid c) g me entry ∧
    t = some ⟨labelAt P rid c, g, entry, none, false⟩) ∧
  ((revealIn P r).isSome → ∃ p ∈ old, rest = p.entry ∧ t = some { p with revealed := true }) ∧
  (commitIn P r = none → revealIn P r = none → rest = [])
theorem tail_is (h : FirmOk x.plan) (held : ∀ u ∈ x.works, ∃ a, IsWork x.plan a u) {r w rest} (e : x.tail aes k r w = .ok (.ok rest, z)) :
    (Along x z ∧ z.phase = x.phase ∧ z.lists = x.lists) ∧ Tails x.plan x.rid x.g x.me r rest x.tally z.tally := by
  simp only [Member.tail] at e
  obtain ⟨a, e1, e⟩ := halts_bind.1 e
  replace e := halts_pure.1 e
  cases ec : commitIn x.plan r with
  | none =>
    rw [ec] at e1
    obtain rfl := halts_pure.1 e1
    split at e <;> rename_i c
    · unfold Member.reveal at e
      split at e
      · split at e <;> cases e
        exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, by simp [ec], fun _ => ⟨_, ‹_›, rfl, rfl⟩, fun _ q => by simp [q] at c⟩
      · cases e
    · cases e
      exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, by simp [ec], fun q => absurd q c, fun _ _ => rfl⟩
  | some c =>
    rw [ec] at e1
    obtain ⟨s, e2, e1⟩ := halts_bind.1 e1
    obtain rfl := halts_pure.1 e1
    have no : ¬ (revealIn x.plan r).isSome := fun q => by
      obtain ⟨d, q⟩ := Option.isSome_iff_exists.1 q
      rw [(Desk.revealIn_some h q).2.2] at ec; cases ec
    rw [if_neg no] at e
    cases e
    have each := sums_each h held (commit_lt ec) e2
    have pub : s.2.mem.publics = x.mem.publics := by
      simp only [Member.sums] at e2
      rw [← halts_pure.1 (need_bind.1 e2).2]
      dsimp only
      split <;> rfl
    have ks := sums_keeps e2
    generalize s.2 = u at ks pub
    generalize u.mem = m, u.works = l at ks pub
    subst ks
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, pub⟩, rfl, rfl⟩, fun d q => ?_, fun q => absurd q no, by simp [ec]⟩
    obtain rfl : c = d := Option.some.inj (ec.symm.trans q)
    exact ⟨_, by rw [entry_opens each (secret_length _ _)]; nofun, rfl, rfl⟩

/-! ## The whole message -/
/-- y has sent the message out in the round after the state x. -/
structure Sent (x y : Member) (out : Bytes) : Prop where
  round : x.done < rounds x.plan
  same : Along x y
  phase : y.stage = .Sent ∧ if (revealIn x.plan (x.done + 1)).isSome ∧ IsAudit x.plan then y.phase = .Closed else y.phase = .Working
  room : loadAt (loads x.plan (x.done + 1)) (loads x.plan (x.done + 1)).length x.me ≤ out.length
  reads : ∀ i < (loads x.plan (x.done + 1)).length, (loads x.plan (x.done + 1))[i]!.senders.testBit x.me →
    Reads x.plan (loads x.plan (x.done + 1))[i]! (cutAt x.plan (x.done + 1) x.me i out)
  lists : y.lists = ownIn x.plan (x.done + 1) x.me out
  note : x.plan.run = false → x.done = 0 → ∀ i < (loads x.plan 1).length, ∀ p, (loads x.plan 1)[i]!.carry = .list p →
    (loads x.plan 1)[i]!.senders.testBit x.me → IsLock (step x.plan p) → cutAt x.plan 1 x.me i out = encode (deg x.plan) .Bit (x.mem.handed p)
  tail : ∃ t, Tails x.plan x.rid x.g x.me (x.done + 1) (tailOf x.plan (x.done + 1) x.me out) x.tally t ∧ (y.phase = .Working → y.tally = t)
theorem round_sent (W : Words64) (B : Proof.Below) {X : Ext} (A : Aes X aes) (E : Either k) (G : Good x) {r} (R : Acts r x) (fit : x.On k)
    (n : x.now = .Working) {out} (e : x.round aes k = .ok (.ok out, z)) : Sent x z out := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have h := G.1.1
  simp only [Member.round] at e
  split at e
  · cases halts_pure.1 e
  have hd : x.done < rounds x.plan := by omega
  rw [ite_bind, if_neg ((G.2 ns).2.2 ph).1] at e
  obtain ⟨⟨_ | _, u⟩, e1, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨⟨o, r1⟩, -, E1⟩ := spec_imp_exists (prepare_spec others B W h R e1)
  have R1 : Acts r1 u := by cases o; exacts [E1.2, E1.elim]
  clear E1
  obtain ⟨K1, p1, t1, hand⟩ := prepared G n e1
  obtain ⟨⟨_ | body, v⟩, e2, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨⟨_ | rest, t⟩, e3, e⟩ := halts_bind.1 e
  · cases halts_pure.1 e
  obtain ⟨eo, ez⟩ := Prod.mk.inj (halts_pure.1 e)
  obtain rfl := Except.ok.inj eo
  dsimp only at ez e2 e3
  clear e
  have small := h.kind.2.2.2.2.2
  have en := word_val (n := x.done + 1) (by omega)
  obtain ⟨d, -, H⟩ := spec_imp_exists (words_spec B W A h R E fit (Build.word (x.done + 1)) (by omega) (by omega) (worded_pos W h (by omega)))
  rw [en] at H
  replace H : HoldWords x.plan (x.done + 1) d.val (x.words aes k (x.done + 1)) := fun i hi =>
    have li : i < d.val.length := by rw [H.1, asks, List.length_append]; omega
    ⟨li, by simpa [getElem!_pos d.val i li] using H.2.2.1 i hi⟩
  generalize x.words aes k (x.done + 1) = ws at *
  have a := K1
  obtain ⟨a1, a2, -, -, a5, -⟩ := a
  obtain ⟨⟨K2, p2, t2, w2, l2⟩, all, cut⟩ := vectors_are W B (a1 ▸ h) R1 (a1 ▸ a5 ▸ hd) (a1 ▸ a5 ▸ H) e2 rest
  obtain ⟨⟨s, -, S⟩, -⟩ := R1.firm
  have K := K1.trans K2
  obtain ⟨⟨K3, p3, l3⟩, T⟩ := tail_is (K.1 ▸ h) (fun u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (w2 ▸ hu)
    rw [K2.1]
    exact ⟨_, (List.forall₂_iff_get.1 S.works).2 i (S.works.length_eq ▸ hi) hi⟩) e3
  rw [K.1, K.2.1, K.2.2.1, K.2.2.2.1, t2, t1] at T
  rw [a1, a2, a5] at all cut l2
  have pt : t.phase = .Working := p3.trans (p2.trans (p1.trans ph))
  have cl : ∀ a : Member, a.stage = .Sent → a.phase = .Working → a.close = { a with phase := .Closed, tally := none, works := [] } :=
    fun a p q => if_pos (by simp [Member.now, p, q])
  refine ⟨hd, ?_, ?_, by rw [List.length_append, all]; omega, fun i hi s => (cut i hi s).1 ▸ (cut i hi s).2, ?_, fun b d i hi p c s lock => ?_,
    t.tally, by rw [tailOf, List.drop_left' all]; exact T, ?_⟩
  · rw [← ez]; split
    · rw [cl _ (by rfl) (by exact pt)]; exact K.trans K3
    · exact K.trans K3
  · rw [← ez]; split
    · rw [cl _ (by rfl) (by exact pt)]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, pt⟩
  · rw [← ez]; split
    · rw [cl _ (by rfl) (by exact pt)]; exact l3.trans l2
    · exact l3.trans l2
  · rw [d] at cut
    obtain ⟨j, q⟩ := lock.2
    obtain ⟨-, _, ew⟩ := Message.of_one (Desk.load_mem hi) (show p ∈ Message.one _ by rw [Message.one, c]; exact List.mem_singleton_self p)
    rw [(cut i hi s).1, ← hand b d]
    simp only [Member.vector, a1, a2, s, if_true, c, Party.part, q,
      show (loads x.plan 1)[i]!.ring = .Bit from (ew ▸ Message.single_fields.1).trans lock.1]
  · rw [← ez]; split
    · rw [cl _ (by rfl) (by exact pt)]; nofun
    · exact fun _ => rfl

end Refine.SeedEngineFirm.Honest.Pair
