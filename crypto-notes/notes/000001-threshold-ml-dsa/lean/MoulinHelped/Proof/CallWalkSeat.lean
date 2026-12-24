import MoulinHelped.Proof.CallWalkGather
import MoulinHelped.Proof.CallWalkTake
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup} {k : Kit G} {g : Fix'} {z z' : St G} {l l' : Link G} {s s' : HiddenStore G} {t : Task G} {h : RoundLog G} {j : Party G}

abbrev Flown (G : Setup) := Link G × (Party G → Parts G) × View G × Broadcast G
def gots (h : RoundLog G) : List (Got G) := h.map fun y => (y.2.2.2, y.2.2.2.list)
def handOf (y : Flown G) (i : Party G) : Bool → Party G → Vals := let l := { y.1 with party := i }
  l.received ((l.cut y.2.2.1.common (y.2.2.1.own i)).getD ⟨[], []⟩)
def handedAt (t : Task G) (h : RoundLog G) (i : Party G) : Bool → Party G → Vals := h.zipIdx.foldl (fun x y => t.receives y.2 x (handOf y.1 i)) 0
def Has (t : Task G) (j : Party G) (n : ℕ) (own : Private G × (ℕ → Pair)) (o : PartyState G) : Prop :=
  (∀ i ∈ t.partners j, ∀ x ∈ own.1.named i, ∀ u ≠ Use.online, x.1 u = (o.streams i).1 u ∧ x.2 u = (o.streams i).2 u) ∧
    (∀ b i e, Filled t j n b i e → own.1.received b i e = o.received b i e) ∧ (2 ≤ n → ∀ c < t.candidates, j ∈ t.rounders → own.2 c = o.dither c)
theorem Filled.mono {n n' b i e} (u : Filled t j n b i e) (le : n ≤ n') : Filled t j n' b i e := by
  unfold Filled at u ⊢; split_ifs at u ⊢
  exacts [u.trans le, ⟨u.1, u.2.trans_le (sum_le_sum_of_subset (range_mono (by omega)))⟩]
theorem Has.mono {n n' own o} (u : Has t j n' own o) (le : n ≤ n') : Has t j n own o :=
  ⟨u.1, fun b i e f => u.2.1 b i e (f.mono le), fun two => u.2.2 (two.trans le)⟩
theorem hands_filled {n b i e} (u : Filled t j n b i e) (x y) : t.receives n x y b i e = x b i e := by
  unfold Filled at u; unfold Task.receives; split_ifs at u ⊢ with k0 n1
  exacts [by omega, rfl, if_neg fun v => absurd u.2 (not_lt.2 v.1)]
theorem handedAt_append (y : Flown G) (i) : handedAt t (h ++ [y]) i = t.receives h.length (handedAt t h i) (handOf y i) := by
  simp [handedAt, List.zipIdx_append]
variable (g t h j) in
def Hist (B : Link G) (own : Private G × (ℕ → Pair)) (s : HiddenStore G) : Prop := ∀ (n : ℕ) y, h[n]? = some y → ∃ (l : Link G) (b : Message G),
  l.party = j ∧ l.task = t ∧ l.n = n ∧ l.fields = t.rounds.getD n [] ∧ l.nonce = B.nonce ∧ l.seeds = B.seeds ∧
  (n ≠ 0 → l.runs = B.runs ∧ l.sid = B.sid) ∧ Wrote g s l b (y.2.1 j) ∧
  (n ≠ 0 → ∃ m f, (t.plan.party t j).after (gots (h.take n)) = .send m f ∧ ∀ o, Has t j n own o → b = m.body o)
variable (g t h j) in
def Waits (l : Link G) (z : St G) : Prop := l.runBelow = .inl l.first ∧ (l.live = 0 ∧ l.picks = []) ∧ ∃ a ∈ (wd z.2).runs[l.first]?, a.party = j ∧ a.transcript.task = t ∧
  a.transcript.past.reverse.drop 1 = (h.map (·.2.2.2)).drop 1 ∧ a.transcript.past.length = h.length ∧
  (∃ m f, a.wait = some f ∧ a.log.head? = some (m, l.last) ∧ (t.plan.party t j).after (gots h) = .send m f ∧ (∃ o, l.last = m.body o) ∧
    (h ≠ [] → ∀ o, Has t j h.length a.own o → l.last = m.body o)) ∧ (1 ≤ h.length → Arcs g (sh z.2) l a.own.1.named) ∧
  ((2 ≤ h.length → Diths g (sh z.2) l a.own.2) ∧ a.own.1.received = handedAt t h j) ∧ Hist g t h j l a.own (sh z.2)
theorem Hist.later {B own} (u : Hist g t h j B own s) (e : Later g s s') : Hist g t h j B own s' := fun n y hy => by
  obtain ⟨l, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := u n y hy
  exact ⟨l, b, a1, a2, a3, a4, a5, a6, a7, a8.later e, a9⟩
theorem Waits.keep {c} (u : Waits g t h j l z) (at' : z.1.links[c]? = some l) (e : Grown g z z') (sp : Spared c z z') : Waits g t h j l z' := by
  obtain ⟨a1, a2, a, ha, b1, b2, b3, b4, b5, b6, b7, b8⟩ := u
  have := (sp l at').2; rw [a1] at this
  exact ⟨a1, a2, a, this.trans ha, b1, b2, b3, b4, b5, fun n => (b6 n).later e.later, ⟨fun n => (b7.1 n).later e.later, b7.2⟩, b8.later e.later⟩
theorem gots_length : (gots h).length = h.length := List.length_map ..
theorem gots_eq : gots h = Packed.heardOf (h.map (·.2.2.2)) := by simp [gots, Packed.heardOf]
theorem gots_append (y : Flown G) : gots (h ++ [y]) = gots h ++ [(y.2.2.2, y.2.2.2.list)] := by simp [gots]
theorem Hist.push {own} {y : Flown G} (u : Hist g t h j l own s) (a1 : l.party = j) (a2 : l.task = t) (a3 : l.n = h.length) (a4 : l.attempts = 0)
    (w : Wrote g s l l.last (y.2.1 j)) {m f} (fly : (t.plan.party t j).after (gots h) = .send m f)
    (has : h ≠ [] → ∀ o, Has t j h.length own o → l.last = m.body o) : Hist g t (h ++ [y]) j l own s := fun n y' hy => by
  rcases lt_or_ge n h.length with lt | ge
  · rw [List.getElem?_append_left lt] at hy; rw [List.take_append_of_le_length lt.le]; exact u n y' hy
  · have e : n = h.length := by have := (List.getElem?_eq_some_iff.1 hy).1; simp at this; omega
    subst e
    rw [List.getElem?_concat_length] at hy; cases hy
    exact ⟨l, l.last, a1, a2, a3, by rw [Link.fields, if_pos a4, a2, a3], rfl, rfl, fun _ => ⟨rfl, rfl⟩, w,
      fun n => ⟨m, f, by rwa [List.take_left'  rfl], has fun e => n (by simp [e])⟩⟩

theorem fields_early (u : Like l l') (h0 : l.attempts = 0) : l'.fields = l.fields := by
  rw [Link.fields, Link.fields, u.tries, u.t, u.n, if_pos h0, if_pos h0]
theorem batch_fields (b : Batch l.task) (h0 : l.attempts = 0) : ∀ f ∈ l.fields, match f with
    | .echo name _ to' .. => to' = l.task.afterCommit.partyList ∧ (name = "locked" → l.n = lockAt l.task) | .word n => n = 64 ∧ (l.n = 1 ∨ l.n = 2)
    | .image n => n = 1536 * l.task.attempts ∧ l.n = (if l.task.slots = 0 then 3 else 6) | .clear n => n = l.task.slots * Packed.openedIn l.task 11 ∧ l.n = 10
    | .batched .. => l.n = 17 ∧ l.task.slots = 0 | _ => True := by
  obtain ⟨S, key, ⟨K, k, w, T⟩, e⟩ := b.form
  rw [Link.fields, if_pos h0, e]
  generalize l.n = n
  intro f hf
  rcases lt_or_ge n 20 with lt | ge <;> rcases k with _ | k
  · interval_cases n <;> simp [Task.rounds, checkRounds] at hf <;> rcases hf with rfl | rfl | rfl | rfl <;> simp [Task.attempts, lockAt] <;> rfl
  · interval_cases n <;> simp [Task.rounds] at hf <;> rcases hf with rfl | rfl | rfl | rfl <;> simp [Task.attempts, lockAt] <;> rfl
  · rw [List.getD_eq_default _ _ (by simpa [Task.rounds, checkRounds] using ge)] at hf; cases hf
  · rw [List.getD_eq_default _ _ (by simp [Task.rounds]; omega)] at hf; cases hf

def Parted (t : Task G) (l : Link G) : Prop := l.party ∉ t.holders ∧ l.n = lockAt t
theorem put_open (b : Batch l.task) (h0 : l.attempts = 0) (hs : l.fast = false) (hn : l.n < 19) (hj : l.party ∈ l.task.parties) (x) :
    (putLink l x).isOpen ∨ Parted l.task (putLink l x) := by
  refine or_iff_not_imp_right.2 fun n => ?_
  simp only [putLink, Bool.not_eq_true', List.any_eq_false]
  intro f hf
  have := batch_fields b h0 f hf
  cases f <;> try (simp [h0]; done)
  case echo =>
    simp only [decide_eq_true_eq, this.1, mem_olds, Task.after_old]
    rintro ⟨a, k0 | e⟩
    exacts [a (Task.holders_plain k0 ▸ hj), n ⟨a, this.2 e⟩]
  case sum => simp [hs, b.old.new, show l.n ≠ 19 by omega]

theorem Like.put (u : Like l l') (b) : Like l (putLink l' b) := ⟨u.t, u.parts, u.rid, u.dg, u.nu, u.audited, u.n, u.start, u.tries, u.short⟩
theorem Kin.put (u : Kin l l') (b) : Kin l (putLink l' b) := ⟨u.seat, u.first, u.keys, u.nonce, u.seeds, u.runs⟩

def ownAfter (a : PrepRun G) (p : Private G) (d : ℕ → Pair) : Private G × (ℕ → Pair) := let n := a.transcript.past.length
  (⟨if n = 0 then p.named else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2)
theorem reply_fly {w w' : GameState G} {e r p d v a m f said} (ha : w.1.runs[e]? = some a) (hu : a.heard r p = some (.inr (.send m f)))
    (mv : Keep.Moves g (.reply e r p d v) w said w') : ∃ (a' : PrepRun G) (x : World G) (a₀ : PrepRun G), a₀.own = ownAfter a p d ∧
      said = .sent (m.body (x.own a₀)) ∧ w'.2 = w.2 ∧ w'.1.runs[e]? = some a' ∧ a'.party = a.party ∧ a'.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ ∧
      a'.own = ownAfter a p d ∧ a'.wait = some f ∧ a'.log.head? = some (m, m.body (x.own a₀)) := by
  obtain ⟨w, s⟩ := w
  simp only [Keep.Moves, StepCall.answer, show w.runs[e]? = some a from ha, hu] at mv
  cases (PMF.mem_support_pure_iff ..).1 mv
  exact ⟨_, _, _, rfl, rfl, rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, rfl, rfl, rfl, rfl, rfl⟩
theorem reply_blame {w w' : GameState G} {e r p d v a i said} (ha : w.1.runs[e]? = some a) (hu : a.heard r p = some (.inl (.complaint i)))
    (mv : Keep.Moves g (.reply e r p d v) w said w') : said = .complaint i := by
  obtain ⟨w, s⟩ := w
  simp only [Keep.Moves, StepCall.answer, show w.runs[e]? = some a from ha, hu] at mv
  cases (PMF.mem_support_pure_iff ..).1 mv
  rfl
theorem first_blind {m f} (e : (t.plan.party t j).after [] = .send m f) (r l r' l') : f r l = f r' l' := by
  rw [PartySteps.after_nil] at e; cases e; rfl
variable (g) in
structure Holding (t : Task G) (h : RoundLog G) (y : Flown G) (word : Bytes) : Prop where
  (task : y.1.task = t) (seat : y.1.party ∈ t.parties) (n : y.1.n = h.length) (tries : y.1.attempts = 0) (start : y.1.start = 0) (live : y.1.live = 0)
  (last : y.1.last = {}) (nu : 2 ≤ h.length → y.1.ditherSalt ≠ []) (fitted : Fitted y.1 y.2.1) (fits : WordFits y.1 word)
  (view : ∃ given, y.2.2.1 = formReply y.1 y.2.1 word given) (heard : y.2.2.2 = heardAs g y.1 (cutOf y.1 y.2.2.1) y.2.2.1.common noWires)
  (audited : ∀ c ∈ y.1.audited, c < t.candidates)
abbrev Flown.next (g : Fix') (y : Flown G) : Link G := Road.next g y.1 (cutOf y.1 y.2.2.1) y.2.2.1.common
variable (g t h j) in
def Sent' (l : Link G) (c : ℕ) (w : Option Bytes) (l' : Link G) (z : St G) : Prop := ∃ p, w = some (flat p) ∧ z.1.links[c]? = some l' ∧
  (l'.isOpen ∨ Parted t l') ∧ l'.party = j ∧ Like l l' ∧ Wrote g (sh z.2) l' l'.last p ∧ Waits g t h j l' z
theorem Sent'.keep {c w} (u : Sent' g t h j l c w l' z) (e : Grown g z z') (sp : Spared c z z') : Sent' g t h j l c w l' z' := by
  obtain ⟨p, a1, a2, a3, a4, a5, a6, a7⟩ := u
  exact ⟨p, a1, (sp _ a2).1, a3, a4, a5, a6.later e.later, a7.keep a2 e sp⟩
theorem seat_step (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (gr : Grown g z z') (b : Batch t) {y : Flown G} {word L c w i m₁ f₁}
    (H : Holding g t h y word) (W : Written g y.1 y.2.1 L z) (hj : j ∈ t.parties \ G.corrupt) (at' : z.1.links[c]? = some (L j)) (op : (L j).isOpen)
    (u : Waits g t h j (L j) z) (fly : (t.plan.party t i).after (gots (h ++ [y])) = .send m₁ f₁)
    (mk : Makes k g (.reply c y.2.2.1.common (y.2.2.1.own j)) z w z') :
    Blames t j w ∨ ∃ l', Kin (L j) l' ∧ Sent' g t (h ++ [y]) j (y.next g) c w l' z' := by
  obtain ⟨l, M, v, r⟩ := y
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨given, h11⟩, h12, -⟩ := H
  dsimp only [Flown.next] at *
  subst h1 h11 h12
  have fl := F.staged G _ ok.1 b
  have hjo := (mem_sdiff.1 hj).1
  obtain ⟨w1, w2, w3, w4⟩ := W.wrote j hj
  obtain ⟨u1, u2, a, ha, u3, u4, u5, u6, ⟨m, f, v1, v2, v3, ⟨o₀, v4⟩, v5⟩, u7, u8, u9⟩ := u
  have sp := fl.fly j _ m f (gots_eq ▸ v3)
  rw [List.length_map] at sp
  obtain ⟨ps, bad, l', said, c1, c2, c3, c4, c5, -, -, c6, c7, c8, -, c9⟩ := takes F ok law hz b h2 (fun _ => h4) (.inl h4) h9 h10 W
    (fun name x e => by
      have := batch_fields b h4 (.batched name x) (by simp [e]); have s := sp.2.1
      rw [lockAt, if_pos this.2] at s; omega) hj at' op mk
  rw [deposits_none fun u => by have := sp.2.1; have : l.n + 1 = 19 := u.1; unfold lockAt at *; split_ifs at * <;> omega] at c9
  rw [u1] at c6
  obtain ⟨named, d, x, mv, arcs, dith⟩ := c6
  have like := heardAs_like (g := g) (cs := (cutOf l (formReply l M word given)).cs) (ps := (cutOf l (formReply l M word given)).ps) (ps' := ps)
    (common := (formReply l M word given).common) w2 noWires z.1
  generalize hr : heardAs g (L j) ⟨(cutOf l (formReply l M word given)).cs, ps⟩ _ z.1 = r' at *
  generalize hr₀ : heardAs g l (cutOf l (formReply l M word given)) _ noWires = r at *
  rcases heard_cases (r := r') (p := ⟨named, (L j).received ⟨(cutOf l (formReply l M word given)).cs, ps⟩, bad⟩) v1 v2 (fun ls => by
      obtain ⟨X, x1, x2, x3, x4⟩ := F.listsFit G _ j _ _ f ok.1 b hjo (gots_eq ▸ v3) ls
      rw [sp.1, if_neg Bool.false_ne_true, u3, c5 X (by rwa [Link.fields, if_pos h4, h3, ← List.length_map]) x2 x3, v4, x4]) with hu | ⟨i', hi', hu⟩
  swap
  · cases reply_blame ha hu mv
    exact .inl ⟨i', c2 hi', c9.2.trans (by rw [moved_number b c3])⟩
  have go : f r' r'.list = (l.task.plan.party l.task j).after (gots (h ++ [(l, M, formReply l M word given, r)])) := by
    rw [gots_append, PartySteps.after_append, v3, PartySteps.after_fly_cons, PartySteps.after_nil]
    by_cases n : l.n = 0
    · obtain rfl := List.length_eq_zero_iff.1 (h3.symm.trans n); exact first_blind v3 ..
    · rw [like.2 n]
  obtain ⟨m', f', fly'⟩ := fl.same i j _ _ _ (gots_eq ▸ fly)
  rw [← gots_eq] at fly'
  rw [sp.1, if_neg Bool.false_ne_true, go, fly'] at hu
  obtain ⟨a', X, a₀, e0, rfl, e1, e2, e3, e4, e5, e6, e7⟩ := reply_fly ha hu mv
  replace c3 := (moved_still (congrArg (·.runs.length) e1)).trans c3
  obtain ⟨p1, p, p2, p3⟩ := c9
  have t' : l'.task = l.task := c3.t
  rw [← t'] at arcs dith
  have at₁ : l'.runBelow = .inl l'.first := by rw [c7, c4.first]; simp [Keep.moved, e1, u1]
  have runs (n : h ≠ []) : l'.runs = (L j).runs ∧ l'.sid = (L j).sid := by
    have n' : l.n ≠ 0 := by rw [h3]; simpa using n
    exact ⟨c4.runs (w2.n ▸ n'), c3.rid.trans (by simp [next, took, n', w2.rid])⟩
  have arcs' : Arcs g (sh z'.2) l' (ownAfter a ⟨named, (L j).received ⟨(cutOf l (formReply l M word given)).cs, ps⟩, bad⟩ d).1.named := by
    by_cases n : h = []
    · subst n; simpa [ownAfter, u6] using arcs h3
    · have := (u7 (List.length_pos_iff.2 n)).later gr.later
      simp only [ownAfter, u6, List.length_eq_zero_iff, n, if_false]
      simpa only [Arcs, Arced, Link.streamId, t', c4.seat, (runs n).1, w2.t] using this
  have sj : (L j).fast = false := by
    have r := (hz.1.2 (L j) (List.mem_of_getElem? at')).2
    rw [u1] at r
    exact r.2.1.1.2
  have hs : l'.fast = false := c3.short.trans (w2.short.symm.trans sj)
  have hn : l'.n < 19 := by
    have := sp.2.1; rw [c3.n]; show l.n + 1 < 19; unfold lockAt at this; split_ifs at this <;> omega
  refine .inr ⟨_, c4.put _, p, p3, p1, t' ▸ put_open (t' ▸ b) (c3.tries.trans h4) hs hn (by rw [t', c4.seat, w1]; exact hjo) _,
    c4.seat.trans w1, c3.put _, p2, at₁, ⟨by rw [show (putLink l' _).live = l'.live from rfl, c8.1]; simp [Keep.moved, e1, u1, u2.1],
      c8.2.trans (pickedAt_left at₁ _)⟩,
    a', by rw [show (putLink l' _).first = l'.first from rfl, c4.first]; exact e2, e3.trans u3, by rw [e4]; exact u4, ?_, by simp [e4, u6],
    ⟨_, f', e6, e7, fly', ⟨_, rfl⟩, fun _ o has => F.blind G _ j _ _ _ _ _ ok.1 b hjo (gots_eq ▸ fly')
      ⟨fun i hi u hu => ?_, fun q i e fd => ?_, fun two c hc hr => ?_⟩⟩, fun _ => e5 ▸ arcs', ⟨fun n => ?_, ?_⟩, ?_⟩
  · rw [e4, List.reverse_cons, List.map_append]
    by_cases n : h = []
    · subst n; simp [List.length_eq_zero_iff.1 u6]
    · have n' := List.length_pos_iff.2 n
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_append_of_le_length (by simp; omega), u5, like.2 (by omega)]; rfl
  · obtain ⟨q, q1, -⟩ := arcs' i (by rwa [t', c4.seat, w1])
    simpa only [World.own, e0, q1, Option.getD_some] using has.1 i hi q (e5 ▸ q1) u hu
  · exact (congrArg (·.1.received q i e) (e0.trans e5.symm)).trans (has.2.1 q i e (by simpa using fd))
  · exact (congrFun (congrArg (·.2) (e0.trans e5.symm)) c).trans (has.2.2 (by simpa using two) c hc hr)
  · rw [e5]
    by_cases n1 : h.length = 1
    · simp only [ownAfter, u6, n1, if_true]; exact dith (h3.trans n1)
    · have n2 : 2 ≤ h.length := by simp at n; omega
      have ne : h ≠ [] := fun e => by simp [e] at n2
      simp only [ownAfter, u6, n1, if_false]
      have nu : l'.ditherSalt = (L j).ditherSalt := c3.nu.trans (by simp [next, took, h3, n1, w2.nu])
      simpa only [Diths, Link.dither, putLink, t', c4.seat, c4.seeds, (runs ne).2, nu, w2.t] using (u8.1 n2).later gr.later
  · have cut : Link.cut { l with party := j } (formReply l M word given).common ((formReply l M word given).own j) =
        some ⟨(cutOf l (formReply l M word given)).cs, ps⟩ := by
      rw [← c1]; unfold Link.cut; rw [w3, w2.t, w1]; rfl
    rw [e5, handedAt_append, ← u8.2]
    simp only [ownAfter, u6, u4, handOf, cut, Option.getD_some]
    by_cases k0 : l.task.slots = 0
    · rw [Task.hands_plain k0, Task.hands_plain k0]
      split_ifs with n1
      swap; · rfl
      funext q i
      simp only [Link.received, w1, w2.t, h7, v4, sp.2.2.2 k0 n1]
    · congr 1; funext q i; simp only [Link.received, w1, w2.t, k0, ne_eq, not_false_eq_true, if_true]
  · intro n q hq
    obtain ⟨l₁, b₁, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := (u9.push (y := (l, M, formReply l M word given, r)) w1 w2.t (w2.n.trans h3)
      (w2.tries.trans h4) w4 v3 v5) n q hq
    have lt := (List.getElem?_eq_some_iff.1 hq).1
    rw [List.length_append, List.length_singleton] at lt
    have ne (n0 : n ≠ 0) : h ≠ [] := fun e => by simp [e] at lt; omega
    refine ⟨l₁, b₁, a1, a2, a3, a4, a5.trans c4.nonce.symm, a6.trans c4.seeds.symm, fun n0 =>
      ⟨(a7 n0).1.trans (runs (ne n0)).1.symm, (a7 n0).2.trans (runs (ne n0)).2.symm⟩, a8.later gr.later, fun n0 => ?_⟩
    obtain ⟨m₂, f₂, y1, y2⟩ := a9 n0
    refine ⟨m₂, f₂, y1, fun o has => y2 o ?_⟩
    have h0 : h.length ≠ 0 := by simpa using ne n0
    rw [e5] at has
    refine ⟨by simpa [ownAfter, u6, h0] using has.1, fun q i e fd => ?_, fun two => ?_⟩
    · rw [← has.2.1 q i e fd]; simp only [ownAfter, u6, u4]; exact (hands_filled (fd.mono (by omega)) ..).symm
    · simpa [ownAfter, u6, show h.length ≠ 1 by omega] using has.2.2 two
end MoulinHelped.ByteBlame.Road
