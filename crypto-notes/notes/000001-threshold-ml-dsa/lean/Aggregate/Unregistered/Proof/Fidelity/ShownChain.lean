import Aggregate.Circuit.Proof.Fidelity.ShownPath
import Aggregate.Circuit.Proof.Fidelity.ShownTree
import Aggregate.Unregistered.Statement.Fidelity.Fold
import Aggregate.Unregistered.Statement.Fidelity.Shown
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Any Aggregate.Iop.InnerGame.Any Compressed

open Classical Finset
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.Fidelity.Shown.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.WalkGame hiding entries
open Aggregate.Iop.Fidelity.Ran (num e4 entries started)
open Aggregate.Iop.Fidelity.Ran.Any (sizes Forces)
open Aggregate.Iop.InnerGame (Labels proofTree)
open Aggregate.Iop.InnerGame.Any (Head Reader IsC0 trees reading wordOfCell boundaryAt firstBoundary)
open Aggregate.Iop.FoldGame.Any (caps foldGame foldFrame muWords Tested)
open Aggregate.Iop.Events (Hashed digOf)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

def Spread {T : Sorts} (ts : List (Shape T)) (all : ℕ) : Prop :=
  (∃ t₀ t₁ rest, ts = t₀ :: t₁ :: rest ∧ t₀.round = 0 ∧ t₀.first = 0 ∧ t₁.round = 0 ∧
    t₁.first = 2 ^ t₀.capLog ∧ (∀ t ∈ rest, t.first = 0 ∧ 0 < t.round ∧ t.round < all) ∧
    (rest.map Shape.round).Nodup) ∧ ∀ t ∈ ts, ∀ a ∈ t.steps, a ≤ 2

theorem boundaryAt_mono (Z : Digested) {l l' : ℕ} (h : l ≤ l') :
    boundaryAt Z l ≤ boundaryAt Z l' := by
  unfold boundaryAt
  apply Nat.add_le_add_left
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem boundaryAt_lt (Z : Digested) {l l' : ℕ} (h : l < l') (hl : l < Z.pins.levels.length) :
    boundaryAt Z l < boundaryAt Z l' := by
  unfold boundaryAt
  apply Nat.add_lt_add_left
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show l + d + 1 = l + (d + 1) by omega, List.take_add, List.map_append, List.sum_append]
  apply Nat.lt_add_of_pos_right
  have hne : (List.take (d + 1) (List.drop l Z.pins.levels)) ≠ [] := by
    simp only [ne_eq, List.take_eq_nil_iff, List.drop_eq_nil_iff, not_or]; omega
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]; simp

theorem spread {T : Sorts} (b : Labels T) (Z : Digested) : Spread (trees b Z) (innerRounds Z) := by
  have hfb : 2 * Z.pins.n + 12 < firstBoundary Z := by unfold firstBoundary; omega
  have hb0 : firstBoundary Z = boundaryAt Z 0 := by simp [boundaryAt]
  have hend : ∀ l ≤ Z.pins.levels.length, boundaryAt Z l < innerRounds Z := fun l hl => by
    unfold innerRounds
    have := boundaryAt_mono Z hl
    omega
  have hlow : ∀ l, 2 * Z.pins.n + 12 < boundaryAt Z l := fun l =>
    hfb.trans_le (hb0 ▸ boundaryAt_mono Z (Nat.zero_le l))
  have hidx : ∀ x ∈ (Z.pins.levels.zip (Z.pins.bounds.filterMap Boundary.next)).zipIdx,
      x.2 < Z.pins.levels.length := fun x hx => by
    have := List.snd_lt_of_mem_zipIdx hx
    simp only [List.length_zip] at this
    omega
  have h0 := (hlow 0).trans (hend 0 (Nat.zero_le _))
  refine ⟨⟨_, _, proofTree b (Z.pins.n + 4) 0 Z.pins.c₁ Z.M.ids₂.card ::
    proofTree b (2 * Z.pins.n + 12) 0 Z.pins.c₁ Z.M.ids₃.card ::
    (Z.pins.levels.zip (Z.pins.bounds.filterMap Boundary.next)).zipIdx.map fun x =>
      proofTree b (boundaryAt Z x.2) 0 x.1.2 (4 * 2 ^ x.1.1.fold), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | rfl | ⟨x, hx, rfl⟩
    · exact ⟨rfl, by simp only [proofTree]; omega, by simp only [proofTree]; omega⟩
    · exact ⟨rfl, by simp only [proofTree]; omega, h0⟩
    · exact ⟨rfl, (Nat.zero_le _).trans_lt (hlow x.2), hend _ (hidx x hx).le⟩
  · have e : ∀ l : List ((Level × Code) × ℕ), (l.map fun x =>
        proofTree b (boundaryAt Z x.2) 0 x.1.2 (4 * 2 ^ x.1.1.fold)).map Shape.round =
        (l.map Prod.snd).map (boundaryAt Z) := fun l => by simp [proofTree]
    rw [List.map_cons, List.map_cons, e, List.zipIdx_map_snd]
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ?_⟩⟩
    · simp only [proofTree, List.mem_cons, List.mem_map]
      rintro (h | ⟨l, -, h⟩)
      · omega
      · have := hlow l; omega
    · simp only [proofTree, List.mem_map]
      rintro ⟨l, -, h⟩
      have := hlow l; omega
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (List.nodup_range' ..)
      simp only [List.mem_range'_1, List.length_zip] at hx hy
      rcases lt_trichotomy x y with h | h | h
      · exact absurd hxy (boundaryAt_lt Z h (by omega)).ne
      · exact h
      · exact absurd hxy (boundaryAt_lt Z h (by omega)).ne'
  · intro t ht a ha
    simp only [trees, List.cons_append, List.mem_cons, List.nil_append, List.mem_map] at ht
    rcases ht with rfl | rfl | rfl | rfl | ⟨x, -, rfl⟩
    · simp only [List.mem_append, List.mem_replicate] at ha; omega
    all_goals simp only [proofTree, List.mem_replicate] at ha; omega

section Chain
variable {X : Model K Q} {D : DB (Cell sorts) sorts.Val} {s : Salt} {tag : K}
  {ch : Chain sorts} {rs : List (List (List K))}

theorem Lists.start (h : Lists X s tag ch rs) :
    ch.start.msg.1 = s ∧ ch.start.tag = tag ∧ ch.round + 1 = rs.length := by
  induction h with
  | first m r hm => exact ⟨rfl, rfl, rfl⟩
  | next k m _ _ _ _ ih => exact ⟨ih.1, ih.2.1, by simp [Chain.round, ih.2.2]⟩

theorem Lists.last (h : Lists X s tag ch rs) (hA : Agrees X D ch.last) :
    ∃ v, D ch.last = some v ∧ List.ofFn v.1 = cv X (ivFs X (wide s) tag) rs ∧
      ∀ p, v.2 p = stream X (cv X (ivFs X (wide s) tag) rs.tail) (rs.headD []) p := by
  cases h with
  | first m r hm =>
    obtain ⟨v, hv, h1, h2⟩ := hA
    refine ⟨v, hv, ?_, fun p => ?_⟩
    · rw [h1]; dsimp only; rw [hm, (filled X _ _).1]; rfl
    · rw [h2 p]; dsimp only; rw [hm, (filled X _ _).2]; rfl
  | next k m r h' hk hm =>
    obtain ⟨v, hv, h1, h2⟩ := hA
    refine ⟨v, hv, ?_, fun p => ?_⟩
    · rw [h1, hk, hm, (filled X _ _).1]; rfl
    · rw [h2 p, hk, hm, (filled X _ _).2]; rfl

theorem Lists.short (h : Lists X s tag ch rs) : ∀ r ∈ rs, ∀ b ∈ r, b.length ≤ 16 := by
  have one : ∀ (m : Shown.sorts.Msg) (r : List (List K)), m.1 = r.map fill → ∀ b ∈ r, b.length ≤ 16 :=
    fun m r hm b hb => by
      have := m.2.2 (fill b) (hm ▸ List.mem_map_of_mem hb)
      rw [fill, List.length_append] at this
      omega
  induction h with
  | first m r hm => simpa using one m r hm
  | next k m r _ _ hm ih => exact List.forall_mem_cons.2 ⟨one m r hm, ih⟩

theorem Lists.mem_prefixes : ∀ {c : Chain sorts}, c ∈ c.prefixes
  | .first _ => List.mem_singleton_self _
  | .next _ _ _ => List.mem_cons_self

theorem Lists.linked (h : Lists X s tag ch rs) (hA : ∀ c ∈ ch.prefixes, Agrees X D c.last)
    {G : Game sorts} (hG : ∀ v, G.cv v = v.1) : G.Linked D ch := by
  induction h with
  | first m r hm => trivial
  | @next ch older k m r' h' hk hm ih =>
    have hA' : ∀ c ∈ ch.prefixes, Agrees X D c.last := fun c hc => hA c (List.mem_cons_of_mem _ hc)
    refine ⟨ih hA', ?_⟩
    obtain ⟨v, hv, h1, -⟩ := h'.last (hA' ch Lists.mem_prefixes)
    exact ⟨v, hv, by rw [hG]; exact List.ofFn_injective (h1.trans hk.symm)⟩

theorem Lists.past {S : Type} (h : Lists X s tag ch rs) (hA : ∀ c ∈ ch.prefixes, Agrees X D c.last)
    (c : WalkGame.Reading sorts (List (List K)) (Fin 224 → K) S) (hi : ∀ m i, c.items m i = m.2.1.reverse)
    (hs : ∀ v, c.stream v = v.2) {v : sorts.Val} (hv : D ch.last = some v) :
    c.past ch (ch.vals D) ++ [(c.items (lastMsg ch), c.stream v)] =
      (calls X (ivFs X (wide s) tag) rs).map fun a =>
        ((fun _ => a.1.map fill : ℕ → List (List K)), a.2) := by
  induction h generalizing v with
  | first m r hm =>
    obtain ⟨v', hv', -, h2⟩ := (Lists.first (X := X) (s := s) (tag := tag) m r hm).last
      (hA _ Lists.mem_prefixes)
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    simp only [WalkGame.Reading.past, List.nil_append, calls, List.map_nil,
      List.map_cons, List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨funext fun i => (hi _ i).trans (by simp [lastMsg, hm]), funext fun p => ?_⟩
    rw [hs, h2]; rfl
  | @next ch older k m r h' hk hm ih =>
    have hA' : ∀ c ∈ ch.prefixes, Agrees X D c.last := fun c hc => hA c (List.mem_cons_of_mem _ hc)
    obtain ⟨u, hu, -, -⟩ := h'.last (hA' ch Lists.mem_prefixes)
    obtain ⟨v', hv', -, h2⟩ := (Lists.next k m r h' hk hm).last (hA _ Lists.mem_prefixes)
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    have e : c.past (.next ch k (0, m)) ((Chain.next ch k (0, m)).vals D) =
        c.past ch (ch.vals D) ++ [(c.items (lastMsg ch), c.stream u)] := by
      simp [WalkGame.Reading.past, Chain.vals, hu]
    rw [e, ih hA' hu]
    simp only [calls, List.map_append, List.map_cons, List.map_nil, List.append_cancel_left_eq,
      List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨funext fun i => (hi _ i).trans (by simp [lastMsg, hm]), funext fun p => ?_⟩
    rw [hs, h2]; rfl

theorem Lists.msg (h : Lists X s tag ch rs) {r : ℕ} (hr : r ≤ ch.round) :
    ∃ pre ∈ ch.prefixes, pre.round = r ∧ pre.start = ch.start ∧
      ∃ a ∈ rs.reverse[r]?, (lastMsg pre).2.1 = a.map fill := by
  induction h generalizing r with
  | first m r' hm =>
    obtain rfl : r = 0 := by simpa [Chain.round] using hr
    exact ⟨_, List.mem_singleton_self _, rfl, rfl, r', rfl, hm⟩
  | @next ch older k m r' h' hk hm ih =>
    have hl := (h'.start).2.2
    by_cases e : r = ch.round + 1
    · subst e
      exact ⟨_, List.mem_cons_self, rfl, rfl, r', by simp [hl], hm⟩
    · have hr' : r ≤ ch.round := by simp [Chain.round] at hr; omega
      obtain ⟨pre, hp, h1, h2, a, h3, h4⟩ := ih hr'
      refine ⟨pre, List.mem_cons_of_mem _ hp, h1, h2, a, ?_, h4⟩
      rw [List.reverse_cons, Option.mem_def, List.getElem?_append_left (by simp; omega)]
      exact h3

theorem Lists.msg_zero (h : Lists X s tag ch rs) : Chain.first ch.start ∈ ch.prefixes ∧
    ∃ a ∈ rs.reverse[0]?, ch.start.msg.2.1 = a.map fill := by
  obtain ⟨pre, hp, h1, h2, h3⟩ := h.msg (Nat.zero_le _)
  cases pre with
  | first st => obtain rfl : st = ch.start := h2; exact ⟨hp, h3⟩
  | next _ _ _ => cases h1

theorem lists_cut (h : Lists X s tag ch rs) :
    List.Forall₂ (fun (c : Chain sorts) (cut : List ℕ) => let u := (lastMsg c).2.1.reverse
      u.length = cut.length ∧ (List.zipWith List.take cut u).map fill = u) ch.prefixes.reverse
      (rs.reverse.map fun r => r.reverse.map List.length) := by
  have one : ∀ r : List (List K), (List.zipWith List.take (r.map List.length) (r.map fill)).map fill = r.map fill := by
    intro r; induction r <;> simp_all [fill]
  induction h with
  | first m r e => exact .cons (by simp only [lastMsg, e, ← List.map_reverse, one]; simp) .nil
  | next k m r _ _ e ih =>
    simp only [Chain.prefixes, List.reverse_cons, List.map_append]
    exact List.rel_append ih (.cons (by simp only [lastMsg, e, ← List.map_reverse, one]; simp) .nil)

end Chain

section Cut
variable {R Row S : Type} [Field R] [Algebra K R] (X : Model K R) (salt : ℕ → K) (tag : K)

theorem cuts_eq {y : Kind} {e : Trees K Row} {p : Iop Row S} {w cap : List K} {s : S} {m' : Mach K}
    (h : RunsQ X e p y.steps (started X salt tag w cap) s m') (hw : w.length = y.atCap)
    (hc : cap.length = y.len - y.atCap) :
    m'.ended.reverse.map (fun r => r.reverse.map List.length) = y.cuts := by
  refine shape_ended (runs_shape h ?_)
  rw [started, started, List.length_replicate, hc]
  exact shape_digests X limbs (shape_all X limbs (m := Mach.init X salt tag) (m' := Mach.init limbs 0 0)
    rfl (hw.trans List.length_replicate.symm)) _ (hc.trans List.length_replicate.symm)

end Cut

section Path
variable {β : Type} {ys : List (System β)} {d : Doms} {D : DB (Cell sorts) sorts.Val}
  {X : Model K Q} {s : Salt} {tag : K}

theorem lists_start {ch rs} (h : Lists X s tag ch rs) : ch.start.msg.1 = s ∧ ch.start.tag = tag ∧
    (rs.getLast?.map (List.map fill)) = some ch.start.msg.2.1 := by
  induction h with
  | first m r e => exact ⟨rfl, rfl, congrArg some e.symm⟩
  | next k m r h _ _ ih =>
    refine ⟨ih.1, ih.2.1, ?_⟩
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 ih.2.2
    rw [List.getLast?_cons, hx]; exact congrArg some e

theorem self_mem_prefixes (ch : Chain sorts) : ch ∈ ch.prefixes := by
  cases ch <;> simp [Chain.prefixes]

theorem lists_carries {u ch rs} (h : Lists (unit u) s tag ch rs)
    (ha : ∀ c ∈ ch.prefixes, Agrees (unit u) D c.last)
    (h8 : ∀ r ∈ rs.dropLast, ∃ ws, r = [ws] ∧ ws.length = 8) :
    Fold.Any.Carries (unit u) embAlg (foldReader ys) D ch
      (cells (unit u) (ivFs (unit u) (wide s) tag) rs).reverse := by
  induction h with
  | first m r e =>
    obtain ⟨v, hv, -, h2⟩ := ha _ (self_mem_prefixes _)
    refine .first _ _ fun v' hv' => ?_
    obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    simp only [foldReader, h2, el_unit u, e, (enter_fill _ r).2]; rfl
  | @next ch older k m r h hk e ih =>
    have ha' := fun c hc => ha c (List.mem_cons_of_mem _ hc)
    obtain ⟨v, hv, -, h2⟩ := ha _ (self_mem_prefixes _)
    obtain ⟨w, hw, -⟩ := ha' _ (self_mem_prefixes _)
    have ne : older ≠ [] := by cases h <;> simp
    rw [List.dropLast_cons_of_ne_nil ne] at h8
    rw [cells, List.reverse_append, List.reverse_singleton, List.singleton_append]
    refine .next k (0, m) _ (ih ha' fun r hr => h8 r (List.mem_cons_of_mem _ hr)) (by rw [hw]; rfl) ?_
      fun v' hv' => ?_
    · obtain ⟨ws, rfl, l8⟩ := h8 r List.mem_cons_self
      simp only [foldReader, el_unit u, e, List.map_cons, List.map_nil, List.reverse_singleton,
        List.flatten_singleton, fill]
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
      exact congrArg _ (el_congr fun p hp => List.getD_append _ _ _ _ (by simp; omega))
    obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    simp only [foldReader, h2, hk, el_unit u, e, (enter_fill _ r).2]

theorem hashA_eq {dom : ℕ} (h : dom ≠ 0x2a) (w : List K) (i : ℕ) : hashA X s dom tag w i = hashT X (wide s) dom tag w i :=
  if_neg h

theorem dig_called {u} {a : ℕ → K} (h : ∀ i < 7, a i = wide s i) {w : List K}
    (hc : w.length < 2 ^ 24 ∧ Agrees (unit u) D (cell s 0 0x1d w)) :
    digOf (frame d) D () (label 0 0x1d) (salted s w) = some fun i : Fin 7 => hashK (unit u) a 0x1d w i := by
  obtain ⟨hl, v, hv, h2⟩ := hc
  rw [digOf, show D (.hash () (label 0 0x1d) (salted s w)) = some v from hv, Option.map_some]
  congr 1
  funext i
  have := h2 i
  simp only [salted, label_dom _ (show 0x1d < 2 ^ 24 by norm_num), input_val hl, hashA_eq (show 0x1d ≠ 0x2a by norm_num)] at this
  exact this.trans (hash_zero h _ (by norm_num) w i)

theorem salted_inj {s' : Salt} {w w' : List K} (h : w.length < 2 ^ 24) (h' : w'.length < 2 ^ 24)
    (e : salted s w = salted s' w') : w = w' := by
  rw [← input_val h, show input w = input w' from congrArg (·.2.1) e, input_val h']

end Path

variable (G : Game sorts) (D : DB (Cell sorts) sorts.Val) (salt : Salt)

def Path (t : Shape sorts) (top : ℕ → sorts.Dig) (o : Opening K) : Prop :=
  o.row.length = t.rowLen ∧ o.x / 2 ^ t.steps.sum < 2 ^ t.capLog ∧
  ∀ pre rest, t.steps = pre ++ rest → (inp o rest.length).length < 2 ^ 24 ∧
    (∀ a r, rest = a :: r → (inp o rest.length).length = 7 * 2 ^ a) ∧
    ∃ v, D (.hash () (if rest = [] then t.leafLab else t.nodeLab) (salted salt (inp o rest.length))) =
        some v ∧ (pre = [] → G.dig v = top (o.x / 2 ^ rest.sum)) ∧
      ∀ pre' a, pre = pre' ++ [a] →
        G.dig v = digest (inp o (rest.length + 1)) (o.x / 2 ^ rest.sum % 2 ^ a)

variable {G D salt}

theorem Path.same (hst : ¬ G.system.ST D) {t : Shape sorts} {top : ℕ → sorts.Dig}
    {o o' : Opening K} (h : Path G D salt t top o) (h' : Path G D salt t top o') (pre : List ℕ) :
    ∀ rest, t.steps = pre ++ rest → o.x / 2 ^ rest.sum = o'.x / 2 ^ rest.sum →
      inp o rest.length = inp o' rest.length := by
  have fin : ∀ pre rest, t.steps = pre ++ rest → (∀ v v', (pre = [] → G.dig v = top (o.x / 2 ^ rest.sum)) →
      (∀ pre' a, pre = pre' ++ [a] →
        G.dig v = digest (inp o (rest.length + 1)) (o.x / 2 ^ rest.sum % 2 ^ a)) →
      (pre = [] → G.dig v' = top (o'.x / 2 ^ rest.sum)) →
      (∀ pre' a, pre = pre' ++ [a] →
        G.dig v' = digest (inp o' (rest.length + 1)) (o'.x / 2 ^ rest.sum % 2 ^ a)) →
      G.dig v = G.dig v') → inp o rest.length = inp o' rest.length := by
    intro pre rest hs hd
    obtain ⟨hl, -, v, hv, h1, h2⟩ := h.2.2 pre rest hs
    obtain ⟨hl', -, v', hv', h1', h2'⟩ := h'.2.2 pre rest hs
    by_contra hne
    refine hst ⟨_, _, v, v', fun e => hne ?_, hv, hv', rfl, congrArg Sum.inl (hd v v' h1 h2 h1' h2')⟩
    have e' : salted salt (inp o rest.length) = salted salt (inp o' rest.length) := by injection e
    exact salted_inj hl hl' e'
  induction pre using List.reverseRecOn with
  | nil =>
    intro rest hs hx
    exact fin [] rest hs fun v v' h1 _ h1' _ => by rw [h1 rfl, h1' rfl, hx]
  | append_singleton pre a ih =>
    intro rest hs hx
    have up := ih (a :: rest) (by simpa using hs) (by rw [div_cons, div_cons, hx])
    exact fin _ rest hs fun v v' _ h2 _ h2' => by
      rw [h2 pre a rfl, h2' pre a rfl, hx]
      exact congrArg (digest · _) up

variable {ts : List (Shape sorts)} {all : ℕ}

theorem Spread.unique (h : Spread ts all) {j j' E : ℕ} {t t' : Shape sorts} (ht : ts[j]? = some t)
    (ht' : ts[j']? = some t') (hr : t.round = t'.round) (h1 : t.first ≤ E)
    (h2 : E < t.first + 2 ^ t.capLog) (h1' : t'.first ≤ E) (h2' : E < t'.first + 2 ^ t'.capLog) :
    j = j' := by
  obtain ⟨⟨t₀, t₁, rest, rfl, a0, b0, a1, b1, hrest, hnd⟩, -⟩ := h
  rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ht ht'
  · rfl
  · subst ht ht'; omega
  · have := hrest _ (List.mem_of_getElem? ht'); subst ht; omega
  · subst ht ht'; omega
  · rfl
  · have := hrest _ (List.mem_of_getElem? ht'); subst ht; omega
  · have := hrest _ (List.mem_of_getElem? ht); subst ht'; omega
  · have := hrest _ (List.mem_of_getElem? ht); subst ht'; omega
  · obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 ht
    obtain ⟨l', e'⟩ := List.getElem?_eq_some_iff.1 ht'
    have : j = j' := (List.Nodup.getElem_inj_iff hnd (i := j) (j := j') (hi := by simpa using l)
      (hj := by simpa using l')).1 (by simp [e, e', hr])
    rw [this]

theorem Spread.cap (h : Spread ts all) {j e : ℕ} {t : Shape sorts} (ht : ts[j]? = some t)
    (he : e < 2 ^ t.capLog) : locate ts (.cap t.round (t.first + e)) = some (j, t.steps, e) := by
  cases hl : locate ts (.cap t.round (t.first + e)) with
  | none =>
    rw [locate, Option.map_eq_none_iff, List.find?_eq_none] at hl
    exact absurd (by simp; omega) (hl (t, j) (List.mem_zipIdx_iff_getElem?.2 ht))
  | some x =>
    obtain ⟨j', rest, i⟩ := x
    obtain ⟨t', ht', hr, h1, h2, rfl, rfl⟩ := locate_cap hl
    obtain rfl : j = j' := h.unique ht ht' hr.symm (Nat.le_add_right _ e) (by omega) h1 h2
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    simp

theorem Spread.descend (h : Spread ts all) {j x : ℕ} {t : Shape sorts} (ht : ts[j]? = some t)
    (hx : x / 2 ^ t.steps.sum < 2 ^ t.capLog) (pre : List ℕ) :
    ∀ rest, t.steps = pre ++ rest → ∃ p, locate ts p = some (j, rest, x / 2 ^ rest.sum) := by
  induction pre using List.reverseRecOn with
  | nil =>
    intro rest hs
    obtain rfl : t.steps = rest := hs
    exact ⟨_, h.cap ht hx⟩
  | append_singleton pre a ih =>
    intro rest hs
    obtain ⟨p, hp⟩ := ih (a :: rest) (by simpa using hs)
    refine ⟨.kid p (x / 2 ^ rest.sum % 2 ^ a), ?_⟩
    simp only [locate, hp, Option.bind_some, Nat.mod_lt _ (Nat.two_pow_pos a), if_true, div_cons,
      Nat.div_add_mod]

variable (sl : ℕ → Salt) (ts) (os : List (Opening K))

def At (p : Pos) (ws : sorts.Ws) : Prop :=
  ∃ o ∈ os, ∃ rest, locate ts p = some (o.tree, rest, o.x / 2 ^ rest.sum) ∧
    ws = salted (sl o.tree) (inp o rest.length)

noncomputable def table (p : Pos) : Option sorts.Ws :=
  if h : ∃ ws, At ts sl os p ws then some h.choose else none

variable {sl ts os} {top : ℕ → ℕ → sorts.Dig}

theorem table_iff (hst : ¬ G.system.ST D)
    (hp : ∀ o ∈ os, ∃ t ∈ ts[o.tree]?, Path G D (sl o.tree) t (top o.tree) o) {p : Pos} {ws : sorts.Ws} :
    table ts sl os p = some ws ↔ At ts sl os p ws := by
  have one : ∀ {w w'}, At ts sl os p w → At ts sl os p w' → w = w' := by
    rintro _ _ ⟨o, ho, rest, hl, rfl⟩ ⟨o', ho', rest', hl', rfl⟩
    have e := Option.some.inj (hl.symm.trans hl')
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, rfl, e3⟩ := e
    obtain ⟨t, ht, h⟩ := hp o ho
    obtain ⟨t', ht', h'⟩ := hp o' ho'
    rw [← e1] at ht' h'
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    obtain ⟨t'', ht'', -, pre, hs, -⟩ := locate_tree hl
    obtain rfl := Option.some.inj (ht.symm.trans ht'')
    rw [h.same hst h' pre rest hs e3, e1]
  unfold table
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun a => congrArg some (one h.choose_spec a)⟩
  · exact ⟨fun e => (nomatch e), fun a => absurd ⟨_, a⟩ h⟩

theorem table_hashed (hst : ¬ G.system.ST D) (hs : Spread ts all) {ch : Chain sorts}
    (hp : ∀ o ∈ os, ∃ t ∈ ts[o.tree]?, Path G D (sl o.tree) t (top o.tree) o)
    (hshape : ∀ p, G.shape ch.start p = shapeAt 7 ts p) (hlen : ∀ w, G.len w = w.2.1.1.length)
    (hkids : ∀ w, G.kids w = (digests w.2.1.1).take 4)
    (hcap : ∀ o ∈ os, ∀ t ∈ ts[o.tree]?, ∀ e < 2 ^ t.capLog, ∃ pre ∈ ch.prefixes,
      pre.round = t.round ∧ (G.caps pre)[t.first + e]? = some (top o.tree e)) :
    Hashed G D ch (table ts sl os) := by
  intro p ws hw
  obtain ⟨o, ho, rest, hl, rfl⟩ := (table_iff hst hp).1 hw
  obtain ⟨t, ht, h⟩ := hp o ho
  obtain ⟨t', ht', -, pre, hpre, hdep, -⟩ := locate_tree hl
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  obtain ⟨hlt, hnode, v, hv, h1, h2⟩ := h.2.2 pre rest hpre
  refine ⟨G.dig v, ⟨_, v, ?_, hv, rfl⟩, ?_⟩
  · rw [hshape, hlen, salted, input_val hlt, shapeAt, hl, Option.bind_some, ht', Option.map_some]
    cases rest with
    | nil => simp [inp, h.1]
    | cons a r => simp [hnode a r rfl, -List.length_cons]
  cases p with
  | cap r e =>
    obtain ⟨t', ht'', hr, a1, a2, a3, a4⟩ := locate_cap hl
    obtain rfl := Option.some.inj (ht.symm.trans ht'')
    obtain ⟨pre', m, b1, b2⟩ := hcap o ho t ht (e - t.first) (by omega)
    refine ⟨pre', m, b1.trans hr, ?_⟩
    rw [show t.first + (e - t.first) = e by omega] at b2
    rw [b2, h1 (List.length_eq_zero_iff.1 hdep), a4]
  | kid p' k =>
    obtain ⟨a, i₀, hp', hk, hi⟩ := locate_kid hl
    obtain ⟨t', ht'', -, pre', hpre', -⟩ := locate_tree hp'
    obtain rfl := Option.some.inj (ht.symm.trans ht'')
    have e : pre = pre' ++ [a] := List.append_cancel_right (bs := rest) (by simpa using hpre.symm.trans hpre')
    have e1 : i₀ = o.x / 2 ^ (a :: rest).sum := by
      rw [div_cons, hi, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hk, Nat.add_zero]
    have e2 : o.x / 2 ^ rest.sum % 2 ^ a = k := by rw [hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    obtain ⟨hlt', hnode', -⟩ := h.2.2 pre' (a :: rest) hpre'
    have ha : a ≤ 2 := hs.2 t (List.mem_of_getElem? ht) a (by simp [hpre'])
    have hk4 : k < 4 := hk.trans_le (Nat.pow_le_pow_right (by norm_num) ha)
    refine ⟨_, (table_iff hst hp).2 ⟨o, ho, a :: rest, e1 ▸ hp', rfl⟩, ?_⟩
    rw [hkids, salted, input_val hlt', h2 pre' a e, e2, List.getElem?_take_of_lt hk4, digests,
      hnode' a rest rfl, List.getElem?_map, List.getElem?_range (by omega)]
    rfl

theorem table_row (hst : ¬ G.system.ST D) (hs : Spread ts all)
    (hp : ∀ o ∈ os, ∃ t ∈ ts[o.tree]?, Path G D (sl o.tree) t (top o.tree) o) {o : Opening K}
    (ho : o ∈ os) : o.row.length < 2 ^ 24 ∧
      ∃ p, locate ts p = some (o.tree, [], o.x) ∧ table ts sl os p = some (salted (sl o.tree) o.row) := by
  obtain ⟨t, ht, h⟩ := hp o ho
  obtain ⟨p, hl⟩ := hs.descend ht h.2.1 t.steps [] (by simp)
  exact ⟨(h.2.2 t.steps [] (by simp)).1, p, by simpa using hl,
    (table_iff hst hp).2 ⟨o, ho, [], hl, rfl⟩⟩

end Aggregate.Iop.Fidelity.Shown.Any
