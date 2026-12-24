import MoulinHelped.Adaptive.Witness.RoundStep
/-! # A four-round session, step by step -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} (g : Tables) (b : Session G) (o : Party G → OutputShares) (v : ℕ → Party G → Vals) (π : ℕ → Table G)

/-- Signer i has sent n i messages, formed from the values v on the streams π, in the run R i. -/
structure At (R n : Party G → ℕ) (z : Stand G) : Prop where
  ready : ∀ i ∈ b.batch.task.signers ∪ b.batch.task.holders, n i = 0 → i ∉ z.fallen → ∃ a, z.s.runs[b.ready i]? = some a ∧ a.party = i ∧ a.transcript = b.batch ∧ a.own.2 = o i ∧
    a.result = some (some b.pool)
  going : ∀ i k, n i = k + 1 → ∃ a, z.s.runs[R i]? = some a ∧ a.party = i ∧ a.transcript = b.round k ∧ a.own.2 = o i ∧
    a.log.map (·.2.sum) = ((List.range (k + 1)).map fun k => (b.out g k i).shown (v k i)).reverse ∧ (i ∉ z.fallen → z.s.fast.waits.lookup (R i) = some (b.next g k i))
  marks : ∀ i, ∀ k < 4, z.s.fast.marks.lookup (i, b.round k) = if k < n i then some (v k i) else none
  links : ∀ k < 4, z.links.lookup (b.round k) = if ∃ i, k < n i then some (π k) else none
  session : (∃ i, n i ≠ 0) → (b.pool.key.keyNo, b.round 0, b.msg, muAt g b.pool b.msg) ∈ z.s.sessions
  only : ∀ y ∈ z.s.sessions, y.2.1 = b.round 0
  spent : (z.opened.map (·.2.2)).sum ≤ ∑ i, n i
variable {g b o v π} {R n : Party G → ℕ} {z : Stand G}
theorem lookup_filter {α β : Type} [BEq α] [LawfulBEq α] {p : α × β → Bool} {a : α} (h : ∀ y, p (a, y)) : ∀ l : List (α × β), (l.filter p).lookup a = l.lookup a
  | [] => rfl
  | (c, y) :: l => by
    by_cases e : a = c
    · subst e; simp [h y]
    · by_cases u : p (c, y) <;> simp [u, List.lookup_cons, beq_false_of_ne e, lookup_filter h l]
theorem At.fall (h : At g b o v π R n z) (j : Party G) : At g b o v π R n (z.without j) := by
  have keep {c : ℕ} {a : OnlineRun G} (e : z.s.runs[c]? = some a) :
      (z.without j).s.runs[c]? = some (if a.party = j then { a with wait := none, result := none } else a) := by
    simp only [Stand.without, List.getElem?_map, e, Option.map_some]
  refine ⟨fun i hi e u => ?_, fun i k e => ?_, h.marks, h.links, h.session, h.only, h.spent⟩
  · rw [without_fallen, mem_insert, not_or] at u
    obtain ⟨a, h₁, rfl, r⟩ := h.ready i hi e u.2
    exact ⟨a, (keep h₁).trans (by rw [if_neg u.1]), rfl, r⟩
  · obtain ⟨a, h₁, rfl, h₃, h₄, h₅, h₆⟩ := h.going i k e
    refine ⟨_, keep h₁, by split_ifs <;> rfl, by split_ifs <;> exact h₃, by split_ifs <;> exact h₄, by split_ifs <;> exact h₅, fun u => ?_⟩
    rw [without_fallen, mem_insert, not_or] at u
    exact (lookup_filter (fun y => decide_eq_true fun c hc => Option.some.inj (h₁.symm.trans hc) ▸ u.1) _).trans (h₆ u.2)
/-- The state after a step of signer i in round k, from a state s that differs from that of z at runs of i alone. -/
theorem At.spoke (h : At g b o v π R n z) {i k c} (hk : k < 4) (e : n i = k) {s : State G} {a : OnlineRun G} {op} (ha : s.runs[c]? = some a) (hi : a.party = i)
    (hd : a.transcript = b.round k) (ho : a.own.2 = o i) (hl : a.log.map (·.2.sum) = ((List.range k).map fun k => (b.out g k i).shown (v k i)).reverse)
    (runs : ∀ (c' : ℕ) (a' : OnlineRun G), z.s.runs[c']? = some a' → a'.party ≠ i → s.runs[c']? = some a') (marks : s.fast.marks = z.s.fast.marks)
    (waits : ∀ c' ≠ c, s.fast.waits.lookup c' = z.s.fast.waits.lookup c')
    (ses : (b.pool.key.keyNo, b.round 0, b.msg, muAt g b.pool b.msg) ∈ s.sessions) (only : ∀ y ∈ s.sessions, y.2.1 = b.round 0)
    (hop : (op.map (·.2.2)).sum ≤ (z.opened.map (·.2.2)).sum + 1) :
    At g b o v π (update R i c) (update n i (k + 1))
      { z with s := spoke s c a (b.out g k i) (b.next g k i) (v k i), opened := op, links := linked z.links a.transcript (π k) } := by
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have other {c' : ℕ} {a' : OnlineRun G} (u : z.s.runs[c']? = some a') (ne : a'.party ≠ i) : c' ≠ c ∧ (Witness.spoke s c a (b.out g k i) (b.next g k i) (v k i)).runs[c']? = some a' := by
    have : c' ≠ c := fun q => ne (by subst q; rw [Option.some.inj ((runs _ a' u ne).symm.trans ha), hi])
    exact ⟨this, (List.getElem?_set_ne this.symm).trans (runs c' a' u ne)⟩
  refine ⟨fun i' hi' q up => ?_, fun i' k' q => ?_, fun i' k' hk' => ?_, fun k' hk' => ?_, fun _ => ses, only, ?_⟩
  · have ne : i' ≠ i := by rintro rfl; simp at q
    rw [update_of_ne ne] at q
    obtain ⟨a', h₁, h₂, r⟩ := h.ready i' hi' q up
    exact ⟨a', (other h₁ (h₂ ▸ ne)).2, h₂, r⟩
  · by_cases u : i' = i
    · subst u
      obtain rfl : k = k' := by simpa using q
      rw [update_self]
      exact ⟨_, List.getElem?_set_self lt, hi, hd, ho, by rw [List.map_cons, hl, List.range_succ]; simp, fun _ => List.lookup_cons_self⟩
    · rw [update_of_ne u] at q ⊢
      obtain ⟨a', h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.going i' k' q
      have := other h₁ (h₂ ▸ u)
      exact ⟨a', this.2, h₂, h₃, h₄, h₅, fun w => by
        simp only [Witness.spoke, List.lookup_cons, beq_false_of_ne this.1]; exact (waits _ this.1).trans (h₆ w)⟩
  · simp only [Witness.spoke, hi, hd, marks]
    by_cases u : i' = i ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := u
      simp
    · rw [List.lookup_cons, beq_false_of_ne fun q => u ⟨(Prod.mk.inj q).1, round_inj hk' hk (Prod.mk.inj q).2⟩, h.marks i' k' hk']
      refine if_congr ?_ rfl rfl
      by_cases w : i' = i
      · subst w; simp only [update_self, true_and] at u ⊢; omega
      · rw [update_of_ne w]
  · have l := h.links k hk
    show (linked _ _ _).lookup _ = _
    rw [hd, lookup_linked (by rw [l]; split_ifs <;> simp), h.links k' hk']
    by_cases u : k' = k
    · subst u; rw [if_pos rfl, if_pos ⟨i, by simp⟩]
    · rw [if_neg fun q => u (round_inj hk' hk q)]
      refine if_congr (exists_congr fun i' => ?_) rfl rfl
      by_cases w : i' = i
      · subst w; rw [update_self]; omega
      · rw [update_of_ne w]
  · have := h.spent
    rw [sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i), sdiff_singleton_eq_erase] at *
    show (op.map _).sum ≤ _
    omega
/-- What a step keeps. -/
def Keeps (z z' : Stand G) : Prop := z'.w = z.w ∧ z'.falls = z.falls ∧ z'.s.stored = z.s.stored ∧ z'.s.tags = z.s.tags
theorem path_open {c ts msg x} {a : OnlineRun G} {p} (h₁ : z.s.runs[c]? = some a) (h₂ : a.result = some (some p))
    (h₃ : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, p.image τ ≠ none) ∧ a.party ∈ a.transcript.task.signers) {r s l}
    (m : ((r, s), l) ∈ (fixed g (State.fastSettle ((@rounds G (Bad.of z.fallen)).hooks (@realHooks (Bad.of z.fallen) G)) z.s.runs.length x
      (fastSigning a.transcript.task a.party p ts msg) { z.s with
        runs := z.s.runs.set c { a with result := some (some { p with image := fun τ => if τ ∈ ts then none else p.image τ }) } ++
          [⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩] } z.links)).support) :
    Path g z [roundMove c (.inl (ts, msg)) x] { z with s := s, opened := z.opened ++ [(a.party, a.transcript.task, ts.length)], links := l } := by
  refine .cons _ _ r _ _ _ ?_ (.nil _)
  simp only [roundMove, Sum.elim_inl, Stand.answer, Stand.move, State.openFour, h₁, h₂]
  rw [if_pos h₃, Up.fixed_map]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨(((r, _), s), l), ?_, rfl⟩
  show _ ∈ (fixed g (State.fastSettle ((@rounds G (Bad.of z.fallen)).hooks (@realHooks (Bad.of z.fallen) G)) _ _ _ _ z.links >>= _)).support
  rw [Up.fixed_bind]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, m, (PMF.mem_support_pure_iff _ _).2 rfl⟩
theorem path_reply {c y x} {a : OnlineRun G} {k} (h₁ : z.s.runs[c]? = some a) (h₂ : z.s.fast.waits.lookup c = some k) {r s l}
    (m : ((r, s), l) ∈ (fixed g (State.fastSettle ((@rounds G (Bad.of z.fallen)).hooks (@realHooks (Bad.of z.fallen) G)) c x (k y 0) { z.s with
      runs := z.s.runs.set c { a with transcript := ⟨a.transcript.task, y :: a.transcript.past⟩ }, fast.waits := z.s.fast.waits.filter (·.1 ≠ c) } z.links)).support) :
    Path g z [roundMove c (.inr y) x] { z with s := s, links := l } := by
  refine .cons _ _ r _ _ _ ?_ (.nil _)
  simp only [roundMove, Sum.elim_inr, Stand.answer, Stand.move, State.answer, h₁, h₂]
  rw [Up.fixed_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, m, rfl⟩
theorem At.step (h : At g b o v π R n z) (fresh : b.pool.image b.τ ≠ none) (live : b.ch g b.τ ≠ none) {i k x}
    (hi : i ∈ b.batch.task.signers) (up : i ∉ z.fallen) (hk : k < 4) (e : n i = k)
    (hv : v k i = term b.batch.task i (b.out g k i) (o i) + padAmong (π k) (b.batch.task.signers \ z.fallen) i + x) (test : (b.out g 3 i).holds (v 2 i)) :
    ∃ c z', (k ≠ 0 → c = R i) ∧ Path g z [Session.send { b with run := update R i c } i k x] z' ∧ At g b o v π (update R i c) (update n i (k + 1)) z' ∧ Keeps z z' := by
  let _ := Bad.of z.fallen
  have hl (d) (e : d = b.round k) : z.links.lookup d = none ∨ z.links.lookup d = some (π k) := by rw [e, h.links k hk]; split_ifs <;> simp
  rw [← corrupt_at z.fallen] at hv
  rcases k with _ | k
  · obtain ⟨a, h₁, rfl, h₃, h₄, h₅⟩ := h.ready i (mem_union_left _ hi) e up
    let left : ReadyBatch := { b.pool with image := fun τ => if τ ∈ [b.τ] then none else b.pool.image τ }
    let a' : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := ([b.τ], b.msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩
    let s : State G := { z.s with runs := z.s.runs.set (b.ready a.party) { a with result := some (some left) } ++ [a'] }
    have d : a'.transcript = b.round 0 := by simp only [a', h₃]; rfl
    have at' : s.runs[z.s.runs.length]? = some a' := by simp [s]
    let s' : State G := { s with sessions := (b.pool.key.keyNo, a'.transcript, b.msg, muAt g b.pool b.msg) :: s.sessions }
    have m := send_mem (g := g) (s := s') at' (b.out g 0 a.party) (b.next g 0 a.party) x (hl _ d) trivial (y := v 0 a.party) (by rw [hv, d, ← h₄]; rfl)
    have q := settle_ask (g := g) (s := s) at' x z.links (k := fun mu => .send (sentW b.pool.A [b.τ] (b.pool.on [b.τ]))
      fun r _ => shortGv b.batch.task a.party b.pool [b.τ] mu r.sum) (serve_spend s a' b.pool b.msg)
    rw [← short_eq] at q
    replace m := (congrArg PMF.support q).ge m
    rw [← h₃] at m
    refine ⟨z.s.runs.length, _, fun u => absurd rfl u, path_open h₁ h₅
      ⟨List.cons_ne_nil _ _, List.pairwise_singleton _ _, by simpa using fresh, h₃ ▸ hi⟩ m,
      h.spoke hk e (s := s') (op := z.opened ++ [(a.party, a.transcript.task, 1)]) at' rfl d h₄ rfl (fun c' a'' u ne => ?_) rfl (fun _ _ => rfl)
        (d ▸ List.mem_cons_self) (fun y m => (List.mem_cons.1 m).elim (fun e => e ▸ d) (h.only y)) (by simp), rfl, rfl, rfl, rfl⟩
    · have ne' : b.ready a.party ≠ c' := fun q => ne (by rw [Option.some.inj ((q ▸ h₁ : z.s.runs[c']? = some a).symm.trans u)])
      have lt := (List.getElem?_eq_some_iff.1 u).1
      simp only [s', s]
      rw [List.getElem?_append_left (by simpa using lt), List.getElem?_set_ne ne', u]
  · obtain ⟨a, h₁, rfl, h₃, h₄, h₅, h₆⟩ := h.going i k e
    let r := if k = 0 then b.r₁ else if k = 1 then b.r₂ else b.r₃
    let a' : OnlineRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    let s : State G := { z.s with runs := z.s.runs.set (R a.party) a', fast.waits := z.s.fast.waits.filter (·.1 ≠ R a.party) }
    have d : a'.transcript = b.round (k + 1) := by
      simp only [a', h₃, r]
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals rfl
    have at' : s.runs[R a.party]? = some a' := List.getElem?_set_self (List.getElem?_eq_some_iff.1 h₁).1
    have last : s.last a' = v k a.party := by
      show (z.s.fast.marks.lookup (a.party, ⟨a.transcript.task, a.transcript.past⟩)).getD 0 = _
      rw [show (⟨a.transcript.task, a.transcript.past⟩ : Transcript G) = b.round k from h₃, h.marks _ k (by omega), if_pos (by omega)]; rfl
    have m := send_mem (g := g) (s := s) at' (b.out g (k + 1) a.party) (b.next g (k + 1) a.party) x (hl _ d)
      (by
        rw [last]
        obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        exacts [trivial, trivial, test]) (y := v (k + 1) a.party) (by rw [hv, d, ← h₄]; rfl)
    refine ⟨R a.party, _, fun _ => rfl, ?_,
      h.spoke hk e (s := s) (op := z.opened) at' rfl d h₄ h₅ (fun c' a'' u ne => ?_) rfl (fun c' ne => lookup_filter (fun _ => decide_eq_true ne) _)
        (h.session ⟨_, by rw [e]; omega⟩) h.only (Nat.le_succ _), rfl, rfl, rfl, rfl⟩
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · obtain ⟨q, e₁, e₂⟩ := next_zero live a.party
        simp only [Session.send, update_self]
        exact path_reply h₁ (h₆ up) (by rw [e₁]; exact (settle_ask at' x z.links (serve_offsets s a' ..)).symm ▸ e₂.symm ▸ m)
      all_goals
        simp only [Session.send, update_self]
        exact path_reply h₁ (h₆ up) m
    · have ne' : R a.party ≠ c' := fun q => ne (by rw [Option.some.inj ((q ▸ h₁ : z.s.runs[c']? = some a).symm.trans u)])
      exact (List.getElem?_set_ne ne').trans u
end MoulinHelped.Adaptive.Witness
