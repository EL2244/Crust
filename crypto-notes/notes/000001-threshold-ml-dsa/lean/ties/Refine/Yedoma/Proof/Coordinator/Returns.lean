import Refine.Yedoma.Proof.Coordinator.Others
import Refine.Yedoma.Proof.Coordinator.Adds
import Refine.Yedoma.Proof.Script.Reduced
import Refine.Yedoma.Proof.Coordinator.Few
/-! # Under the laws each call returns and keeps the invariant -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Matches Words64)

theorem close_message (B : Books) (r kept spent fault) : (B.close r kept spent fault).message = B.message := by
  obtain ⟨_, _, _, _, -, -, -, e⟩ := close_shape (B := B) r kept spent fault
  rw [e]
theorem order_message (p) (B : Books) (busy n salts) : (B.order p busy n salts).2.message = B.message := by
  unfold Books.order; dsimp only; split_ifs <;> rfl
theorem pass_message (p) (B : Books) (o s) : (B.pass p o s).message = B.message := by
  suffices ∀ B : Books, (B.bindAll p o s).2.message = B.message from this _
  intro B
  refine List.foldlRecOn (motive := fun a : List Ready × Books => a.2.message = B.message) _ _ rfl fun a ha k _ => ?_
  have : (a.2.bind p o s k).2.message = a.2.message := by
    unfold Books.bind; dsimp only; split <;> cases a.2.find _ <;> rfl
  dsimp only; split <;> rename_i e <;> rw [e] at this <;> exact this.trans ha
theorem spend_message (l : List Name) (B : Books) : (l.foldl Books.spend B).message = B.message := by
  induction l generalizing B with
  | nil => rfl
  | cons x l ih => exact ih _
theorem top_le (n : Used) (a b : Bool) : Used.top { n with gates := n.gates + a.toNat, bands := n.bands + b.toNat } ≤ n.top + 1 := by
  have := a.toNat_le; have := b.toNat_le
  simp only [Used.top, List.foldr]; omega
variable [Engine] {E : Sight} {c : Yedoma.Coordinator}
/-- The step returns, keeps the invariant and adds at most k. -/
def Keeps {α : Type} (E : Sight) (c : Yedoma.Coordinator) (k : ℕ) (x : Coordinator.Acts α) : Prop :=
  ∃ a c', x c = some (a, c') ∧ c'.Good E ∧ c.books.Adds c'.books k

theorem fail_good (h : c.Good E) : c.fail.Good E :=
  ⟨h.key, ⟨(fail_keeps h.books.1).1, (fail_keeps h.books.1).2 h.books.2⟩, fun _ k => (by cases k), h.live⟩
theorem close_good (h : c.p.Valid ∧ c.p.Fits c.terms) (hb : c.books.Sound c.p ∧ c.books.Apart)
    (hw : ∀ w ∈ c.work, w.2.Sized c.p ∧ ∀ x ∈ w.1, x.Good E w.2) (fault : Bool) : (c.close fault).Good E ∧ (c.close fault).live = none := by
  unfold Coordinator.close
  cases hl : c.live with
  | none => exact ⟨⟨h, hb, hw, by simp [hl]⟩, hl⟩
  | some l =>
    have := close_keeps (r := l.request) (kept := l.kept) (spent := l.spent) (fault := fault) hb.1
    simp only [Option.elim_some]
    generalize c.books.close l.request l.kept l.spent fault = B at this ⊢
    refine ⟨⟨h, ⟨this.1, this.2 hb.2⟩, hw, fun _ k => ?_⟩, trivial⟩
    cases k

theorem close_small (h : ∀ l ∈ c.live, l.Good E) (fault : Bool) : c.books.Adds (c.close fault).books 36 := by
  unfold Coordinator.close
  cases hl : c.live with
  | none => exact adds_refl ..
  | some l =>
    obtain ⟨k1, k2, k3, _, _, ⟨_, -, S, -⟩, -⟩ := h l hl
    exact close_adds k1 k2 (k3 ▸ S.plain.1.2.2.2.1)

theorem request_keeps (watchReturns : WatchReturns) (L : Laws E) (h : c.Good E) (n salts) : Keeps E c 256 (Coordinator.request n salts) := by
  have hf := plansFit c.p c.books c.work.isSome n salts
  have h1 := order_sound (busy := c.work.isSome) (n := n) (salts := salts) h.key.1 h.books.1
  have h2 := order_apart (p := c.p) (busy := c.work.isSome) (n := n) (salts := salts) h.books.2
  have h4 := order_adds (p := c.p) (B := c.books) (busy := c.work.isSome) (n := n) (salts := salts)
  have h3 := order_message c.p c.books c.work.isSome n salts
  simp only [Keeps, Coordinator.request, get_bind, set_bind]
  generalize Books.order c.p c.books c.work.isSome n salts = z at *
  obtain ⟨_ | o, B⟩ := z
  · exact ⟨_, _, rfl, ⟨h.key, ⟨h1, h2⟩, h.work, fun l hl => h3 ▸ h.live l hl⟩, adds_trans h4 (adds_refl _ 0) (by omega)⟩
  · obtain ⟨-, k1, k2⟩ := hf _ _ h.key.1 h.books.1 rfl
    obtain ⟨-, k2, -⟩ := k2 h.books.2
    have hg : Yedoma.Coordinator.Good E { c with books := B } := ⟨h.key, ⟨h1, h2⟩, h.work, fun l hl => h3 ▸ h.live l hl⟩
    obtain ⟨a, ha, hw⟩ := (watchReturns E L).1 c.group c.terms (B.call c.group.kid c.setup o salts) o (B.carried o) k2 (by
      intro x hx
      obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hx
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hy
      have := (h1.parts _ (find_some hi).2.1).1
      have sz := h.key.1.sizes
      simp only [New.Fits, lanes] at this ⊢
      split at this <;> omega)
    simp only [need_bind, reply_bind, k2, true_and]
    cases a with
    | error e => exact ⟨_, _, ⟨_, ha, rfl⟩, fail_good hg, adds_trans h4 (fail_adds h1) le_rfl⟩
    | ok w => exact ⟨_, _, ⟨_, ha, rfl⟩, ⟨h.key, ⟨h1, h2⟩, by rintro _ ⟨⟩; exact ⟨k1, by rintro _ ⟨⟩; exact hw w rfl⟩, hg.live⟩,
        adds_trans h4 (adds_refl _ 0) (by omega)⟩

theorem batch_keeps (watchReturns : WatchReturns) (L : Laws E) (h : c.Good E) (m) : Keeps E c 256 (Coordinator.batch m) := by
  simp only [Keeps, Coordinator.batch, get_bind]
  have hw := h.work
  generalize hc : c.work = cw at hw
  rcases cw with _ | ⟨_ | w, o⟩
  · exact ⟨_, _, rfl, h, adds_refl ..⟩
  · exact ⟨_, _, rfl, h, adds_refl ..⟩
  obtain ⟨k1, k2⟩ := hw _ rfl
  obtain ⟨⟨r, w'⟩, hr, k3⟩ := ((watchReturns E L).2 o w (k2 w rfl)).1 m
  simp only [reply_bind]
  cases r with
  | error e => exact ⟨_, _, ⟨_, hr, rfl⟩, fail_good h, fail_adds h.books.1⟩
  | ok l =>
    have k3 := k3 nofun
    obtain ⟨s, hs, k4⟩ := ((watchReturns E L).2 o w' k3).2
    cases s with
    | none => exact ⟨_, _, ⟨_, hr, reply_bind.2 ⟨_, hs, rfl⟩⟩,
        ⟨h.key, h.books, by rintro _ ⟨⟩; exact ⟨k1, by rintro _ ⟨⟩; exact k3⟩, h.live⟩, adds_refl ..⟩
    | some s =>
      by_cases k : c.Knows s.digest
      · exact ⟨_, c.fail, ⟨_, hr, reply_bind.2 ⟨_, hs, by simp only [if_pos k]; rfl⟩⟩, fail_good h, fail_adds h.books.1⟩
      exact ⟨_, { c with work := none, books := c.books.pass c.p o s },
        ⟨_, hr, reply_bind.2 ⟨_, hs, by simp only [if_neg k]; exact need_bind.2 ⟨k4 s rfl, rfl⟩⟩⟩, ⟨h.key,
        ⟨pass_sound h.key.1 h.books.1 k1, pass_apart h.books.2 fun x hx e => k (.inl ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx)), e⟩)⟩,
        fun _ k => (by cases k), fun l hl => (pass_message ..).symm ▸ h.live l hl⟩, pass_adds k1⟩

theorem start_keeps (L : Laws E) (h : c.Good E) (closes) : Keeps E c 16 (Coordinator.start closes) := by
  by_cases k : c.books.message = none ∨ c.live ≠ none
  · exact ⟨_, _, start_idle k, h, adds_refl ..⟩
  simp only [not_or, not_not] at k
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 k.1
  have hs : Books.Sound c.p { c.books with ended := none } := ⟨h.books.1.sets, h.books.1.numbers, h.books.1.parts, h.books.1.ready, nofun⟩
  have ha : Books.Apart { c.books with ended := none } := h.books.2
  have hm' : Books.message { c.books with ended := none } = some m := hm
  simp only [Keeps, start_on hm k.2]
  rw [show c.books.gated = Books.gated { c.books with ended := none } from rfl]
  change ∃ a c', _ ∧ _ ∧ Books.Adds { c.books with ended := none } _ _
  generalize ({ c.books with ended := none } : Books) = B at hs ha hm'
  split_ifs with hg
  · exact ⟨_, _, rfl, ⟨h.key, ⟨hs, ha⟩, h.work, by simp [k.2]⟩, adds_refl ..⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := taken_keeps hs
  have g1 : B.gated ≤ 2 ∧ B.gated ≤ B.wanted := by simp only [Books.gated]; omega
  have sz := h.key.1.sizes
  have less : B.taken.size ≤ B.size + 16 := by simp only [Books.size, Books.taken, List.length_take]; omega
  obtain ⟨o, ho, hr⟩ := (scriptReturns E L.builds).1 c.p c.terms (B.request m).online (B.request m).approvers (bytes (B.request m).mu.val)
    (B.request m).gates.length (B.next.map (·.facts)) c.limits h.key.1 h.key.2 (by rw [show (B.request m).online = B.online from rfl, hs.sets.2.2.1]; omega)
    (by rw [k6]; omega) (by rw [k6]; omega) (by rw [← List.length_pos_iff, List.length_map]; omega) (by rw [List.length_map]; omega)
    (by simpa [Ready.Fits] using k3)
  simp only [Coordinator.launch, get_bind, reply_bind]
  cases o with
  | error e => exact ⟨_, _, ⟨_, ho, rfl⟩, ⟨h.key, ⟨k1, k2 ha⟩, h.work, by simp [k.2]⟩, less, Nat.le_add_right ..⟩
  | ok a =>
    obtain ⟨s, P⟩ := a
    obtain ⟨⟨n, R, p1, p2, -⟩, -, -, -, p3, -, -, p4⟩ := hr _ rfl
    obtain ⟨relay, q1, q2⟩ := (L.passes.new P n R (tagOf ((B.request m).runName c.group.kid c.setup)) p1).2
    refine ⟨_, _, ⟨_, ho, reply_bind.2 ⟨_, q1, rfl⟩⟩, ⟨h.key, ⟨⟨k1.sets, k1.numbers, k1.parts, k1.ready, k1.ended⟩, k2 ha⟩, h.work, ?_⟩,
      less, by simp only [Used.top, List.foldr]; omega⟩
    rintro _ ⟨⟩
    refine ⟨⟨by simp [Books.request]; omega, by rw [k6]; omega, by simpa using (congrArg List.length p4).symm, n, R, p2,
      (L.serves.plan P n R p1).2.2.2 (by obtain ⟨_, -, -, -, -, -, r, -⟩ := p2; exact r), by simpa [show s.done = 0 from p3] using q2⟩, hm'⟩

theorem begin_keeps (L : Laws E) (h : c.Good E) (ctx message) : Keeps E c 52 (Coordinator.begin ctx message) := by
  simp only [Keeps, Coordinator.begin, get_bind]
  cases digests c.group ctx message with
  | none => exact ⟨_, _, rfl, h, adds_refl ..⟩
  | some m =>
    obtain ⟨k, hl⟩ := close_good (E := E) h.key h.books h.work true
    obtain ⟨a, c', e, g, n⟩ := start_keeps L (c := { c.close true with books := { (c.close true).books with message := some m, approved := none } })
      ⟨k.key, ⟨⟨k.books.1.sets, k.books.1.numbers, k.books.1.parts, k.books.1.ready, k.books.1.ended⟩, k.books.2⟩, k.work, by simp [hl]⟩ c.live.isSome
    exact ⟨a, c', e, g, adds_trans (close_small (fun l hl => (h.live l hl).1) true) n le_rfl⟩

theorem finish_run {l σ} (h : Coordinator.signature c.group l = some σ) :
    let d := Coordinator.close { c with live := some l, books.counts.released := c.books.counts.released + 1 } σ.isNone
    Coordinator.finish l c = some (σ.elim (.error .Test) (.ok ∘ .signed),
      { d with books := { d.books with approved := none, message := if σ = none then d.books.message else none } }) := by
  simp only [Coordinator.finish, get_bind, reply_bind]
  exact ⟨_, h, rfl⟩

theorem take_keeps (L : Laws E) (h : c.Good E) (m) : Keeps E c 52 (Coordinator.take m) := by
  simp only [Keeps, Coordinator.take, get_bind]
  cases hl : c.live with
  | none => exact ⟨_, _, rfl, h, adds_refl ..⟩
  | some l =>
  obtain ⟨⟨k1, k2, k3, n, R, k4, k5, k6⟩, k7⟩ := h.live l hl
  have hb := h.books.1
  dsimp only
  split_ifs
  · cases macSums l.request (owned m.val) with
    | error e => exact ⟨_, _, rfl, h, adds_refl ..⟩
    | ok s => exact ⟨_, _, rfl, ⟨h.key, ⟨⟨hb.sets, hb.numbers, hb.parts, hb.ready, hb.ended⟩, h.books.2⟩, h.work,
        by rintro _ ⟨⟩; exact ⟨⟨k1, k2, k3, n, R, k4, k5, k6⟩, k7⟩⟩, adds_refl ..⟩
  obtain ⟨o, relay, p1, p2⟩ := L.passes.round _ _ _ _ m k6
  simp only [reply_bind]
  cases o with
  | error e => exact ⟨_, _, ⟨_, p1, rfl⟩, h, adds_refl ..⟩
  | ok replies =>
  obtain ⟨-, p2, p3⟩ := p2 _ rfl
  have run : n.run := by obtain ⟨_, -, -, -, -, -, r, -⟩ := k4; exact r
  obtain ⟨f, s, q1, -, -, -, q2, -, q3, q4, q5, q6⟩ := (scriptReturns E L.builds).2 l.script n (relayed relay) c.group.t k4
    (by have := p2 run; omega) (Sign.reduced_relayed _) ((L.passes.state _ _ _ _ p3).2.2 (by omega))
  have len : s.tries.length = l.script.tries.length := by simpa using congrArg List.length q3
  have counted (l : List Name) (n : Used) : (l.foldl Books.spend { c.books with counts := n }).Sound c.p ∧
      (l.foldl Books.spend { c.books with counts := n }).Apart :=
    have k := spend_keeps (B := { c.books with counts := n }) l ⟨hb.sets, hb.numbers, hb.parts, hb.ready, hb.ended⟩
    ⟨k.1, k.2 h.books.2⟩
  have spent : ∀ relay n R, s.Good E n → R < 256 → E.Relays relay n R (s.done + 1) → Keeps E c 52 (do
      need ((s.spendGate → 0 < s.begun ∧ s.begun ≤ 32) ∧ s.spend.length ≤ 16 ∧ ∀ a ∈ s.spend, a < l.kept.length)
      set (c.spend { l with script := s, relay })
      pure (.ok (.send (replies.map (1 :: ·)))) : Coordinator.Acts (Except seed_engine.Abort Turn)) := by
    intro relay n R g1 g2 g3
    obtain ⟨_, -, S, -⟩ := id g1
    obtain ⟨⟨-, -, -, a0, -⟩, -, -, a1, a2, a3, -, a4⟩ := S.plain
    have a5 := Sign.next_few q1
    refine ⟨_, _, need_bind.2 ⟨⟨fun k => ⟨a3 k, by omega⟩, by omega, fun a ha => by have := a4.1 a ha; omega⟩, rfl⟩, ⟨h.key,
      counted _ _, h.work, ?_⟩, adds_trans (j := 1) ?_ (spend_adds _ h.books.2) ((Nat.add_le_add_left (List.length_filterMap_le ..) 1).trans ?_)⟩
    rotate_left
    · exact ⟨Nat.le_add_right .., top_le _ _ _⟩
    · dsimp only; omega
    · rintro _ ⟨⟩; exact ⟨⟨k1, k2, k3.trans len.symm, n, R, g1, g2, g3⟩, (spend_message ..).trans k7⟩
  rcases f with e | P | _ | _
  · exact ⟨_, _, ⟨_, p1, reply_bind.2 ⟨_, q1, rfl⟩⟩, h, adds_refl ..⟩
  · cases P with
    | none =>
      obtain ⟨a, c', e, g⟩ := spent relay n R (q4 rfl) k5 (q2 ▸ p3)
      exact ⟨_, _, ⟨_, p1, reply_bind.2 ⟨_, q1, reply_bind.2 ⟨_, rfl, e⟩⟩⟩, g⟩
    | some P =>
      obtain ⟨n', R', r1, r2, -⟩ := q5 P rfl
      obtain ⟨o, relay', r3, r4⟩ := L.passes.grow _ _ _ _ P n' R' p3 r1
      cases o with
      | error e => exact ⟨_, _, ⟨_, p1, reply_bind.2 ⟨_, q1, reply_bind.2 ⟨_, r3, rfl⟩⟩⟩, h, adds_refl ..⟩
      | ok u =>
        obtain ⟨a, c', e, g⟩ := spent relay' n' R' r2
          ((L.serves.plan P n' R' r1).2.2.2 (by obtain ⟨_, -, -, -, -, -, r, -⟩ := r2; exact r)) (q2 ▸ r4 rfl)
        exact ⟨_, _, ⟨_, p1, reply_bind.2 ⟨_, q1, reply_bind.2 ⟨_, r3, e⟩⟩⟩, g⟩
  · obtain ⟨a, c', e, g, n⟩ := start_keeps L (close_good (E := E) h.key h.books h.work false).1 true
    exact ⟨_, _, ⟨_, p1, reply_bind.2 ⟨_, q1, e⟩⟩, g, adds_trans (close_small (fun l hl => (h.live l hl).1) false) n le_rfl⟩
  · obtain ⟨z, z1, z2, z3, z4, z5⟩ := q6 rfl
    obtain ⟨_, -, S, -⟩ := k4
    have i := S.plain.2.2.2.2.2.2.1
    have ball := (S.tries _ (List.getElem_mem i)).2.2.2.1 (by rw [z3]; nofun)
    have sig : ∃ σ, Coordinator.signature c.group { l with script := s, relay } = some σ := by
      simp only [Coordinator.signature, z4, z5, List.getElem?_eq_getElem i, show s.opened (relayed relay) = some z from z1]
      simp [guard, z2, ball.1]
    obtain ⟨σ, sig⟩ := sig
    obtain ⟨k, hk⟩ := close_good (E := E) (c := { c with live := some { l with script := s, relay }, books.counts.released := c.books.counts.released + 1 })
      h.key ⟨⟨hb.sets, hb.numbers, hb.parts, hb.ready, hb.ended⟩, h.books.2⟩ h.work σ.isNone
    refine ⟨_, _, ⟨_, p1, reply_bind.2 ⟨_, q1, finish_run sig⟩⟩, ⟨k.key,
      ⟨⟨k.books.1.sets, k.books.1.numbers, k.books.1.parts, k.books.1.ready, k.books.1.ended⟩, k.books.2⟩, k.work, fun l hl => ?_⟩, ?_⟩
    · rw [Option.mem_def, hk] at hl; cases hl
    · have := close_adds (B := { c.books with counts.released := c.books.counts.released + 1 }) (spent := l.spent) (fault := σ.isNone) k1 k2
        (k3 ▸ S.plain.1.2.2.2.1)
      have one : c.books.Adds { c.books with counts.released := c.books.counts.released + 1 } 1 :=
        ⟨Nat.le_add_right .., by simp only [Used.top, List.foldr]; omega⟩
      have := adds_trans (n := 52) one this (by omega)
      exact ⟨this.1, this.2⟩

theorem round_keeps (L : Laws E) (h : c.Good E) (m) : Keeps E c 88 (Coordinator.round m) := by
  obtain ⟨a, c', e, g, n⟩ := take_keeps L h m
  simp only [Keeps, Coordinator.round, run_bind]
  cases a with
  | ok a => exact ⟨_, _, ⟨_, _, e, rfl⟩, g, adds_trans n (adds_refl _ 0) (by omega)⟩
  | error a => exact ⟨_, _, ⟨_, _, e, rfl⟩, (close_good g.key g.books g.work true).1,
      adds_trans n (close_small (fun l hl => (g.live l hl).1) true) le_rfl⟩

end Refine.Yedoma.Proof.Coordinator
