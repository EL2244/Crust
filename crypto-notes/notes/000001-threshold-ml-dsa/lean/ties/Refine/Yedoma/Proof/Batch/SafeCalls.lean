import Refine.Yedoma.Proof.Batch.SafeGates
import Refine.Yedoma.Proof.Batch.SafeDigits
import Refine.Yedoma.Proof.Batch.SafeNonces
import Refine.Yedoma.Proof.Batch.SafeRound
import Refine.Yedoma.Proof.Batch.SafeMade
/-! # The calls of a preparer and of the coordinator return -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

open Classical
omit X in
theorem stands_no_lists {L : Layout} {n U c} (h : L.Stands n U c) : Layout.Stands { L with lists := [] } n U c := by
  obtain ⟨h1, counts, h2, h3⟩ := h.slots
  exact ⟨h.formed, h.rounds, h.dealing, by simp, h.gates, ⟨h1, counts,
    fun l hl => let y := h2 l hl; ⟨y.lots, y.lines, y.nonces, y.digits, y.rounding, y.tables, y.once⟩, h3⟩, h.guards⟩
theorem Stays.only {E x} {α : Type} {p : Prop} {a : α} {s : Plays α} {post} (yes : p → Stays E x s post) (no : ¬ p → post a) :
    Stays E x (Mind.onlyIf p a s) post := by
  unfold Mind.onlyIf; split
  · exact yes ‹_›
  · exact Stays.pure (no ‹_›)

section
variable {E : Sight} {x : Seen} {b : Mind} {U : U32} {carried : List New} (G : Ground E x b U carried)
include G
theorem first_stays (now : x.Until 0) : Stays E x b.first (· = { b with layout.lists := [] }) := by
  have S := G.laws.serves
  unfold Mind.first
  refine (Stays.forM fun y hy => ?_).bind fun _ _ => ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := G.stands.lists y (List.mem_reverse.1 hy)
    exact Stays.of ((S.shows x _ _ h1 rfl h2 now).2 _ rfl rfl h3)
  obtain ⟨d1, -, d2, -⟩ := G.stands.dealing
  refine (Stays.of ?_).bind fun _ _ => (gateTerms_stays G now).bind fun _ _ => Stays.pure rfl
  rw [G.me]
  exact (G.below.deal E S _ x d1 (by rw [now.1]; nofun)).2.1 false 1 [] d2 now fun _ _ _ h => nomatch h

theorem work_stays (A) (now : x.stage = .ready) (H : b.Holds (· < x.done)) : Stays E x (b.work A) fun b' =>
    b'.layout.Stands x.net U carried ∧ b'.p = b.p ∧ b'.o = b.o ∧ b'.me = b.me ∧ b'.Holds (· ≤ x.done) := by
  intro r hr
  have S := G.laws.serves
  have st := S.state r x hr
  obtain ⟨hf, fits, -⟩ := G.stands.formed
  obtain ⟨-, r1, r3, r0, -, last⟩ := G.stands.rounds
  have sizes := hf.1.sizes
  have packs := hf.1.packs
  refine Stays.bind (Stays.need ⟨hf, ?a, ?b, ?c, ?d⟩) (fun _ _ => ?e) r hr
  rotate_left
  · rw [G.me]; have := st.2.2.2.2.2.2.1; have := fits.2.1; omega
  · rw [G.stands.gates.1]; split <;> omega
  · have := congrArg List.length G.stands.slots.1
    have := List.length_filter_le (fun s => decide ((lotsIn b.layout.profile b.layout.order s).1 ≠ [])) (List.range b.layout.profile.slots)
    simp only [List.length_map, List.length_range] at *
    omega
  · rw [r1]; simp only [late] at last; split <;> omega
  refine (Stays.reads fun r hr => (S.state r x hr).2.2.2.2.2.2.2.2.1).bind ?_
  rintro _ rfl
  have hs : Shaped b := ⟨H.lists, H.carried⟩
  refine (Stays.only (post := fun b1 => Ground E x b1 U carried ∧ b1.p = b.p ∧ b1.o = b.o ∧ b1.me = b.me ∧ b1.held = b.held ∧
      b1.gates = b.gates ∧ b1.layout.rounds = b.layout.rounds) (fun z => (first_stays G ⟨now, z.le⟩).mono ?_)
    fun _ => ⟨G, rfl, rfl, rfl, rfl, rfl, rfl⟩).bind ?_
  · rintro _ rfl
    exact ⟨⟨G.laws, G.below, stands_no_lists G.stands, G.me⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rintro b1 ⟨G1, p1, o1, m1, h1, g1, q1⟩
  refine (Stays.only (post := fun b2 => b2.layout = b1.layout ∧ b2.me = b1.me ∧ b2.held = b1.held ∧
      (1 ≤ x.done ∨ b.o.gates = 0 → Residues q (b.o.gates * 1536) b2.gates))
    (fun z => Stays.map ((gateSides_stays G1 ⟨now, z.le⟩ z).mono fun g hg => ⟨rfl, rfl, rfl, fun _ => o1 ▸ hg⟩))
    fun z => ⟨rfl, rfl, rfl, fun h => g1 ▸ H.gates (by omega)⟩).bind ?_
  rintro ⟨L, me, held, gates⟩ ⟨rfl, rfl, rfl, hg⟩
  have G2 : Ground E x ⟨b1.layout, b1.me, b1.held, gates⟩ U carried := ⟨G.laws, G.below, G1.stands, G1.me⟩
  have hs2 : Shaped ⟨b1.layout, b1.me, b1.held, gates⟩ := by
    unfold Shaped at hs ⊢; rw [← h1, ← p1, ← o1] at hs; exact hs
  refine Stays.bind (mid := fun b3 => b3.layout = b1.layout ∧ b3.me = b1.me ∧ b3.gates = gates ∧ Shaped b3 ∧
      (b.layout.rounds[0]! ≤ x.done → Full b3)) (Stays.only (fun z => ?_) fun z => ⟨rfl, rfl, rfl, hs2, fun h => ?_⟩) ?_
  · exact Stays.map ((nonces_stays G2 now (q1 ▸ z.1) hs2).mono fun g hg => ⟨rfl, rfl, rfl, hg.1, fun _ => hg.2⟩)
  · by_cases zero : b.layout.rounds[0]! = 0
    · exact full_of_zero G2 (q1 ▸ zero) hs2
    · have := H.new (by omega)
      rw [← h1, ← p1] at this; exact this
  rintro ⟨L, me, held, gates⟩ ⟨rfl, rfl, rfl, hs3, full⟩
  have G3 : Ground E x ⟨b1.layout, b1.me, held, gates⟩ U carried := ⟨G.laws, G.below, G1.stands, G1.me⟩
  have named (h : b.layout.rounds[1]! ≤ x.done) (n : NamesNew b1.o) : Full ⟨b1.layout, b1.me, held, gates⟩ :=
    full (by rw [r1, if_pos (show NamesNew b.o from o1 ▸ n)] at h; exact h)
  refine (Stays.only (fun z => differences_stays G3 A now (q1 ▸ z.1) ?_ hs3 (named z.1.ge)) fun _ => trivial).bind fun _ _ => ?_
  · have := z.2; rw [← p1] at this; by_contra h; rw [if_neg h] at this; cases this
  refine (Stays.only (fun z => late_stays G3 A now ?_ hs3 (named (by omega))) fun _ => trivial).bind fun _ _ => ?_
  · simp only [Layout.lateRound, q1, z, show b1.layout.profile = b.p from p1]
    by_cases h : b.p.leaders = 0 <;> simp [h, Nat.pos_of_ne_zero]
  refine (Stays.only (fun z => picks_stays G3 now (q1 ▸ z)) fun _ => trivial).bind fun _ _ => ?_
  refine (Stays.only (fun z => digits_stays G3 now (q1 ▸ z)) fun _ => trivial).bind fun _ _ => ?_
  exact Stays.pure ⟨G1.stands, p1, o1, m1, hs3.1, hs3.2, fun h => full (q1 ▸ h), fun h => o1 ▸ hg (o1 ▸ h)⟩
end

omit X in
theorem held_length (l : List (Origin × New)) : (Order.held l).length = 66 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Order.held] at ih ⊢; omega
omit X in
theorem carried_le {o : Order} (h : o.Formed) : o.carried.length ≤ 128 := by
  have : o.carried.length ≤ o.named.length := List.length_filterMap_le _ _
  have e : o.named.length = 2 * o.attempts.length := by simp [Order.named, List.length_flatMap, mul_comm]
  have := h.counts
  omega

theorem batchReturns (R : Return) : BatchReturns := by
  intro X E laws G k hk
  have S := laws.serves
  refine ⟨fun salt r o l ho hb hU hon hl => ?_, fun o b ⟨x, U, carried, hr, st, hp, ho, hme, hU, hon, h0, H⟩ =>
    ⟨?_, fun reply => ⟨?_, ?_⟩⟩⟩
  · unfold Batch.start
    split; · exact ⟨_, rfl, nofun⟩
    next h1 =>
    split; · exact ⟨_, rfl, nofun⟩
    next h2 =>
    split; · exact ⟨_, rfl, nofun⟩
    next h3 =>
    simp only [not_or, not_not] at h1 h2 h3
    have sizes := h1.1.sizes
    obtain ⟨y, ey, hy⟩ := R.layout E laws G.profile k.terms r.preparers o (l.map (·.new)) ho (by
      simp only [List.forall_mem_map]; intro c hc; have := (hl c hc).2.2.1; simp only [lanes]; omega)
    rw [Option.mem_def] at ey
    simp only [ey, Option.bind_eq_bind, Option.bind_some]
    match y, hy with
    | .error _, _ => exact ⟨_, rfl, nofun⟩
    | .ok (L, P), hy =>
      obtain ⟨n, rounds, pl, ep, eo, -, st⟩ := hy _ rfl
      have := carried_le ho
      obtain ⟨z, ez, hz⟩ := S.start k salt r (Order.held (l.map fun c => (c.origin, c.new))) P n rounds hk hb
        (by rw [held_length]; simp [lanes]; omega) pl st.formed.2.2.2.2.2.2 st.formed.2.2.2.2.2.1
      refine ⟨_, Option.map_eq_some_iff.2 ⟨z, ez, rfl⟩, ?_⟩
      cases z with
      | error _ => nofun
      | ok z =>
        rintro _ ⟨⟩
        dsimp only at ep eo
        refine ⟨_, _, _, hz z rfl, st, ep, eo, rfl, hU, hon, fun _ => rfl, by simp [Mind.o, eo], ?_, by simp, by simp +contextual [Residues]⟩
        simp only [Mind.o, Mind.p, eo, ep]
        refine List.forall₂_iff_zip.2 ⟨by simp [h3], fun {a c} hm => ?_⟩
        simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, List.zip_map_left, List.mem_map] at hm
        obtain ⟨⟨part, c'⟩, hm, ⟨⟩⟩ := hm
        have kind := (h2.2 _ hm).1
        obtain ⟨-, -, -, -, f1, f2, f3, f4, -⟩ := hl part (List.of_mem_zip hm).1
        dsimp only at kind
        rw [kind] at f1 f3 f4
        exact ⟨f1, f2, f3, f4⟩
  · obtain ⟨a, e, -⟩ := (S.state _ x hr).2.2.2.2.2.2.2.2.2.2.1
    simp [Batch.waits, e]
  · obtain ⟨t, r, e, ht⟩ := S.take x k reply hk _ hr
    unfold Batch.step
    simp only [e, Option.bind_eq_bind, Option.bind_some]
    cases t with
    | error _ => exact ⟨_, rfl, nofun⟩
    | ok _ =>
      obtain ⟨x', hr', e1, e2, e3, H'⟩ : ∃ x' : Seen, E.Runs r x' ∧ x'.net = x.net ∧ x'.me = x.me ∧ x'.stage = .ready ∧ b.mind.Holds (· < x'.done) := by
        rcases ht rfl with ⟨s, h⟩ | ⟨s, h⟩
        · exact ⟨_, h, rfl, rfl, rfl, H.lists, H.carried, by simp [h0 s], fun h => H.gates (.inr (by simpa [h0 s] using h))⟩
        · exact ⟨_, h, rfl, rfl, rfl, H.lists, H.carried, fun h => H.new ⟨by simp [s], by simpa using Nat.le_of_lt_succ h⟩,
            fun h => H.gates (h.imp_left fun h => ⟨by simp [s], by simpa using Nat.le_of_lt_succ h⟩)⟩
      obtain ⟨m, r1, ew, hr1, st1, p1, o1, m1, H1⟩ := work_stays ⟨⟨laws.builds, laws.serves⟩, R, e1 ▸ st, e2 ▸ hme⟩ G.A e3 H' r hr'
      obtain ⟨out, r2, es, hs⟩ := S.send x' k hk _ hr1
      simp only [ew, es, Option.bind_some]
      refine ⟨_, rfl, fun h => ⟨_, U, carried, (hs h).2, st1, p1.trans hp, o1.trans ho, m1.trans (e2 ▸ hme), hU, hon, ?_, H1.lists, H1.carried,
        fun h => H1.new h.2, fun h => H1.gates (h.imp_left (·.2))⟩⟩
      dsimp only; split <;> nofun
  · obtain ⟨t, r, e, ht⟩ := S.finish x reply _ hr
    unfold Batch.finish
    simp only [e, Option.bind_eq_bind, Option.bind_some]
    cases t with
    | error _ => exact ⟨_, rfl, nofun⟩
    | ok g =>
      obtain ⟨s, hr'⟩ := ht nofun
      have st' := S.state _ _ hr'
      have done : x.net.last ≤ x.done := (st'.2.2.2.2.1 rfl) ▸ st'.2.1
      have G' : Ground E { x with stage := .passed } b.mind U carried := ⟨⟨laws.builds, laws.serves⟩, R, st, hme⟩
      have hg : Residues q (b.mind.o.gates * 1536) b.mind.gates := by
        refine H.gates (or_iff_not_imp_right.2 fun z => ⟨by simp [s], le_trans ?_ done⟩)
        have sizes := st.formed.1.1.sizes
        have len := st.gates.1
        rw [if_neg (by simpa using z)] at len
        exact (st.gates.2 0 (by omega)).2.2.2.2.2.2.2.2
      obtain ⟨out, r', em, -, fit⟩ := made_stays G' g rfl ⟨H.lists, H.carried⟩ (H.new ⟨by simp [s], st.rounds.2.2.2.1.trans done⟩) hg
        (hp ▸ hU) (ho ▸ hon) r hr'
      exact ⟨_, Option.map_eq_some_iff.2 ⟨_, em, rfl⟩, by rintro _ ⟨⟩; exact hp ▸ ho ▸ fit⟩

theorem watchReturns (R : Return) : WatchReturns := by
  intro X E laws
  have P := laws.passes
  refine ⟨fun G t r o l ho hl => ?_, fun o w ⟨n, rounds, k, U, carried, hr, last, st, ho⟩ => ⟨fun m => ?_, ?_⟩⟩
  · obtain ⟨y, ey, hy⟩ := R.layout E laws G.profile t r.preparers o (l.map (·.2)) ho (by simpa using fun b a h => hl (a, b) h)
    unfold Watch.new
    rw [Option.mem_def] at ey
    simp only [ey, Option.bind_eq_bind, Option.bind_some]
    match y, hy with
    | .error _, _ => exact ⟨_, rfl, nofun⟩
    | .ok (L, plan), hy =>
      obtain ⟨n, rounds, pl, -, eo, -, st⟩ := hy _ rfl
      obtain ⟨c, ec, hc⟩ := (P.new plan n rounds (tagOf (SeedEngine.rid r (Order.held l))) pl).1
      refine ⟨_, Option.map_eq_some_iff.2 ⟨c, ec, rfl⟩, ?_⟩
      rintro _ ⟨⟩
      exact ⟨n, rounds, 0, _, _, hc, (laws.serves.plan _ _ _ pl).2.1, stands_no_lists st, eo⟩
  · obtain ⟨a, c, e, h⟩ := P.round _ n rounds k m hr
    refine ⟨_, Option.map_eq_some_iff.2 ⟨_, e, rfl⟩, fun ha => ?_⟩
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 ha
    exact ⟨n, rounds, k + 1, U, carried, (h l hl).2.2, last, st, ho⟩
  · obtain ⟨⟨_, e, rfl⟩, ⟨d, ed, -⟩, stand⟩ := P.state _ n rounds k hr
    unfold Watch.seen
    simp only [e, Option.bind_eq_bind, Option.bind_some, decide_eq_true_eq]
    split
    · next hk =>
      obtain ⟨y, ey, hy⟩ := (R.replies _ n U carried _ _ st (stand (by omega))).2 (by omega)
      rw [Option.mem_def] at ey
      simp only [given, st.formed.1, if_true, Option.bind_some, ey, ed]
      exact ⟨_, rfl, by rintro _ ⟨⟩; exact ho ▸ hy⟩
    · exact ⟨_, rfl, nofun⟩

end Refine.Yedoma.Proof.Batch
