import MoulinUnaided.Carries.Proof.Honest.EnterRoll
import MoulinUnaided.Proof.EngineWitness.EnterRound
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {H : Bytes → Out} {U : Moulin.Engine.Upper F} {ρ : Moulin.Engine.Rules G} {s : Moulin.Engine.Crs G}

def replyC (t : Moulin.Engine.Task G) (L : Moulin.Engine.Layout G) (y : Moulin.Engine.Party G → Moulin.Engine.Seen G) : Moulin.Engine.Common G :=
  ⟨commonC t L fun j => (y j).elim {} (·.1), fun i => if i ∈ seats t then .inl ((seats t).idxOf i) else .inr 0, fun _ => [], 0⟩

variable {base : U.σ → Moulin.Engine.Tossed G} {coins takes} (hU : Moulin.Engine.IdealRules H U base coins takes ρ.lay)
include hU
theorem play_roundC {t : Moulin.Engine.Task G} {L n cs giv r r' y l w g h} (hC : Disjoint (t.old ∪ t.new) G.C)
    (hh : (t.old.sort (· ≤ ·)).head? = some h) (B : Board t cs giv r y l w)
    (hr : ∀ j ∈ t.old ∪ t.new, ∃ m k, r j = .inr (m, k) ∧ m.echo = echoAt t n j cs.length ∧ Deaf (j ∈ t.old) m.echo k ∧
      Hops (k (relayC t L g (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none) :
    ∃ y' l' w', CanC H U base coins ρ s
        (roll (seats t) none fun c j => Coin.call (Moulin.Engine.Move.reply c (replyC t L y) (heldC t L (fun j => (y j).elim {} (·.1)) j) 0))
        (w, l) y' (w', l') ∧
      Board t (replyC t L y :: cs) (fun j => if cs.length = 1 then (relayC t L g (fun i => sentOf (r i)) j).given else giv j)
        r' y' l' w' := by
  have hb : ∀ j ∈ t.old ∪ t.new, (y j).elim {} (·.1) = (sentOf (r j)).body := fun j hj =>
    (place_of hj).elim fun c hc => (B.seat c j hc).2.1
  have mark : ∀ e j j', echoAt t n j cs.length = some e → j' ∈ e.senders t →
      sealsAt w e (t, cs) j' = some ((sentOf (r j')).dealing, (sentOf (r j')).coin) := by
    intro e j j' hn hj'
    obtain ⟨c, hc⟩ := place_of (senders_sub t e hj')
    obtain ⟨m, k, e', hm, -⟩ := hr j' (senders_sub t e hj')
    obtain ⟨-, -, h1⟩ := B.seat c j' hc
    rw [echoAt_spec hn j' hj'] at hm
    rw [e'] at h1 ⊢
    exact h1 e hm hj'
  have hh' : h ∈ t.old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  set b := replyC t L y
  refine Exists.elim (play_rollC (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s)
    (seats_nodup t) none (fun c j => Coin.call (Moulin.Engine.Move.reply c b (heldC t L (fun j => (y j).elim {} (·.1)) j) 0))
    (fun c st => st.1.runs.length = (seats t).length ∧ st.1.passed = [] ∧
      (∀ c' ≥ c, st.1.runs[c']? = w.runs[c']?) ∧ (∀ e j, sealsAt st.1 e (t, cs) j = sealsAt w e (t, cs) j) ∧
      (cs.length < 2 → st.1.fours = [] ∧ st.2 = []) ∧ (cs.length = 2 → st.1.fours = [] ∧ st.2 = [] ∨
        st.1.fours.lookup (Moulin.Engine.Digest.near (t, cs)) = some g))
    (fun c y' st => ∀ j, (seats t)[c]? = some j → Placed (t, b :: cs)
      (if cs.length = 1 then (relayC t L g (fun i => sentOf (r i)) j).given else giv j) (r' j) y' st.1 c j)
    (st := (w, l)) ?_ ⟨B.len, B.passed, fun _ _ => rfl, fun _ _ => rfl, fun h => B.fresh h.le,
      fun h => .inl (B.fresh h.le)⟩) ?_
  rotate_right
  · rintro y' ⟨⟨w', l'⟩, h1, ⟨i1, i2, -, -, i3, -⟩, h3⟩
    exact ⟨y', l', w', h1, i1, i2, fun hl => i3 (by simpa using hl), fun c j hc => h3 c j hc j hc⟩
  rintro c j ⟨w₁, l₁⟩ hc ⟨i1, i2, i3, i4, i5, i6⟩
  have hj := mem_seats.1 (List.mem_of_getElem? hc)
  obtain ⟨m, k, e, hm, hd, hk, hne⟩ := hr j hj
  obtain ⟨⟨a, ha, rfl, hdg, hrest, hgiv⟩, -⟩ := B.seat c _ hc
  have hlen : Moulin.Engine.Digest.near (t, cs) ≠ Moulin.Engine.Digest.near (t, b :: cs) := fun h => by simpa using Moulin.Engine.Digest.length_of_near h
  rw [e, ← i3 c le_rfl] at ha
  obtain ⟨seat, dg, x, first, rest, given, wait, kept⟩ := a
  dsimp only at *
  subst hdg hrest hgiv
  refine Exists.elim (play_replyC (s := s) hU (l := l₁) (g := g)
    (b := b) (held := heldC t L (fun j => (y j).elim {} (·.1)) seat) (r := r' seat)
    (giv := if cs.length = 1 then (relayC t L g (fun i => sentOf (r i)) seat).given else giv seat) ha rfl rfl
    (fun _ => ⟨?_, fun j i hi => ?_⟩) (fun n hn j hj => ?_) (fun h4 => i6 (echoAt_four (hm ▸ h4))) ?_ ?_ hne) ?_
  rotate_right
  · rintro y' ⟨f, l', p2, p4, p1⟩
    have hcl : c < w₁.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    refine ⟨y', _, p1, ⟨by simp [i1], i2, fun c' hc' => ?_, fun e j => (sealsAt_other (.inr hlen) _ _).trans (i4 e j),
      fun h => ?_, fun h => ?_⟩, fun j hj => ?_, fun c' hc' y' hq j hj => (hq j hj).keep ?_
        fun e => sealsAt_other (.inl (seat_ne hc hj hc'.ne)) _ _⟩
    · dsimp only; rw [List.getElem?_set_ne (by omega), i3 c' (by omega)]
    · rw [if_neg fun h4 => by have := echoAt_four (hm ▸ h4); omega] at p4
      exact p4.1 ▸ p4.2 ▸ i5 h
    · split_ifs at p4
      · exact .inr p4
      · exact p4.1 ▸ p4.2 ▸ i6 h
    · obtain rfl := Option.some.inj (hc.symm.trans hj)
      exact ⟨⟨_, by dsimp only; rw [List.getElem?_set_self hcl], rfl, rfl, rfl, rfl⟩, p2, marks_tagged _ _ _ _⟩
    · dsimp only; rw [List.getElem?_set_ne (by omega)]
  · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hc
    simp [b, replyC, landed, ← h2, (seats_nodup t).idxOf_getElem]
  · simp only [b, replyC] at hi
    split at hi
    · cases hi; rw [i1]; exact List.idxOf_lt_length_iff.2 ‹_›
    · cases hi
  · show (sealsAt w₁ n (t, cs) j).isSome
    rw [i4, mark n seat j (hm ▸ hn) (mem_sdiff.1 hj).1]; rfl
  · show _ = if m.echo = some .one then ∑ i ∈ t.old \ G.C, (sealsAt w₁ .one (t, cs) i).elim 0 (·.1 seat) else giv seat
    simp only [hm, echoAt_one, honest_old hC]
    split
    · exact sum_congr rfl fun i hi => by
        rw [i4, mark .one seat i (echoAt_one.2 ‹_›) (mem_union_left _ hi)]; rfl
    · rfl
  · have := hd.apply (relayC t L g (fun i => sentOf (r i)) seat) (c := w₁.coin (m.echo.getD .final) (t, cs))
      (x := if cs.length = 1 then (relayC t L g (fun i => sentOf (r i)) seat).given else giv seat)
      (fun h => if_pos (echoAt_one.1 (hm ▸ h))) fun h1 h2 h3 => by
        obtain ⟨e', hn⟩ := Option.ne_none_iff_exists'.1 h2
        have q := sealsAt_some ((i4 e' h).trans (mark e' seat h (hm ▸ hn) (old_senders (fun x => h3 (x ▸ hn)) hh')))
        obtain ⟨τ, hτ, q⟩ := Option.map_eq_some_iff.1 q
        have q' : τ.coin = (sentOf (r h)).coin := congrArg Prod.snd q
        simp [Moulin.Engine.World.coin, Moulin.Engine.honest, honest_old hC, hh, relayC, e, hn, hτ, q', show (sentOf (.inr (m, k))).echo = m.echo from rfl]
    rw [← this] at hk
    refine (congrArg (fun x => Hops (k x) (r' seat)) ?_).mpr hk
    rw [Moulin.Engine.Got.mk.injEq]
    exact ⟨common_congrC hb, congrFun (held_congrC hb) _, rfl, rfl, by simp [relayC, e, sentOf], rfl⟩
end MoulinUnaided.Engine.Witness.Enter
