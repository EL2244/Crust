import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterRoll
-- A copy of `MoulinUnaided.Proof.EngineWitness.EnterRound`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {H : Bytes → Out} {U : Moulin.Engine.Upper F} {ρ : Moulin.Engine.Rules G} {s : Moulin.Engine.Crs G}

def seats (t : Moulin.Engine.Task G) : List (Moulin.Engine.Party G) := t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)
theorem seats_nodup (t : Moulin.Engine.Task G) : (seats t).Nodup :=
  List.nodup_append.2 ⟨sort_nodup _ _, sort_nodup _ _, fun a ha b hb e => by simp at ha hb; exact hb.2 (e ▸ ha)⟩
theorem mem_seats {t : Moulin.Engine.Task G} {j} : j ∈ seats t ↔ j ∈ t.old ∪ t.new := by simp [seats]; tauto
theorem place_of {t : Moulin.Engine.Task G} {j} (h : j ∈ t.old ∪ t.new) : ∃ c : ℕ, (seats t)[c]? = some j :=
  List.mem_iff_getElem?.1 (mem_seats.2 h)
theorem seat_ne {t : Moulin.Engine.Task G} {c c' : ℕ} {j j'} (h : (seats t)[c]? = some j) (h' : (seats t)[c']? = some j') (hc : c' ≠ c) :
    j' ≠ j := by
  rintro rfl
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 h'
  exact hc ((seats_nodup t).getElem_inj_iff.1 (e2.trans e1.symm))
def Placed (d : Moulin.Engine.Digest G) (giv : Moulin.Engine.Dealt) (r : Stop G (Option (Moulin.Engine.Kept G))) (y : Moulin.Engine.Seen G) (w : Moulin.Engine.World G) (c : ℕ) (j : Moulin.Engine.Party G) : Prop :=
  (∃ a, w.runs[c]? = some (landed a r) ∧ a.party = j ∧ a.dg = d ∧ a.rest = none ∧ a.given = giv) ∧
    y.elim {} (·.1) = (sentOf r).body ∧ Marks w d j r
theorem Placed.keep {d : Moulin.Engine.Digest G} {giv r y} {w w' : Moulin.Engine.World G} {c j} (h : Placed d giv r y w c j) (h1 : w'.runs[c]? = w.runs[c]?)
    (h2 : ∀ e, sealsAt w' e d j = sealsAt w e d j) : Placed d giv r y w' c j := by
  refine ⟨h1 ▸ h.1, h.2.1, ?_⟩
  have := h.2.2
  rcases r with o | ⟨m, k⟩ <;> simpa only [Marks, h2] using this
structure Board (t : Moulin.Engine.Task G) (cs : List (Moulin.Engine.Common G)) (giv : Moulin.Engine.Party G → Moulin.Engine.Dealt) (r : Moulin.Engine.Party G → Stop G (Option (Moulin.Engine.Kept G)))
    (y : Moulin.Engine.Party G → Moulin.Engine.Seen G) (l : Moulin.Engine.Tossed G) (w : Moulin.Engine.World G) : Prop where
  len : w.runs.length = (seats t).length
  passed : w.passed = []
  fresh : cs.length ≤ 2 → w.fours = [] ∧ l = []
  seat : ∀ c j, (seats t)[c]? = some j → Placed (t, cs) (giv j) (r j) (y j) w c j
def reply (t : Moulin.Engine.Task G) (L : Moulin.Engine.Layout G) (y : Moulin.Engine.Party G → Moulin.Engine.Seen G) : Moulin.Engine.Common G :=
  ⟨common t L fun j => (y j).elim {} (·.1), fun i => if i ∈ seats t then .inl ((seats t).idxOf i) else .inr 0, fun _ => [], 0⟩
theorem senders_sub (t : Moulin.Engine.Task G) (e : Moulin.Engine.Echo) : e.senders t ⊆ t.old ∪ t.new := by cases e <;> simp [Moulin.Engine.Echo.senders]
theorem honest_old {t : Moulin.Engine.Task G} (hC : Disjoint (t.old ∪ t.new) G.C) : t.old \ G.C = t.old :=
  (hC.mono_left subset_union_left).sdiff_eq_left

variable {base : U.σ → Moulin.Engine.Tossed G} {coins takes} (hU : Moulin.Engine.IdealRules H U base coins takes ρ.lay)
include hU
theorem play_round {t : Moulin.Engine.Task G} {L n cs giv r r' y l w g h} (hC : Disjoint (t.old ∪ t.new) G.C)
    (hh : (t.old.sort (· ≤ ·)).head? = some h) (B : Board t cs giv r y l w)
    (hr : ∀ j ∈ t.old ∪ t.new, ∃ m k, r j = .inr (m, k) ∧ m.echo = echoAt t n j cs.length ∧ Deaf (j ∈ t.old) m.echo k ∧
      Hops (k (relay t L g (fun i => sentOf (r i)) j)) (r' j) ∧ r' j ≠ .inl none) :
    ∃ y' l' w', Can H U base coins ρ s
        (roll (seats t) none fun c j => Coin.call (Moulin.Engine.Move.reply c (reply t L y) (held t L (fun j => (y j).elim {} (·.1)) j) 0))
        (w, l) y' (w', l') ∧
      Board t (reply t L y :: cs) (fun j => if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) j).given else giv j)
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
  set b := reply t L y
  refine Exists.elim (play_roll (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s)
    (seats_nodup t) none (fun c j => Coin.call (Moulin.Engine.Move.reply c b (held t L (fun j => (y j).elim {} (·.1)) j) 0))
    (fun c st => st.1.runs.length = (seats t).length ∧ st.1.passed = [] ∧
      (∀ c' ≥ c, st.1.runs[c']? = w.runs[c']?) ∧ (∀ e j, sealsAt st.1 e (t, cs) j = sealsAt w e (t, cs) j) ∧
      (cs.length < 2 → st.1.fours = [] ∧ st.2 = []) ∧ (cs.length = 2 → st.1.fours = [] ∧ st.2 = [] ∨
        st.1.fours.lookup (Moulin.Engine.Digest.near (t, cs)) = some g))
    (fun c y' st => ∀ j, (seats t)[c]? = some j → Placed (t, b :: cs)
      (if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) j).given else giv j) (r' j) y' st.1 c j)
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
  refine Exists.elim (play_reply (s := s) hU (l := l₁) (g := g)
    (b := b) (held := held t L (fun j => (y j).elim {} (·.1)) seat) (r := r' seat)
    (giv := if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) seat).given else giv seat) ha rfl rfl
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
    simp [b, reply, landed, ← h2, (seats_nodup t).idxOf_getElem]
  · simp only [b, reply] at hi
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
  · have := hd.apply (relay t L g (fun i => sentOf (r i)) seat) (c := w₁.coin (m.echo.getD .final) (t, cs))
      (x := if cs.length = 1 then (relay t L g (fun i => sentOf (r i)) seat).given else giv seat)
      (fun h => if_pos (echoAt_one.1 (hm ▸ h))) fun h1 h2 h3 => by
        obtain ⟨e', hn⟩ := Option.ne_none_iff_exists'.1 h2
        have q := sealsAt_some ((i4 e' h).trans (mark e' seat h (hm ▸ hn) (old_senders (fun x => h3 (x ▸ hn)) hh')))
        obtain ⟨τ, hτ, q⟩ := Option.map_eq_some_iff.1 q
        have q' : τ.coin = (sentOf (r h)).coin := congrArg Prod.snd q
        simp [Moulin.Engine.World.coin, Moulin.Engine.honest, honest_old hC, hh, relay, e, hn, hτ, q', show (sentOf (.inr (m, k))).echo = m.echo from rfl]
    rw [← this] at hk
    refine (congrArg (fun x => Hops (k x) (r' seat)) ?_).mpr hk
    rw [Moulin.Engine.Got.mk.injEq]
    exact ⟨common_congr hb, congrFun (held_congr hb) _, rfl, rfl, by simp [relay, e, sentOf], rfl⟩
end MoulinUnaided.Engine.Witness.Enter
