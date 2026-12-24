import MoulinBinary.OutBoth
/-! Phases, clones and disputes on machine code. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On
open E2E (upd)
variable {ι ι' ε τ : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc}
  {tr : ι → Entry → Processor.Place → List Nat → Tr} {W : Num → Com} {O : Oracle} {R J : Coordinator} {ask : Lang.Proc} {x : Runner} {w : World Store}
  {c : Docket} {m m' : Nat → Machine XQ Store} {F F' : List Nat × Stage PartySlots → Orc Bool}

def Slim (y : Option Store) : Prop := ∀ z, y = some z → Upto (2 ^ 31) z.1 ∧ Upto (2 ^ 31) z.2
def Thin (p : List (Option Store × Bool × Chain) × Chain) : Prop :=
  (∀ e ∈ p.1, Slim e.1 ∧ ∀ v ∈ e.2.2, Upto (2 ^ 31) v.1.tail ∧ Upto (2 ^ 31) (v.2.getD [])) ∧ ∀ v ∈ p.2, Upto (2 ^ 31) v.1.tail
theorem lean_upd {p : Pools} (h : ∀ k, Thin (p k)) {j : Nat} {v} (hv : Thin v) (k : Nat) : Thin (upd p j v k) := by
  unfold upd
  split
  · exact hv
  · exact h k
theorem Thin.add {p e z v} (h : Thin p) (he : e ∈ p.1) (hz : Slim z) (hv : Upto (2 ^ 31) v.1.tail ∧ Upto (2 ^ 31) (v.2.getD [])) :
    Thin (p.1 ++ [(z, e.2.1, e.2.2 ++ [v])], p.2) := ⟨fun y m => (List.mem_append.1 m).elim (h.1 y) fun m => List.mem_singleton.1 m ▸
  ⟨hz, fun u m => (List.mem_append.1 m).elim ((h.1 e he).2 u) fun m => List.mem_singleton.1 m ▸ hv⟩, h.2⟩
theorem relink_apes (hR : Mimic O x R.take ∧ Mimic O x R.next ∧ Mimic O x R.call) {p : Prop}
    (h : Apes O (fun y : PartySlots => p ∧ ∀ k, Slim (y k)) (c.serve m) (c.serve m')) (s : Stage Pools) (y : Move) :
    Goes O (fun q : Pools => p ∧ ∀ k, Thin (q k)) s y.Brief (c.relink m R W s y x) (c.relink m' R W s y) := by
  have go : ∀ a (t : Stage Pools) z, (s.flag = true → t.flag = true) → (y.Brief → z.Brief) → (Trim (fun q : Pools => p ∧ ∀ k, Thin (q k)) s →
      Trim (fun q : Pools => p ∧ ∀ k, Thin (q k)) t ∧ Upto (2 ^ 31) a) → Goes O (fun q : Pools => p ∧ ∀ k, Thin (q k)) s y.Brief
      (move R (fun y _ _ => .ret (a, y, false)) (min c.S.length 128) (fun k => Honest W (c.who k)) t z x)
      (move R (fun y _ _ => .ret (a, y, false)) (min c.S.length 128) (fun k => Honest W (c.who k)) t z) := fun a t z f b u => by
    obtain ⟨v, s', g1, g2, g3⟩ := move_apes (J := fun q : Pools => (p ∧ ∀ k, Thin (q k)) ∧ Upto (2 ^ 31) a)
      (sv := fun y _ _ => .ret (a, y, false)) (sv' := fun y _ _ => .ret (a, y, false)) (hon := fun k => Honest W (c.who k)) hR
      (Nat.le_trans (Nat.min_le_right c.S.length 128) (by decide)) (fun _ _ _ => ⟨_, rfl, fun j _ => .inr ⟨rfl, j, j.2⟩⟩) t z
    exact ⟨v, s', g1, fun e => g2 (f e), fun j e => (g3 ⟨⟨(u j).1.1, (u j).2⟩, (u j).1.2⟩ (b e)).imp_right fun r => ⟨r.1, r.2.1.1, r.2.2⟩⟩
  have plain := go [] s y id id fun j => ⟨j, .nil⟩
  cases y with
  | take k | skip k => exact .rest id id
  | xof _ | drop _ | next _ => exact plain
  | hand k a =>
    simp only [Docket.relink]
    split
    · exact plain
    cases e : (s.side k).1[num a.nat.tail]? with
    | none => exact .rest id id
    | some e' =>
    have me := List.mem_of_getElem? e
    have sh : ∀ {n : Nat} {u : Bytes}, ((s.side k).2.map (·.1) ++ s.queue k)[n]? = some u → Trim (fun q : Pools => p ∧ ∀ k, Thin (q k)) s → Upto (2 ^ 31) u.tail :=
      fun z j => (List.mem_append.1 (List.mem_of_getElem? z)).elim (fun m => let ⟨v, a, b⟩ := List.mem_map.1 m; b ▸ (j.1.2 k).2 v a) (j.2.2 k _)
    simp only [Option.elim]
    split
    · next u _ z =>
      obtain ⟨r, g, t⟩ := h (fun _ => e'.1) k u
      refine ⟨none, _, g.map _, fun f => by simp only [f, Bool.true_or], fun j _ => ?_⟩
      exact (t ⟨j.1.1, fun _ => ((j.1.2 k).1 _ me).1⟩ (sh z j)).imp (fun f => by simp only [f, Bool.or_true]) fun q =>
        ⟨q.1.map _, ⟨j.1.1, lean_upd j.1.2 ((j.1.2 k).add me (q.2.1.2 k) ⟨sh z j, q.2.2⟩)⟩, j.2⟩
    · next u _ z =>
      exact .rest (fun f => by simp only [f, Bool.true_or]) fun j =>
        ⟨⟨j.1.1, lean_upd j.1.2 ((j.1.2 k).add me ((j.1.2 k).1 _ me).1 ⟨sh z j, .nil⟩)⟩, j.2⟩
    · next u r _ z =>
      split
      · refine go _ _ _ id (fun _ => by split <;> nofun) fun j => ⟨⟨⟨j.1.1, lean_upd j.1.2 ⟨(j.1.2 k).1, fun v q => (((j.1.2 k).1 _ me).2 v q).1⟩⟩, j.2⟩, ?_⟩
        exact (((j.1.2 k).1 _ me).2 _ (List.mem_of_getLast? z)).2
      · exact .rest id id
    · exact .rest id id
theorem partySlots_slim (hw : Short w) (k : Nat) : Slim (c.partySlots w k) := fun y e => by
  obtain ⟨Q, q, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 q).1
  exact hw.procs Q (List.mem_of_getElem? u)
theorem opening_le {K : τ → Prop} {st st'} (h : ∀ s m, Goes O K s m.Brief (st s m) (st' s m)) {G G' : List Nat × Stage τ → Orc Bool}
    (h1 : ∀ r, Trim K r.2 → (Orc.under O (G r)).E ind ≤ (Orc.under O (G' r)).E ind) (h2 : ∀ r, r.2.flag = true → 1 ≤ (Orc.under O (G' r)).E ind)
    {P : Player τ} (hP : P.Budget Move.long 0) (hx : Mimic O x R.open) {y : τ} (hy : K y) (hs : ∀ v ∈ c.strings, Upto (2 ^ 31) v.nat) :
    (Orc.under O ((c.opening R W w y x).bind fun r => (P.via st r.2).bind G)).E ind ≤
      (Orc.under O ((c.opening R W w y).bind fun r => ((halt P).via st' r.2).bind G')).E ind := by
  simp only [Docket.strings, List.forall_mem_cons] at hs
  unfold Docket.opening
  refine whole_le (l := []) h h1 h2 hP nofun hx ⟨hy, ⟨.zeros (by decide), .zeros (by decide)⟩, fun k a m => ?_⟩ hs.1 hs.2.1 hs.2.2.1 ⟨?_, encQ_lt _⟩
  · dsimp only at m
    split at m
    · exact List.mem_singleton.1 m ▸ hs.1
    · cases m
  · rw [length_encQ, E2E.PB.Alg.tab_len]; decide
theorem opening_one {G : Stage τ → Orc Bool} (h2 : ∀ r, r.flag = true → 1 ≤ (Orc.under O (G r)).E ind) (f : w.flag = true) (y : τ) :
    1 ≤ (Orc.under O ((c.opening R W w y).bind fun r => G r.2)).E ind := by
  unfold Docket.opening
  dsimp only
  generalize hs : Stage.mk .. = s
  obtain ⟨r, z, f', g, -⟩ := run_apes O Lang.Proc.events s R.open c.req.nat c.M.nat c.seen.nat (encQ (E2E.tab 3840 c.yp))
  rw [under_bind, gives_under g]
  exact h2 _ (by simp only [← hs, f, Bool.true_or])
section
variable (hR : Mimic O x R.open ∧ Mimic O x R.take ∧ Mimic O x R.next ∧ Mimic O x R.call) (hw : Short w) (hs : ∀ v ∈ c.strings, Upto (2 ^ 31) v.nat)
  (h : Apes O (fun y : PartySlots => True ∧ ∀ k, Slim (y k)) (c.serve m) (c.serve m'))
  (h1 : ∀ r, Upto (2 ^ 31) r.2.phaseCoord.1 ∧ Upto (2 ^ 31) r.2.phaseCoord.2 → (Orc.under O (F r)).E ind ≤ (Orc.under O (F' r)).E ind)
  (h2 : ∀ r, r.2.flag = true → 1 ≤ (Orc.under O (F' r)).E ind)
include hR hw hs h h1 h2
theorem plain_le {P : Player PartySlots} (hP : P.Budget Move.long 0) :
    (Orc.under O ((c.stage m R W w P x).bind F)).E ind ≤ (Orc.under O ((c.stage m' R W w (halt P)).bind F')).E ind := by
  simp only [Docket.stage, bind_bind]
  exact opening_le (move_apes hR.2 (Nat.le_trans (Nat.min_le_right ..) (by decide)) h) (fun r t => h1 r t.2.1) h2 hP hR.1 ⟨trivial, partySlots_slim hw⟩ hs
theorem linked_le {P : Player Pools} (hP : P.Budget Move.long 0) :
    (Orc.under O ((c.linked m R W w P x).bind F)).E ind ≤ (Orc.under O ((c.linked m' R W w (halt P)).bind F')).E ind := by
  simp only [Docket.linked, bind_bind, map_bind']
  refine opening_le (relink_apes hR.2 h) (fun r t => h1 _ t.2.1) (fun r f => h2 _ f) hP hR.1 ⟨trivial, fun k => ⟨fun e q => ?_, nofun⟩⟩ hs
  rcases List.mem_cons.1 q with rfl | q
  · exact ⟨partySlots_slim hw k, nofun⟩
  · obtain ⟨Q, u, rfl⟩ := List.mem_map.1 q
    exact ⟨fun z v => Option.some.inj v ▸ hw.procs Q (List.mem_filter.1 u).1, nofun⟩
end
theorem plain_one (h2 : ∀ r, r.2.flag = true → 1 ≤ (Orc.under O (F' r)).E ind) (f : w.flag = true) :
    1 ≤ (Orc.under O ((c.stage m R W w (.ret [])).bind F')).E ind := by
  simp only [Docket.stage, bind_bind]
  exact opening_one (G := fun s => F' ([], s)) (fun r f => h2 _ f) f _
theorem linked_one (h2 : ∀ r, r.2.flag = true → 1 ≤ (Orc.under O (F' r)).E ind) (f : w.flag = true) :
    1 ≤ (Orc.under O ((c.linked m R W w (.ret [])).bind F')).E ind := by
  simp only [Docket.linked, bind_bind, map_bind', Prog.via, ret_bind]
  exact opening_one (G := fun s : Stage Pools => F' ([], { s with side := fun k => ((s.side k).1.find? (·.2 = (true, (s.side k).2))).bind (·.1) }))
    (fun r f => h2 _ f) f _
def noDocket : Docket := ⟨0, [], [], [], [], fun _ => 0⟩
theorem coordinator_on (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (hD : ∀ i, ∃ F, InPlace (D i) phaseEntry (fun _ => False) F)
    (hN : ∀ e, Tidy fun _ => phaseEntry e) (hE : ∀ p ∈ [R.open, R.take, R.next, R.call, ask, J.open, J.take, J.next, J.call], ∃ e, phaseEntry e = p)
    {red red' red''} (g1 : Finishes (fun e => opened (code e)) R red) (g2 : Finds (fun e => opened (code e)) R ask red')
    (g3 : Copied (fun e => opened (code e)) R ask red red') (g4 : Judges (fun e => opened (code e)) J red'') :
    CoordinatorOn B code D phaseEntry R ask J (reduceOn tr noDocket red) (reduceOn tr (noDocket, []) red') (reduceOn tr ⟨0, 0, [], [], [], []⟩ red'') := by
  have fine : ∀ {O x}, (∀ e, Mimic O x (phaseEntry e)) → (Mimic O x R.open ∧ Mimic O x R.take ∧ Mimic O x R.next ∧ Mimic O x R.call) ∧ Mimic O x ask ∧
      Mimic O x J.open ∧ Mimic O x J.take ∧ Mimic O x J.next ∧ Mimic O x J.call := fun {O x} h => by
    have k : ∀ p ∈ [R.open, R.take, R.next, R.call, ask, J.open, J.take, J.next, J.call], Mimic O x p := fun p m => (hE p m).elim fun e q => q ▸ h e
    simp only [List.forall_mem_cons] at k
    obtain ⟨a, b, c, d, e, f, g, i, j, -⟩ := k
    exact ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩
  have ap : ∀ {O} {X : Nat → Picks ι Entry} {c : Docket}, (∀ j, (X j).Ok B code) → (∀ v ∈ c.strings, Upto (2 ^ 31) v.nat) →
      Apes O (fun y : PartySlots => True ∧ ∀ k, Slim (y k)) (c.serve fun j => roving B code (X j)) (c.serve fun _ => prog code) := fun hX hs y k a =>
    let ⟨r, u, v⟩ := serve_apes hB hT hX _ (hs _ (.tail _ (.head _))) y k a
    ⟨r, u, fun j l => (v j.2 l).imp_right fun e => ⟨e.1, ⟨trivial, e.2.1⟩, e.2.2⟩⟩
  refine ⟨bounded_on hB hT hD hN _ g1 (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => ?_,
    bounded_on hB hT hD hN _ g2 (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => ?_,
    bounded_on hB hT hD hN _ g3.1 (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => ?_,
    bounded_on hB hT hD hN _ g3.2 (fun O W c w X x P _ hw hX hx hs hP => ?_) fun O W c w _ f => ?_,
    bounded_on hB hT hD hN _ g4 (fun O W c w X x P hW hw hX hx hs hP => ?_) fun O W c w hW f => ?_⟩
  · exact plain_le (fine hx).1 hw hs (ap hX hs) (fun _ _ => Rat.le_refl) (fun _ => amiss_flag c) hP
  · exact plain_one (fun _ => amiss_flag c) f
  · exact plain_le (fine hx).1 hw hs (ap hX hs) (fun _ => lacking_le (fine hx).2.1 c) (fun _ => lacking_one c) hP
  · exact plain_one (fun _ => lacking_one c) f
  · exact linked_le (fine hx).1 hw hs (ap hX hs) (fun _ _ => Rat.le_refl) (fun _ => amiss_flag c) hP
  · exact linked_one (fun _ => amiss_flag c) f
  · exact linked_le (fine hx).1 hw hs (ap hX hs) (fun _ => lacking_le (fine hx).2.1 c) (fun _ => lacking_one c) hP
  · exact linked_one (fun _ => lacking_one c) f
  all_goals
    have n : (W c.d).N ≤ 256 := Nat.le_trans (hW c.d).2.2.2.1 (by decide)
    simp only [misjudged_eq, leadJ]
  · simp only [List.forall_mem_cons] at hs
    refine whole_le (J := fun _ => True) (sit_apes (fine hx).2.2.2 n fun _ k a => ?_) (fun r _ => ((rest_equal c r.2).map _).le)
      (fun _ => rest_one c) hP (fun y q k a e => ?_) (fine hx).2.2.1 ⟨trivial, ⟨.zeros (by decide), .nil⟩, fun _ _ q => absurd q List.not_mem_nil⟩
      hs.2.1 hs.1 .nil .nil
    · obtain ⟨y, u, v⟩ := answer_apes (O := O) (W := W) hB hT hX hw k a
      exact ⟨_, u, fun _ => v⟩
    · subst e
      unfold Plaint.lead at q
      split at q
      · cases q
      · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate, reduceCtorEq, and_false, false_or, List.not_mem_nil,
          or_false, Move.hand.injEq] at q
        simpa only [q.2, Octets.nat, List.length_map] using hs.2.2.1.1
  · refine whole_one (J := fun _ => False) (sit_apes (m := fun _ => prog code) (fine fun e => fine_text (hN e)).2.2.2 n fun _ k a => ?_)
      (fun _ => rest_one c) _ _ f ..
    obtain ⟨y, -, u⟩ := hear_equal (O := O) (code := code) (W := W) (w := w) k a
    exact ⟨_, u, nofun⟩
end Threshold.Moulin.Out
