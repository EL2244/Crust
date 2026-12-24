import Graupel.Moves.Proof.RareCcaSpoilt
/-! # The reduction to one capsule beside the game on hidden keys -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Cca
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : Table L kem} {v v' : Vault L kem} {x : Door L kem}
  {κ : Pairs L kem} {Q n : ℕ} {ρ : Room L} {l : List (Mark L kem.CT)} {s : Seat L} {d : kem.DK} {u k : Key} {j : Source L kem}

variable (κ Q s n d u k j) in
/-- The game, whose value at the source j is u, and the reduction, whose capsule is made on u and has the key k, run alike. -/
structure Sync (ρ : Room L) (z : St L kem) (t : Bool × Vault L kem) : Prop where
  live : t.1 = false
  sane : Sane κ Q ρ z
  near : Near (star s (kem.encaps (publics κ s) u).1 j) (junk s κ d) z.1 t.2
  source : z.1.Hidden j.h
  honest : s ∉ z.1.fallen
  once : ¬ Twice ((kem.encaps (publics κ s) u).1, k) t.2
  stage : z.1.toward s ≤ n ∧ (∀ k, .used j.h k j.x true ∉ z.1.log) ∨ slot s n z.1.log = some (kem.encaps (publics κ s) u, j) ∧
    slot s n t.2.log = some (((kem.encaps (publics κ s) u).1, k), j) ∧ j.h.ends.2 = j.h.ends.1
theorem one_equal {c : kem.CT} {m : List (Event L kem.CT)} (o : m.countP (equal c) < 2) {K a b K' a' b'} (i : .wrapped c K a b true ∈ m)
    (i' : .wrapped c K' a' b' true ∈ m) : a = a' := by
  induction m with
  | nil => cases i
  | cons e m ih =>
    have no {K a b K' a' b'} (z : .wrapped c K a b true = e) (q : .wrapped c K' a' b' true ∈ m) : False := by
      have : m.countP (equal c) ≠ 0 := fun z => countP_equal.1 z _ _ _ q
      rw [← z, List.countP_cons_of_pos (by simp [equal])] at o; omega
    rcases List.mem_cons.1 i with z | i <;> rcases List.mem_cons.1 i' with z' | i'
    · exact (Event.wrapped.inj (z.trans z'.symm)).2.2.1
    · exact (no z i').elim
    · exact (no z' i).elim
    · exact ih ((List.sublist_cons_self ..).countP_le.trans_lt o) i i'
theorem news_coins {w : Caps L kem} {h κ' me fresh k' tid} (m : .used h κ' (.capsule me fresh k' tid) true ∈ news F g w x v) :
    ∃ a ek r d, x = .key a ek (.send r me fresh k' tid d) ∧ v.label a (coinAt a me) = some h := by
  rcases x with ⟨a, ek, x⟩ | _ | _ | _ | _
  · rcases List.mem_append.1 (news_key .. ▸ m) with m | m
    · cases x <;> simp [closing] at m
    obtain ⟨r, i, m⟩ := List.mem_flatMap.1 m
    obtain ⟨h', c, ⟨z, -⟩ | ⟨z, -⟩⟩ := (mem_marks m).resolve_left (by simp)
    swap; · cases (Event.used.inj z).2.2.2
    obtain ⟨rfl, -, z, -⟩ := Event.used.inj z
    cases x <;> simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at i
    case send => subst i; cases z; exact ⟨_, _, _, _, rfl, c⟩
    case link r _ k _ _ _ => cases q : (v.ring a).sent r k <;> simp [q] at i; rcases i with rfl | rfl <;> cases z
    case keep => rcases i with rfl | i; · cases z
                 obtain ⟨_, -, rfl⟩ := List.mem_map.1 i; cases z
    all_goals subst i; cases z
  · simp [news] at m
  · rename_i a _; simp only [news] at m; cases z : v.origin a <;> simp [z] at m
  all_goals cases m
theorem slot_placed {w : Caps L kem} {a ek r} (f : a ∉ v.fallen) (f' : s ∉ v.fallen) (c : v.label a (coinAt a j.me) = some j.h) (o : v.toward s = n)
    (i : (turn F g w (.key a ek (.send r j.me j.fresh j.k j.tid s)) v).2.log.countP (equal (capsule g w v a ek j.me j.fresh j.k j.tid s).1) < 2) :
    slot s n (turn F g w (.key a ek (.send r j.me j.fresh j.k j.tid s)) v).2.log = some (capsule g w v a ek j.me j.fresh j.k j.tid s, j) := by
  obtain ⟨h, k', z, c', -, z'⟩ := trace_send (me := j.me) (fresh := j.fresh) (k := j.k) (tid := j.tid) f
  obtain rfl := Option.some.inj (c.symm.trans c')
  rw [turn_log, news_send, z', decide_eq_true f'] at i ⊢
  have e : slot s n (.used j.h k' j.x true :: v.log) = none := (slot_same (t := [_]) (.inr rfl)).trans (slot_none o.le)
  rw [List.cons_append, List.countP_cons_of_pos (by simp [equal]), List.singleton_append, List.countP_cons_of_neg (by simp [equal])] at i
  simp only [List.cons_append, List.nil_append, slot] at e ⊢
  rw [e, places, if_pos ⟨rfl, by rw [z], (toward_eq ..).symm.trans o, by omega⟩]; rfl
/-- One call keeps both runs alike, or stops the reduction, or leaves the slot to another source. -/
theorem Sync.step {t} (c : Sync κ Q n s d u k j ρ (v, l) t) (o : ρ.Lets x) :
    let y := ((kem.encaps (publics κ s) u).1, k); let z := step F (update g j.cell u) x (v, l); let r := probed F s n (κ s.1 s.2).2 y g x t
    z.1 = r.1 ∧ Sync κ Q n s d u k j (ρ.next x) z.2 r.2 ∨ Spoilt s n (kem.encaps (publics κ s) u) j z.2 ∧
      (r.2 = (true, t.2) ∧ (slot s n v.log = none ∨ ∀ k' z, .asked k' z ∉ news F (update g j.cell u) .own x v) ∨
        slot s n v.log = none ∧ Lost s n y j r.2) := by
  intro y z r
  obtain ⟨b, v'⟩ := t
  obtain rfl : b = false := c.live
  have N : Near _ _ v v' := c.near
  have star : v.Hidden (star s y.1 j) := ⟨c.source.1, c.honest⟩
  have few : v.log.countP (equal y.1) < 2 := like_equal N.log _ ▸ not_le.1 c.once
  have same (i : (news F (update g j.cell u) .own x v).countP (aims s) = 0) : slot s n z.2.1.log = slot s n v.log :=
    (congrArg _ (turn_log ..)).trans (slot_same (.inr i))
  by_cases stop : Stops s n y v' x
  · have e : r.2 = (true, v') := congrArg Prod.snd (if_pos (.inr stop))
    rcases x with ⟨a, ek, x⟩ | _ | ⟨a, _⟩ | _ | _ <;> try exact stop.elim
    · cases x <;> try exact stop.elim
      · obtain ⟨h, _, b, m⟩ := stop
        obtain ⟨_, m⟩ := (like_used N.log).1 ⟨_, m⟩
        exact .inr ⟨.inl (repeat_clash c.sane o m), .inl ⟨e, .inr fun _ _ => send_plain c.sane o⟩⟩
      · rename_i r' me k' tid got
        obtain ⟨rfl, rfl, p, p'⟩ := stop
        have i : slot a n v.log = none := slot_none (N.toward a ▸ not_lt.1 p)
        have i' : ((v.ring a).sent r' k').isSome := by rcases N.sent a r' k' with ⟨-, q⟩ | ⟨_, _, _, q, -⟩ <;> simp_all
        refine .inr ⟨.inr (.inr ⟨by rw [same ((news_aims a).resolve_right (by simp)), i]; simp, ?_⟩), .inl ⟨e, .inl i⟩⟩
        iterate 4 right
        simp only [z, Rare.step, added, noted, i', if_true]; exact List.mem_cons_self
    · have i : ∀ k' z, .asked k' z ∉ news F (update g j.cell u) .own (.fall a ‹_›) v := fun _ _ m => by
        simp only [news] at m; cases q : v.origin a <;> simp [q] at m
      have i' : .fell a ∈ z.2.2 := by simp [z, Rare.step, added, noted]
      refine .inr ⟨?_, .inl ⟨e, .inr i⟩⟩
      rcases stop with rfl | m
      · exact .inr (.inl fun p => p.2 i')
      rcases c.stage with p | p
      · refine .inr (.inr ⟨by rw [same ((news_aims s).resolve_right (by simp)), slot_none p.1]; simp, .inr (.inr (.inr (.inl fun q => ?_)))⟩)
        simp only [z, Rare.step, turn_log, List.countP_append] at q
        exact countP_equal.1 ((like_equal N.log _).trans (Nat.eq_zero_of_add_eq_zero_left q)) _ _ _ m
      · obtain rfl := one_equal (not_le.1 c.once) m (slot_wrapped p.2.1)
        exact .inr (.inl fun p => p.1 i')
  let W := swapped s n (κ s.1 s.2).2 y
  have go : r = if Twice y (turn F g W x v').2 then ((turn F g W x v').1, true, v') else ((turn F g W x v').1, false, (turn F g W x v').2) :=
    if_neg (by simpa using stop)
  have lost (p : v.toward s ≤ n) (q : slot s n (turn F g W x v').2.log ≠ some (y, j)) (q' : n < (turn F g W x v').2.toward s ∨
      ¬ (turn F g W x v').2.Hidden j.h ∨ ∃ k, .used j.h k j.x true ∈ (turn F g W x v').2.log) : Lost s n y j r.2 := by
    rw [go]; split
    · exact ⟨by rw [slot_none (N.toward s ▸ p)]; simp, .inl rfl⟩
    · exact ⟨q, .inr q'⟩
  have close (e : turn F g W x v' = turn F (update g j.cell u) W x v') (p : (turn F (update g j.cell u) W x v').1 = z.1 ∧
      Near (Cca.star s y.1 j) (junk s κ d) z.2.1 (turn F (update g j.cell u) W x v').2) (f : z.2.1.Hidden j.h)
      (q : ¬ Twice y (turn F g W x v').2 → z.2.1.toward s ≤ n ∧ (∀ k, .used j.h k j.x true ∉ z.2.1.log) ∨
        slot s n z.2.1.log = some (kem.encaps (publics κ s) u, j) ∧ slot s n (turn F g W x v').2.log = some (y, j) ∧ j.h.ends.2 = j.h.ends.1) :
      z.1 = r.1 ∧ Sync κ Q n s d u k j (ρ.next x) z.2 r.2 ∨ Spoilt s n (kem.encaps (publics κ s) u) j z.2 ∧
      (r.2 = (true, v') ∧ (slot s n v.log = none ∨ ∀ k' z, .asked k' z ∉ news F (update g j.cell u) .own x v) ∨
        slot s n v.log = none ∧ Lost s n y j r.2) := by
    rw [← e] at p
    rw [go]; split
    · rename_i i
      have := twice_luck (F := F) (g := update g j.cell u) c.sane o few (like_equal p.2.log _ ▸ i)
      exact .inr ⟨.inl this.1, .inl ⟨rfl, .inr this.2⟩⟩
    · refine .inl ⟨p.1.symm, rfl, c.sane.step F _ o, p.2, f, fun i => ?_, ‹_›, q ‹_›⟩
      rcases turn_fallen.1 i with i | ⟨_, rfl⟩; exacts [c.honest i, stop (.inl rfl)]
  have tow (a u k x) : (more v' (marks v' a u k x)).toward s = v.toward s := by
    rw [toward_eq, ← N.toward, toward_eq]; exact List.countP_append.trans (by rw [marks_aims, zero_add])
  by_cases A : ∃ k, .used j.h k j.x true ∈ news F g W x v'
  · obtain ⟨k₀, A⟩ := A
    obtain ⟨a, ek, r', e, rfl, lab⟩ := news_coins A
    have f : a ∉ v.fallen := mt (c.sane.fallen a).1 o.1
    have lab' := N.label.symm.trans lab
    have p : v.toward s ≤ n := (c.stage.resolve_right fun p => let ⟨_, m⟩ := slot_used p.2.1; stop ⟨_, _, _, m⟩).1
    have hid : z.2.1.Hidden j.h := ⟨fun i => by simpa [c.source.1] using turn_fallen.1 i, fun i => by simpa [c.source.2] using turn_fallen.1 i⟩
    by_cases P : e = s ∧ v.toward s = n
    · obtain ⟨rfl, P⟩ := P
      have w (g) : capsule g W v' a ek j.me j.fresh j.k j.tid e = y := if_pos ⟨rfl, (tow ..).trans P⟩
      have w' : capsule (update g j.cell u) .own v a ek j.me j.fresh j.k j.tid e = kem.encaps (publics κ e) u := by
        simp only [capsule, Caps.own, if_neg c.honest, look_coins lab' c.source, update_self]; rw [c.sane.keys]
      obtain ⟨h, c', ends⟩ := coin_label v a j.me
      obtain rfl := Option.some.inj (lab'.symm.trans c')
      have N' := N.turn (F := F) (g := update g j.cell u) (w := .own) (w' := W) (x := .key a ek (.send r' j.me j.fresh j.k j.tid e)) star nofun
        (by rintro _ _ _ _ _ _ _ _ ⟨⟩; exact ⟨by rw [w, w'], .inr ⟨by rw [w', Cca.star, ends], c.honest⟩⟩) nofun
      have e' : turn F g W (.key a ek (.send r' j.me j.fresh j.k j.tid e)) v' =
        turn F (update g j.cell u) W (.key a ek (.send r' j.me j.fresh j.k j.tid e)) v' := by simp only [turn, said, logged, ringed, w]
      refine close e' N' hid fun i => .inr ⟨?_, ?_, by rw [ends]⟩
      · exact w' ▸ slot_placed f c.honest lab' P (by rw [w', ← like_equal N'.2.log, ← e']; exact not_le.1 i)
      · exact w g ▸ slot_placed (N.fallen ▸ f) (N.fallen ▸ c.honest) lab ((N.toward e).trans P) (by rw [w]; exact not_le.1 i)
    · have no {g w y} {v₁ : Vault L kem} (q : v₁.toward s = v.toward s) :
          slot s n (turn F g w (.key a ek (.send r' j.me j.fresh j.k j.tid e)) v₁).2.log ≠ some (y, j) := fun i => by
        rcases slot_news (turn_log F .. ▸ i) with i | ⟨i, -, -, -, _, _, i', -⟩
        · rw [slot_none (q ▸ p)] at i; cases i
        · exact P ⟨by cases i'; rfl, q ▸ i⟩
      obtain ⟨h, k', -, c', -, z'⟩ := trace_send (me := j.me) (fresh := j.fresh) (k := j.k) (tid := j.tid) f
      obtain rfl := Option.some.inj (lab'.symm.trans c')
      exact .inr ⟨.inr (.inr ⟨no rfl, .inr (.inr (.inl ⟨k', by simp [z, Rare.step, turn_log, news_send, z']⟩))⟩),
        .inr ⟨slot_none p, lost p (no (N.toward s)) (.inr (.inr ⟨k₀, turn_log F .. ▸ List.mem_append_left _ A⟩))⟩⟩
  have e := (turn_update (N.hidden.2 c.source) id (fun k i => A ⟨k, i⟩) u).1.symm
  have no {g w y} {v₁ : Vault L kem} (q : v₁.toward s ≤ n) (q' : ∀ a u, v₁.label a u = v.label a u) :
      slot s n (turn F g w x v₁).2.log ≠ some (y, j) := fun i => by
    rcases slot_news (turn_log F .. ▸ i) with i | ⟨-, -, -, -, _, _, rfl, i, -⟩
    · rw [slot_none q] at i; cases i
    · exact A ⟨_, List.mem_cons_of_mem _ (marks_shut (x := j.x) (N.label.trans ((q' ..).symm.trans i)) (N.hidden.2 c.source) id ▸ List.mem_singleton_self _)⟩
  by_cases P : v.toward s = n ∧ ∃ a ek r me fresh k tid, x = .key a ek (.send r me fresh k tid s)
  · obtain ⟨P, a, ek, r', me, fresh, k', tid, rfl⟩ := P
    have up {g w} {v₁ : Vault L kem} (q : v₁.toward s = n) : n < (turn F g w (.key a ek (.send r' me fresh k' tid s)) v₁).2.toward s := by
      rw [toward_turn, news_send, List.countP_cons_of_pos (by simp [aims])]; omega
    exact .inr ⟨.inr (.inr ⟨no P.le fun _ _ => rfl, .inl (up P)⟩), .inr ⟨slot_none P.le,
      lost P.le (no ((N.toward s).trans P).le fun _ _ => N.label) (.inl (up ((N.toward s).trans P)))⟩⟩
  have N' := N.turn (F := F) (g := update g j.cell u) (w := .own) (w' := W) (x := x) star
    (by rintro a _ rfl; rw [junk, if_neg fun i => stop (.inl i), (c.sane.first a).1, c.sane.dk])
    (by
      rintro a ek r' me fresh k' tid b rfl
      have : capsule (update g j.cell u) W v' a ek me fresh k' tid b = capsule (update g j.cell u) .own v a ek me fresh k' tid b := by
        refine (if_neg fun i => P ⟨(tow ..).symm.trans i.2, _, _, _, _, _, _, _, by rw [i.1]⟩).trans ?_
        rw [N.fallen, N.keys, N.look star]; rfl
      exact ⟨by rw [this], .inl (by rw [this])⟩)
    (by
      rintro a ek r' me k' tid got y₁ y₂ rfl - q
      by_cases i : a = s ∧ got = y.1
      · obtain ⟨rfl, rfl⟩ := i
        have p := c.stage.resolve_left fun p => stop ⟨rfl, rfl, not_lt.2 ((N.toward a).trans_le p.1), by simp [q]⟩
        have m := slot_wrapped p.1
        rcases q : v.label a (.got y.1) with _ | h
        · exact absurd (List.findSome?_eq_none_iff.1 q _ m) (by simp [y])
        · obtain ⟨_, _, rfl, m'⟩ := got_spec q
          exact .inr (by rw [one_equal few m' m])
      · refine .inl ?_
        simp only [opened, W, swapped, Caps.own, more]
        split
        · rw [if_neg fun q => i ⟨‹_›, q⟩, c.sane.dk, ‹a = s›]
        · rw [N.ring, junk, if_neg ‹_›, c.sane.dk])
  by_cases f : z.2.1.Hidden j.h
  · refine close e N' f fun _ => c.stage.imp (fun p => ⟨?_, fun k i => ?_⟩) fun p =>
      ⟨turn_log F .. ▸ slot_append p.1 _, turn_log F .. ▸ slot_append p.2.1 _, p.2.2⟩
    · refine toward_turn.trans_le ?_
      rcases news_aims (F := F) (g := update g j.cell u) (w := .own) (v := v) (x := x) s with i | i
      · rw [i, zero_add]; exact p.1
      · have := p.1.lt_of_ne fun q => P ⟨q, i⟩
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := i
        rw [news_send, List.countP_cons, trace, marks_aims]; split <;> omega
    · obtain ⟨k', i⟩ := (like_used N'.2.log).2 ⟨k, i⟩
      rw [← e, turn_log] at i
      rcases List.mem_append.1 i with i | i
      · exact A ⟨_, i⟩
      · obtain ⟨_, i⟩ := (like_used N.log).1 ⟨_, i⟩; exact p.2 _ i
  have p := (c.stage.resolve_right fun p => f (by
    have : j.h.ends.1 ∉ z.2.1.fallen := fun i => (turn_fallen.1 i).elim c.source.1 fun ⟨_, q⟩ => stop (q ▸ .inr (slot_wrapped p.2.1))
    exact ⟨this, p.2.2 ▸ this⟩)).1
  exact .inr ⟨.inr (.inr ⟨no p fun _ _ => rfl, .inr (.inl f)⟩), .inr ⟨slot_none p,
    lost p (no ((N.toward s).trans_le p) fun _ _ => N.label) (.inr (.inl (e ▸ mt N'.2.hidden.1 f)))⟩⟩
end Graupel.Reshare.Moves.Rare.Cca
