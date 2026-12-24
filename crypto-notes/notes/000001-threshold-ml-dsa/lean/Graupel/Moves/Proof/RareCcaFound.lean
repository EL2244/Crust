import Graupel.Moves.Proof.RareCcaSlot
/-! # A guess at the secret of a capsule names a slot -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Cca
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : Table L kem} {w : Caps L kem} {v : Vault L kem}
  {x : Door L kem} {κ : Pairs L kem} {Q n : ℕ} {ρ : Room L} {l t : List (Mark L kem.CT)} {e : Mark L kem.CT} {s : Seat L}
  {y : kem.CT × Key} {j : Source L kem} {N : Seat L → ℕ}

theorem events_append : events (t ++ l) = events t ++ events l := List.filterMap_append
theorem events_suffix (i : t <:+ l) : events t <:+ events l := i.filterMap _
theorem events_added : events (added F g x (v, l)) = news F g .own x v := by
  have a : events (noted F v (turn F g .own x v).2 x (turn F g .own x v).1) = [] := List.filterMap_eq_nil_iff.2 fun e m => by
    unfold noted at m
    split at m <;> (try split at m) <;> simp at m <;> first | (subst m; rfl) | (rcases m with rfl | rfl <;> rfl) | (obtain ⟨_, -, rfl⟩ := m; rfl)
  have b : events (warned l v x) = [] := List.filterMap_eq_nil_iff.2 fun e m => by
    unfold warned at m
    split at m
    · rcases List.mem_append.1 m with m | m <;> split at m <;> simp at m <;> (subst m; rfl)
    · cases m
  simp only [added, events_append, a, b, List.nil_append, List.append_nil]
  simp [events, List.filterMap_map]
theorem calm_odd (c : Calm l) : .odd ∉ l := fun m => let ⟨_, _, o⟩ := c.one m; o (.inr (.inl rfl))
/-- Each capsule for an honest machine follows the read of its coins, and has a number below the bound N. -/
structure Framed (N : Seat L → ℕ) (ρ : Room L) (v : Vault L kem) : Prop where
  count : ∀ b, v.log.countP (aims b) + ρ.cap b ≤ N b
  framed : ∀ c K a b t, .wrapped c K a b true :: t <:+ v.log → t.countP (aims b) < N b ∧
    ∃ (j : Source L kem) (k : Key) (t' : _), t = .used j.h k j.x true :: t' ∧ j.h.ends.1 = a
theorem trace_send {a me fresh k tid} (o : a ∉ v.fallen) : ∃ h k', h.ends = (a, a) ∧ v.label a (coinAt a me) = some h ∧ v.Hidden h ∧
    trace v a (coinAt a me) (.capsule me fresh k tid) = [.used h k' (.capsule me fresh k tid) true] :=
  let ⟨h, c, z⟩ := coin_label v a me
  have i : v.Hidden h := by simp only [Vault.Hidden, z]; exact ⟨o, o⟩
  ⟨h, _, z, c, i, marks_shut c i id⟩
theorem Framed.step (a : Framed N ρ v) (b : ∀ d, d ∈ v.fallen ↔ d ∈ ρ.C) (o : ρ.Lets x) : Framed N (ρ.next x) (turn F g w x v).2 := by
  have i (d) : (news F g w x v).countP (aims d) ≤ (x.toward d).toNat := by
    rcases news_aims (F := F) (g := g) (w := w) (v := v) (x := x) d with z | ⟨_, _, _, _, _, _, _, rfl⟩
    · exact z.trans_le (Nat.zero_le _)
    · rw [news_send, List.countP_cons, trace, marks_aims]; simp [aims, Door.toward]
  refine ⟨fun d => ?_, fun c K a' d t u => ?_⟩
  · have := a.count d; have := i d; have := o.2.2.2.2 d
    simp only [turn_log, List.countP_append, Room.next]; omega
  rw [turn_log] at u
  rcases news_aims (F := F) (g := g) (w := w) (v := v) (x := x) d with z | ⟨a, ek, r, me, fresh, k, tid, rfl⟩
  · rcases List.suffix_or_suffix_of_suffix u (List.suffix_append ..) with u | ⟨p, q⟩
    · exact a.framed _ _ _ _ _ u
    rcases p with _ | ⟨_, p⟩
    · exact a.framed _ _ _ _ _ ⟨[], q.symm⟩
    rw [← q, List.suffix_append_inj_of_length_eq rfl] at u
    obtain ⟨rfl, -⟩ := List.cons.inj q
    exact absurd (by simp [aims]) (List.countP_eq_zero.1 z _ (u.1.subset List.mem_cons_self))
  obtain ⟨h, k', z, -, -, z'⟩ := trace_send (me := me) (fresh := fresh) (k := k) (tid := tid) (mt (b a).1 o.1)
  rw [news_send, z'] at u
  rcases List.suffix_cons_iff.1 u with u | u
  · obtain ⟨u', u''⟩ := List.cons.inj u
    obtain rfl := (Event.wrapped.inj u').2.2.1
    subst u''
    have := ‹Framed ..›.count d; have := o.2.2.2.2 d
    simp only [Door.toward, decide_true, Bool.toNat_true] at this
    exact ⟨(List.countP_cons_of_neg (by simp [aims])).trans_lt (show v.log.countP (aims d) < _ by omega), ⟨h, me, fresh, k, tid⟩, k', _, rfl, by rw [z]⟩
  rcases List.suffix_cons_iff.1 u with u | u
  · cases u
  · exact ‹Framed ..›.framed _ _ _ _ _ u
/-- The name of the secret of the capsule in the slot. -/
abbrev star (s : Seat L) (c : kem.CT) (j : Source L kem) : Label L kem.CT := .capsule c j.h.ends.1 s
/-- The public table is read at the hidden secret of the capsule y in the slot, with no rare event and no clash before. -/
def Found (s : Seat L) (n : ℕ) (y : kem.CT × Key) (j : Source L kem) (l : List (Mark L kem.CT)) : Prop := Ever l fun t e =>
  Calm t ∧ Shut t (star s y.1 j) ∧ slot s n (events t) = some (y, j) ∧ ∃ x, .asked y.2 x ∈ events (e :: t) ∧ sentIn x = some y.1
theorem claim_slot (a : Sane κ Q ρ (v, l)) (b : Framed N ρ v) (i : e :: t <:+ l) {c d k z} (u : e.Claims (.capsule c d s) k z) (o : Calm t)
    (f : ¬ Failure t e) : sentIn z = some c ∧ ∃ m < N s, ∃ j : Source L kem, j.h.ends.1 = d ∧ slot s m (events t) = some ((c, k), j) := by
  obtain ⟨⟨k', m⟩, p⟩ := (a.past e t i).sealed c d s k z (.inl u)
  obtain rfl : k' = k := by_contra fun q => f ⟨c, d, s, k, k', z, .inl u, m, q⟩
  obtain ⟨p', t', q⟩ := List.append_of_mem m
  have i' : _ :: t' <:+ t := ⟨p', q.symm⟩
  obtain ⟨r, j, k₀, t₀, q', rfl⟩ := b.framed c k' d s (events t') (a.log ▸ events_suffix (i'.trans ((List.suffix_cons ..).trans i)))
  refine ⟨p (calm_odd o), _, r, j, rfl, slot_suffix ?_ (events_suffix i')⟩
  have none : slot s ((events t').countP (aims s)) (events t') = none := by
    rcases z : slot s _ (events t') with _ | _; exacts [rfl, absurd (slot_lt z) (lt_irrefl _)]
  have once : (events t').countP (equal c) = 0 := countP_equal.2 fun K a' b' m => (o.suffix i').head
    (.inl (.inr (.inr (.inl ⟨c, k', _, s, K, a', b', rfl, .inl (mem_events.1 m)⟩))))
  change (slot s _ (events t')).or (places s _ _ (events t')) = _
  rw [none, q'] at *
  simpa [places, aims, equal, List.countP_cons] using once
theorem found_of_first (a : Sane κ Q ρ (v, l)) (b : Framed N ρ v) (o : First l CapsuleGuess) : ∃ s, ∃ m < N s, ∃ y j, Found s m y j l := by
  obtain ⟨e, t, i, ⟨-, f, ⟨k, z, h, z', p, rfl, u, u', e', m, c⟩ | ⟨h, k, z, z', p, c, u, m⟩⟩, o⟩ := o <;> cases h <;> try exact p.elim
  · obtain ⟨p', t', q⟩ := List.append_of_mem m
    have i' : e' :: t' <:+ t := ⟨p', q.symm⟩
    have i'' := i'.trans ((List.suffix_cons ..).trans i)
    obtain ⟨r, m', r', j, rfl, q'⟩ := claim_slot a b i'' c (o.suffix i').tail fun f => (o.suffix i').head (.inl (.inr (.inl f)))
    have : Paired z' := ((a.past _ _ i'').shape _ _ _ (.inl c)).1.1 trivial
    obtain rfl : z = z' := Single.eq (by cases z' <;> first | exact this.elim | trivial) u.symm
    exact ⟨_, m', r', _, j, _, t, i, o, u', slot_suffix q' (events_suffix ((List.suffix_cons ..).trans i')), z, List.mem_cons_self, r⟩
  · obtain ⟨r, m', r', j, rfl, q'⟩ := claim_slot a b i c o f
    have : Paired z := ((a.past _ _ i).shape _ _ _ (.inl c)).1.1 trivial
    obtain rfl : z' = z := Single.eq (by cases z <;> first | exact this.elim | trivial) u
    exact ⟨_, m', r', _, j, e, t, i, o, (a.past _ _ i).shut _ _ _ c, q', z', mem_events.2 (List.mem_cons_of_mem _ m), r⟩
theorem Found.beside (a : Sane κ Q ρ (v, l)) (o : Found s n y j l) :
    slot s n v.log = some (y, j) ∧ ∃ x, .asked y.2 x ∈ v.log ∧ sentIn x = some y.1 :=
  let ⟨_, _, i, _, _, q, x, m, r⟩ := o
  ⟨slot_suffix q (a.log ▸ events_suffix ((List.suffix_cons ..).trans i)), x, a.log ▸ (events_suffix i).subset m, r⟩
/-- A new find needs a slot that was filled before the call. -/
theorem found_step (a : Sane κ Q ρ (v, l)) (o : Found s n y j (step F g x (v, l)).2.2) : Found s n y j l ∨ Calm l ∧ Shut l (star s y.1 j) ∧
    slot s n v.log = some (y, j) ∧ ∃ z, .asked y.2 z ∈ news F g .own x v ++ v.log ∧ sentIn z = some y.1 := by
  refine (ever_append.1 o).imp id fun ⟨p, e, b, q, c, u, r, z, m, r'⟩ => ⟨c.suffix (List.suffix_append ..),
    ⟨fun i => u.1 (List.mem_append_right _ i), fun i => u.2 (List.mem_append_right _ i)⟩, ?_, z, ?_, r'⟩
  · rw [events_append, a.log, slot_same (.inr ?_)] at r
    · exact r
    have i : events b <:+ news F g .own x v := events_added (l := l) ▸ q ▸ events_suffix ⟨p ++ [e], by simp⟩
    rcases news_aims (F := F) (g := g) (w := .own) (v := v) (x := x) s with z | ⟨d, ek, r, me, fresh, k, tid, rfl⟩
    · exact Nat.le_zero.1 (z ▸ i.sublist.countP_le)
    have i' : b <:+ (added F g (.key d ek (.send r me fresh k tid s)) (v, l)).tail := by
      rw [q]; rcases p with _ | ⟨_, p⟩; exacts [List.suffix_refl _, ⟨p ++ [e], by simp⟩]
    have := events_added (F := F) (g := g) (l := l) (v := v) (x := .key d ek (.send r me fresh k tid s))
    exact Nat.le_zero.1 ((events_suffix i').sublist.countP_le.trans_eq ((congrArg _ (List.cons.inj this).2).trans marks_aims))
  · rw [← events_added (l := l), ← a.log, ← events_append, q]
    exact (events_suffix ⟨p, by simp⟩).subset m
/-- The capsule in the slot is made on the value at the source of its coins. -/
def Valued (κ : Pairs L kem) (g : Table L kem) (s : Seat L) (n : ℕ) (v : Vault L kem) : Prop :=
  ∀ y j, slot s n v.log = some (y, j) → y = kem.encaps (publics κ s) (g j.cell)
theorem look_coins {a me fresh k tid h} (c : v.label a (coinAt a me) = some h) (o : v.Hidden h) :
    look g v a (coinAt a me) (.capsule me fresh k tid) = g (cell h (.capsule me fresh k tid)) := by
  rw [look, peek, aim_shut c o]
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rfl
theorem Valued.step (a : Valued κ g s n v) (b : v.keys = publics κ) : Valued κ g s n (turn F g .own x v).2 := fun y j i => by
  rcases slot_news (turn_log F g .own x v ▸ i) with i | ⟨-, -, o, o', ek, r, -, c, rfl⟩
  · exact a y j i
  · simp only [capsule, Caps.own, o, if_false, b, look_coins c o']
end Graupel.Reshare.Moves.Rare.Cca
