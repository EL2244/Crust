import Graupel.Moves.Proof.RareCcaDefs
/-! # The capsule with a given number for a given machine, read from the log -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Cca
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem}

/-- The name of a key for coins, with the input on which the coins of a capsule are read. -/
structure Source (L : Line) (kem : Kem) where (h : Label L kem.CT) (me : Number) (fresh : Seed) (k : Number) (tid : Digest)
abbrev Source.x (j : Source L kem) : PrfIn kem.CT := .capsule j.me j.fresh j.k j.tid
abbrev Source.cell (j : Source L kem) : Spot L kem.CT := Rare.cell j.h j.x
/-- The number of capsules for the machine s. -/
def aims (s : Seat L) : Event L kem.CT → Bool | .wrapped _ _ _ d _ => d = s | _ => false
theorem toward_eq (v : Vault L kem) (s) : v.toward s = v.log.countP (aims s) := congrArg (List.countP · _) (funext fun e => by cases e <;> rfl)
/-- The event e makes capsule number n for the honest machine s, no capsule for an honest machine was equal before, and
the event before it read the coins. -/
def places (s : Seat L) (n : ℕ) : Event L kem.CT → List (Event L kem.CT) → Option ((kem.CT × Key) × Source L kem)
  | .wrapped c K a d true, .used h κ (.capsule me fresh k tid) true :: t =>
      if d = s ∧ a = h.ends.1 ∧ t.countP (aims s) = n ∧ t.countP (equal c) = 0 then some ((c, K), ⟨h, me, fresh, k, tid⟩) else none
  | _, _ => none
/-- This capsule with its secret and the source of its coins. -/
def slot (s : Seat L) (n : ℕ) : List (Event L kem.CT) → Option ((kem.CT × Key) × Source L kem)
  | [] => none
  | e :: t => (slot s n t).or (places s n e t)
variable {s s' : Seat L} {n n' : ℕ} {l t : List (Event L kem.CT)} {e : Event L kem.CT} {y y' : kem.CT × Key} {j j' : Source L kem} {o}
theorem places_spec (a : places s n e l = some (y, j)) : e = .wrapped y.1 y.2 j.h.ends.1 s true ∧ ∃ κ t, l = .used j.h κ j.x true :: t ∧
    t.countP (aims s) = n ∧ t.countP (equal y.1) = 0 := by
  unfold places at a
  split at a
  · split at a <;> cases a
    rename_i z; exact ⟨by rw [z.1, z.2.1], _, _, rfl, z.2.2⟩
  · cases a
theorem slot_spec (a : slot s n l = some (y, j)) : ∃ κ t, .wrapped y.1 y.2 j.h.ends.1 s true :: .used j.h κ j.x true :: t <:+ l ∧
    t.countP (aims s) = n ∧ t.countP (equal y.1) = 0 := by
  induction l with
  | nil => cases a
  | cons e l ih =>
    rcases Option.or_eq_some_iff.1 a with a | ⟨-, a⟩
    · obtain ⟨κ, t, i, z⟩ := ih a; exact ⟨κ, t, i.trans (List.suffix_cons ..), z⟩
    · obtain ⟨rfl, κ, t, rfl, z⟩ := places_spec a; exact ⟨κ, t, List.suffix_refl _, z⟩
theorem slot_lt (a : slot s n l = some o) : n < l.countP (aims s) := by
  obtain ⟨κ, t, i, z, -⟩ := slot_spec (y := o.1) (j := o.2) a
  have := i.sublist.countP_le (p := aims s)
  simp only [List.countP_cons, aims, decide_true, if_true] at this
  omega
theorem slot_wrapped (a : slot s n l = some (y, j)) : .wrapped y.1 y.2 j.h.ends.1 s true ∈ l :=
  let ⟨_, _, i, _⟩ := slot_spec a; i.subset List.mem_cons_self
theorem slot_used (a : slot s n l = some (y, j)) : ∃ κ, .used j.h κ j.x true ∈ l :=
  let ⟨κ, _, i, _⟩ := slot_spec a; ⟨κ, i.subset (List.mem_cons_of_mem _ List.mem_cons_self)⟩
theorem slot_append (a : slot s n l = some o) (t) : slot s n (t ++ l) = some o := by
  induction t with
  | nil => exact a
  | cons e t ih => simp only [List.cons_append, slot, ih, Option.some_or]
theorem slot_suffix (a : slot s n l = some o) (i : l <:+ t) : slot s n t = some o := let ⟨p, z⟩ := i; z ▸ slot_append a p
/-- Events that make no capsule number n for s leave the slot as it is. -/
theorem slot_same (a : n < l.countP (aims s) ∨ t.countP (aims s) = 0) : slot s n (t ++ l) = slot s n l := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have i := ih (a.imp id fun z => by rw [List.countP_cons] at z; omega)
    rw [List.cons_append, slot, i]
    rcases z : places s n e (t ++ l) with _ | ⟨y, j⟩
    · exact Option.or_none
    obtain ⟨rfl, κ, t', u, u', -⟩ := places_spec z
    have := congrArg (List.countP (aims s)) u
    simp only [List.countP_append, List.countP_cons, aims, decide_true, if_true] at this a
    simp at this; omega
theorem countP_equal {c : kem.CT} : l.countP (equal c) = 0 ↔ ∀ K a b, .wrapped c K a b true ∉ l := by
  rw [List.countP_eq_zero]
  refine ⟨fun z K a b m => z _ m (by simp [equal]), fun z e m i => ?_⟩
  unfold equal at i
  split at i
  · exact z _ _ _ (of_decide_eq_true i ▸ m)
  · cases i
/-- Two slots hold two capsules. -/
theorem slot_inj (a : slot s n l = some (y, j)) (b : slot s' n' l = some (y', j')) (c : y.1 = y'.1) : (s, n) = (s', n') := by
  induction l with
  | nil => cases a
  | cons e l ih =>
    have no {s s' n n' y y' j j'} (a : slot s n l = some (y, j)) (b : places s' n' e l = some (y', j')) (c : y.1 = y'.1) : False := by
      obtain ⟨-, κ, t, rfl, -, z⟩ := places_spec b
      exact countP_equal.1 z _ _ _ (by simpa [c] using slot_wrapped a)
    rcases Option.or_eq_some_iff.1 a with a | ⟨-, a⟩ <;> rcases Option.or_eq_some_iff.1 b with b | ⟨-, b⟩
    · exact ih a b
    · exact (no a b c).elim
    · exact (no b a c.symm).elim
    · obtain ⟨u, _, _, v, rfl, -⟩ := places_spec a; obtain ⟨u', _, _, v', rfl, -⟩ := places_spec b
      rw [(List.cons.inj (v.symm.trans v')).2, (Event.wrapped.inj (u.symm.trans u')).2.2.2.1]
/-- The public table was read at the key k beside the capsule of the slot, whose coins came from j. -/
def Beside (s : Seat L) (n : ℕ) (j : Source L kem) (k : Key) (l : List (Event L kem.CT)) : Prop :=
  ∃ y, slot s n l = some (y, j) ∧ ∃ x, .asked k x ∈ l ∧ sentIn x = some y.1
theorem card_key : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card Key = 256 ^ 32 := by simp
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
/-- Each read of the public table names one capsule, so a uniform key meets the reads of all slots rarely. -/
theorem beside_sum (S : Finset (Seat L × ℕ)) (l : List (Event L kem.CT)) :
    ∑ σ ∈ S, ∑' j, mean (unif Key) (fun k => ind (Beside σ.1 σ.2 j k l)) ≤ l.countP isAsked / 2 ^ 256 := by
  let P (σ : Seat L × ℕ) (x : PrfIn kem.CT) := ∃ o ∈ slot σ.1 σ.2 l, sentIn x = some o.1.1
  have one (σ : Seat L × ℕ) : ∑' j, mean (unif Key) (fun k => ind (Beside σ.1 σ.2 j k l)) ≤
      mean (unif Key) fun k => ind (∃ x, .asked k x ∈ l ∧ P σ x) := by
    rcases z : slot σ.1 σ.2 l with _ | ⟨y, j⟩
    · simp [Beside, z]
    rw [tsum_eq_single j fun j' i => by simp [Beside, z, i.symm]]
    exact mean_ind_mono _ fun k _ ⟨y', u, x, m, v⟩ => ⟨x, m, _, u, v⟩
  have all (t : List (Event L kem.CT)) : mean (unif Key) (fun k => ∑ σ ∈ S, ind (∃ x, .asked k x ∈ t ∧ P σ x)) ≤ t.countP isAsked / 2 ^ 256 := by
    induction t with
    | nil => simp
    | cons e t ih =>
      have head : mean (unif Key) (fun k => ∑ σ ∈ S, ind (∃ x, .asked k x = e ∧ P σ x)) ≤ (if isAsked e then 1 else 0 : ℕ) / 2 ^ 256 := by
        cases e <;> try simp
        rename_i k x
        refine (mean_mono _ (g' := fun k' => ind (k' = k)) fun k' _ => ?_).trans (by rw [mean_ind_eq, unif_apply, card_key]; simp [isAsked])
        by_cases i : ∃ σ ∈ S, k' = k ∧ P σ x
        · obtain ⟨σ, m, rfl, o, u, v⟩ := i
          rw [sum_eq_single_of_mem σ m fun σ' _ w => ind_neg ?_]
          · exact ind_mono fun _ => rfl
          rintro ⟨-, o', u', v'⟩
          exact w (slot_inj u' u (Option.some.inj (v'.symm.trans v)))
        · exact (sum_eq_zero fun σ m => ind_neg fun c => i ⟨σ, m, c⟩).trans_le zero_le
      rw [List.countP_cons, Nat.cast_add, ENNReal.add_div]
      refine le_trans ?_ (add_le_add ih head)
      rw [← mean_add]
      refine mean_mono _ fun k _ => ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun σ _ => (ind_mono fun ⟨x, m, p⟩ => (List.mem_cons.1 m).elim (.inr ⟨x, ·, p⟩) (.inl ⟨x, ·, p⟩)).trans (ind_or_le ..)
  exact (sum_le_sum fun σ _ => one σ).trans ((mean_sum ..).symm.trans_le (all l))

/-! ## The slot after a call -/
variable {F : Prims E L kem.CT} {g : Table L kem} {w : Caps L kem} {v : Vault L kem} {x : Door L kem}
theorem marks_aims {a u k x} : (marks v a u k x).countP (aims s) = 0 :=
  List.countP_eq_zero.2 fun e m => by have := quiet_marks e m; cases e <;> first | exact this.elim | simp [aims]
theorem reads_aims {a} (r : List (Read kem)) : (r.flatMap fun r => marks v a r.1 r.2.1 r.2.2).countP (aims s) = 0 :=
  List.countP_eq_zero.2 fun e m => let ⟨_, _, i⟩ := List.mem_flatMap.1 m; List.countP_eq_zero.1 marks_aims e i
/-- A call makes no capsule for s, or it is a call that sends one. -/
theorem news_aims (s) : (news F g w x v).countP (aims s) = 0 ∨ ∃ a ek r me fresh k tid, x = .key a ek (.send r me fresh k tid s) := by
  rcases x with ⟨a, ek, x⟩ | _ | _ | _ | _
  · rw [news_key, List.countP_append, reads_aims]
    cases x <;> try exact .inl rfl
    rename_i d
    by_cases i : d = s
    · subst i; exact .inr ⟨_, _, _, _, _, _, _, rfl⟩
    · exact .inl (by simp [closing, aims, i])
  · exact .inl rfl
  · simp only [news]; cases v.origin _ <;> exact .inl rfl
  all_goals exact .inl rfl
theorem news_send (a ek r me fresh k tid d) : news F g w (.key a ek (.send r me fresh k tid d)) v =
    .wrapped (capsule g w v a ek me fresh k tid d).1 (capsule g w v a ek me fresh k tid d).2 a d (d ∉ v.fallen) ::
      trace v a (coinAt a me) (.capsule me fresh k tid) := rfl
theorem coin_label (v : Vault L kem) (a me) : ∃ h, v.label a (coinAt a me) = some h ∧ h.ends = (a, a) := by
  unfold coinAt; split
  · exact ⟨_, rfl, by simp [Label.ends]⟩
  · exact ⟨_, rfl, rfl⟩
/-- A call that fills the slot. -/
theorem slot_news (a : slot s n (news F g w x v ++ v.log) = some (y, j)) : slot s n v.log = some (y, j) ∨
    v.toward s = n ∧ v.log.countP (equal y.1) = 0 ∧ s ∉ v.fallen ∧ v.Hidden j.h ∧ ∃ ek r, x = .key j.h.ends.1 ek (.send r j.me j.fresh j.k j.tid s) ∧
      v.label j.h.ends.1 (coinAt j.h.ends.1 j.me) = some j.h ∧ y = capsule g w v j.h.ends.1 ek j.me j.fresh j.k j.tid s := by
  rcases news_aims (F := F) (g := g) (w := w) (v := v) (x := x) s with z | ⟨b, ek, r, me, fresh, k, tid, rfl⟩
  · exact .inl (slot_same (.inr z) ▸ a)
  rw [news_send, List.cons_append] at a
  rcases Option.or_eq_some_iff.1 a with a | ⟨-, a⟩
  · exact .inl (slot_same (.inr marks_aims) ▸ a)
  obtain ⟨u, κ, t, i, z, z'⟩ := places_spec a
  obtain ⟨h, c, -⟩ := coin_label v b me
  by_cases o : v.Hidden h
  · rw [trace, marks_shut c o id] at i
    obtain ⟨y₁, y₂⟩ := y; obtain ⟨h', me', fresh', k', tid'⟩ := j
    cases i
    simp only [Event.wrapped.injEq, decide_eq_true_eq] at u
    obtain ⟨rfl, rfl, rfl, -, u⟩ := u
    exact .inr ⟨(toward_eq ..).trans z, z', u, o, ek, r, rfl, c, rfl⟩
  · simp [trace, marks, c, o] at i
end Graupel.Reshare.Moves.Rare.Cca
