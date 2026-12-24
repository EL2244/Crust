import DealtWrap.LowFirst.Statement
import DealtWrap.Protocol.Proof.Counts
import Common.Tools.Calls
import Common.Tools.Prog
/-! # The simulator settles each started attempt once -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
set_option synthInstance.maxSize 4096

section Generic
variable {Q β σ : Type} {R : Q → Type} {o : Q → Bool} {P : σ → ℕ → Prop}
theorem keeps_look {S : Setting} (z : Oracle S) (T : Table S) {f : z.Answer × Table S → Prog Q R (β × σ)} {n}
    (h : ∀ y, Keeps o P (f y) n) : Keeps o P (look z T >>= f) n := by
  unfold look
  split
  · exact h _
  · exact fun _ => h _
theorem keeps_ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R (β × σ)} {n} (h : Keeps o P p n) (h' : Keeps o P p' n) :
    Keeps o P (if c then p else p') n := by split_ifs; exacts [h, h']
end Generic

variable {S : Setting}
/-- The attempts that are settled. -/
def Sim.settled (σ : Sim S) : Finset (Slot S) := {a | ∃ x ∈ σ.stores a, x.settled.isSome}
/-- Settled attempts and attempts with a record are started ones, and the queries that are left cover the cap. -/
def Room (σ : Sim S) (n : ℕ) : Prop := #σ.log.started ≤ S.attempts ∧ σ.settled ⊆ σ.log.started ∧
  (∀ a i, σ.log.records a i ≠ none → a ∈ σ.log.started) ∧ S.attempts ≤ n + #σ.settled
theorem settled_update {σ : Sim S} {a : Slot S} {x : Stored S} (st : SetNo S × Fin S.names → Option (Stored S))
    (e : st = update σ.stores a (some x)) (T G k l) :
    Sim.settled ⟨T, G, st, k, l⟩ = if x.settled.isSome then insert a σ.settled else σ.settled.erase a := by
  subst e
  ext b
  by_cases h : b = a
  · subst h; split_ifs with c <;> simp [Sim.settled, c]
  · split_ifs <;> simp [Sim.settled, h]
theorem settled_same {σ : Sim S} {a : Slot S} {x x' : Stored S} (h : σ.stores a = some x) (e : x'.settled = x.settled) (T G k l) :
    Sim.settled ⟨T, G, update σ.stores a (some x'), k, l⟩ = σ.settled := by
  rw [settled_update _ rfl, e]
  split_ifs with c
  · exact insert_eq_of_mem (by simp [Sim.settled, h, c])
  · exact erase_eq_of_notMem (by simp [Sim.settled, h, c])
theorem put_records {l : Log S} (h : ∀ a i, l.records a i ≠ none → a ∈ l.started) (a i x) :
    ∀ b k, (l.put a i x).records b k ≠ none → b ∈ (l.put a i x).started := fun b k hb => by
  by_cases e : b = a
  · exact e ▸ mem_insert_self ..
  · exact mem_insert_of_mem (h b k (by simpa [Log.put, update_of_ne e] using hb))
theorem Room.put {σ : Sim S} {n a i y x} (r : Room σ n) (e : σ.log.records a i = some y) (T G st k)
    (hs : Sim.settled ⟨T, G, st, k, σ.log.put a i x⟩ = σ.settled) : Room ⟨T, G, st, k, σ.log.put a i x⟩ n := by
  have m : a ∈ σ.log.started := r.2.2.1 a i (by simp [e])
  refine ⟨?_, hs ▸ r.2.1.trans (subset_insert ..), put_records r.2.2.1 _ _ _, hs ▸ r.2.2.2⟩
  simpa [Log.put, insert_eq_of_mem m] using r.1

theorem keeps_settle {Q β : Type} {R : Q → Type} {g : Group S} {x : Stored S} {i r log k n} {f : Option Settled × ℕ → Code Q R (β × Sim S)}
    (h : ∀ y, y.1 = x.settled → Keeps (Sum.elim (fun _ => false) Form.Ask.draws) Room (f y) n)
    (h' : ¬ x.settled.isSome → 1 ≤ n ∧ ∀ y, y.1.isSome → Keeps (Sum.elim (fun _ => false) Form.Ask.draws) Room (f y) (n - 1)) :
    Keeps (Sum.elim (fun _ => false) Form.Ask.draws) Room (settle g x i r log k >>= f) n := by
  unfold settle
  split_ifs with h1 h2 h3
  · exact h _ rfl
  · exact ⟨(h' h1).1, fun _ => (h' h1).2 _ rfl⟩
  · exact ⟨(h' h1).1, fun _ => (h' h1).2 _ rfl⟩
  · exact h _ (Option.not_isSome_iff_eq_none.1 h1).symm

theorem keeps_simulate {Q : Type} {R : Q → Type} (H a₀ t points) (x : Call S) (σ : Sim S) (n : ℕ) (r : Room σ n) :
    Keeps (Sum.elim (fun _ => false) Form.Ask.draws) Room (simulate (Q := Q) (R := R) H a₀ t points x σ) n := by
  cases x with
  | oracle z => exact keeps_look z _ fun _ => r
  | set k members holds lowFirst known more =>
    rw [simulate]
    try dsimp only
    split_ifs
    all_goals first | exact r | exact fun _ _ _ _ _ => r | exact fun _ _ _ _ _ _ => r
  | store a known more =>
    rw [simulate]
    try dsimp only
    split
    · rename_i g _ h
      have e : σ.settled.erase a = σ.settled := erase_eq_of_notMem (by simp [Sim.settled, h])
      have this (T) (z : Stored S) (hz : z.settled = none) : Room ⟨T, σ.sets, update σ.stores a (some z), σ.spoils, σ.log⟩ n := by
        have := (settled_update (σ := σ) (a := a) (x := z) _ rfl T σ.sets σ.spoils σ.log).trans ((if_neg (by simp [hz])).trans e)
        exact ⟨r.1, this.le.trans r.2.1, r.2.2.1, r.2.2.2.trans_eq (congrArg (n + #·) this.symm)⟩
      intro _ _
      cases g.lowFirst
      · exact keeps_look _ _ fun y _ _ => this _ _ rfl
      · exact fun _ _ _ => this _ _ rfl
    · exact r
  | point i k => exact r
  | check i k D =>
    rw [simulate]
    try dsimp only
    split
    · split_ifs
      all_goals first | exact r | exact fun _ => r
    · exact r
  | ready i k κ =>
    rw [simulate]
    try dsimp only
    split
    · split_ifs
      · exact keeps_look _ _ fun y => by dsimp only [Keeps, pure]; split_ifs <;> exact r
      · exact r
    · exact r
  | first i q =>
    rw [simulate]
    try dsimp only
    split
    · rename_i g x hg hx
      by_cases c : i ∈ honest g.members ∧ σ.log.Starts g.holds q.slot i
      · rw [if_pos c]
        refine keeps_look _ _ fun y k => ?_
        have cap : #(insert q.slot σ.log.started) ≤ S.attempts := c.2.2.2.elim (fun m => by rw [insert_eq_of_mem m]; exact r.1)
          fun l => (card_insert_le ..).trans l
        have stay (T st k') (z) (h : Sim.settled ⟨T, σ.sets, st, k', σ.log.put q.slot i z⟩ = σ.settled) :
            Room ⟨T, σ.sets, st, k', σ.log.put q.slot i z⟩ n :=
          ⟨cap, h ▸ r.2.1.trans (subset_insert ..), put_records r.2.2.1 _ _ _, h ▸ r.2.2.2⟩
        have move (hn : ¬ x.settled.isSome) : 1 ≤ n ∧ ∀ T st k' z, Sim.settled ⟨T, σ.sets, st, k', σ.log.put q.slot i z⟩ =
            insert q.slot σ.settled → Room ⟨T, σ.sets, st, k', σ.log.put q.slot i z⟩ (n - 1) := by
          have out : q.slot ∉ σ.settled := by simp [Sim.settled, hx, hn]
          have sub : insert q.slot σ.settled ⊆ insert q.slot σ.log.started := insert_subset_insert _ r.2.1
          have le := (card_le_card sub).trans cap
          rw [card_insert_of_notMem out] at le
          have := r.2.2.2
          refine ⟨by omega, fun T st k' z h => ⟨cap, h ▸ sub, put_records r.2.2.1 _ _ _, ?_⟩⟩
          rw [h, card_insert_of_notMem out]; omega
        exact keeps_settle (fun y hy => stay _ _ _ _ (settled_same hx (by exact hy) ..)) fun hn =>
          ⟨(move hn).1, fun y hy => (move hn).2 _ _ _ _ ((settled_update _ rfl ..).trans (if_pos (by exact hy)))⟩
      · rw [if_neg c]; exact r
    · exact r
  | second i a k ctW dgV =>
    rw [simulate]
    try dsimp only
    split
    · rename_i g x q rq hg hx hr
      refine keeps_look _ _ fun y => ?_
      try dsimp only
      refine keeps_ite (keeps_look _ _ fun y' => keeps_ite ?_ (r.put hr _ _ _ _ rfl)) r
      split
      · exact r.put hr _ _ _ _ (settled_same hx (by rfl) ..)
      · exact ⟨Nat.zero_le _, fun _ => r.put hr _ _ _ _ (settled_same hx (by rfl) ..)⟩
      · exact r.put hr _ _ _ _ (settled_same hx (by rfl) ..)
    · exact r
  | third i a psi ctV =>
    rw [simulate]
    try dsimp only
    split
    · rename_i g x q rq k dgV w1 c hg hx hr
      refine keeps_look _ _ fun y => keeps_look _ _ fun y' => ?_
      exact keeps_ite (fun _ => r.put hr _ _ _ _ (settled_same hx (by rfl) ..)) r
    · exact r
  | thirdLow i a psi =>
    rw [simulate]
    split
    · rename_i g x q rq k dgV w1 c hg hx hr
      exact keeps_ite (fun _ => r.put hr _ _ _ _ (settled_same hx (by rfl) ..)) r
    · exact r
  | fourth i a κ ctV =>
    rw [simulate]
    split
    · rename_i g x q rq c psi hg hx hr
      refine keeps_look _ _ fun y => keeps_look _ _ fun y' => keeps_ite (keeps_ite (fun m => ?_) r) r
      have (T) (z : Stored S) (hz : z.settled = x.settled) : Room ⟨T, σ.sets, update σ.stores a (some z), σ.spoils, σ.log⟩ n := by
        have := settled_same hx hz T σ.sets σ.spoils σ.log
        exact ⟨r.1, this.le.trans r.2.1, r.2.2.1, r.2.2.2.trans_eq (congrArg (n + #·) this.symm)⟩
      exact this _ _ rfl
    · exact r

/-! ## At most one query for each call -/
theorem look_calls {Q' : Type} {R' : Q' → Type} (o : Q' → Bool) {β : Type} (z : Oracle S) (T : Table S)
    {f : z.Answer × Table S → Prog Q' R' β} {n} (h : ∀ y, (f y).Calls o n) : (look z T >>= f).Calls o n := by
  unfold look
  split
  · exact h _
  · exact fun _ => h _

abbrev dr {Q : Type} : Q ⊕ form.Ask → Bool := Sum.elim (fun _ => false) Form.Ask.draws
theorem settle_calls {Q : Type} {R : Q → Type} (g : Group S) (x i r log n) :
    (settle (Q := Q) (R := R) g x i r log n).Calls dr 1 := by
  unfold settle
  split_ifs
  · trivial
  · exact (Prog.Calls.call_one _).map
  · exact (Prog.Calls.call_one _).map
  · trivial

theorem sim_calls {Q : Type} {R : Q → Type} (H a₀ t points) (x : Call S) (σ : Sim S) :
    (simulate (Q := Q) (R := R) H a₀ t points x σ).Calls dr (1 * (!x.isOracle).toNat) := by
  cases x with
  | oracle z => exact look_calls _ z _ fun _ => trivial
  | set k members holds low known more =>
    rw [simulate]; try dsimp only
    split_ifs
    all_goals first | trivial | exact fun _ _ _ _ _ => trivial | exact fun _ _ _ _ _ _ => trivial
  | store a known more =>
    rw [simulate]; try dsimp only
    split
    · rename_i g _ _
      refine fun _ _ => ?_
      cases g.lowFirst
      · exact look_calls _ _ _ fun _ _ _ => trivial
      · exact fun _ _ _ => trivial
    · trivial
  | point i k => trivial
  | check i k D =>
    rw [simulate]; try dsimp only
    split
    · split_ifs
      all_goals first | trivial | exact fun _ => trivial
    · trivial
  | ready i k κ =>
    rw [simulate]; try dsimp only
    split
    · split_ifs
      · exact look_calls _ _ _ fun y => trivial
      · trivial
    · trivial
  | first i q =>
    rw [simulate]; try dsimp only
    split
    · split_ifs
      all_goals first
        | trivial
        | exact look_calls _ _ _ fun y => Prog.Calls.sample_bind fun k =>
            Prog.Calls.bind_le (b := 0) (m := 1) (settle_calls ..) (fun _ => trivial) le_rfl
    · trivial
  | second i a k ctW dgV =>
    rw [simulate]; try dsimp only
    split
    · refine look_calls _ _ _ fun y => ?_
      try dsimp only
      split_ifs
      all_goals first
        | trivial
        | exact look_calls _ _ _ fun y' => trivial
        | (refine look_calls _ _ _ fun y' => ?_
           try dsimp only
           split
           all_goals first | trivial | exact ⟨Nat.zero_le _, fun _ => trivial⟩)
    · trivial
  | third i a psi ctV =>
    rw [simulate]; try dsimp only
    split
    · refine look_calls _ _ _ fun y => look_calls _ _ _ fun y' => ?_
      try dsimp only
      split_ifs
      all_goals first | trivial | exact fun _ => trivial
    · trivial
  | thirdLow i a psi =>
    rw [simulate]; try dsimp only
    split
    · split_ifs
      all_goals first | trivial | exact fun _ => trivial
    · trivial
  | fourth i a κ ctV =>
    rw [simulate]; try dsimp only
    split
    · refine look_calls _ _ _ fun y => look_calls _ _ _ fun y' => ?_
      try dsimp only
      split_ifs
      all_goals first | trivial | exact fun _ => trivial
    · trivial

/-- The reduction starts at most m attempts, whatever the cap is. -/
theorem counts_by_calls (H expandA) (B : Adversary S) (n m) (h : Within B n m) :
    form.Starts _ (reduce H expandA B) m := fun pk points => Prog.Calls.map <| by
  simpa using Prog.Calls.serve (o := fun x : Call S => !x.isOracle) (k := 1) (fun x s => sim_calls H _ _ _ x s) (h _).2 _

theorem counts : Counts := fun S H expandA B => ⟨fun pk points => Prog.Calls.map (calls_of_keeps (keeps_simulate H _ _ _) _
  ⟨Nat.zero_le _, by simp [Sim.settled], fun _ _ h => absurd rfl h, Nat.le_add_right ..⟩), counts_by_calls H expandA B⟩
theorem starts {H expandA} {B : Adversary S} {n m N} (w : Within B n m) (h : min S.attempts m ≤ N) :
    form.Starts _ (reduce H expandA B) N := fun pk => (min_le_iff.1 h).elim (((counts S H expandA B).1 pk).mono ·)
  (((counts S H expandA B).2 n m w pk).mono ·)
end DealtWrap.LowFirst
