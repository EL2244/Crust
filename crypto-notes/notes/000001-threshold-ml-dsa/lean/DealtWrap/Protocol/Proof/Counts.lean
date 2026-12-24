import DealtWrap.Protocol.Statement
import Common.Tools.Calls
import Common.Tools.Prog
/-! # The simulator settles each started attempt once -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
set_option synthInstance.maxSize 4096

section Generic
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} (o : Q → Bool) (P : σ → ℕ → Prop)
/-- On each path the marked calls stay within `n`, and the last state meets `P` with the count that is left. -/
def Keeps : Prog Q R (β × σ) → ℕ → Prop
  | .ret a, n => P a.2 n
  | .draw _ k, n => ∀ b, Keeps (k b) n
  | .ask x k, n => (o x).toNat ≤ n ∧ ∀ r, Keeps (k r) (n - (o x).toNat)
variable {o P}
theorem Keeps.bind {p : Prog Q R (β × σ)} {f : β × σ → Prog Q R α} {n} (h : Keeps o P p n)
    (hf : ∀ r m, P r.2 m → (f r).Calls o m) : (p.bind f).Calls o n := by
  induction p generalizing n with
  | ret a => exact hf a n h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_of_keeps {h : (x : Q') → σ → Prog Q R (R' x × σ)} (hh : ∀ x s n, P s n → Keeps o P (h x s) n) (p : Prog Q' R' α)
    {s n} (hs : P s n) : (p.serve h s).Calls o n := by
  induction p generalizing s n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b hs
  | ask x k ih => exact (hh x s n hs).bind fun r m hm => ih r.1 hm
theorem keeps_look {S : Setting} (z : Oracle S) (T : Table S) {f : z.Answer × Table S → Prog Q R (β × σ)} {n}
    (h : ∀ y, Keeps o P (f y) n) : Keeps o P (look z T >>= f) n := by
  unfold look
  split
  · exact h _
  · exact fun _ => h _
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
  | set k members holds known =>
    rw [simulate]
    try dsimp only
    split_ifs
    exacts [fun _ _ _ => r, fun _ _ _ _ => r, r]
  | store a known =>
    rw [simulate]
    try dsimp only
    split
    · rename_i h
      refine fun _ _ => keeps_look _ _ fun y => ?_
      have e : σ.settled.erase a = σ.settled := erase_eq_of_notMem (by simp [Sim.settled, h])
      have this (z : Stored S) (hz : z.settled = none) : Sim.settled ⟨y.2, σ.sets, update σ.stores a (some z), σ.spoils, σ.log⟩ = σ.settled :=
        (settled_update _ rfl ..).trans ((if_neg (by simp [hz])).trans e)
      exact ⟨r.1, (this _ rfl).le.trans r.2.1, r.2.2.1, r.2.2.2.trans_eq (congrArg (n + #·) (this _ rfl).symm)⟩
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
      split_ifs with c
      · refine keeps_look _ _ fun y k => ?_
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
      · exact r
    · exact r
  | second i a k ctW dgV =>
    rw [simulate]
    try dsimp only
    split
    · rename_i g x q rq hg hx hr
      refine keeps_look _ _ fun y => ?_
      try dsimp only
      split_ifs
      · refine keeps_look _ _ fun y' => ?_
        try dsimp only
        split
        · exact r.put hr _ _ _ _ (settled_same hx (by rfl) ..)
        · exact ⟨Nat.zero_le _, fun _ => r.put hr _ _ _ _ (settled_same hx (by rfl) ..)⟩
        · exact r.put hr _ _ _ _ (settled_same hx (by rfl) ..)
      · exact keeps_look _ _ fun y' => r.put hr _ _ _ _ rfl
      · exact r
    · exact r
  | third i a psi ctV =>
    rw [simulate]
    try dsimp only
    split
    · rename_i g x q rq k dgV w1 c hg hx hr
      refine keeps_look _ _ fun y => keeps_look _ _ fun y' => ?_
      try dsimp only
      split_ifs
      all_goals first | exact r | exact fun _ => r.put hr _ _ _ _ (settled_same hx (by rfl) ..)
    · exact r

theorem counts : Counts := fun S H expandA B pk points => Prog.Calls.map (calls_of_keeps (keeps_simulate H _ _ _) _
  ⟨Nat.zero_le _, by simp [Sim.settled], fun _ _ h => absurd rfl h, Nat.le_add_right ..⟩)
end DealtWrap.Protocol
