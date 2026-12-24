import Graupel.Moves.Witness.Base
/-! # One round of a move, where the adversary runs the fallen machines -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : (z : Query kem.CT) → z.Ans} {y : Given L kem}
  {C D : Finset (Seat L)} {n run : ℕ} {cmd cmd' : Orders L kem} {w : Conf F} {z : Taken E L kem} {q : Request L}

/-- The step of s on x with the reply o is in the log of w', and the state before it is among the earlier states of s. -/
def Took (w' : Conf F) (s : Seat L) (run : ℕ) (x : Input' L kem) (o : Output ⊕ Reply kem.CT) (m : Machine E L kem) : Prop :=
  .step s run x o (notes m.1.table.pk o) ∈ w'.log.events ∧ m ∈ (w'.state s).2
theorem Took.grows {w' s x o m} (h : Took w s run x o m) (u : Grows w w') : Took w' s run x o m := ⟨u.1 h.1, u.2 s h.2⟩
theorem plays_say {s x Q} (h : Stand y C D n cmd w z) (small : n < 2 ^ 30) (good : s ∉ D) (idle : z s = none)
    (fresh : x.isLeft → ∀ c, ¬ w.log.Started s run c) (u : ∀ c, x = .inl c → cmd s run c) (spec : Does F g y.2 s run (w.state s).1 x Q) :
    Plays g (say F s run x) w fun r => Stand y C D (n + 1) cmd r.2 z ∧ (∃ o, r.1 = some o ∧ Q (o, (r.2.state s).1) ∧
      Took r.2 s run x o (w.state s).1) ∧ (∀ i, i ≠ s → r.2.state i = w.state i) ∧ Grows w r.2 ∧ r.2.shared.2 = w.shared.2 ∪ told x ∧
      ∀ i n c, r.2.log.Started i n c → w.log.Started i n c ∨ i = s ∧ n = run := by
  refine sure_bind.2 ((answer_step ⟨(h.corrupt s).not.2 good, allows_few (h.short.trans_lt small) .., fresh⟩ (h.keys ▸ spec)).mono ?_)
  rintro _ ⟨o, m, v, rfl⟩
  refine ⟨⟨h.pub, (List.countP_cons_of_pos rfl).trans_le (Nat.succ_le_succ h.short), fun i => corrupt_add.trans (h.corrupt i), fun i r c e => (started_add e).elim (h.started i r c)
    fun ⟨a, b, e⟩ => a ▸ b ▸ u c e, h.keys, h.side⟩, ⟨o, rfl, stepped_same ▸ v, .head _, stepped_same ▸ .head _⟩, fun _ => stepped_ne,
    ⟨fun _ => .tail _, fun i => ?_⟩, rfl, fun _ _ _ e => (started_add e).imp_right fun e => ⟨e.1, e.2.1⟩⟩
  by_cases e : i = s
  · subst e; exact stepped_same ▸ fun _ => .tail _
  · exact stepped_ne e ▸ fun _ => id
theorem plays_give {s x Q} (h : Stand y C D n cmd w z) (small : n < 2 ^ 30) (out : s ∉ C)
    (fresh : x.isLeft → ∀ c, ¬ w.log.Started s run c) (u : ∀ c, x = .inl c → s ∉ D → cmd s run c) (spec : Does F g y.2 s run (now z w s) x Q) :
    Plays g ((z s).elim ((·, z) <$> say F s run x) fun m => (fun y => (some y.1, update z s (some y.2))) <$> alone F y.2 s run x m) w fun r =>
      Stand y C D (n + 1) cmd r.2 r.1.2 ∧ (∃ o, r.1.1 = some o ∧ Q (o, now r.1.2 r.2 s) ∧ (s ∉ D → Took r.2 s run x o (now z w s))) ∧
      (∀ i, i ≠ s → now r.1.2 r.2 i = now z w i) ∧ Grows w r.2 ∧ ∀ i n c, r.2.log.Started i n c → w.log.Started i n c ∨ i = s := by
  have side := h.side s out
  cases e : z s with
  | none =>
    have good : s ∉ D := fun m => by simpa [e] using side.2 m
    rw [h.now out good] at spec ⊢
    refine Plays.map (Sure.mono (plays_say h small good e fresh (fun c a => u c a good) spec) fun r ⟨a, ⟨o, b, c, d⟩, same, grow, _, st⟩ =>
      ⟨a, ⟨o, b, a.now out good ▸ c, fun _ => d⟩, fun i ne => by rw [now, same i ne, now], grow, fun i n c m => (st i n c m).imp_right (·.1)⟩)
  | some m =>
    have bad : s ∈ D := side.1 (by rw [e]; rfl)
    rw [now, e] at spec
    refine Plays.map (Sure.mono (plays_asks (sure_map.2 (sure_code spec))) ?_)
    rintro ⟨⟨o, m'⟩, _⟩ ⟨v, rfl⟩
    refine ⟨⟨h.pub, h.short.trans (Nat.le_succ _), h.corrupt, h.started, h.keys, fun i c => ?_⟩, ⟨o, rfl, ?_, fun c => (c bad).elim⟩,
      fun i ne => by simp only [now, update_of_ne ne], .refl, fun _ _ _ => .inl⟩
    · by_cases a : i = s
      · subst a; simpa using bad
      · simpa only [update_of_ne a] using h.side i c
    · show Q (o, (update z s (some m') s).getD _)
      rw [update_self]; exact v
/-- What a round gives. -/
structure Round (q : Request L) (run : ℕ) (x : Number → Input' L kem) (P : Number → Prop) (Q : Number → _ → Prop) (D : Finset (Seat L))
    (w : Conf F) (z : Taken E L kem) (r : ((Number → Reshare.Control.Said kem.CT) × Taken E L kem) × Conf F) : Prop where
  yes : ∀ k, P k → ∃ o, r.1.1 k = some o ∧ Q k (o, now r.1.2 r.2 (q.seat k)) ∧ (q.seat k ∉ D → Took r.2 (q.seat k) run (x k) o (now z w (q.seat k)))
  no : ∀ k, ¬ P k → r.1.1 k = none
  same : ∀ s, (∀ k, P k → s ≠ q.seat k) → now r.1.2 r.2 s = now z w s
  grows : Grows w r.2
theorem plays_round (inj : Injective q.seat) {x : Number → Input' L kem} (l : List Number) (nd : l.Nodup) (h : Stand y C D n cmd w z)
    (small : n + l.length ≤ 2 ^ 30) (out : ∀ k ∈ l, q.seat k ∉ C) (fresh : ∀ k ∈ l, (x k).isLeft → ∀ c, ¬ w.log.Started (q.seat k) run c)
    (u : ∀ k ∈ l, ∀ c, x k = .inl c → q.seat k ∉ D → cmd (q.seat k) run c) {Q : Number → _ → Prop}
    (spec : ∀ k ∈ l, Does F g y.2 (q.seat k) run (now z w (q.seat k)) (x k) (Q k)) :
    Plays g (round F y.2 q run x l z) w fun r => Stand y C D (n + l.length) cmd r.2 r.1.2 ∧ Round q run x (· ∈ l) Q D w z r := by
  induction l generalizing w z n with
  | nil => exact ⟨h, nofun, fun _ _ => rfl, fun _ _ => rfl, .refl⟩
  | cons j l ih =>
    obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
    have other {i} (m : i ∈ l) : q.seat i ≠ q.seat j := fun e => new (inj e ▸ m)
    rw [List.length_cons] at small
    refine (plays_give h (by omega) (out j (.head _)) (fresh j (.head _)) (u j (.head _)) (spec j (.head _))).bind ?_
    rintro ⟨⟨_, z'⟩, w'⟩ ⟨h', ⟨o, rfl, v, took⟩, same, grow, st⟩
    refine Plays.map (Sure.mono (ih nd h' (by omega) (fun k m => out k (.tail _ m))
      (fun k m a c s => (st _ _ _ s).elim (fresh k (.tail _ m) a c) (other m)) (fun k m => u k (.tail _ m))
      fun k m => same _ (other m) ▸ spec k (.tail _ m)) fun r ⟨a, b⟩ => ⟨a.more (by simp; omega) fun _ _ _ => id, fun k m => ?_, fun k m => ?_,
        fun s m => (b.same s fun k i => m k (.tail _ i)).trans (same s (m j (.head _))), grow.trans b.grows⟩)
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, update_self .., b.same _ (fun i m => (other m).symm) ▸ v, fun c => (took c).grows b.grows⟩
      · obtain ⟨o, e, t⟩ := b.yes k m
        exact ⟨o, (update_of_ne (fun e => other m (congrArg _ e)) ..).trans e, same _ (other m) ▸ t⟩
    · exact (update_of_ne (fun e : k = j => m (e ▸ .head _)) ..).trans (b.no k fun i => m (.tail _ i))
/-- The machines of B fall, and then the participants that P marks get their inputs. -/
theorem plays_go (inj : Injective q.seat) (B : Finset (Seat L)) {x : Number → Input' L kem} {P : Number → Prop} (h : Stand y C D n cmd w z)
    (small : n ≤ 2 ^ 29) (out : ∀ k, P k → q.seat k ∉ C) (fresh : ∀ k, P k → (x k).isLeft → ∀ c, ¬ cmd (q.seat k) run c)
    (more : ∀ i n c, cmd i n c → cmd' i n c) (u : ∀ k c, P k → x k = .inl c → q.seat k ∉ D ∪ B → cmd' (q.seat k) run c) {Q : Number → _ → Prop}
    (spec : ∀ k, P k → Does F g y.2 (q.seat k) run (now z w (q.seat k)) (x k) (Q k)) :
    Plays g (takes F B.toList z >>= round F y.2 q run x (univ.filter P).toList) w fun r =>
      Stand y C (D ∪ B) (n + 256) cmd' r.2 r.1.2 ∧ Round q run x P Q (D ∪ B) w z r := by
  have len : (univ.filter P).toList.length ≤ 256 := by simpa using card_le_univ (univ.filter P)
  have mem {k} : k ∈ (univ.filter P).toList ↔ P k := by simp
  refine (plays_takes B.toList h).bind fun r ⟨a, same, grow⟩ => ?_
  rw [toList_toFinset] at a
  refine Sure.mono (plays_round inj _ (nodup_toList _) (a.more le_rfl more) (by omega) (fun k m => out k (mem.1 m))
    (fun k m l c s => fresh k (mem.1 m) l c (a.started _ _ _ s)) (fun k m c => u k c (mem.1 m)) fun k m => same _ ▸ spec k (mem.1 m))
    fun r' ⟨b, c⟩ => ⟨b.more (by omega) fun _ _ _ => id, fun k m => same _ ▸ c.yes k (mem.2 m), fun k m => c.no k (mt mem.1 m),
      fun s m => (c.same s fun k i => m k (mem.1 i)).trans (same s), grow.trans c.grows⟩
end Graupel.Reshare.Moves.Control
