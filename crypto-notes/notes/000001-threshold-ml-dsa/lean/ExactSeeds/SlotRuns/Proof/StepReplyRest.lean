import ExactSeeds.SlotRuns.Proof.Speaks
import ExactSeeds.SlotRuns.Proof.StepPlain
import ExactSeeds.SlotRuns.Proof.StepReplyTest
import ExactSeeds.SlotRuns.Proof.StepReplyPass
import ExactSeeds.SlotRuns.Proof.StepReplyFold
import ExactSeeds.SlotRuns.Proof.StepReplyOrder
/-! The act of taking a reply, from the test of Verdict to the next message. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}

section Couplings
variable {α β : Type} {Rel : α → β → Prop} {q : PMF α} {q' : PMF β}
theorem coupled_left (h : ∀ a ∈ q.support, ∀ b, Rel a b) : Coupled Rel 1 0 q q' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean q F = mean q' (fun _ => mean q F) := (mean_const _ _).symm
    _ ≤ mean q' F' := mean_mono q' fun b _ => mean_le q fun a ha => hF a b (h a ha b)
theorem coupled_self (q : PMF α) : Coupled (fun a b => a = b ∧ a ∈ q.support) 1 0 q q := fun F F' _ hF => by
  simpa using mean_mono q fun a ha => hF a a ⟨rfl, ha⟩
theorem coupled_pick (h : Coupled Rel 1 0 q q') {a : α} (ha : a ∈ q.support) : ∃ b ∈ q'.support, Rel a b := by
  by_contra no
  have k := h (fun z => ind (z = a)) (fun b => ind (Rel a b)) (fun _ => ind_le_one _) fun z b r => ind_mono fun e => e ▸ r
  have z : mean q' (fun b => ind (Rel a b)) ≤ 0 := mean_le _ fun b hb => (ind_neg fun r => no ⟨b, hb, r⟩).le
  rw [one_mul, add_zero, mean_ind_eq] at k
  exact ha (le_zero_iff.1 (k.trans z))
theorem coupled_bind {α' β' : Type} {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} (h : Coupled Rel 1 0 q q')
    (h₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) : Coupled Rel₂ 1 0 (q.bind f) (q'.bind f') := by
  simpa using h.bind h₂
end Couplings

/-- The act after the test and the call of the chain. -/
def afterCall {Q τ : Type} {R : Q → Type} (side : X.G.Side X.ρ Q R τ) (m : X.Mem) (i : X.G.H) (n : ℕ) (u : X.G.Sight) (e : X.G.Msg)
    (y : X.G.Dg × X.G.Coins) (x : τ) : Prog Q R (X.G.Answer X.ρ × X.Mem × τ) :=
  if u.Stops X.t y.2 then closes side m i n x else
    (u.replies X.t e (X.ch u e)).foldlM (fun s z => side.rules (.reply i n z) s.2) (.done, x) >>= fun z =>
      if (X.next u e y).step X.t = .stop then pure (.stopped, m.put i n none, z.2) else speaks X.pk side m i n (X.next u e y) z.1 z.2
/-- The act after the test. -/
def afterTest {Q τ : Type} {R : Q → Type} (oracle : (z : X.G.Hash) → Prog Q R z.Ans) (side : X.G.Side X.ρ Q R τ) (m : X.Mem)
    (i : X.G.H) (n : ℕ) (u : X.G.Sight) (e : X.G.Msg) (z : Prop × τ) : Prog Q R (X.G.Answer X.ρ × X.Mem × τ) :=
  if ¬ z.1 then closes side m i n z.2 else
    oracle (.chain (u.round + 1) u.g (u.keep X.t e)) >>= fun y => afterCall side m i n u (u.keep X.t e) y z.2
theorem front_reply {Q τ : Type} {R : Q → Type} (oracle : (z : X.G.Hash) → Prog Q R z.Ans) (side : X.G.Side X.ρ Q R τ) (x : τ)
    (run : (m.runs i)[n]? = some (some (true, u))) (y : Option X.G.Ver) :
    front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun y => pure (X.H y)) X.pk side (.inr (.reply i n e y)) (m, x) =
      (if u.check X.t = none then pure (True, x) else y.elim (pure (False, x)) (side.passes m i u · x)) >>=
        afterTest oracle side m i n u e := by
  simp only [front, run, ExactSeeds.Proof.challenges_eq X.Γ X.pk (H := X.H) (hash := fun y => (pure (X.H y) : Prog Q R Out)) fun _ => rfl,
    pure_bind]
  by_cases h : u.check X.t = none
  · simp only [h, if_true, pure_bind, afterTest, not_true, if_false]; rfl
  · simp only [h, if_false]; rfl
theorem front_refuse {Q τ : Type} {R : Q → Type} (oracle : (z : X.G.Hash) → Prog Q R z.Ans) (side : X.G.Side X.ρ Q R τ) (x : τ)
    (run : ∀ u, (m.runs i)[n]? ≠ some (some (true, u))) (y : Option X.G.Ver) :
    front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) oracle (fun y => pure (X.H y)) X.pk side (.inr (.reply i n e y)) (m, x) =
      pure (.refused, m, x) := by
  simp only [front]

/-- The answers are equal and the invariant holds. -/
def ReplyAgree (μ : X.G.Streams) (r : (X.G.Answer X.ρ × X.Mem × X.St) × BoxLog X.G × X.Tb)
    (r' : (X.G.Answer X.ρ × X.Mem × X.G.Log) × (X.St × VaultLog X.G) × X.Tb) : Prop := r.1.1 = r'.1.1 ∧ Inv μ none (r.1.2, r.2) (r'.1.2, r'.2)
theorem Inv.closes (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (run : (m.runs i)[n]? = some (some (true, u))) :
    Coupled (ReplyAgree μ) 1 0 (lawWith X.leftHost (closes (X.boxed μ) m i n st) (L, T))
      (lawWith (X.rightHost μ) (closes X.revealer m i n x) ((st', W), T)) := by
  obtain ⟨z, z', st₁, st₁', l, r, s, mv⟩ := both_close (μ := μ) (st := st) (st' := st') I.tied.same (I.order.runs i n u run (by simp)).1
  rw [Engine.closes, Engine.closes, l, lawWith_map, lawWith_map, right_rule r, lawWith_pure, PMF.pure_map, PMF.pure_map]
  exact .pure ⟨rfl, I.shut run mv s⟩

theorem keep_keep (u : X.G.Sight) (e : X.G.Msg) : u.keep X.t (u.keep X.t e) = u.keep X.t e := by
  funext a z; simp only [Sight.keep]; split_ifs <;> rfl
theorem Inv.afterCall (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (run : (m.runs i)[n]? = some (some (true, u)))
    (ok : u.check X.t ≠ none → ∃ y, Passes m x i u y) (kept : u.keep X.t e = e) (call : T (.chain (u.round + 1) u.g e) = some y) :
    Coupled (ReplyAgree μ) 1 0 (lawWith X.leftHost (afterCall (X.boxed μ) m i n u e y st) (L, T))
      (lawWith (X.rightHost μ) (afterCall X.revealer m i n u e y x) ((st', W), T)) := by
  unfold Setup.afterCall
  by_cases stop : u.Stops X.t y.2
  · rw [if_pos stop, if_pos stop]; exact I.closes run
  rw [if_neg stop, if_neg stop]
  obtain ⟨-, lead, goes, -⟩ := I.order.runs i n u run (by simp)
  have tk : X.Takes u e y := ⟨goes, kept, stop⟩
  have stp : X.Steps T u (X.next u e y) := ⟨e, y, tk, call, rfl⟩
  have whole (q : u.check X.t ≠ none) := (ok q).elim fun _ h => I.whole run h
  have allows : Allows st' u := fun k a φ q =>
    (ok (by simp [q])).elim fun _ h => I.allows (I.whole run h) (fun c w => (h.2 c w).1) k a φ q
  obtain ⟨z, z', st₁, st₁', live, l, r, s, mv, lv, last⟩ :=
    both_fold (μ := μ) (st := st) I.order I.tied.filled I.tied.same run tk (Leads.step lead stp) allows
  rw [l, pure_bind, lawWith_seq]
  erw [r]
  rw [PMF.pure_bind]
  by_cases q : (X.next u e y).step X.t = .stop
  · rw [if_pos q, if_pos q]
    obtain rfl : live = false := by
      cases live
      · rfl
      · exact ((lv.1 rfl).1 q).elim
    exact .pure ⟨rfl, I.shut run mv s⟩
  · rw [if_neg q, if_neg q]
    exact speaksKeeps X μ m st₁ L T x st₁' W i n _ z z' (I.pending run stp whole mv lv q s) last
/-- In the first game the rest of the act keeps the table, the values, and the memory but for runs. -/
theorem left_afterCall {r} (h : r ∈ (lawWith X.leftHost (afterCall (X.boxed μ) m i n u e y st) (L, T)).support) :
    r.2.2 = T ∧ r.1.2.2.values = st.values ∧ ∃ z, r.1.2.1 = m.put i n z := by
  unfold afterCall at h
  by_cases stop : u.Stops X.t y.2
  · obtain ⟨z, l, s⟩ := left_close (μ := μ) (i := i) (n := n) st
    rw [if_pos stop, Engine.closes, l, map_pure, mem_lawWith_pure] at h
    subst h; exact ⟨rfl, s, _, rfl⟩
  obtain ⟨z, l, s⟩ := left_fold (μ := μ) (i := i) (n := n) (u.replies X.t e (X.ch u e)) (.done, st)
  rw [if_neg stop, l, pure_bind] at h
  split_ifs at h
  · rw [mem_lawWith_pure] at h
    subst h; exact ⟨rfl, s, _, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 h
    obtain ⟨w', hw', rfl⟩ := mem_lawWith_map.1 hw
    rw [box, lawWith_call] at hw'
    obtain ⟨w'', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw'
    exact ⟨rfl, s, _, rfl⟩
/-- A call of the oracle breaks or keeps the invariant. -/
theorem Inv.call (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) {z : X.G.Hash} {r} (h : r ∈ (ro X.G.uniform z T).support) :
    X.Break m T none m r.2 (X.vals μ m st) ∨ Inv μ none ((m, st), L, r.2) ((m, x), (st', W), r.2) := by
  have l : X.mid μ (.inl (.inr z)) ((m, st), L, T) = (ro X.G.uniform z T).map fun r => (r.1, (m, st), L, r.2) := by
    simp only [mid, under, leftFront, front, lawWith_map, lawWith_call, beside, PMF.map_comp]; rfl
  have l' : X.shown μ (.inl (.inr z)) ((m, x), (st', W), T) = (ro X.G.uniform z T).map fun r => (r.1, (m, x), (st', W), r.2) := by
    simp only [shown, under, rightFront, front, lawWith_map, lawWith_call, beside, PMF.map_comp]; rfl
  have k := step_hash X μ z _ _ I
  rw [l, l'] at k
  obtain ⟨b, -, k | ⟨-, k⟩⟩ := coupled_pick k.of_map h
  · exact .inl k
  · have t : b.2 = r.2 := k.table
    exact .inr (t ▸ k)

theorem Break.carry {m' : X.Mem} {T' V V' z} (h : X.Break m T none m T' V) (e : m' = m.put i n z) (e' : V' = V) :
    X.Break m T none m' T' V' := by subst e e'; exact h
theorem Inv.afterTest (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T)) (run : (m.runs i)[n]? = some (some (true, u)))
    {ok : Prop} (pass : ok → u.check X.t ≠ none → ∃ y, Passes m x i u y) :
    Coupled (fun r r' => X.Break m T none r.1.2.1 r.2.2 (X.vals μ r.1.2.1 r.1.2.2) ∨ ReplyAgree μ r r') 1 0
      (lawWith X.leftHost (afterTest (fun z => Common.call (R := Left.Ans X) (Sum.inr z)) (X.boxed μ) m i n u e (ok, st)) (L, T))
      (lawWith (X.rightHost μ) (afterTest (fun z => Common.call (R := Right.Ans X) (Sum.inr z)) X.revealer m i n u e (ok, x))
        ((st', W), T)) := by
  unfold Setup.afterTest
  by_cases h : ok
  swap
  · rw [if_pos h, if_pos h]; exact (I.closes run).mono (fun _ _ => .inr) le_rfl le_rfl
  rw [if_neg (not_not.2 h), if_neg (not_not.2 h), lawWith_call_seq, lawWith_call_seq]
  simp only [leftHost, rightHost, beside, PMF.bind_map]
  refine coupled_bind (coupled_self _) ?_
  rintro r _ ⟨rfl, hr⟩
  rcases I.call hr with b | J
  · refine coupled_left fun w hw _ => .inl ?_
    obtain ⟨t, s, z, k⟩ := left_afterCall hw
    rw [t]
    exact b.carry k (by rw [k]; simp only [vals, s]; rfl)
  · exact (J.afterCall run (pass h) (keep_keep u e) (by rw [(mem_ro _ hr).1, update_self])).mono (fun _ _ => .inr) le_rfl le_rfl
end ExactSeeds.SlotRuns.Proof.Setup
