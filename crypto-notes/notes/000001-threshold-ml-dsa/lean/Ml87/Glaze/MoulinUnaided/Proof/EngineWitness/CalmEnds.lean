import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CopyRound
-- A copy of `MoulinUnaided.Proof.EngineWitness.CalmEnds`, cut to what is used here, with no constant changed.
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} {α β γ : Type} (t : Moulin.Engine.Task G) (hub : (Party G → Sent G) → Party G → Got G)

def merge (mA mB : Party G → Sent G) (i : Party G) : Sent G :=
  if i ∈ t.old ∪ t.new then (if i ∈ t.old then mA i else mB i) else {}
theorem merge_old (mA mB : Party G → Sent G) {i : Party G} (hi : i ∈ t.old) : merge t mA mB i = mA i := by
  simp [merge, hi]
theorem merge_new (mA mB : Party G → Sent G) {i : Party G} (hi : i ∈ t.new) (hi' : i ∉ t.old) : merge t mA mB i = mB i := by
  simp [merge, hi, hi']
def Ends (n : ℕ) (A B : Party G → Steps G α) (K : Party G → Option α) : Prop :=
  lawD false (together (t.old ∪ t.new) hub n fun j => (if j ∈ t.old then A j else B j).run) = .pure K
def Busy (p : Steps G α) : Prop := p.run = pure none ∨ ∃ m k, p.run = call (Port.send m) >>= k
variable {t hub} {n : ℕ} {A A' B B' : Party G → Steps G α} {K : Party G → Option α}

theorem Ends.congr (h : Ends t hub n A' B' K) (hA : ∀ j ∈ t.old, (A j).run = (A' j).run)
    (hB : ∀ j ∈ t.new, j ∉ t.old → (B j).run = (B' j).run) : Ends t hub n A B K := by
  unfold Ends at *
  rw [← h]
  congr 1
  refine together_outside _ _ _ fun j hj => ?_
  by_cases ho : j ∈ t.old
  · simp only [ho, if_true, hA j ho]
  · simp only [ho, if_false, hB j ((mem_union.1 hj).resolve_left ho) ho]
theorem Ends.fly (mA mB : Party G → Sent G) (kA kB : Party G → Got G → Steps G α)
    (hA : ∀ j ∈ t.old, (A j).run = call (Port.send (mA j)) >>= fun r => (kA j r).run)
    (hB : ∀ j ∈ t.new, j ∉ t.old → (B j).run = call (Port.send (mB j)) >>= fun r => (kB j r).run)
    (h : Ends t hub n (fun j => kA j (hub (merge t mA mB) j)) (fun j => kB j (hub (merge t mA mB) j)) K) :
    Ends t hub (n + 1) A B K := by
  unfold Ends at *
  rw [lawD_together_fly _ _ _ _ (fun j => if j ∈ t.old then mA j else mB j)
    (fun j r => (if j ∈ t.old then kA j r else kB j r).run), ← h]
  · congr 1
    refine together_outside _ _ _ fun j hj => ?_
    simp only [hj, if_true]
    rfl
  · intro j hj
    by_cases ho : j ∈ t.old
    · simp only [ho, if_true, hA j ho]
      rfl
    · simp only [ho, if_false, hB j ((mem_union.1 hj).resolve_left ho) ho]
      rfl
theorem Ends.ret (ht : t.old.Nonempty) (a b : Party G → α) :
    Ends t hub (n + 1) (fun j => pure (a j)) (fun j => pure (b j))
      fun j => if j ∈ t.old ∪ t.new then some (if j ∈ t.old then a j else b j) else none := by
  unfold Ends
  refine lawD_together_ret _ (ht.mono subset_union_left) _ _ _ _ fun j _ => ?_
  split_ifs <;> rfl
theorem Ends.stop (h0 : ∃ j ∈ t.old, (A j).run = pure none) (hA : ∀ j ∈ t.old, Busy (A j))
    (hB : ∀ j ∈ t.new, j ∉ t.old → Busy (B j)) : Ends t hub (n + 1) A B fun _ => none := by
  have hb : ∀ j ∈ t.old ∪ t.new, Busy (if j ∈ t.old then A j else B j) := fun j hj => by
    by_cases ho : j ∈ t.old
    · simpa only [ho, if_true] using hA j ho
    · simpa only [ho, if_false] using hB j ((mem_union.1 hj).resolve_left ho) ho
  have hr : ∀ j, ∃ r : Option α ⊕ Sent G × (Got G → PartyProg G (Option α)), r.getLeft?.join = none ∧ (j ∈ t.old ∪ t.new →
      upTo (if j ∈ t.old then A j else B j).run = pure r) := fun j => by
    by_cases hj : j ∈ t.old ∪ t.new
    · rcases hb j hj with e | ⟨m, k, e⟩
      · exact ⟨.inl none, rfl, fun _ => by rw [e]; rfl⟩
      · exact ⟨.inr (m, k), rfl, fun _ => by rw [e]; rfl⟩
    · exact ⟨.inl none, rfl, fun h => (hj h).elim⟩
  choose r hr hr' using hr
  unfold Ends
  rw [lawD_together_stop _ _ _ _ r hr']
  · simp only [hr, ite_self]
  · obtain ⟨j, hj, e⟩ := h0
    refine ⟨j, mem_union_left _ hj, ?_⟩
    have := hr' j (mem_union_left _ hj)
    rw [if_pos hj, e, upTo_pure] at this
    rw [← Prog.ret.inj this]
    rfl

theorem run_fly (D : Scene G) (j : Party G) (s : ℕ) (m : Sent G) (f : Got G × Scene G → Steps G α) :
    (D.exchange j s m >>= f).run = call (Port.send m) >>= fun r : Got G => ((guard (∀ x : Moulin.Engine.Field G, x.step = s →
      In x.stride (r.body.ring x) ∧ (x.Of j → r.body.ring x = m.body.ring x)) : Steps G Unit) >>= fun _ =>
        f (r, { D with V := fun x => if x.step = s then r.body.ring x else D.V x })).run := by
  simp only [Scene.exchange, bind_assoc, pure_bind, liftM_eq, run_lift_bind]
theorem run_opening (e : Echo) (c : Coins G) (f : Coins G → Steps G α) :
    (opening e c >>= f).run = call (Port.send { echo := e, coin := c }) >>= fun r : Got G => (f r.coin).run := by
  simp only [opening, run_lift_bind, bind_map_left]
theorem run_guard_pos {c : Prop} {_ : Decidable c} (hc : c) (f : Unit → Steps G α) : (guard c >>= f).run = (f ()).run := by
  simp [guard, hc]
theorem run_guard_neg {c : Prop} {_ : Decidable c} (hc : ¬ c) (f : Unit → Steps G α) : (guard c >>= f).run = pure none := by
  simp [guard, hc, OptionT.run_bind, failure, OptionT.fail, Option.elimM]
theorem Busy.fly (D : Scene G) (j : Party G) (s : ℕ) (m : Sent G) (f : Got G × Scene G → Steps G α) :
    Busy (D.exchange j s m >>= f) := .inr ⟨_, _, run_fly ..⟩
theorem Busy.lift (m : Sent G) (f : Got G → Steps G α) :
    Busy (OptionT.lift (call (Port.send m) : PartyProg G (Got G)) >>= f) := .inr ⟨_, _, run_lift_bind ..⟩
theorem Busy.guard {c : Prop} {_ : Decidable c} {f : Unit → Steps G α} (h : Busy (f ())) : Busy (_root_.guard c >>= f) := by
  by_cases hc : c
  · unfold Busy
    rw [run_guard_pos hc]
    exact h
  · exact .inl (run_guard_neg hc f)
theorem Ends.flight {D D' : Scene G} {s : ℕ} {mA mB : Party G → Sent G} {f : Party G → Got G × Scene G → Steps G α}
    {g : Party G → Got G → Steps G α} (R : Party G → Got G) (hR : ∀ j ∈ t.old ∪ t.new, hub (merge t mA mB) j = R j)
    (h23 : ∀ j ∈ t.old, ∀ x : Moulin.Engine.Field G, x.step = s →
      In x.stride ((R j).body.ring x) ∧ (x.Of j → (R j).body.ring x = (mA j).body.ring x))
    (hD : ∀ j ∈ t.old, { D with V := fun x => if x.step = s then (R j).body.ring x else D.V x } = D')
    (h : Ends t hub n (fun j => f j (R j, D')) (fun j => g j (R j)) K) :
    Ends t hub (n + 1) (fun j => D.exchange j s (mA j) >>= f j)
      (fun j => OptionT.lift (call (Port.send (mB j)) : PartyProg G (Got G)) >>= g j) K := by
  refine Ends.fly mA mB _ g (fun j _ => run_fly ..) (fun j _ _ => run_lift_bind ..) (h.congr (fun j hj => ?_) fun j hj _ => ?_)
  · rw [hR j (mem_union_left _ hj), run_guard_pos (h23 j hj), hD j hj]
  · rw [hR j (mem_union_right _ hj)]
theorem Ends.opening {e : Echo} {cA : Party G → Coins G} {mB : Party G → Sent G} {f : Party G → Coins G → Steps G α}
    {g : Party G → Steps G α} (c : Coins G)
    (hc : ∀ j ∈ t.old, (hub (merge t (fun j => { echo := e, coin := cA j }) mB) j).coin = c)
    (h : Ends t hub n (fun j => f j c) g K) : Ends t hub (n + 1) (fun j => Moulin.Engine.opening e (cA j) >>= f j)
      (fun j => OptionT.lift (call (Port.send (mB j)) : PartyProg G (Got G)) >>= fun _ => g j) K := by
  refine Ends.fly _ mB (fun j r => f j r.coin) (fun j _ => g j) (fun j _ => run_opening ..)
    (fun j _ _ => run_lift_bind ..) (h.congr (fun j hj => ?_) fun j hj _ => rfl)
  rw [hc j hj]
theorem Ends.pass {c : Party G → Prop} {_ : ∀ j, Decidable (c j)} {f : Party G → Unit → Steps G α} (hc : ∀ j ∈ t.old, c j)
    (h : Ends t hub n (fun j => f j ()) B K) : Ends t hub n (fun j => guard (c j) >>= f j) B K :=
  h.congr (fun j hj => run_guard_pos (hc j hj) _) fun _ _ _ => rfl
theorem Ends.test {c : Party G → Prop} {_ : ∀ j, Decidable (c j)} {f : Party G → Unit → Steps G α}
    (hA : ∀ j ∈ t.old, Busy (f j ())) (hB : ∀ j ∈ t.new, j ∉ t.old → Busy (B j))
    (h0 : ¬ (∀ j ∈ t.old, c j) → K = fun _ => none) (h : (∀ j ∈ t.old, c j) → Ends t hub (n + 1) (fun j => f j ()) B K) :
    Ends t hub (n + 1) (fun j => guard (c j) >>= f j) B K := by
  by_cases hc : ∀ j ∈ t.old, c j
  · exact (h hc).pass hc
  · rw [h0 hc]
    push Not at hc
    obtain ⟨j, hj, hc⟩ := hc
    exact Ends.stop ⟨j, hj, run_guard_neg hc _⟩ (fun j hj => (hA j hj).guard) hB
end MoulinUnaided.Engine.Witness.Calm
