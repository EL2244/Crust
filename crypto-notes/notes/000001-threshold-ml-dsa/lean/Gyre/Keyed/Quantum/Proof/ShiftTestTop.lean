import Gyre.Keyed.Quantum.Proof.ShiftTest
/-! # The whole test in the two runs

The checks of headers and digests read nothing hidden. After them the list has clashed, or each parcel of an honest dealer is
the dealer's own, so the keys that the member finds move with the shift, and the streams at them give the same points. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}
attribute [local irreducible] column

theorem Sim.ite_of_iff {T T' : Table p π} {z z' : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m m' : Mem p π}
    {P : Book p.N π → Log p π → Prop} {Q : β → α → Book p.N π → Log p π → Prop} {c' c : Prop} [Decidable c'] [Decidable c]
    {x' y' : Code p π β} {x y : Code p π α} (e : c' ↔ c) (hx : c → Sim T T' z z' ν inlaid m m' P x' x Q)
    (hy : ¬ c → Sim T T' z z' ν inlaid m m' P y' y Q) :
    Sim T T' z z' ν inlaid m m' P (if c' then x' else y') (if c then x else y) Q := by
  by_cases h : c
  · rw [if_pos h, if_pos (e.2 h)]; exact hx h
  · rw [if_neg h, if_neg (mt e.1 h)]; exact hy h
theorem plain_signed (enc : Use × Digest → Bytes) (sid : Digest) (h : Party p → Option (Head p)) (s : Sigs p π) :
    PlainC (signed enc sid h s) := by
  unfold signed
  refine PlainC.map _ (PlainC.each fun i => ?_)
  cases h i with
  | none => exact PlainC.pure _
  | some k => exact PlainC.signed ..
theorem plain_opened (j : Party p) (r : ℕ) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) : PlainC (opened j r b D h w) := by
  unfold opened
  refine (PlainC.each fun i => PlainC.hash _).bind fun d => (PlainC.each fun i => ?_).bind fun _ => PlainC.pure _
  cases h i with
  | none => exact PlainC.pure _
  | some k => exact (PlainC.hash _).bind fun _ => PlainC.ask trivial

theorem testSim : TestSim := by
  intro p π δ z₀ T u ω enc mat m l₀ c n x b D h w s a henc hS hL hrec hx hb
  have hin : ¬ ((1 : Stage) = 3) := by decide
  have fx := hS.procs n x hx
  have hj : x.party ∉ p.C := fx.honest.1
  have hp := Shift.proc_of_some δ hb
  rw [hp]
  unfold test
  dsimp only
  refine Sim.bind_plain (plain_signed ..) (R := fun v bk l => bk = m.book ∧ l₀ <:+ l ∧ (v → ∀ i k, h i = some k →
      (∃ σ, verdict (withU z₀ u) m.book i (enc (.header, T.hash (.head b.sid i k))) σ) ∧
      (Node.head b.sid i k, T.hash (.head b.sid i k)) ∈ l)) (fun bk l hP => ?_) fun v bk l₁ q₁ => ?_
  · obtain ⟨rfl, hl⟩ := hP
    refine W.last (signed_gives enc b.sid h s) fun l' hA => ⟨rfl, hl.trans hA.1, fun hv i k hk =>
      ⟨?_, hA.2.1 _ (Set.mem_iUnion.2 ⟨i, by simp [hk]⟩)⟩⟩
    have := hv i
    rw [hk] at this
    cases hs : s i with
    | none => rw [hs] at this; exact this.elim
    | some σ => rw [hs] at this; exact ⟨σ, this⟩
  obtain ⟨rfl, hl₁, hsig⟩ := q₁
  refine Sim.ite (fun _ => Sim.pure fun _ _ _ => ⟨rfl, hp.symm⟩) fun hv => ?_
  replace hsig := hsig (not_not.1 hv)
  refine Sim.bind_plain (plain_opened ..) (R := fun r bk l => bk = m.book ∧ l₁ <:+ l ∧
      (∀ i, (Node.parcel (w i), T.hash (.parcel (w i))) ∈ l) ∧ (r.1 → ∀ i a', w i = some a' → i ≠ x.party ∧ ∃ k, h i = some k ∧
        k.digests[(roll (listed b.M)).idxOf x.party]? = some (T.hash (.parcel (some a'))))) (fun bk l hP => ?_) fun r bk l₂ q₂ => ?_
  · obtain ⟨rfl, rfl⟩ := hP
    refine W.last (opened_gives x.party _ b D h w) fun l' hA => ⟨rfl, hA.1, fun i => hA.2.1 _ (.inl (Set.mem_iUnion.2 ⟨i, rfl⟩)),
      fun hok i a' hw => ?_⟩
    obtain ⟨-, -, hwj, hall⟩ := hok
    have hij : i ≠ x.party := fun e => by rw [e, hwj] at hw; cases hw
    have := hall i
    cases hk : h i with
    | none => rw [hk] at this; rw [this.2] at hw; cases hw
    | some k =>
      rw [hk] at this
      obtain ⟨-, -, e | ⟨_, -, -, e⟩⟩ := this
      · exact (hij e).elim
      · exact ⟨hij, k, rfl, hw ▸ e⟩
  obtain ⟨ok, γ⟩ := r
  obtain ⟨rfl, hl₂, hpar, hok⟩ := q₂
  dsimp only at hok ⊢
  refine Sim.ite (fun _ => Sim.pure fun _ _ _ => ⟨rfl, (Shift.proc_of_some δ (x := { x with halted := true }) hb).symm⟩) fun hv => ?_
  replace hok := hok (not_not.1 hv).1
  by_cases hc : Clash l₂
  · exact Sim.dead fun _ _ e => e.2 ▸ hc
  obtain ⟨-, -, -, -, -, ox, -⟩ := fx.listed b hb
  have live (i : Party p) (hD : δ.D b.sid i x.party ≠ 0) : i ∉ p.C := (hL.1 (b.sid, i) x.party (.inl hD)).1
  refine (Sim.mono (Sim.each (P := fun bk l => bk = m.book ∧ l = l₂) (Q := fun i k' k => k' = k.map (· + δ.D b.sid i x.party) ∧
      (δ.D b.sid i x.party ≠ 0 → ∀ k₀ ∈ k, (T.keys (b.sid, i)).1 x.party = k₀)) fun i => ?_) (fun _ _ e => e) fun _ _ _ _ q => q).bind
    fun keys' keys bk l q => ?_
  · rcases hw : w i with _ | a'
    · exact Sim.pure fun _ _ e => ⟨⟨rfl, fun _ _ h => nomatch h⟩, e⟩
    · have := sim_unmask (δ := δ) (z₀ := z₀) (T := T) (u := u) (ν := nth ω.2) (m := m) (m' := δ.mem m)
        (P := fun bk l => bk = m.book ∧ l = l₂) hin x b i a' (a i) hj fun hD => by
          have hi := live i hD
          obtain ⟨hij, k, hk, hd⟩ := hok i a' hw
          obtain ⟨⟨σ, hv⟩, hh⟩ := hsig i k hk
          obtain ⟨K, h1, h2, -⟩ := parcel_exact henc hS (hl₁.trans hl₂) hc hx hb hi hij hv (hl₂.subset hh) hd (hw ▸ hpar i)
          exact ⟨fun h => (ox _ h).2.2.2.elim hj hi, fun h => hi (fx.objected h), hi, K, h1, h2⟩
      rw [hp] at this
      exact this
  obtain ⟨hq, rfl, rfl⟩ := q
  obtain rfl : keys' = fun i => (keys i).map (· + δ.D b.sid i x.party) := funext fun i => (hq i).1
  generalize hL' : @Finset.filter (Party p) (_) (_) univ = L'
  generalize hL₀ : @Finset.filter (Party p) (_) (_) univ = L₀
  obtain rfl : L' = L₀ := by rw [← hL', ← hL₀]; ext i; simp
  refine Sim.ite (fun _ => ?_) fun _ => ?_
  · refine (sim_plain δ z₀ T u _ _ _ _ (PlainC.each fun i => PlainC.ite (PlainC.signOn ..) (PlainC.pure _))).bind fun σ' σ _ _ e => ?_
    subst e
    exact Sim.pure fun _ _ _ => ⟨rfl, (Shift.proc_of_some δ (x := { x with objected := x.objected ∪ L' }) hb).symm⟩
  refine (Sim.mono (Sim.each (P := fun _ _ => True) (Q := fun _ v' v => v' = v) fun i => ?_) (fun _ _ _ => trivial)
    fun _ _ _ _ q => q).bind fun pts' pts bk l q => ?_
  · dsimp only
    rcases hki : keys i with _ | k <;> rcases hwi : w i with _ | a' <;> simp only [Option.map_none, Option.map_some]
    · exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
    · exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
    · exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
    · refine (Sim.ask (x' := .stream (k + δ.D b.sid i x.party) b.sid i x.party) (x := .stream k b.sid i x.party)
        (Q₁ := fun v' v _ _ => v' = v) trivial trivial fun _ _ _ =>
          rd_move_stream δ z₀ T u _ _ _ _ hin rfl fun hD => ⟨live i hD, (hq i).2 hD k hki⟩).map fun v' v _ _ e => ⟨by rw [e], trivial⟩
  obtain rfl : pts' = pts := funext q.1
  refine Sim.ite_of_iff (by simp) (fun _ => ?_) fun _ =>
    Sim.pure fun _ _ _ => ⟨rfl, (Shift.proc_of_some δ (x := { x with keys, halted := true }) hb).symm⟩
  generalize x.job = job
  cases job with
  | keygen =>
    refine (sim_plain δ z₀ T u _ _ _ _ (PlainC.pure none)).bind fun v' v _ _ e => ?_
    subst e
    exact (sim_plain δ z₀ T u _ _ _ _ (PlainC.hash _)).map fun V' V _ _ e => by
      subst e
      exact ⟨rfl, (Shift.proc_of_some δ (x := { x with job := .keygen, keys, points := pts', seen := some ⟨D, [], V'⟩ }) hb).symm⟩
  | sign name wd B =>
    refine (sim_plain δ z₀ T u _ _ _ _ (PlainC.map some (PlainC.hash _))).bind fun v' v _ _ e => ?_
    subst e
    exact (sim_plain δ z₀ T u _ _ _ _ (PlainC.hash _)).map fun V' V _ _ e => by
      subst e
      exact ⟨rfl, (Shift.proc_of_some δ (x := { x with job := .sign name wd B, keys, points := pts', seen := some ⟨D, [], V'⟩ }) hb).symm⟩
end Gyre.Keyed.Typed.Lifted
