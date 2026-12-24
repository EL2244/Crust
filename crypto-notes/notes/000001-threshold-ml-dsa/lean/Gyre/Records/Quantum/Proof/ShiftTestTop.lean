import Gyre.Records.Quantum.Proof.ShiftParts
/-! # The whole test in the two runs

The checks of headers and digests read nothing hidden. After them the list has clashed, or each parcel of an honest dealer is
the dealer's own, so the keys that the member finds move with the shift, and the streams at them give the same points. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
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
theorem plain_signed (enc : Use × Digest → Bytes) (c : Record p π) (sid : Digest) (h : Party p → Option (Head p)) (s : Sigs p π) :
    PlainC (signed enc c sid h s) :=
  PlainC.map _ (PlainC.each fun _ => .elim _ (.pure _) fun _ => .signed ..)
theorem plain_opened (c : Committee p) (j : Party p) (r : ℕ) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
    (w : Party p → Option (Parcel π)) : PlainC (opened c j r b D h w) := by
  unfold opened
  exact (PlainC.each fun i => PlainC.hash _).bind fun d => (PlainC.each fun i => .ite
    (.elim _ (.pure _) fun _ => (PlainC.hash _).bind fun e => PlainC.ask (x := .coin e) trivial) (.pure _)).bind fun _ => PlainC.pure _

theorem testSim : TestSim := by
  intro p π _ δ z₀ T u ω enc mat m l₀ n x b D h w s a hF hA S hL hx hb
  have hin : ¬ ((1 : Stage) = 3) := by decide
  have F := S.procs n x hx
  have hj : x.party ∉ p.C := F.honest.1
  have hp := Shift.proc_of_some δ hb
  show SimS δ z₀ T u (linkedAt z₀ m.state (.test n D h w s a)) _ _ m _ _ _ _
  have hf (ct l) : linkedAt z₀ m.state (.test n D h w s a) ct l ↔ Reaches z₀ x.slot ct :=
    ⟨fun ⟨y, hy, e⟩ => Option.some.inj (hx.symm.trans hy) ▸ e, fun e => ⟨x, hx, e⟩⟩
  generalize linkedAt z₀ m.state (.test n D h w s a) = f at hf
  have um := fun i a' hex => sim_unmask (T := T) (u := u) (ν := nth ω.2) (inlaid := (1 : Stage) = 3) (P := Any) hA hL.2.2 x hf b i a' (a i) hex
  rw [hp] at um ⊢
  unfold test
  dsimp only
  refine Sim.bind_plain (plain_signed ..) (R := fun v bk l => bk = m.book ∧ (l₀ <:+ l ∧ ∀ y ∈ {y | ∃ i, ∃ k ∈ h i,
      y = Node.head b.sid (num x.duty.who.com i) (k.lines x.duty.who.com)}, (y, T.hash y) ∈ l) ∧ v = signedV T (withU z₀ u) enc m.book x.duty.who b.sid h s)
    (fun bk l hP => ?_) fun v bk l₁ q₁ => ?_
  · obtain ⟨rfl, hl⟩ := hP
    exact W.last (gives_signed enc _ b.sid h s) fun l' af => ⟨rfl, ⟨hl.trans af.1, af.2.1⟩, rfl⟩
  obtain ⟨rfl, af₁, rfl⟩ := q₁
  refine Sim.ite (fun _ => Sim.pure fun _ _ _ => ⟨rfl, hp.symm⟩) fun hv => ?_
  replace hv := not_not.1 hv
  refine Sim.bind_plain (plain_opened ..) (R := fun r _ l => r.1 → Clash l ∨ ∀ i a', w i = some a' → i ∈ x.duty.who.com.members ∧ (i ∉ p.C →
      Reaches z₀ x.slot a'.ct ∧ Sees m b.sid (x.num i) (x.num x.party) ∧ ∀ K ∈ secret (withU z₀ u) a'.ct,
        a'.c = T.keys (b.sid, x.num i) (x.num x.party) +
          rd T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) m (.mask false K a'.ct b.sid (x.num i) (x.num x.party) a'.kappa)))
    (fun bk l hP => ?_) fun r bk l₂ q₂ => ?_
  · obtain ⟨rfl, rfl⟩ := hP
    exact W.last (gives_opened _ _ _ b D h w) fun l' af ok => or_iff_not_imp_left.2 fun hc i a' hi =>
      S.parcel_exact hx hb hF.2.2.2 hA af₁ hv af (fun i => .inl ⟨i, rfl⟩) hc ok hi
  obtain ⟨ok, γ⟩ := r
  dsimp only at q₂ ⊢
  refine Sim.ite (fun _ => Sim.pure fun _ _ _ => ⟨rfl, (Shift.proc_of_some δ (x := { x with halted := true }) hb).symm⟩) fun hv => ?_
  rcases q₂ (not_not.1 hv).1 with c | hok
  · exact Sim.dead fun _ _ e => e.2 ▸ c
  obtain ⟨-, -, -, -, -, ox, -⟩ := F.listed b hb
  refine relB (across (Q := fun i k' k => k' = k.map (· + δ.D b.sid (x.num i) (x.num x.party)) ∧ (δ.D b.sid (x.num i) (x.num x.party) ≠ 0 →
      ∀ k₀ ∈ k, Sees m b.sid (x.num i) (x.num x.party) ∧ T.keys (b.sid, x.num i) (x.num x.party) = k₀)) fun i => ?_) fun keys' keys hq => ?_
  · rcases hw : w i with _ | a'
    · exact Sim.pure fun _ _ _ => ⟨rfl, fun _ _ h => nomatch h⟩
    · refine um i a' fun hD => ?_
      have hi : i ∉ p.C := fun c => hD (S.corrupt_dealer hx hb hL (hok i a' hw).1 c _)
      exact ⟨fun h => (ox _ h).2.2.2.elim hj hi, fun h => hi (F.objected h), (hok i a' hw).2 hi⟩
  obtain rfl : keys' = fun i => (keys i).map (· + δ.D b.sid (x.num i) (x.num x.party)) := funext fun i => (hq i).1
  generalize hL' : @Finset.filter (Party p) (_) (_) univ = L'
  generalize hL₀ : @Finset.filter (Party p) (_) (_) univ = L₀
  obtain rfl : L' = L₀ := by rw [← hL', ← hL₀]; ext i; simp
  refine Sim.ite (fun _ => ?_) fun _ => ?_
  · exact eqB (plainE (PlainC.each fun i => PlainC.ite (PlainC.signOn ..) (PlainC.pure _))) fun σ =>
      Sim.pure fun _ _ _ => ⟨rfl, (Shift.proc_of_some δ (x := { x with objected := x.objected ∪ L' }) hb).symm⟩
  refine eqB (acrossE fun i => ?_) fun pts => ?_
  · dsimp only
    rcases hki : keys i with _ | k <;> rcases hwi : w i with _ | a' <;> simp only [Option.map_none, Option.map_some]
    · exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
    · exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
    · exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
    · exact eqM (askR (x' := .stream (k + δ.D b.sid (x.num i) (x.num x.party)) b.sid (x.num i) (x.num x.party))
        (x := .stream k b.sid (x.num i) (x.num x.party)) (R := fun a' a => a' = a ∧ True) trivial trivial
        ⟨rd_move_stream hin hL.2.2 rfl fun hD => (hq i).2 hD k hki, trivial⟩) fun _ _ _ => ⟨rfl, trivial⟩
  refine Sim.ite_of_iff (by simp) (fun _ => ?_) fun _ =>
    Sim.pure fun _ _ _ => ⟨rfl, (Shift.proc_of_some δ (x := { x with keys, halted := true }) hb).symm⟩
  generalize x.duty.job = job
  cases job with
  | keygen =>
    refine eqB (plainE (PlainC.pure none)) fun v => eqM (plainE (PlainC.hash _)) fun V _ _ => ?_
    exact ⟨rfl, (Shift.proc_of_some δ (x := { x with keys, points := pts, seen := some ⟨D, [], V⟩ }) hb).symm⟩
  | _ =>
    refine eqB (plainE (PlainC.map some (PlainC.hash _))) fun v => eqM (plainE (PlainC.hash _)) fun V _ _ => ?_
    exact ⟨rfl, (Shift.proc_of_some δ (x := { x with keys, points := pts, seen := some ⟨D, [], V⟩ }) hb).symm⟩
end Gyre.Records.Typed.Lifted
