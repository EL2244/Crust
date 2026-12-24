import Refine.MoulinHelped.Join.StartOpenEnc
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
open Refine.Helped.Msg (runW runW_bind runW_pure)
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick)

private theorem runW_sec' (x : SecretCall G) (hx : x.kept = false) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (MoulinHelped.down (.sec x hx)) w b f =
      ((some (safeAt k X ch x b.2 f).1, w), (b.1, (safeAt k X ch x b.2 f).2.1), (safeAt k X ch x b.2 f).2.2) := rfl

def seeded (sf : Safe G) (m : ℕ) : Safe G :=
  { sf with pos := sf.pos + 64 * m, names := sf.names ++ (List.range m).map fun c => sf.u.read (sf.pos + 64 * c) 64 }

theorem runW_seeds (w : Wires G) (z : GameState G) (sf : Safe G) (rg : KemState G) (f : Feed) (xs : List ℕ)
    (hp : sf.pos + 64 * xs.length ≤ 2 ^ 25) :
    runW k X ch (xs.mapM fun _ => MoulinHelped.down (.sec .seed)) w (z, sf, rg) f =
      ((some ((List.range xs.length).map (sf.names.length + ·)), w), (z, seeded sf xs.length, rg), f) := by
  induction xs generalizing sf with
  | nil => simp [seeded]; rfl
  | cons x xs ih =>
    rw [List.mapM_cons, runW_bind]
    erw [runW_sec']
    rw [safeAt_seed k X ch sf rg f (by simp at hp; omega)]
    simp only
    rw [runW_bind]
    erw [ih _ (by simp at hp ⊢; omega)]
    simp only
    rw [runW_pure]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, seeded, List.length_append,
      List.append_assoc, List.singleton_append, Function.comp_def]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl)
    · simp only [Option.some.injEq, List.cons.injEq, Nat.add_zero, true_and]
      apply List.map_congr_left; intro c _; simp; omega
    · simp only [Safe.mk.injEq, true_and]
      refine ⟨by omega, ?_⟩
      simp only [Nat.mul_zero, Nat.add_zero]
      congr 2
      apply List.map_congr_left; intro c _; congr 1; rw [Nat.succ_mul]; omega

theorem encFold_u (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) :
    (encFold k ch s xs (sf, rg, f)).2.2.2.u = f.u := by
  induction xs generalizing sf rg f with
  | nil => rfl
  | cons i xs ih => simp only [encFold]; split_ifs <;> simp [ih]
theorem encFold_safe (s : Wires G) (xs : List (Party G)) (sf : Safe G) (rg : KemState G) (f : Feed) :
    (encFold k ch s xs (sf, rg, f)).2.1.pos = sf.pos + 32 * xs.length ∧ (encFold k ch s xs (sf, rg, f)).2.1.u = sf.u ∧
      (encFold k ch s xs (sf, rg, f)).2.1.names = sf.names ∧ (encFold k ch s xs (sf, rg, f)).2.1.hedge = sf.hedge ∧
      (encFold k ch s xs (sf, rg, f)).2.1.pk = sf.pk ∧ (encFold k ch s xs (sf, rg, f)).2.1.pairs = sf.pairs := by
  induction xs generalizing sf rg f with
  | nil => simp [encFold]
  | cons i xs ih =>
    simp only [encFold]
    split_ifs <;> simp [ih] <;> omega

def openOut (w : Wires G) (z : GameState G) (sf : Safe G) (rg : KemState G) (x1 x2 : Sixty') (us : List Sixty') (i : ℕ)
    (j : Party G) (t : MoulinHelped.Task G) (parts : List Bytes) (keys : Party G → ℕ) :
    Link G × Wires G × (GameState G × Safe G × KemState G) × Feed :=
  let c := z.1.runs.length
  let z1 : GameState G := ({ z.1 with runs := z.1.runs ++ [firstRun t j] }, z.2)
  let e := encFold k ch w (openTargets t j) (sourced X sf x1, rg, ⟨x2 :: us, i⟩)
  let sf2 : Safe G := if t.attempts = 0 then sourced X e.2.1 x2 else e.2.1
  let f2 : Feed := if t.attempts = 0 then ⟨us, e.2.2.2.i⟩ else e.2.2.2
  let m := if j ∈ t.rounders then t.candidates else 0
  let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys, nonce := sf2.u.read sf2.pos 64, seeds := (List.range m).map (sf2.names.length + ·), sent := fun i => (e.1.lookup i).getD ([], 0) }
  let last := l.fields.any fun | .echo w _ to' .. => decide (l.party ∉ to' ∧ (l.task.slots = 0 ∨ w = "locked")) | .toCoordinator .. => decide (l.attempts ≠ 0) | .sum .. => if l.fast then decide (l.n = l.start + 3) else if l.task.receivers = ∅ then decide (l.n = 19 ∧ l.task.attempts ≠ 0) else decide (l.party ∈ l.task.parties) | _ => false
  (l, { w with links := (w.links ++ [l]).set w.links.length { l with last := {}, isOpen := !last } },
    (z1, seeded { sf2 with pos := sf2.pos + 64 } m, e.2.2.1), f2)

namespace Start
theorem runW_modify (g : Wires G → Wires G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (modify g : W G PUnit) w b f = ((some ⟨⟩, g w), b, f) := rfl
end Start
open Refine.Helped.Start

theorem openRest_run (w : Wires G) (z : GameState G) (sf : Safe G) (rg : KemState G) (x1 x2 : Sixty') (us : List Sixty') (i : ℕ)
    (j : Party G) (t : MoulinHelped.Task G) (parts : List Bytes) (keys : Party G → ℕ)
    (hc : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.1.runs.length < G.maxRuns ∧ (z.2.share t j).isSome ∧
      (t.IsLeader j → z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2))
    (hkey : ∀ i ∈ openTargets t j, k.K.key (committeeKey w i))
    (hpos : 32 * (openTargets t j).length + 64 * (1 + t.candidates) ≤ 2 ^ 25)
    (hroom : openTargets t j = [] ∨ rg.2.length + ((openTargets t j).filter (· ∉ G.corrupt)).length ≤ k.m)
    (hhost : ∀ i ∈ openTargets t j, i ∉ G.corrupt → k.host (k.host i) = k.host i) :
    runW k X ch (openRest k w j parts t keys) w (z, sf, rg) ⟨x1 :: x2 :: us, i⟩ =
      (let o := openOut k X ch w z sf rg x1 x2 us i j t parts keys; runW k X ch (o.1.message {}) o.2.1 o.2.2.1 o.2.2.2) := by
  obtain ⟨zw, zs⟩ := z
  unfold openRest
  rw [runW_bind, runW_count]
  simp only
  rw [runW_bind, runW_start k X ch w _ _ j t hc]
  simp only
  rw [runW_bind]
  erw [runW_sec']
  rw [safeAt_source]
  simp only
  rw [runW_bind]
  erw [runW_encs k X ch w w (openTargets t j) _ (sourced X sf x1) rg ⟨x2 :: us, i⟩ hkey (by simp [sourced]; omega) hroom hhost]
  simp only
  have hu := encFold_u k ch w (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, i⟩
  obtain ⟨hp, hsu, hsn, hsh, hspk, hspr⟩ := encFold_safe k ch w (openTargets t j) (sourced X sf x1) rg ⟨x2 :: us, i⟩
  by_cases ht : t.attempts = 0
  · rw [if_pos ht]
    generalize he : encFold k ch w (openTargets t j) (sourced X sf x1, rg, { u := x2 :: us, i := i }) = e at hu hp hsu hsn hsh hspk hspr ⊢
    obtain ⟨E, sf2, rg2, ⟨fu, fi⟩⟩ := e
    simp only at hu hp hsu hsn hsh hspk hspr ⊢
    subst hu
    rw [runW_bind]
    erw [runW_sec']
    rw [safeAt_source]
    simp only
    rw [runW_bind]
    erw [runW_sec']
    rw [safeAt_nonce k X ch _ _ _ (by simp [sourced])]
    simp only
    rw [runW_bind]
    rw [runW_seeds k X ch _ _ _ _ _ _ (by
      have hp' := hpos; rw [show (2 : ℕ) ^ 25 = 33554432 by norm_num] at hp'
      simp [sourced]; split_ifs <;> omega)]
    simp only
    rw [runW_bind, runW_modify]
    simp only
    unfold Link.put
    rw [runW_bind, runW_modify]
    simp only [openOut, he, if_pos ht, List.length_range]
    rfl
  · rw [if_neg ht]
    generalize he : encFold k ch w (openTargets t j) (sourced X sf x1, rg, { u := x2 :: us, i := i }) = e at hu hp hsu hsn hsh hspk hspr ⊢
    obtain ⟨E, sf2, rg2, ⟨fu, fi⟩⟩ := e
    simp only at hu hp hsu hsn hsh hspk hspr ⊢
    subst hu
    rw [runW_bind]
    erw [runW_sec']
    rw [safeAt_nonce k X ch _ _ _ (by rw [hp]; simp [sourced]; omega)]
    simp only
    rw [runW_bind]
    rw [runW_seeds k X ch _ _ _ _ _ _ (by simp only [hp, sourced, List.length_range]; split_ifs <;> omega)]
    simp only
    rw [runW_bind, runW_modify]
    simp only
    unfold Link.put
    rw [runW_bind, runW_modify]
    simp only [openOut, he, if_neg ht, List.length_range]
    rfl

theorem openRest_fail (w : Wires G) (z : GameState G) (sf : Safe G) (rg : KemState G) (x1 : Sixty') (us : List Sixty') (i : ℕ)
    (j : Party G) (t : MoulinHelped.Task G) (parts : List Bytes) (keys : Party G → ℕ)
    (hc : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ z.1.runs.length < G.maxRuns ∧ (z.2.share t j).isSome ∧
      (t.IsLeader j → z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2))
    (hbad : ∃ i ∈ openTargets t j, ¬ k.K.key (committeeKey w i))
    (hpos : 32 * (openTargets t j).length + 64 * (1 + t.candidates) ≤ 2 ^ 25)
    (hroom : openTargets t j = [] ∨ rg.2.length + ((openTargets t j).filter (· ∉ G.corrupt)).length ≤ k.m)
    (hhost : ∀ i ∈ openTargets t j, i ∉ G.corrupt → k.host (k.host i) = k.host i) :
    (runW k X ch (openRest k w j parts t keys) w (z, sf, rg) ⟨x1 :: us, i⟩).1 = (none, w) := by
  obtain ⟨zw, zs⟩ := z
  unfold openRest
  rw [runW_bind, runW_count]
  simp only
  rw [runW_bind, runW_start k X ch w _ _ j t hc]
  simp only
  rw [runW_bind]
  erw [runW_sec']
  rw [safeAt_source]
  simp only
  rw [runW_bind]
  obtain ⟨b', f', hfail⟩ := runW_encs_fail k X ch w w (openTargets t j) _ (sourced X sf x1) rg ⟨us, i⟩ hbad
    (by simp [sourced]; omega) hroom hhost
  erw [hfail]
end Refine.Helped
