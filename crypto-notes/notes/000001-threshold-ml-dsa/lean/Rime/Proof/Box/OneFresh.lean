import Rime.Proof.Box.CallSets
open Common.Hop
noncomputable section
namespace Rime.Core.Single
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Anew
open Rime.Constants (wide xiLaw)
variable {ℓ : Line} (W : World ℓ.n) (mark : Place → ℝ)
abbrev Side := Pair × ℤ × B 8 × B 8
def sideLaw (P : Place) : PMF Side := do pure (← wide 1 P.V 0, ← xiLaw, ← unif (B 8), ← unif (B 8))
theorem sideLaw_fst (P : Place) : (sideLaw P).map Prod.fst = wide 1 P.V 0 := by
  simp only [sideLaw, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_const, PMF.bind_pure]
def spots (k : Start) (mu : Dig) (off : Fin ℓ.K → Wrap ℓ.t) (m : Fin ℓ.K) (z : Side) : Fin 8 → Bytes :=
  points mu (cellsAt k.A (.carry ℓ.t) ℓ.hidden (off m) (image k.A z.1))
def bound' (s : State ℓ) (t : Vec 6 Fq) (j : ℕ) (e : Pair) (mu : Dig) (off : Fin ℓ.K → Wrap ℓ.t) (x : Fin ℓ.K → Side)
    (o : Fin ℓ.K → Fin 8 → Out) : Option (Fin ℓ.K → High) × State ℓ :=
  (some fun m => encodeHigh (image s.k.A (x m).1), { s with bound := s.bound ++ [⟨mu, fun m =>
    (pickOn s.k.g ℓ.hidden t mu (cellsAt s.k.A (.carry ℓ.t) ℓ.hidden (off m) (image s.k.A (x m).1)) (o m)).map fun p =>
      (p, Tries.result (ℓ.place j) p.c (scaled (s.k.s + e)) (x m).1 (x m).2.1 (x m).2.2.1 (x m).2.2.2), false⟩] })
def code : (x : Tries.Call ℓ) → State ℓ → C Side (x.Reply × State ℓ)
  | .f y, s => (·, s) <$> rd s.k.g blank y
  | .bind r mu _ off, s => match s.key, s.rows[r]? with
    | some t, some (j, e) => if ¬ s.lost ∧ s.bound.length < W.qS then
        (fun d => bound' s t j e mu off (fun m => ((d m).getD 0).1) fun m => ((d m).getD 0).2) <$>
          sets (fun _ => sideLaw (ℓ.place j)) (spots s.k mu off)
      else pure (none, s)
    | _, _ => pure (none, s)
  | x, s => (answer W mark .exact x s).via fun y => call (Ask.ask y)
def close (weak : Bool) (o : Bytes × Bytes) (s : State ℓ) : C Side Bool := s.key.elim (pure false) fun t =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Wins weak s x)) <$> pointOf (rd s.k.g blank) ⟨s.k.rho, s.k.A, high t⟩ o.1 o.2
def begin (φ : Figures) : PMF ((Key × Mat) × State ℓ) := (startLaw (Open.setting ℓ W) true).map fun k =>
  ((k.rho, k.A), ⟨k, false, none, [], true && decide (¬ (φ.Good k.A ∧ φ.Even k.g)), [], fun _ => none⟩)
theorem code_counts (x : Tries.Call ℓ) (s : State ℓ) : ∃ n, (¬ x.isOra → Cost (code W mark x s) (n * 8)) ∧
    Law.Calls isSet (code W mark x s) n ∧ (n = 0 ∨ n = ℓ.K ∧ s.bound.length < W.qS) ∧
    Leaves (fun y => y.2.bound.length * ℓ.K = s.bound.length * ℓ.K + n ∧ y.2.k = s.k ∧ (s.lost → y.2.lost)) (code W mark x s) := by
  obtain ⟨k, asked, key, rows, lost, bound, set⟩ := s
  cases x with
  | f y => exact ⟨0, fun h => (h rfl).elim, Law.calls_map.2 (sets_rd ..), .inl rfl, leaves_map _ fun _ => ⟨rfl, rfl, id⟩⟩
  | tries => exact ⟨0, fun _ => trivial, trivial, .inl rfl, rfl, rfl, id⟩
  | deal rest =>
    refine ⟨0, fun _ => trivial, trivial, .inl rfl, ?_⟩
    simp only [code, answer, Hop.via_pure]; split_ifs <;> exact ⟨rfl, rfl, id⟩
  | load j e =>
    refine ⟨0, fun _ => trivial, trivial, .inl rfl, ?_⟩
    simp only [code, answer, Hop.via_pure]; split_ifs <;> first | exact ⟨rfl, rfl, id⟩ | exact ⟨rfl, rfl, fun _ => rfl⟩
  | sign n =>
    refine ⟨0, fun _ => trivial, trivial, .inl rfl, ?_⟩
    simp only [code, answer, Hop.via_pure]
    cases bound[n]? with
    | none => exact ⟨rfl, rfl, id⟩
    | some b => dsimp only; split_ifs; exacts [⟨rfl, rfl, id⟩, ⟨congrArg (· * ℓ.K) (List.length_set ..), rfl, id⟩]
  | bind r mu pick off =>
    simp only [code]; split
    · split_ifs with h
      · exact ⟨ℓ.K, fun _ => cost_map _ cost_sets, Law.calls_map.2 (Law.calls_mono count_sets (mul_one _).le), .inr ⟨rfl, h.2⟩,
          leaves_map _ fun _ => ⟨by simp [bound', add_mul], rfl, id⟩⟩
      · exact ⟨0, fun _ => trivial, trivial, .inl rfl, rfl, rfl, id⟩
    · exact ⟨0, fun _ => trivial, trivial, .inl rfl, rfl, rfl, id⟩
variable {W mark} {φ : Figures} {dither least : ℝ}
theorem world_stage (H : φ.HoldsOpen ℓ dither least mark) (new weak : Bool) (B : Caller ℓ) :
    (world (W.qS * ℓ.K) (φ.e * φ.cell) new (begin W φ) (code W mark) (close weak)).chance B =
      (stage ℓ W mark φ (if new then .fresh else .exact) true weak).chance B := by
  refine world_eq (fun s T => { s with set := merge blank T }) (fun s => s.bound.length * ℓ.K) (fun s => ¬ s.lost → φ.Good s.k.A)
    (fun G => ?_) (fun y hy => ?_) (fun x s J => ?_) (fun G x s c T J hc hT => ?_) (fun G a s c T => ?_) B
  · rw [begin, PMF.map_comp, fixed_bind, Anew.fixed_sample, show decide ((if new then Stage.fresh else .exact) ≠ .early) = true by
      cases new <;> rfl]
    refine congrArg _ (funext fun k => congrArg PMF.pure (Prod.ext rfl ?_))
    dsimp only [comp]; congr 1; funext y; simp [merge]
  · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    intro h; by_contra g; exact h (by simp [g])
  · obtain ⟨n, -, a, -, b⟩ := code_counts W mark x s
    refine ⟨n, a, bind_pure (code W mark x s) ▸ leaves_bind (f := pure) b fun y u => ?_⟩
    exact ⟨u.1.ge, fun h => u.2.1 ▸ J fun l => h (u.2.2 l)⟩
  · obtain ⟨k, asked, key, rows, lost, bound, set⟩ := s
    cases x with
    | f y => simp only [answer, code, fixed_map, fixed_read, run_map, run_rd, PMF.pure_map]
    | tries => exact Eq.trans (by rfl) (run_done _ _ _)
    | deal rest => simp only [answer, code, Hop.via_pure, run_pure, PMF.pure_map]; split_ifs <;> rfl
    | load j e => simp only [answer, code, Hop.via_pure, run_pure, PMF.pure_map]; split_ifs <;> rfl
    | sign n =>
      simp only [answer, code, Hop.via_pure, run_pure, PMF.pure_map]
      cases bound[n]? with
      | none => rfl
      | some b => dsimp only; split_ifs <;> rfl
    | bind r mu pick off =>
      simp only [answer, code]
      rcases key with _ | t
      · exact Eq.trans (by rfl) (run_done _ _ _)
      rcases rows[r]? with _ | ⟨j, e⟩
      · exact Eq.trans (by rfl) (run_done _ _ _)
      dsimp only
      by_cases h : ¬ lost ∧ bound.length < W.qS
      swap
      · rw [if_neg h, if_neg h]; exact Eq.trans (by rfl) (run_done _ _ _)
      have fit (m : Fin ℓ.K) : Fits (φ.e * φ.cell) (sideLaw (ℓ.place j)) (spots k mu off m) fun _ => True :=
        fits H.common k.A mu (off m) (w := fun z : Side => image k.A z.1) (fun x => by
          have := (H.common.flat k.A (J h.1) _ ⟨j, rfl⟩ 1 le_rfl 0 x).1
          rwa [← sideLaw_fst, PMF.map_comp] at this) _
      have room : c + ℓ.K ≤ W.qS * ℓ.K := by
        have := Nat.mul_le_mul_right ℓ.K (Nat.succ_le_of_lt h.2); rw [Nat.succ_mul] at this; dsimp only at hc; omega
      rw [if_pos h, if_pos h, run_map, fixed_map, PMF.map_comp]
      cases new
      · obtain rfl := hT rfl
        rw [sets_old fit room, PMF.map_comp]
        simp only [draws, Bool.false_eq_true, if_false, reduceCtorEq, fixed_bind, Anew.fixed_sample, or_self]
        rw [PMF.map_bind]
        refine congrArg _ (funext fun x => ?_)
        rw [fixed_each G (v := fun m i => G (spots k mu off m (x m) i)) fun m => fixed_each G fun i => rfl, PMF.pure_bind]
        rw [fixed_pure, PMF.pure_map]
        simp only [comp, bound', Option.getD_some, Anew.look, Option.getD_none, spots]
      · rw [sets_new fit room]
        simp only [draws, if_true, reduceCtorEq, if_false, fixed_bind, Anew.fixed_sample, true_or, PMF.map_bind]
        refine congrArg _ (funext fun x => ?_)
        rw [PMF.map_comp]
        refine congrArg _ (funext fun o => (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext rfl ?_)))
        dsimp only [comp, bound']; congr 1
        exact (merge_blank_puts _ (fun _ _ => length_points ..) _).symm
  · unfold close; dsimp only; cases s.key with
    | none => exact Eq.trans (by rfl) (run_done _ _ _)
    | some t => simp only [Option.elim, fixed_map, run_map, PMF.map_comp]; rw [run_pointOf (S := Side) _ _ _ _ _ c, PMF.map_comp]; rfl
theorem freshens (T : Tools) : Freshens := fun ℓ W φ _ _ mark B weak H v bounds => by
  have pos : 0 ≤ φ.e * φ.cell := mul_nonneg (zero_le_one.trans H.common.e.1) H.common.signs.2.2.1
  have := near (W.qS * ℓ.K) _ false (begin W φ) (code W mark) (close weak) T Tries.Call.isOra
    (fun s => (W.qS * ℓ.K - s.bound.length * ℓ.K) * 8 + 8) (8 * (W.qS * ℓ.K) + 8) pos ?_ (fun y _ => by omega) ?_ ?_ B v bounds
  · rwa [world_stage H, world_stage H] at this
  · intro x s h; cases x <;> first | exact ora_rd .. | cases h
  · intro x s h
    obtain ⟨n, a, -, b, c⟩ := code_counts W mark x s
    have room : n ≤ W.qS * ℓ.K - s.bound.length * ℓ.K := by
      rcases b with rfl | ⟨rfl, b⟩; · exact Nat.zero_le _
      have := Nat.mul_le_mul_right ℓ.K (Nat.succ_le_of_lt b); rw [Nat.succ_mul] at this; omega
    refine ⟨_, a h, by omega, bind_pure (code W mark x s) ▸ leaves_bind (f := pure) c fun y u => ?_⟩
    show _ ≤ _; rw [u.1]; omega
  · intro a s; unfold close; cases s.key with
    | none => trivial
    | some t => exact cost_map _ (cost_mono (cost_pointOf ..) (by omega))
end Rime.Core.Single
