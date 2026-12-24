import AllLive.Proof.Box.FreshWorld
/-! # The steps of the two worlds, at fixed answers -/
noncomputable section
namespace AllLive.Proof.Fresh
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (B Cells)
open Rime.Core.Anew (Ask sets rd blank merge Fits run world isSet)
variable {r : Row} (C : Finset r.Party) (qs : ℕ)

theorem take_at (g : Table) (o : Out) : g (B.take 48 o) = g fun i => o (i.castLE (by decide)) := by
  congr 1; funext i; simp only [B.take, B.slice, zero_add]; rw [dif_pos (by have := i.2; omega)]; rfl
theorem base_some_take (g : Table) (o : Out) : base (some g) (take 48 o) = pure (g fun i => o (i.castLE (by decide))) := by
  rw [base_eq, Rime.Core.base_take, take_at g o]
theorem challenges_some (g : Table) (o : Fin 8 → Out) :
    Inner.challenges (base (some g)) o = pure fun j => g.at (o j) := by
  simp only [Inner.challenges, base_some_take, Table.at]; exact Rime.Core.each_pure (fun j => sampleInBall _)
theorem base_points (g : Option Table) (mu : Dig) (X : Cells) (j : Fin 8) : base g (Inner.points mu X j) = call (Inner.points mu X j) := by
  rw [base_eq, Rime.Core.base_long _ (by rw [points_eq, Rime.Core.length_points]; decide)]
theorem fixed_free {Z α : Type} {V : Z → Type} {p : Prog Z V α} (h : Law.Calls (fun _ => true) p 0) (g g' : (z : Z) → V z) :
    fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact bind_congr_support q fun b hb => ih b (h b hb)
  | ask x k ih => exact absurd h.1 (by simp)

variable {m : ℕ} {ε : ℝ} {new : Bool} (G : Bytes → Out)
theorem run_host (x : Inner.Call r) (s : Wst r) (t) : run m ε G new (host C qs x s) t =
    (run m ε G new (code C qs s.1 x s.2) t).map fun y => ((y.1.1, s.1, y.1.2), y.2) := Rime.Core.Anew.run_map ..
theorem step_f (y : Bytes) (s : Wst r) (c : ℕ) (T : Inner.Cover) :
    fixed G (Held.answer C qs new (.f y) (proj s T)) = (run m ε G new (host C qs (.f y) s) (c, T)).map fun r => (r.1.1, proj r.1.2 r.2.2) := by
  rw [run_host]
  simp only [Held.answer, code, proj, Rime.Core.Anew.run_map, Rime.Core.Anew.run_rd, PMF.pure_map, look_eq, fixed_map,
    Rime.Core.Anew.fixed_read]

/-- The steps other than `f` and `bind` make no call, and touch neither the table nor the written points. -/
def Other : Inner.Call r → Prop | .f _ | .bind .. => False | _ => True
theorem answer_other {x : Inner.Call r} (hx : Other x) (b : Bool) (st : St r) (g' : Option Table) (U : Inner.Cover) :
    Held.answer C qs b x { st with g := g', set := U } =
      (fun y => (y.1, { y.2 with g := g', set := U })) <$> Held.answer C qs false x st ∧
    Law.Calls (fun _ => true) (Held.answer C qs false x st) 0 := by
  rcases x with y | mu | ⟨m, i, off⟩ | ⟨m, i, streams⟩ | ⟨m, i, want⟩
  · exact hx.elim
  · exact ⟨rfl, trivial⟩
  · exact hx.elim
  · simp only [Held.answer]
    rcases st.contents[m]? with _ | c
    · exact ⟨rfl, trivial⟩
    · dsimp only
      rcases c.y i with _ | y <;> rcases c.flags i with _ | f
      · exact ⟨rfl, trivial⟩
      · exact ⟨rfl, trivial⟩
      · refine ⟨?_, fun _ _ => trivial⟩
        simp only [map_bind, map_pure]; rfl
      · exact ⟨rfl, trivial⟩
  · simp only [Held.answer]
    rcases st.contents[m]? with _ | c
    · exact ⟨rfl, trivial⟩
    · dsimp only; split_ifs <;> exact ⟨rfl, trivial⟩
theorem step_other {x : Inner.Call r} (hx : Other x) (s : Wst r) (c : ℕ) (T : Inner.Cover) :
    fixed G (Held.answer C qs new x (proj s T)) = (run m ε G new (host C qs x s) (c, T)).map fun r => (r.1.1, proj r.1.2 r.2.2) := by
  obtain ⟨e, free⟩ := answer_other C qs hx new s.2 (some s.1) (merge blank T)
  have code_eq : code C qs s.1 x s.2 = (Held.answer C qs false x s.2).via fun y => call (Ask.ask y) := by
    rcases x with _ | _ | _ | _ | _ <;> first | exact hx.elim | rfl
  rw [run_host, code_eq, Rime.Core.Anew.run_via (v := fun y => Rime.Core.Anew.look G T y) G new
    (fun y => Rime.Core.Anew.run_ask ..), proj, e, fixed_map, fixed_free free G, PMF.map_comp, PMF.map_comp]
  rfl
end AllLive.Proof.Fresh
