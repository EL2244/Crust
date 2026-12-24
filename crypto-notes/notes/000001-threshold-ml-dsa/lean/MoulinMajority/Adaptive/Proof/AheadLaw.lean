import MoulinMajority.Adaptive.Proof.Plan
import MoulinMajority.Adaptive.Static.Proof.EarlyDith
/-! # Parts of the draws of a session that nobody has read may be drawn again -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open scoped ENNReal
variable {G : Setup} {ν : PMF (List (Coins G))} {k k' n : ℕ}

/-- The parts of the draws of one session. -/
inductive DrawPart (G : Setup) | table | dith (j : Party G) | wide (j : Party G) | late
/-- The draws ω with the part p taken from u. -/
def DrawPart.take : DrawPart G → Coins G → Coins G → Coins G
  | .table, u, ω => { ω with T := u.T }
  | .dith j, u, ω => { ω with dith := update ω.dith j (u.dith j) }
  | .wide j, u, ω => { ω with wide := update ω.wide j (u.wide j) }
  | .late, u, ω => { ω with π := u.π, u := u.u, R := u.R }
/-- The same in session number k. -/
def DrawPart.put (p : DrawPart G) (k : ℕ) (u : Coins G) (c : List (Coins G)) : List (Coins G) := c.modify k (p.take u)
/-- A new draw of part p of session k leaves ν as it is. -/
def PartRedrawn (ν : PMF (List (Coins G))) (k : ℕ) (p : DrawPart G) : Prop :=
  ∀ F : List (Coins G) → ℝ≥0∞, avg ν F = avg (coinLaw G) fun u => avg (ν.map (p.put k u)) F
/-- A new session whose streams are those of u. -/
def drawsGrown (ν : PMF (List (Coins G))) (u : Coins G) : PMF (List (Coins G)) :=
  ν.bind fun c => (coinLaw G).map fun ω => c ++ [DrawPart.table.take u ω]
variable {p p' : DrawPart G} {u : Coins G}

section
variable {α β : Type}
theorem ahead_bind (q : PMF α) (f : α → PMF β) (φ : β → ℝ≥0∞) : avg (q.bind f) φ = avg q fun a => avg (f a) φ := avg_bind q f φ
theorem ahead_map (q : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (q.map f) φ = avg q fun a => φ (f a) := avg_map q f φ
theorem ahead_swap (q : PMF α) (q' : PMF β) (F : α → β → ℝ≥0∞) :
    avg q (fun a => avg q' fun b => F a b) = avg q' fun b => avg q fun a => F a b := MoulinMajority.Check.avg_swap q q' F
theorem ahead_congr {q : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a, F a = F' a) : avg q F = avg q F' := congrArg _ (funext h)
theorem ahead_each {m : ℕ} (P : Fin m → PMF α) (j : Fin m) (F : (Fin m → α) → ℝ≥0∞) :
    avg (each m P) (fun v => avg (P j) fun x => F (update v j x)) = avg (each m P) F := @each_redraw ⟨fun _ => False⟩ α m P j F
theorem ahead_part {m : ℕ} (P : Fin m → PMF α) (j : Fin m) (H : α → ℝ≥0∞) : avg (each m P) (fun v => H (v j)) = avg (P j) H := by
  rw [← ahead_each P j fun v => H (v j)]
  simp only [update_self]
  exact avg_const _ _
theorem ahead_modify_left (f : α → α) (x : α) : ∀ (c : List α) (k : ℕ), k < c.length → (c ++ [x]).modify k f = c.modify k f ++ [x]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | y :: c, k + 1, h => by
    simp only [List.cons_append, List.modify_succ_cons]
    rw [ahead_modify_left f x c k (Nat.lt_of_succ_lt_succ h)]
theorem ahead_modify_last (f : α → α) (x : α) : ∀ c : List α, (c ++ [x]).modify c.length f = c ++ [f x]
  | [] => rfl
  | y :: c => by
    simp only [List.cons_append, List.length_cons, List.modify_succ_cons]
    rw [ahead_modify_last f x c]
end

/-- The draws as six means. -/
theorem ahead_coin (F : Coins G → ℝ≥0∞) : avg (coinLaw G) F = avg (unif (Table G)) fun T =>
    avg (each G.n fun j => each 64 fun _ => dither (G.roundingRow (G.committee j))) fun d =>
    avg (each G.n fun _ => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) fun w => avg (unif (Table G)) fun π =>
    avg (unif (Fin 2960 → Twin)) fun v => avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R =>
      F ⟨T, d, w, π, v, R⟩ := by
  unfold coinLaw
  refine (ahead_bind _ _ _).trans (ahead_congr fun T => (ahead_bind _ _ _).trans (ahead_congr fun d => (ahead_bind _ _ _).trans
    (ahead_congr fun w => (ahead_bind _ _ _).trans (ahead_congr fun π => (ahead_bind _ _ _).trans (ahead_congr fun v =>
      (ahead_bind _ _ _).trans (ahead_congr fun R => avg_pure _ _))))))

theorem ahead_table (H : Table G → ℝ≥0∞) : avg (unif (Table G)) H = avg (coinLaw G) fun u => H u.T := by
  rw [ahead_coin]; simp only [avg_const]
theorem ahead_dith (j : Party G) (H : (Fin 64 → Pair) → ℝ≥0∞) :
    avg (each 64 fun _ => dither (G.roundingRow (G.committee j))) H = avg (coinLaw G) fun u => H (u.dith j) := by
  rw [ahead_coin]; simp only [avg_const]
  exact (ahead_part (fun j => each 64 fun _ => dither (G.roundingRow (G.committee j))) j H).symm
theorem ahead_wide (j : Party G) (H : (Fin 1301 → ℤ) → ℝ≥0∞) :
    avg (each 1301 fun _ => Moulin.Sampler.wide (13, 0)) H = avg (coinLaw G) fun u => H (u.wide j) := by
  rw [ahead_coin]; simp only [avg_const]
  exact (ahead_part (fun _ : Party G => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) j H).symm
/-- Each part of the draws may be drawn again. -/
theorem DrawPart.redraw (p : DrawPart G) (F : Coins G → ℝ≥0∞) :
    avg (coinLaw G) F = avg (coinLaw G) fun u => avg (coinLaw G) fun ω => F (p.take u ω) := by
  cases p with
  | table =>
    refine Eq.trans ?_ (ahead_table fun T => avg (coinLaw G) fun ω => F { ω with T := T })
    simp only [ahead_coin, avg_const]
  | dith j =>
    refine Eq.trans ?_ (ahead_dith j fun x => avg (coinLaw G) fun ω => F { ω with dith := update ω.dith j x })
    simp only [ahead_coin]
    refine Eq.symm ((ahead_swap _ _ _).trans (ahead_congr fun T => (ahead_swap _ _ _).trans ?_))
    exact ahead_each (fun j => each 64 fun _ => dither (G.roundingRow (G.committee j))) j fun d =>
      avg (each G.n fun _ => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) fun w => avg (unif (Table G)) fun π =>
        avg (unif (Fin 2960 → Twin)) fun v => avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R =>
          F ⟨T, d, w, π, v, R⟩
  | wide j =>
    refine Eq.trans ?_ (ahead_wide j fun x => avg (coinLaw G) fun ω => F { ω with wide := update ω.wide j x })
    simp only [ahead_coin]
    refine Eq.symm ((ahead_swap _ _ _).trans (ahead_congr fun T => (ahead_swap _ _ _).trans (ahead_congr fun d => (ahead_swap _ _ _).trans ?_)))
    exact ahead_each (fun _ : Party G => each 1301 fun _ => Moulin.Sampler.wide (13, 0)) j fun w => avg (unif (Table G)) fun π =>
      avg (unif (Fin 2960 → Twin)) fun v => avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R =>
        F ⟨T, d, w, π, v, R⟩
  | late =>
    rw [ahead_swap]
    simp only [ahead_coin, DrawPart.take, avg_const]
/-- Different parts commute. -/
theorem DrawPart.take_comm (ne : p' ≠ p) (u u' ω : Coins G) : p.take u (p'.take u' ω) = p'.take u' (p.take u ω) := by
  cases p <;> cases p' <;> simp only [DrawPart.take] <;> first | rfl | exact absurd rfl ne | skip
  all_goals rw [update_comm fun e => ne (by rw [e])]
theorem DrawPart.put_comm (ne : ¬ (k' = k ∧ p' = p)) (u u' : Coins G) (c : List (Coins G)) :
    p.put k u (p'.put k' u' c) = p'.put k' u' (p.put k u c) := by
  unfold DrawPart.put
  by_cases e : k' = k
  · subst e
    rw [List.modify_modify_eq, List.modify_modify_eq]
    exact congrArg _ (funext fun ω => DrawPart.take_comm (fun x => ne ⟨rfl, x⟩) u u' ω)
  · exact List.modify_modify_ne _ _ _ e
theorem PartRedrawn.put (h : PartRedrawn ν k p) (ne : ¬ (k' = k ∧ p' = p)) (u : Coins G) : PartRedrawn (ν.map (p'.put k' u)) k p := fun F => by
  simp only [ahead_map, DrawPart.put_comm ne]
  have := h fun c => F (p'.put k' u c)
  simpa only [ahead_map] using this
theorem ahead_avg_grown (ν : PMF (List (Coins G))) (F : Table G → List (Coins G) → ℝ≥0∞) :
    avg ν (fun c => avg (coinLaw G) fun ω => F ω.T (c ++ [ω])) = avg (coinLaw G) fun u => avg (drawsGrown ν u) (F u.T) := by
  simp only [drawsGrown, ahead_bind, ahead_map]
  rw [ahead_swap (coinLaw G) ν]
  exact ahead_congr fun c => DrawPart.redraw .table fun ω => F ω.T (c ++ [ω])
theorem PartRedrawn.grown (len : ∀ c ∈ ν.support, c.length = n) (h : PartRedrawn ν k p) (lt : k < n) (u : Coins G) : PartRedrawn (drawsGrown ν u) k p := fun F => by
  simp only [MoulinMajority.Adaptive.drawsGrown, ahead_bind, ahead_map]
  rw [h fun c => avg (coinLaw G) fun ω => F (c ++ [DrawPart.table.take u ω])]
  refine ahead_congr fun v => ?_
  rw [ahead_map]
  refine MoulinMajority.Check.avg_congr_on fun c hc => ahead_congr fun ω => ?_
  rw [DrawPart.put, DrawPart.put, ahead_modify_left _ _ _ _ (by rw [len c hc]; exact lt)]
theorem ahead_redrawn_new (len : ∀ c ∈ ν.support, c.length = n) (hp : p ≠ .table) (u : Coins G) : PartRedrawn (drawsGrown ν u) n p := fun F => by
  simp only [drawsGrown, ahead_bind, ahead_map]
  rw [ahead_swap (coinLaw G) ν]
  refine MoulinMajority.Check.avg_congr_on fun c hc => ?_
  rw [p.redraw fun ω => F (c ++ [DrawPart.table.take u ω])]
  refine ahead_congr fun v => ahead_congr fun ω => ?_
  rw [DrawPart.put, ← len c hc, ahead_modify_last, DrawPart.take_comm hp]
theorem ahead_mem_grown {c : List (Coins G)} (h : c ∈ (drawsGrown ν u).support) : ∃ c₀ ∈ ν.support, ∃ ω, c = c₀ ++ [ω] := by
  obtain ⟨c₀, h₀, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨ω, -, h⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨c₀, h₀, _, h.symm⟩
end MoulinMajority.Adaptive
