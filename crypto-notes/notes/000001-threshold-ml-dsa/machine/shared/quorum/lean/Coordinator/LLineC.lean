import Coordinator.LLedger
/-! The walk of the replay. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog Orc E2E.RO Fields Spec Lang Classical
variable {J : BatchCoord} {RepB : Ops → Option (Lot × Ledger) → Bytes → Prop} {Run : Ops → Option (Lot × Ledger × Rerun) → Store → Prop} {O : Oracle} {o : Ops}
  {W : Num → Com} {l : Line}
abbrev Walk := (Bytes × Stage Unit) × Stage Unit
noncomputable def turn (J : BatchCoord) (W : Num → Com) (l : Line) (as : List Bytes) (x : Walk) (u : Nat) : Orc Walk := do
  let z ← if u = 0 then pure x.1 else x.1.2.run J.step (l.zs.getD u []).nat []
  let y ← l.same J W z.2 (u + 2) (as.getD (u + 1) [])
  return ((x.1.1 ++ y.1, y.2), z.2)
/-- The replay x names message n. -/
def Differs (O : Oracle) (o : Ops) (W : Num → Com) (l : Line) (x : Option (Lot × Ledger × Rerun)) (n : Nat) (a : Bytes) : Prop := ∃ y t, x = some y ∧
  y.2.2.sealedBy o y.1 y.2.1 (l.sums.getD n []).nat ((l.core W n a).take 64) = some t ∧ ¬ Gives O (hash .shake256 t 64) (stream O .shake256 (l.core W n a) 64)
theorem core_bytes {a : Bytes} (h : IsBytes a) (n : Nat) : IsBytes (l.core W n a) := fun x m => by
  unfold Line.core at m; split at m
  · exact h x (List.mem_of_mem_take m)
  · exact h x (List.mem_of_mem_take (List.mem_of_mem_drop m))
theorem same_gives (hC : BatchCoords J RepB Run) (T : Tied O o) {x} {s : Stage Unit} (r : Run o x s.phaseCoord) (n : Nat) {a : Bytes} (h : IsBytes a) :
    ∃ z, Run o x z ∧ Gives O (l.same J W s n a) ([bit (Differs O o W l x n a)], { s with phaseCoord := z }) :=
  let ⟨z, q, g⟩ := run_gives (hC.same O o T x s.phaseCoord _ _ _ r (bytes_nat _) (fun v m => core_bytes h n v (List.mem_of_mem_take m))
    ⟨length_stream .., stream_lt _ _ _ _⟩)
  ⟨z, q, (hash_gives ..).bind g⟩
theorem walk_gives (hC : BatchCoords J RepB Run) (T : Tied O o) {as : List Bytes} (b : ∀ u, IsBytes (as.getD u [])) {v : Bytes × Stage Unit} {x₀}
    (r : Run o x₀ v.2.phaseCoord) (fl : v.2.flag = false) {Tw : Nat → Option (Lot × Ledger × Rerun) → Prop} (h0 : Tw 0 x₀) {Q : Prop} : ∀ m,
    (∀ u x, u + 1 < m → Tw u x → ∃ aux ok, Tw (u + 1) (x.bind fun x => (x.2.2.step o x.1 x.2.1 (l.zs.getD (u + 1) []).nat aux ok).map (x.1, x.2.1, ·))) →
    (∀ u x, u < m → Tw u x → Q → ¬ Differs O o W l x (u + 2) (as.getD (u + 1) [])) →
    ∃ a x, Gives O ((List.range m).foldlM (turn J W l as) (v, v.2)) a ∧ a.1.2.flag = false ∧ a.2.flag = false ∧ Run o x a.1.2.phaseCoord ∧ Run o x a.2.phaseCoord ∧
      Tw (m - 1) x ∧ (Q → ∀ y ∈ a.1.1, y ∈ v.1 ∨ y = 0)
  | 0, _, _ => ⟨_, x₀, rfl, fl, fl, r, r, h0, fun _ _ => .inl⟩
  | m + 1, h1, h2 => by
    obtain ⟨a, x, g, f1, -, r1, -, t, q⟩ := walk_gives hC T b r fl h0 m (fun u x k => h1 u x (by omega)) fun u x k => h2 u x (by omega)
    have fin : ∀ x' (z : Bytes × Stage Unit), Tw m x' → Run o x' z.2.phaseCoord → z.2.flag = false → ∃ a', Gives O ((l.same J W z.2 (m + 2) (as.getD (m + 1) [])).bind
        fun y => .ret ((a.1.1 ++ y.1, y.2), z.2)) a' ∧ a'.1.2.flag = false ∧ a'.2.flag = false ∧ Run o x' a'.1.2.phaseCoord ∧ Run o x' a'.2.phaseCoord ∧
          Tw m x' ∧ (Q → ∀ y ∈ a'.1.1, y ∈ v.1 ∨ y = 0) := fun x' z t' r' f' =>
      let ⟨_, s1, s2⟩ := same_gives (W := W) (l := l) hC T r' (m + 2) (b (m + 1))
      ⟨_, s2.bind rfl, f', f', s1, r', t', fun k y e => (List.mem_append.1 e).elim (q k y) fun e => .inr
        ((List.mem_singleton.1 e).trans (bit_neg (h2 m x' (Nat.lt_succ_self _) t' k)))⟩
    rw [List.range_succ, List.foldlM_append]
    cases m with
    | zero =>
      obtain ⟨a', g', k⟩ := fin x a.1 t r1 f1
      exact ⟨a', x, g.bind (Gives.bind g' rfl), k⟩
    | succ m =>
      obtain ⟨aux, ok, t'⟩ := h1 m x (Nat.lt_succ_self _) t
      obtain ⟨z, s1, s2⟩ := run_gives (hC.step O o T x a.1.2.phaseCoord _ aux ok r1 (bytes_nat (l.zs.getD (m + 1) [])))
      obtain ⟨a', g', k⟩ := fin _ ([], { a.1.2 with phaseCoord := z }) t' s1 f1
      exact ⟨a', _, g.bind (Gives.bind (s2.bind g') rfl), k⟩
theorem same_budget (hC : BatchCoords J RepB Run) (s n a) : (l.same J W s n a).Budget (fun _ => 1) (1 + 2 ^ 31) :=
  (budget_hash ..).bind fun _ => run_budget (hC.cost _ (by simp)) ..
theorem turn_budget (hC : BatchCoords J RepB Run) (as x u) : (turn J W l as x u).Budget (fun _ => 1) (2 ^ 31 + (1 + 2 ^ 31)) := by
  unfold turn
  split
  · exact (budget_map (same_budget hC ..) _).mono (Nat.le_add_left ..)
  · exact (run_budget (hC.cost _ (by simp)) ..).bind fun _ => budget_map (same_budget hC ..) _
end Threshold.Moulin.Out.L
