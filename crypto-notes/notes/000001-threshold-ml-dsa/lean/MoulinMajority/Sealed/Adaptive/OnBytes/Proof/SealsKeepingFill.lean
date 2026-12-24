import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsHosts
/-! # The points that a first close sets anew: their mass, and the cells that take their values -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (avg_unif_set)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {A B : Type}

theorem listed [Inhabited B] : ∀ {l : List A} {u : List B}, l.Nodup → u.length = l.length → ∃ o : A → B, u = l.map o
  | [], [], _, _ => ⟨default, rfl⟩
  | k :: l, x :: u, nd, e => by
    obtain ⟨o, rfl⟩ := listed (List.nodup_cons.1 nd).2 (Nat.succ.inj e)
    refine ⟨update o k x, ?_⟩
    rw [List.map_cons, update_self]
    exact congrArg _ (List.map_congr_left fun a m => (update_of_ne (fun c : a = k => (List.nodup_cons.1 nd).1 (c ▸ m)) ..).symm)
theorem dueOf_map (all new : List (Party G)) (o a : Party G → Mark) : dueOf all new (all.map o) a = all.map fun j => if j ∈ new then a j else o j := by
  unfold dueOf; induction all with
  | nil => rfl
  | cons j l ih => rw [List.map_cons, List.zipWith_cons_cons, ih]; rfl
theorem map_true (p : PMF A) (g : A → Prop) : (p.map g) True = avg p fun a => indB (decide (g a)) := by
  rw [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases c : g a <;> simp [indB, c]
theorem mass {l : Label} {v : Dig} {i j₀ : Party G} {all new : List (Party G)} (o : Party G → Mark) (nd : all.Nodup) (m : j₀ ∈ new) (m' : j₀ ∈ all) (x : Pt G) :
    (((unif (Party G → Mark)).map fun a => (points l v i all new (all.map o) a, a)).map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 384) := by
  rw [PMF.map_comp, map_true]
  have at' (j : Party G) (y : Mark) (g : (Party G → Mark) → Mark → Mark) (inj : ∀ a, Injective (g a))
      (h : ∀ a u, x ∈ points l v i all new (all.map o) (update a j u) → y = g a u) :
      avg (unif (Party G → Mark)) (fun a => indB (@decide (x ∈ points l v i all new (all.map o) a) (propDecidable _))) ≤ .ofReal (1 / 2 ^ 384) := by
    rw [avg_unif_set (fun a : Party G → Mark => a j) (fun a u => update a j u) (fun _ _ => update_self ..) (fun _ _ => by simp)]
    refine (avg_le_avg fun a _ => le_trans (avg_le_avg fun u _ => ?_) (guess (inj a) y)).trans (avg_const ..).le
    by_cases c : x ∈ points l v i all new (all.map o) (update a j u)
    · simp only [c, h a u c, decide_true, le_refl]
    · simp only [c, decide_false]; exact zero_le
  cases x with
  | cover l' y v' i' =>
    refine at' j₀ y (fun a u => total (all.map (update (fun j => if j ∈ new then a j else o j) j₀ u))) (fun a => total_injective _ nd m') fun a u h => ?_
    rcases List.mem_cons.1 h with h | h
    · rw [(Pt.cover.inj h).2.1, dueOf_map]
      refine congrArg total (List.map_congr_left fun j _ => ?_)
      by_cases c : j = j₀
      · subst c; rw [if_pos m, update_self, update_self]
      · rw [update_of_ne c, update_of_ne c]
    · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
  | hash v' j i' y =>
    refine at' j y (fun _ u => u) (fun _ _ _ e => e) fun a u h => ?_
    rcases List.mem_cons.1 h with h | h
    · cases h
    · obtain ⟨_, -, h⟩ := List.mem_map.1 h
      cases h; exact update_self ..

/-- The private cell that keeps the value of a point, and what it keeps. -/
def cellOf : Pt G → Cell G ⊕ Ora | .cover l _ v i => .inl (.cover l v i) | .hash v j i _ => .inl (.markHash v j i)
def valOf (m : Bytes) : (x : Pt G) → Stream → Below G (cellOf x) | .cover .., P => shifted P m | .hash .., P => head P
theorem valOf_law (m : Bytes) (x : Pt G) : (unif Stream).map (valOf m x) = belowLaw G (cellOf x) := by
  cases x
  exacts [shifted_law m, head_law]
def fills (m : Bytes) (T : Tab (Below G)) : (l : List (Pt G)) → (Fin l.length → Stream) → Tab (Below G)
  | [], _ => T
  | x :: l, y => fills m (put T (cellOf x) (valOf m x (y 0))) l fun i => y i.succ
theorem avg_cons [Fintype A] [Nonempty A] (n : ℕ) (F : A → (Fin n → A) → ℝ≥0∞) :
    avg (unif (Fin (n + 1) → A)) (fun y => F (y 0) fun i => y i.succ) = avg (unif A) fun a => avg (unif (Fin n → A)) (F a) := by
  rw [← unif_map_equiv (Fin.consEquiv fun _ : Fin (n + 1) => A), avg_map]
  simp only [avg, unif, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, Fintype.card_prod, Nat.cast_mul]
  refine tsum_congr fun a => tsum_congr fun b => ?_
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc]; rfl
theorem fills_law (m : Bytes) (u : Low G Bool) : ∀ (l : List (Pt G)) (T : Tab (Below G)), (l.map cellOf).Nodup → (∀ x ∈ l, T (cellOf x) = none) →
    avg (unif (Fin l.length → Stream)) (fun y => lazy (belowLaw G) u (fills m T l y) true) = lazy (belowLaw G) u T true
  | [], T, _, _ => avg_const _ (lazy (belowLaw G) u T true)
  | x :: l, T, nd, h => by
    have nd' := List.nodup_cons.1 nd
    refine (avg_cons l.length fun a y => lazy (belowLaw G) u (fills m (put T (cellOf x) (valOf m x a)) l y) true).trans ?_
    rw [← fill_true u (h x (.head _)), ← valOf_law m x, avg_map]
    refine congrArg _ (funext fun a => fills_law m u l _ nd'.2 fun z mz => ?_)
    rw [put_ne _ _ fun e : cellOf z = cellOf x => nd'.1 (e ▸ List.mem_map_of_mem mz)]; exact h z (.tail _ mz)
theorem fills_spec (m : Bytes) : ∀ (l : List (Pt G)) (y) (W : Pt G → Option Stream) (T : Tab (Below G)), (l.map cellOf).Nodup →
    (∀ z ∉ l.map cellOf, fills m T l y z = T z) ∧ (∀ x ∉ l, Redraw.write W l y x = W x) ∧
      ∀ x ∈ l, ∃ P, Redraw.write W l y x = some P ∧ fills m T l y (cellOf x) = some (valOf m x P)
  | [], _, _, _, _ => ⟨fun _ _ => rfl, fun _ _ => rfl, nofun⟩
  | x :: l, y, W, T, nd => by
    have nd' := List.nodup_cons.1 nd
    obtain ⟨a, b, c⟩ := fills_spec m l (fun i => y i.succ) (update W x (some (y 0))) (put T (cellOf x) (valOf m x (y 0))) nd'.2
    refine ⟨fun z h => ?_, fun z h => ?_, fun z h => ?_⟩
    · exact (a z fun u => h (.tail _ u)).trans (put_ne _ _ fun e => h (e ▸ .head _))
    · exact (b z fun u => h (.tail _ u)).trans (update_of_ne (fun e : z = x => h (e ▸ .head _)) ..)
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨y 0, (b _ fun u => nd'.1 (List.mem_map_of_mem u)).trans (update_self ..), (a _ nd'.1).trans (put_self ..)⟩
      · exact c z h
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal
