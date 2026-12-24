import Ogive.Proof.Plan.ThreeHideInv
import Ogive.Proof.Shared.CallsThree
/-! # The calls of the box that cost, for each call that reads a secret -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Logic
variable {Γ : Setting} {α : Type}

/-- The count on the box, and on code that calls Sec. -/
abbrev onX : Logic (X Γ) := prog isPaid
def onC : Logic (C Γ) where
  t p m P := onX.T (p.via tr) m P
  pure' k := gives (L := onX) k
  bind' k k' := by rw [Common.via_bind]; exact seq k k'
  map' k := by rw [Common.via_map]; exact onMap k
  void' {α x _ _} k := by
    show onX.T (((fun _ => ()) <$> x).via tr) _ _
    rw [Common.via_map]; exact onMap (k.imp fun _ _ => trivial)
  mono' k l e := onX.mono' k l e
theorem pays_put (x : (box Γ).Call) : onX.U (put' x) 1 := of_calls (Prog.Calls.call_one _)
theorem pays_ask (z : Cell Γ) : onX.U (ask z) 1 := pays_put _
theorem pays_fetch (h : Hd Γ) : onX.U (fetch h) 0 := of_calls (Prog.Calls.call_zero (x := Terms.Call.get (𝒯 := box Γ) h) rfl _)
theorem pays_enter (l : List (Hd Γ)) {m : ℕ} (h : l.length ≤ m) : onX.U (enter l) m := by
  refine T.le ?_ h
  clear h
  induction l with
  | nil => exact ret
  | cons x l ih => exact T.le (next (a := 1) (onIte (fun _ => pays_put _) fun _ => pays_put _) fun _ => ih) (by simp [Nat.add_comm])
theorem pays_opens (l : List (Hd Γ)) {m : ℕ} (h : l.length ≤ m) : onX.U (opens l) m :=
  next (b := 0) (pays_enter l h) fun _ => of_calls (Prog.Calls.call_zero (x := Terms.Call.unlock (𝒯 := box Γ) (· ∈ l)) rfl _)
theorem pays_stop : (onX (Γ := Γ)).U stop 0 := void (pays_fetch _)
theorem pays_lookX (z : Ora .three Γ) : onX.U (lookX z) 2 := by
  unfold lookX; split
  · exact onIte (fun _ => (pays_ask _).le (by omega)) fun _ => next (b := 0) (pays_enter _ le_rfl) fun _ => pays_fetch _
  · exact onIte (fun _ => (pays_ask _).le (by omega)) fun _ => ret
  · exact next (b := 0) (pays_enter _ (by simp)) fun _ => pays_fetch _
  · exact (pays_ask _).le (by omega)
theorem length_honest (S : Seats Γ) : (honest S).length ≤ 3 := (List.length_filter_le _ _).trans (by simp)
theorem length_flatMap_le {ι β : Type} {l : List ι} {f : ι → List β} {k : ℕ} (h : ∀ i, (f i).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; have := h x; omega
theorem length_drawnAt (pid : Hash) (S : Seats Γ) (J : ℕ) : (drawnAt pid S J).length ≤ J * 6 := by
  refine (length_flatMap_le (k := 6) fun _ => (length_flatMap_le (k := 2) fun _ => le_rfl).trans ?_).trans (by simp)
  have := List.length_filter_le (fun g => decide (¬ Hidden S g)) (List.finRange 3)
  simp only [List.length_finRange] at this; omega
theorem length_groups (pid : Hash) (S : Seats Γ) (d₁ : Hash) : (groupKeys pid S ++ Hd.halves pid S d₁).length ≤ 9 := by
  have := length_flatMap_le (l := List.finRange 3) (k := 2) (f := fun g => [Hd.half pid S d₁ g g, Hd.half pid S d₁ g (g + 1)]) fun _ => le_rfl
  simp only [List.length_finRange] at this
  simp only [List.length_append, groupKeys, List.length_map, List.length_finRange, Hd.halves]; omega
/-- The weight of a call. -/
def weight : Sec Γ → ℕ
  | .look _ => 2 | .toss _ _ J => 4 + J * 6 | .opening _ _ _ L => 9 + L | .unmask _ _ l => 6 + l.length | .pub _ | .note _ | .cell _ | .write _ => 1 | _ => 10
theorem pays_tr (c : Sec Γ) : onX.U (tr c) (weight c) := by
  cases c with
  | look z => exact pays_lookX z
  | pub z => exact pays_ask _
  | toss pid S J =>
    exact next (pays_enter _ (by simp [groupKeys])) fun _ => next (b := 0) (pays_opens _ (length_drawnAt ..)) fun _ => pays_fetch _
  | cmt pid a K i => exact next (b := 0) (pays_enter _ (by simp)) fun _ => pays_fetch _
  | gated i P pid a K ct =>
    exact next (b := 0) (pays_enter _ (by simp)) fun _ =>
      next (a := 0) (b := 0) (of_calls (Prog.Calls.call_zero (x := Terms.Call.look (𝒯 := box Γ) ⟨i, P.S, P.p, pid, a, K, ct⟩) rfl _)) fun _ =>
      Logic.last (onEach (a := 0) fun _ => onIte (fun _ => ret) fun _ => pays_fetch _) fun _ => trivial
  | reveal pid S a K =>
    have := length_honest S
    exact T.le (next (pays_enter _ (length_flatMap_le (k := 2) fun _ => le_rfl)) fun _ => pays_opens _ (List.length_map _).le) (by show _ ≤ 10; omega)
  | opening pid S d₁ L => exact next (pays_enter _ (length_groups ..)) fun _ => pays_opens _ (by simp)
  | coin pid S p d₁ c => exact next (pays_enter _ (length_groups ..)) fun _ => pays_put _
  | mask pb S p lb => exact next (b := 0) (pays_enter _ (by simp [Hd.keys])) fun _ => pays_fetch _
  | unmask S lb l =>
    exact next (pays_enter _ ((length_flatMap_le (k := 2) fun _ => le_rfl).trans (by simp))) fun _ => next (b := 0) (pays_opens _ (List.length_map _).le) fun _ =>
      onEach (a := 0) fun _ => next (b := 0) (pays_fetch _) fun _ => Logic.last (pays_fetch _) fun _ => trivial
  | blind S pid lb => exact next (b := 0) (pays_enter _ (by simp)) fun _ => pays_fetch _
  | guess S p lb value => exact next (a := 9) (pays_enter _ (by simp [Hd.keys])) fun _ => pays_put _
  | note d => exact pays_put _
  | cell z => exact free pays_stop fun _ _ => pays_ask _
  | write l => exact pays_stop.le (by omega)
theorem pays_sec (c : Sec Γ) {m : ℕ} (h : weight c ≤ m) : onC.U (sec c) m := by
  show onX.T ((call c).via tr) _ _
  rw [Common.via_call]; exact (pays_tr c).le h
/-- The count of all calls of honest code. -/
abbrev allCalls : Logic (Three.Code Γ) := onCode fun _ => true
theorem pays_run {p : Three.Code Γ α} {m : ℕ} (h : allCalls.U p m) : onC.U (run p) (2 * m) := by
  show onX.T ((p.via _).via tr) _ _
  rw [via_via]
  exact of_calls (Prog.Calls.via (k := 2) (fun z => (pays_sec (.look z) le_rfl).1) h.1)
theorem pays_open {p : Three.Code Γ α} {m : ℕ} (h : allCalls.U p m) : onC.U (open' p) m := by
  show onX.T ((p.via _).via tr) _ _
  rw [via_via]
  exact of_calls ((Prog.Calls.via (k := 1) (fun z => (pays_sec (.pub z) le_rfl).1) h.1).mono (by omega))
theorem pays_sample (p : PMF α) : (onC (Γ := Γ)).U (sample p) 0 := onSample (R := Terms.Call.Reply (𝒯 := box Γ)) p
end Ogive.Three.Proof.Hide
