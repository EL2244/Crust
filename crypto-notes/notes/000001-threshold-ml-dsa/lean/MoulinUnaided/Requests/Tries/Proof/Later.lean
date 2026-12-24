import MoulinUnaided.Requests.Tries.Proof.Party
import MoulinUnaided.Requests.Statement
/-! # The channels read under the keys of named sessions -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol')
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)
open Suite Finset
open Active.Keyed (Fine any members)
variable {β : Type} {N : Set (ℕ × Task)} {i n : ℕ} {E : Engine.Setup} {T : Tools E} {C : Finset ℕ} (Has : ℕ → T.suite.Handle → Prop)
def readOk (i : ℕ) : T.suite.Prim → Prop
  | .stream j x => T.suite.handle i j x = T.suite.handle x.2.1 x.2.2.1 x ∧ (j ∉ C → Has i (T.suite.handle i j x))
  | _ => True
def Mine (N : Set (ℕ × Task)) (i : ℕ) (l : T.suite.Local) : Prop := ∀ a, l.own a ≠ none → At' N a ∧ i ∈ a.2
def placed (N : Set (ℕ × Task)) : Act rounds' rounds'.V F → Prop | .send a _ | .commit a _ | .passes a => At' N a | _ => True
variable {Has} (H : ∀ x ∈ N, ∀ i ∈ members x.2, ∀ j ∈ members x.2, i ∉ C → j ∉ C → i ≠ j → Has i (x, min i j, max i j)) (hi : i ∉ C)
include H hi
section
variable {a : rounds'.At} (h : At' N a) (ia : i ∈ members (key a.1).2) {past : T.suite.Hist}
include h ia
theorem reads_list {S : Finset ℕ} (sub : S ⊆ members (key a.1).2) {f : ℕ → T.suite.Stream → β} {l : ℕ → Label _ _ _} {u v : ℕ → ℕ}
    (e : ∀ j, min (u j) (v j) = min i j ∧ max (u j) (v j) = max i j) : Fine (readOk (C := C) Has i) any (fun _ => True)
      (((S.erase i).sort (· ≤ ·)).mapM fun j => f j <$> stream j (l j, u j, v j, a, past)) :=
  Fine.mapM fun j m => Fine.map ⟨⟨by simp only [Suite.handle, e], fun c => let m := mem_erase.1 ((mem_sort _).1 m)
    H _ h.1 i ia j (sub m.2) hi c m.1.symm⟩, fun _ _ => trivial⟩
omit H hi ia in
theorem At'.sub : a.2 ⊆ members (key a.1).2 := by rw [h.2]; exact subset_union_left
theorem reads_to {S} (sub : S ⊆ members (key a.1).2) (l) : Fine (readOk (C := C) Has i) any (fun _ => True) (tagsTo (Γ := T.suite) i l (a, past) S) :=
  reads_list H hi h ia sub (f := fun _ => (·.2.2)) (l := fun _ => l) (u := fun _ => i) (v := id) fun _ => ⟨rfl, rfl⟩
theorem reads_from (l t) : Fine (readOk (C := C) Has i) any (fun _ => True) (tagged (Γ := T.suite) i l (a, past) t) :=
  Fine.map (reads_list H hi h ia h.sub (f := fun _ => (·.2.2)) (l := l) (u := id) (v := fun _ => i) fun _ => ⟨min_comm .., max_comm ..⟩)
theorem reads_zero {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (l) :
    Fine (readOk (C := C) Has i) any (fun _ => True) (zeroShare (Γ := T.suite) i read l (a, past) a.2) :=
  Fine.map (reads_list H hi h ia h.sub (f := fun j y => if i < j then read y else -read y) (l := fun _ => l) (u := (min i ·)) (v := (max i ·))
    fun _ => ⟨min_eq_left min_le_max, max_eq_right min_le_max⟩)
end
omit H hi in
theorem watchers_sub (a : rounds'.At) : rounds'.watchers a.1 ⊆ members (key a.1).2 := by rcases a with ⟨_ | _, _⟩ <;> exact subset_union_right
theorem hear_fine {l : T.suite.Local} (M : Mine N i l) {e} (he : ∀ a t p, e = .passed a t p → At' N a) :
    Fine (readOk (C := C) Has i) any (fun r => r.2.own = l.own ∧ (r.1 → ∀ a ∈ e.passes, At' N a)) (hear i l e) := by
  rcases e with _ | ⟨a, L, t⟩ | ⟨a, r, t⟩ | ⟨a, t, p⟩ <;> simp only [hear]
  · exact ⟨rfl, nofun⟩
  · split
    · rename_i o
      have := M a (by rw [o]; nofun)
      exact .ite (fun _ => ⟨rfl, nofun⟩) fun _ => (reads_from H hi this.1 (this.1.sub this.2) ..).bind fun _ _ => ⟨rfl, fun _ => nofun⟩
    · exact ⟨rfl, nofun⟩
  · split
    · rename_i o
      have := M a fun q => by simp [Local.basis, q] at o
      refine .ite (fun _ => ⟨rfl, nofun⟩) fun _ => (reads_from H hi this.1 (this.1.sub this.2) ..).bind fun _ _ =>
        Fine.bind (P := fun _ => True) (Fine.mapM fun _ _ => by exact ⟨trivial, fun _ _ => trivial⟩) fun _ _ => ⟨rfl, fun _ b q => ?_⟩
      cases q; exact this.1
    · exact ⟨rfl, nofun⟩
  · refine .ite (fun _ => ⟨rfl, nofun⟩) fun o => Fine.map ((reads_from H hi (he _ _ _ rfl) (watchers_sub _ ?_) ..).mono fun _ _ => ⟨rfl, fun _ b q => ?_⟩)
    · exact not_not.1 fun q => o (.inr (.inl q))
    · cases q; exact he _ _ _ rfl
omit H hi in
theorem after_own {V D : Type} (l : T.suite.Local) (e) (x : Act rounds' V D) : (l.after i n e x).own = l.own := by
  cases x <;> simp only [Local.after]
  · split <;> rfl
  · split <;> first | rfl | (split <;> rfl)
theorem emit_fine {l : T.suite.Local} (M : Mine N i l) (e) {x} (h : placed N x) :
    Fine (readOk (C := C) Has i) any (fun r => Mine N i r.2) (emit i n e l x) := by
  have af {V D : Type} (x : Act rounds' V D) : Mine N i (l.after i n e x) := fun a o => M a (after_own l e x ▸ o)
  rcases x with ⟨a, x⟩ | ⟨a, x⟩ | a | a | k <;> simp only [emit]
  · exact .ite (fun o => Fine.map ((reads_zero H hi h (At'.sub h o.1.1) ..).mono fun _ _ => af (V := rounds'.V) (D := F) (.send a x))) fun _ => M
  · refine .ite (fun o => (reads_zero H hi h (At'.sub h o.1.1) ..).bind fun _ _ _ => ⟨trivial, fun _ _ =>
      (reads_to H hi h (At'.sub h o.1.1) (At'.sub h) _).bind fun _ _ b q => ?_⟩) fun _ => M
    by_cases c : b = a
    exacts [c ▸ ⟨h, o.1.1⟩, M b fun z => q ((@update_of_ne _ _ (_) _ _ c _ _).trans z)]
  · split
    · rename_i o
      have := M a (by rw [o]; nofun)
      exact Fine.map ((reads_to H hi this.1 (this.1.sub this.2) this.1.sub _).mono fun _ _ => af _)
    · exact M
  · exact .ite (fun o => Fine.map ((reads_to H hi h (At'.sub h o) (watchers_sub _) _).mono fun _ _ => af _)) fun _ => af _
  · exact af (V := rounds'.V) (D := F) (.follow k)
theorem emitAll_fine (e) : ∀ (t : List (Act rounds' rounds'.V F)) (l : T.suite.Local), (∀ x ∈ t, placed N x) → Mine N i l →
    Fine (readOk (C := C) Has i) any (fun r => Mine N i r.2) (emitAll (emit i n e) t l)
  | [], _, _, M => M
  | _ :: t, _, h, M => (emit_fine H hi M e (h _ (.head _))).bind fun _ M => (emitAll_fine e t _ (fun x m => h x (.tail _ m)) M).bind fun _ => id
omit H hi in
theorem answer_placed {ok : Prop} {e : T.suite.Proof} (he : ok → ∀ a ∈ e.passes, At' N a) {x : Act rounds' rounds'.V F} (h : actOk' N (.inr x))
    {t} (ht : ∀ y ∈ t, placed N y) : ∀ y ∈ (Suite.answer ok e x t).2, placed N y := by
  have add {x} (h : placed N x) : ∀ y ∈ t ++ [x], placed N y := fun y m => (List.mem_append.1 m).elim (ht y) fun m => List.mem_singleton.1 m ▸ h
  rcases x with ⟨a, x⟩ | ⟨a, x⟩ | a | a | k <;> simp only [Suite.answer]
  · exact add h
  · exact add h
  · split_ifs; exacts [add trivial, ht]
  · split_ifs with c; exacts [add (he c.1 a c.2), ht]
  · exact add trivial
end MoulinUnaided.Requests.Tries
