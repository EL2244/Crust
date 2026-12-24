import Ogive.Proof.Shared.CallsLogic
/-! # Counts of calls for the steps of a keeper

A call of the hash of FIPS 204 counts at most 1, and each other call at most v. The case v = 1 serves each marker, and v = 0 counts calls of this hash alone. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop Logic
variable {f : Form} {Γ : Setting} {X Y α : Type}

/-- The marker gives calls of the hash with names and of keyed cells the weight v at most. -/
def Weighs (o : Ora f Γ → Bool) (v : ℕ) : Prop := ∀ z, (o (.inr z)).toNat ≤ v
theorem weighs_one (o : Ora f Γ → Bool) : Weighs o 1 := fun _ => Bool.toNat_le _
theorem weighs_fips : Weighs (f := f) (Γ := Γ) Sum.isLeft 0 := fun _ => le_rfl
/-- The count on code, and on steps that may refuse. -/
abbrev onCode (o : Ora f Γ → Bool) : Logic (Code f Γ) := prog o
abbrev onStep (o : Ora f Γ → Bool) : Logic (Step f Γ) := (onCode o).option
theorem Form.groups_le (f : Form) : f.groups ≤ 3 := by cases f <;> simp [Form.groups]
theorem Form.places_le (f : Form) : f.places ≤ 4 := by cases f <;> simp [Form.places]
theorem Logic.each_le {M : Type → Type 1} [Monad M] {L : Logic M} {n N a : ℕ} {x : Fin n → M α} (l : n ≤ N) (h : ∀ i, L.U (x i) a) :
    L.U (Common.each n x) (N * a) := (onEach h).le (Nat.mul_le_mul_right _ l)
theorem length_mapM {ι : Type} {l : List ι} {x : ι → Option α} {r : List α} (h : l.mapM x = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => cases h; rfl
  | cons i l ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, _, e, rfl⟩ := h
    simp [ih e]

/-! ## Lists have at most 64 places -/
namespace Keeper
def Short (k : Keeper f Γ X Y) : Prop := ∀ d l, k.lists d = some l → l.places.length ≤ 64
variable {k : Keeper f Γ X Y} (h : k.Short)
theorem short_empty : (empty : Keeper f Γ X Y).Short := nofun
include h
theorem Short.of_lists {k' : Keeper f Γ X Y} (e : k'.lists = k.lists) : k'.Short := fun d l c => h d l (e ▸ c)
theorem Short.keep (pid P) : (k.keep pid P).Short := by unfold Keeper.keep; split_ifs <;> exact h
theorem Short.drop (pid) : (k.drop pid).Short := fun d l e => h d l (Option.filter_eq_some_iff.1 e).1
theorem Short.setPool (pid P) : (k.setPool pid P).Short := fun d l e => h d l e
theorem Short.setBlock (x b) : (k.setBlock x b).Short := fun d l e => h d l e
theorem Short.release (l) : (k.release l).Short := fun d l e => h d l e
theorem Short.setList (d) {l : Option (Listed Y)} (hl : ∀ y ∈ l, y.places.length ≤ 64) : (k.setList d l).Short := fun d' y e => by
  by_cases c : d' = d
  · subst c; exact hl y (by simpa only [Keeper.setList, update_self, Option.mem_def] using e)
  · exact h d' y (by simpa only [Keeper.setList, update_of_ne c] using e)
theorem Short.close (d) : (k.setList d none).Short := h.setList d nofun
end Keeper
theorem short_update {ι : Type} [DecidableEq ι] {K : ι → Keeper f Γ X Y} (h : ∀ i, (K i).Short) (i : ι) {k : Keeper f Γ X Y} (hk : k.Short) (j : ι) :
    (update K i k j).Short := by
  by_cases c : j = i
  · subst c; rwa [update_self]
  · rw [update_of_ne c]; exact h j

/-! ## The steps -/
variable {o : Ora f Γ → Bool} {v : ℕ}
theorem uses_fips (y : Bytes) : (onCode o).U (fips y) 1 := of_calls (Prog.Calls.call_one _)
theorem uses_up {p : Code f Γ α} {m : ℕ} {P : α → Prop} (h : (onCode o).T p m P) : (onStep o).T (up p) m P := onLift h
theorem uses_digest (pk msg) : (onCode o).U (digest fips pk msg) 2 := next (uses_fips _) fun _ => last (uses_fips _) fun _ => trivial
theorem uses_steer (A t mu w y) : (onCode o).U (Γ.ρ.steer f fips A t mu w y) 16 :=
  next (onEach fun _ => uses_fips _) fun _ => last (onEach fun _ => umap (uses_fips _)) fun _ => trivial
theorem uses_wins (new : Goal f Γ) (pk log x) : (onCode o).U (wins new pk log x) 4 :=
  umap (of_calls (Prog.Calls.accepts (k := 1) (fun y => (uses_fips y).1) _ _ _ _))
variable (hv : Weighs o v) (A : Mat) (i : Γ.Party) {k : Keeper f Γ X Y} (pid : Hash) (S : Seats f Γ)
include hv
theorem uses_H (x : Point f Γ) : (onCode o).U (H x) v := of_calls ((Prog.Calls.call _).mono (hv _))
theorem uses_F (x : Keyed Γ) : (onCode o).U (F x) v := of_calls ((Prog.Calls.call _).mono (hv _))
theorem uses_stream (c x) : (onCode o).U (stream pid S c x) (2 * v) := T.le (next (uses_F hv _) fun _ => uses_H hv _) (by omega)
theorem uses_nonce (toss j c) : (onCode o).U (nonce A pid S toss j c) (2 * v) := umap (uses_stream hv _ _ _ _)
theorem uses_drawn (toss j c) : (onStep o).U (drawn A pid S toss j c) (4 * v) :=
  T.le (next (b := 2 * v) (umk (uses_nonce hv _ _ _ _ _ _)) fun _ =>
    onIte (fun _ => last (void (umk (uses_stream hv _ _ _ _))) fun _ => trivial) fun _ => ret) (by omega)
theorem uses_sdOf (a K) : (onCode o).U (sdOf i pid a K) (2 * v) := T.le (next (uses_H hv _) fun _ => uses_F hv _) (by omega)
theorem uses_commit (h : k.Short) (a K) : (onCode o).T (commit A i k pid a K) (771 * v) (·.2.Short) :=
  onElim (gives h) fun _ _ => T.le (next (uses_sdOf hv _ _ _ _) fun _ => next (uses_H hv _) fun _ => onElim (gives (h.setPool _ _)) fun _ _ =>
    last (onRun (onEach fun _ => each_le f.groups_le fun _ => onIte (fun _ => uses_drawn hv _ _ _ _ _ _) fun _ => ret)) fun
      | none => (h.setPool _ _).drop _ | some _ => (h.setPool _ _).setBlock _ _) (by omega)
theorem uses_gates (P : Fin f.places → Prop) [DecidablePred P] (x : Fin f.places → Γ.Party × Γ.Party × Hash) :
    (onCode o).U (each f.places fun l => if P l then (F (.gate (x l).1 (x l).2.1 (x l).2.2) : Code f Γ Salt) else pure 0) (4 * v) :=
  each_le f.places_le fun _ => onIte (fun _ => uses_F hv _) fun _ => ret
theorem uses_open (h : k.Short) (a K cm sum) : (onCode o).T («open» i k pid a K cm sum) (12 * v) (·.2.Short) :=
  onElse (Inv := Keeper.Short) (h.setBlock _ _) <| free (onNeed _) fun P _ => T.le (next (uses_up (uses_sdOf hv _ _ _ _)) fun _ =>
    next (uses_up (uses_H hv _)) fun _ => free (onTest _) fun _ _ => next (uses_up (uses_H hv _)) fun ct =>
    next (uses_up (uses_gates hv _ fun l => (P.S l, i, ct))) fun _ => last (uses_up (uses_gates hv _ fun l => (i, P.S l, ct))) fun _ => h.setBlock _ _) (by omega)
theorem uses_takeBlock (h : k.Short) (a K sd) : (onCode o).T (takeBlock k pid a K sd) (4 * v) (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.setBlock _ _) <| free (onNeed _) fun P _ => ?_
  split
  · exact free (onTest _) fun _ _ => last (each_le f.places_le fun _ => next (b := 0) (uses_up (uses_H hv _)) fun _ => free (onTest _) fun _ _ => (onNeed _).any)
      fun _ => (h.setBlock _ _).release _
  · exact onFail
theorem uses_list (h : k.Short) (pk r ready start) : (onStep o).T (list pk k r ready start) (v + 2) (·.2.2.Short) := by
  unfold list
  refine free (onNeed _) fun _ _ => free (onTest _) fun _ t => free (onNeed _) fun l e => free (onTest _) fun _ _ => ?_
  have hl : l.length ≤ 64 := (length_mapM e).trans_le t.2.1
  refine T.le (next (uses_up (uses_digest _ _)) fun mu => next (b := 0) (uses_up (uses_H hv _)) fun d₁ => free (onTest _) fun _ _ => gives ?_) (by omega)
  have := h.setList d₁ (l := some ⟨r.pid, mu, l, start d₁⟩) fun _ y => by cases y; exact hl
  dsimp only
  refine this.of_lists ?_
  simp only [Keeper.setList]
theorem uses_halfOf (d₁ c l) : (onCode o).U (halfOf pid S d₁ c l) (2 * v) := uses_stream hv _ _ _ _
theorem uses_halves (d₁ c) : (onCode o).U (halves pid S d₁ c) (8 * v) :=
  T.le (umap (each_le f.places_le fun _ => onIte (fun _ => uses_halfOf hv _ _ _ _ _) fun _ => ret)) (by omega)
theorem uses_pick (t d₁) (l : Listed Y) (coin n) : (onStep o).U (pick A t d₁ l coin n) (v + 16) :=
  free (onNeed _) fun _ _ => next (umk (uses_H hv _)) fun _ => last (umk (uses_steer _ _ _ _ _)) fun _ => trivial
theorem uses_picks (t d₁) (l : Listed Y) (coin start) {n : ℕ} (hn : n ≤ 64) :
    (onCode o).T (picks A t d₁ l coin start n) (64 * v + 1024) (·.length ≤ n) :=
  onMap (T.imp (T.le (onMapM fun _ => umap (onRun (uses_pick hv _ _ _ _ _ _))) (by rw [List.length_range']; nlinarith)) fun r e =>
    (List.length_filterMap_le _ _).trans (by rw [e, List.length_range']))
theorem uses_answer (z : Ora f Γ) : (onCode o).U z.answer (max 1 v) := by
  rcases z with y | x | x
  exacts [(uses_fips y).le (le_max_left ..), (uses_H hv x).le (le_max_right ..), onIte (fun _ => T.le (umap (uses_F hv x)) (le_max_right ..)) fun _ => ret]
end Ogive
