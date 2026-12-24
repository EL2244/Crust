import Rime.Witness.Game.KeyRun
import Rime.Witness.Shake.Step
open Common Rime.Encoding Rime.Model Rime.Shake
noncomputable section
namespace Rime.Witness.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Whole Rime.Shake.Mk
open Rime.Witness (honest mem_honest plain_zero ev_point counts)
open Rime.Live.Sign (byte msgOf)
theorem ev_same {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) : ev g p = Sign.ev g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact ih _
variable {ρ : Row} {C : Finset (Fin ρ.n)} {h : Fin ρ.n} {F : Prf} (w : Wire (Gm C h F))
def vk0 : Keys ρ (Wm C h F) := fun i => if i ∉ C then some (toySeed ρ.n i) else none
def base0 (p : Option (Description (Gm C h F))) (a : List (Fin ρ.n)) (b : List (Group (Gm C h F) × Held (Gm C h F))) : Model.State ρ (Wm C h F) :=
  ⟨toySeed ρ.n, vk0, p, a.map (·, none), b, fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩
abbrev Lv := ℕ → Option (Shake.Run ρ (Wm C h F) Tag)
def st (a : List (Fin ρ.n)) (b : List (Group (Gm C h F) × Held (Gm C h F))) (v : Lv (C := C) (h := h) (F := F)) : Shake.State ρ (Wm C h F) Tag :=
  ⟨base0 (some (p0 C h F)) a b, v⟩
def starts (l : List (Fin ρ.n)) : Moves ρ (Wm C h F) Tag := l.map fun i => ⟨.start i, some (.one (e1 C h F i))⟩
def steps (r : Fin ρ.n → Shake.Reply ρ (Wm C h F) Tag) (m : Fin ρ.n → Sent ρ (Wm C h F) Tag) (l : List (Fin ρ.n)) (k : ℕ) : Moves ρ (Wm C h F) Tag :=
  (l.zipIdx k).map fun x => ⟨.deliver x.2 (r x.1), some (m x.1)⟩
def recovers (l : List (Fin ρ.n)) : Moves ρ (Wm C h F) Tag := l.map fun i => ⟨.recover i (record w), true⟩
def keyPlay : Moves ρ (Wm C h F) Tag := ⟨.name (p0 C h F), ()⟩ :: starts (honest C) ++
  steps (fun _ => .one (e1 C h F)) (fun i => .two (e2 w i)) (honest C) 0 ++
  steps (fun _ => .two (e2 w)) (fun i => .three (e3 C h F i) (parcels0 C h F i)) (honest C) 0 ++
  steps (fun i => .three (e3 C h F) (parcel0 C h F i)) (fun i => .four (e4 C h F i)) (honest C) 0 ++
  steps (fun _ => .four (e4 C h F)) (fun i => .sealed 0 (pub0 C h F) ((record w).seals i)) (honest C) 0 ++
  recovers w (honest C)
def At (R : List (Fin ρ.n)) (a : Fin ρ.n → Option (Shake.Run ρ (Wm C h F) Tag)) (v : Lv (C := C) (h := h) (F := F)) : Prop :=
  ∀ m i, R[m]? = some i → v m = a i
abbrev Go (x : Tests) := Goes (table w) (Shake.answer x (code w) (toy (code w).L))
variable {w} (S : (code w).Sound) (z : Sizes w) (x : Tests)
include S z
theorem first_mem : (vk0, ⟨base0 none [] [], fun _ => none⟩) ∈ (fixed (table w) (opening (code w) (toy _))).support := by
  have a : ∀ (n : ℕ) (f : Fin n → Code (code w).L (Option Key)), ev (table w) (each n f) = fun i => ev (table w) (f i) := by
    intro n; induction n with
    | zero => intro f; funext i; exact i.elim0
    | succ n ih => intro f; simp only [each, ev_bind, ev_pure, ih]; funext i; refine i.cases rfl fun _ => rfl
  refine (PMF.mem_support_bind_iff ..).2 ⟨toySeed ρ.n, PMF.mem_support_uniformOfFintype _, ?_⟩
  have e : (fun i : Fin ρ.n => ev (table w) (if i ∉ C then some <$> (text (code w) (.h (.identity (toySeed ρ.n i))) >>= (toy _).key) else pure none)) =
      vk0 (C := C) (h := h) (F := F) := by
    funext i; unfold vk0; split
    · rw [ev_map, ev_bind]; exact congrArg some ((congrArg (fun k => ev (table w) (toyKey _ k)) (tab_host S z _)).trans (ev_key w _))
    · rfl
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem (table w) _)
  refine ((ev_bind _ _ _).trans (ev_bind _ _ _)).trans ?_
  rw [a, base0, ← e]; rfl
omit S z in
theorem ev_name (few : ρ.n ≤ 256) : ev (table w) (Shake.answer x (code w) (toy _) (.name (p0 C h F)) ⟨base0 none [] [], fun _ => none⟩) =
    ((), st [] [] fun _ => none) := by
  have := toySeed_inj (n := ρ.n) few
  simp +contextual [Shake.answer, Model.answer, base0, st, p0, vk0, this]
theorem goes_starts (l₁ l₂ : List (Fin ρ.n)) (n : ∀ i ∈ l₂, i ∉ C) (v) (a : At l₁ (fun i => some (.other (in1 C h F i))) v) :
    ∃ v', Go w x (st l₁ [] v) (starts l₂) (st (l₁ ++ l₂) [] v') ∧ At (l₁ ++ l₂) (fun i => some (.other (in1 C h F i))) v' := by
  induction l₂ generalizing l₁ v with
  | nil => rw [List.append_nil]; exact ⟨v, .nil _, a⟩
  | cons i l ih =>
    obtain ⟨v', g, b⟩ := ih (l₁ ++ [i]) (fun j hj => n j (by simp [hj])) (update v l₁.length (some (.other (in1 C h F i)))) fun m j e => by
      by_cases c : m = l₁.length
      · subst c; rw [update_self]; simp at e; rw [e]
      · rw [update_of_ne c]
        have := (List.getElem?_eq_some_iff.1 e).1
        simp at this
        exact a m j (by rwa [List.getElem?_append_left (by omega)] at e)
    rw [List.append_assoc] at g b
    refine ⟨v', goes_one ?_ g, b⟩
    have := step1 S z i
    rw [sval] at this
    refine (congrArg (ev _) (if_pos (n i (by simp)))).trans ((ev_bind ..).trans ?_)
    simp [st, base0, this]
omit S z in
theorem goes_steps {a : Fin ρ.n → Shake.Run ρ (Wm C h F) Tag} {a' c m}
    (e : ∀ i, sval (code w) (table w) (Shake.round x (code w) (toy _) (p0 C h F) (toySeed ρ.n i) i (a i) (c i)) = some (m i, a' i))
    (R l₁ l₂ : List (Fin ρ.n)) (q : R = l₁ ++ l₂) (v) (b : ∀ k i, R[k]? = some i → v k = if k < l₁.length then a' i else some (a i)) :
    ∃ v', Go w x (st R [] v) (steps c m l₂ l₁.length) (st R [] v') ∧ At R a' v' := by
  induction l₂ generalizing l₁ v with
  | nil => exact ⟨v, .nil _, fun k i u => (b k i u).trans (if_pos (by simpa [q] using (List.getElem?_eq_some_iff.1 u).1))⟩
  | cons i l ih =>
    have r : R[l₁.length]? = some i := by simp [q]
    obtain ⟨v', g, d⟩ := ih (l₁ ++ [i]) (by simp [q]) (update v l₁.length (a' i)) fun k j u => by
      by_cases c : k = l₁.length
      · subst c; rw [update_self, if_pos (by simp), Option.some.inj (r.symm.trans u)]
      · rw [update_of_ne c, b k j u]; simp only [List.length_append, List.length_singleton]
        exact if_congr (by omega) rfl rfl
    rw [List.length_append] at g
    refine ⟨v', goes_one ?_ g, d⟩
    have u : v l₁.length = some (a i) := (b _ i r).trans (if_neg (lt_irrefl _))
    have t := e i
    rw [sval] at t
    simp only [Shake.answer, st, base0, List.getElem?_map, r, Option.map_some, u, ev_bind, t]; rfl
omit S z in
theorem goes_stage {a : Fin ρ.n → Shake.Run ρ (Wm C h F) Tag} {a' c m}
    (e : ∀ i, sval (code w) (table w) (Shake.round x (code w) (toy _) (p0 C h F) (toySeed ρ.n i) i (a i) (c i)) = some (m i, a' i)) {s l R}
    (g : ∃ v, Go w x s l (st R [] v) ∧ At R (fun i => some (a i)) v) : ∃ v, Go w x s (l ++ steps c m R 0) (st R [] v) ∧ At R a' v := by
  obtain ⟨v, g, b⟩ := g
  obtain ⟨v', g', b'⟩ := goes_steps x e R [] R rfl v fun k i u => (b k i u).trans (if_neg (Nat.not_lt_zero _)).symm
  exact ⟨v', g.append g', b'⟩
variable (hy : (rowToy ρ C h F).Fit)
include hy
theorem goes_recovers (a b v) (l : List (Fin ρ.n)) (n : ∀ i ∈ l, i ∉ C) :
    Go w x (st a b v) (recovers w l) (st a (b ++ l.map fun i => (group0 C h F, held0 C h F i)) v) := by
  induction l generalizing b with
  | nil => simp only [List.map_nil, List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (b ++ [(group0 C h F, held0 C h F i)]) fun j hj => n j (by simp [hj])
    rw [List.append_assoc] at this
    refine goes_one ?_ this
    have := recovered S z hy i
    rw [sval] at this; simp [Shake.answer, st, base0, n i, this]
theorem goes_key : ∃ b v, Go w x ⟨base0 none [] [], fun _ => none⟩ (keyPlay w) (st (honest C) b v) := by
  obtain ⟨v, g, a⟩ := goes_starts S z x [] (honest C) (fun _ => mem_honest.1) (fun _ => none) nofun
  obtain ⟨v, g, -⟩ := goes_stage x (step5 S z x hy) (goes_stage x (step4 S z x) (goes_stage x (step3 S z x hy) (goes_stage x (step2 S z x)
    ⟨v, goes_one (ev_name x (hy.few.trans (by decide))) g, a⟩)))
  exact ⟨_, v, g.append (goes_recovers S z x hy _ [] v _ fun _ => mem_honest.1)⟩
omit S z hy
theorem keyed_key : Keyed (keyPlay w) (record w) := fun i hi => by
  have m := List.getElem?_idxOf (mem_honest.2 hi)
  have s {c o} : (⟨.deliver ((honest C).idxOf i) (c i), some (o i)⟩ : (y : Shake.Move ρ (Wm C h F) Tag) × y.Reply) ∈ steps c o (honest C) 0 :=
    List.mem_map.2 ⟨(i, (honest C).idxOf i), List.mem_zipIdx_iff_getElem?.2 (by simpa using m), rfl⟩
  refine ⟨(honest C).idxOf i, e1 C h F i, e2 w, e3 C h F i, parcels0 C h F i, .four (e4 C h F), ?_, ?_, ?_, ?_, ?_⟩
  · simp [keyPlay, starts, steps, recovers, List.filterMap_append, List.filterMap_map, comp_def, m]
  · simp [keyPlay, starts, mem_honest.2 hi]
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ s)))
  · exact List.mem_append_left _ (List.mem_append_right _ s)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨i, mem_honest.2 hi, rfl⟩)
def out (w : Wire (Gm C h F)) (y : Bytes) : Shake.Output ρ (Wm C h F) Tag := ⟨record w, [], msgOf false, y⟩
include S z
theorem final_mem (hh : h ∉ C) {y η} (d : Strong.sigDecode y = some ⟨List.replicate 48 (byte false), 0, η⟩) (least weak b v) :
    ev (table w) (Shake.final (code w) (toy _) (counts ρ) least weak (out w y) (st (honest C) b v)) = true := by
  have c := checked S z
  rw [sval] at c
  have k0 : (group0 C h F).pk = ⟨0, 0, 0⟩ := by
    simp only [Group.pk, Group.key, group0, sum_const_zero, PK.mk.injEq, true_and]; funext i; simp [high_form, modpm]
  have p : ev (table w) (pointOf (fun y => text (code w) (Ora.f y)) (group0 C h F).pk (format [] (msgOf false)) y) =
      some (mu false ++ w1Encode (hinted η)) := by
    have e : pointOf (fun y => text (code w) (Ora.f y)) (group0 C h F).pk (format [] (msgOf false)) y =
        (pointOf (fun y => call (Ora.f y)) (group0 C h F).pk (format [] (msgOf false)) y).via (text (code w)) := by
      unfold pointOf
      cases Strong.sigDecode y with
      | none => rfl
      | some s => simp only [Option.elim, verify, recompute, Common.digest, via_bind, via_pure, via_call]
    rw [e, ev_via]
    refine (ev_carry (tab_good S) (not_rare S) (proper_pointOf (fine_ora S) (k := (group0 C h F).pk) plain_zero ..)).trans ?_
    rw [k0]
    exact (ev_same ..).trans (ev_point (tau C h F) (fun y => call (Ora.f y)) (fun _ => rfl) 0 false d zero_small)
  refine (ev_bind _ (Shake.check (code w) (toy _) (p0 C h F) (record w)).run _).trans ?_
  rw [c]
  refine (ev_bind _ (pointOf (fun y => text (code w) (Ora.f y)) (group0 C h F).pk (format [] (msgOf false)) y) _).trans ?_
  rw [p]
  refine decide_eq_true ⟨Nat.zero_lt_succ _, ⟨_, rfl, ?_⟩, ?_⟩
  · cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
  · refine ⟨?_, ⟨h, hh, .inr rfl, ?_⟩, Nat.zero_le _, fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
    · simpa [st, base0, counts, honest] using List.length_filter_le _ (List.finRange ρ.n)
    · have n : (honest C).Nodup := (List.nodup_finRange _).filter _
      simp only [st, base0, counts, List.countP_map]
      exact (List.countP_congr (q := (· == h)) fun _ _ => by simp).trans_le (List.nodup_iff_count_le_one.1 n h)
end Rime.Witness.Shake
