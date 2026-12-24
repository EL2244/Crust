import Rime.Mldsa87.Witness.Game.Key
import Rime.Mldsa87.Witness.Live.KeyRun
import Rime.Proof.Core.Wit.Base
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Controls
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live hiding Fair Flat Keyed Sound Sure Toy Width accept_zero bit_ofBits check_zero cross_zero energy_zero fine fineBall fine_admissible fine_ball fine_energy fine_small fine_weight fold_zero hide_ones hide_zero hide_zeros image_zero keyCheck_zero lead_some length_others logMgf_zero mem_above mem_below mem_led mem_others mem_parts ofBits recovered samp_of samp_when samp_zero samp_zeroStr scale_zero scaled_zero secret_le secret_pos sent_le shareOf_zero started step_zero toyF toyH toyTable toyTable_support toyWorld use_id use_piece val val_H val_all val_bind val_discard val_expand val_failure val_ite val_keyId val_map val_mapM val_mapM' val_mapM_none val_need val_piece val_pure val_test val_test_some value_zero vec_zero wide_of_zero wide_one wide_read_zero wide_xor_self wide_xor_zero widths zeroAns zeroBits zeroStr zero_wide_xor zero₁ zero₂ zero₃ zero₄ zero₅ zero₆ zero₇
open Rime.Mldsa87.Live hiding Claims Fair Keyed Sound Wins accept_zero fine_admissible first_rows recovered samp_zero started widths zero₁ zero₂ zero₃ zero₄ zero₅ zero₆
open Rime.Mldsa87.MaskedForm.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff)
variable {ρ : Row} (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf)
def honest : List (Fin ρ.n) := (List.finRange ρ.n).filter (· ∉ C)
def vk0 : Keys ρ (Wt C h F) := fun i => if i ∉ C then some (toySeed ρ.n i) else none
def empty {W : World ρ.n} : Store ρ W := ⟨fun _ => false, fun _ => none, fun _ => none⟩
def st0 : Model.State ρ (Wt C h F) := ⟨toySeed ρ.n, vk0 C h F, none, [], [], fun _ => empty, []⟩
def st (a : List (Fin ρ.n × Option (Run (Gt C h F)))) (b : List (Group (Gt C h F) × Held (Gt C h F))) : Model.State ρ (Wt C h F) :=
  ⟨toySeed ρ.n, vk0 C h F, some (p0 C h F), a, b, fun _ => empty, []⟩
def stage (a : Fin ρ.n → Option (Run (Gt C h F))) : List (Fin ρ.n × Option (Run (Gt C h F))) := (honest C).map fun i => (i, a i)
def starts (l : List (Fin ρ.n)) : Moves ρ (Wt C h F) := l.map fun i => ⟨.start i, some (.one (e1 C h F i))⟩
def steps (r : Fin ρ.n → Reply (Gt C h F)) (m : Fin ρ.n → Model.Message ρ (Wt C h F)) (l : List (Fin ρ.n)) (k : ℕ) : Moves ρ (Wt C h F) :=
  (l.zipIdx k).map fun x => ⟨.deliver x.2 (r x.1), some (m x.1)⟩
def recovers (l : List (Fin ρ.n)) : Moves ρ (Wt C h F) := l.map fun i => ⟨.recover i (rec0 C h F), true⟩
def keyPlay : Moves ρ (Wt C h F) := ⟨.name (p0 C h F), ()⟩ :: starts C h F (honest C) ++
  steps C h F (fun _ => .one (e1 C h F)) (fun i => .two (e2 C h F i)) (honest C) 0 ++
  steps C h F (fun _ => .two (e2 C h F)) (m3 C h F) (honest C) 0 ++
  steps C h F (fun i => .three (e3 C h F) (parcel0 C h F i)) (fun i => .four (e4 C h F i)) (honest C) 0 ++
  steps C h F (fun _ => .four (e4 C h F)) (fun i => .certification 0 (pub0 C h F) (cert0 C h F i)) (honest C) 0 ++
  recovers C h F (honest C)
def procs0 : List (Group (Gt C h F) × Held (Gt C h F)) := (honest C).map fun i => (group0 C h F, held0 C h F i)
def keyState : Model.State ρ (Wt C h F) := st C h F (stage C h F fun _ => none) (procs0 C h F)
variable {C h F} {sess : (x : (signer ρ (Wt C h F)).P) → (signer ρ (Wt C h F)).A x} {fips : Bytes → Out} (r : Rules) (x : Tests)
theorem mem_honest {i : Fin ρ.n} : i ∈ honest C ↔ i ∉ C := by simp [honest]
theorem first_path : Lifted.OneH.Live.Path (tab sess fips) setup (vk0 C h F, st0 C h F) := by
  have a : ∀ (n : ℕ) (f : Fin n → X (signer ρ (Wt C h F)) (Option Key)), ev (tab sess fips) (each n f) = fun i => ev (tab sess fips) (f i) := by
    intro n; induction n with
    | zero => intro f; funext i; exact i.elim0
    | succ n ih => intro f; simp only [each, ev_bind, ev_pure, ih]; funext i; refine i.cases rfl fun _ => rfl
  refine ⟨toySeed ρ.n, PMF.mem_support_uniformOfFintype _, path_iff.2 ?_⟩
  have e : (fun i => (ev (tab sess fips) (if i ∉ C then (H (T := signer ρ (Wt C h F)) (.identity (toySeed ρ.n i))).run else pure none)).map
      fun x => ((Wt C h F).identity.gen x).1) = vk0 C h F := by funext i; unfold vk0; split <;> rfl
  refine Set.mem_of_eq_of_mem (Eq.symm ?_) (ev_mem (tab sess fips) _)
  refine ((ev_bind _ _ _).trans (ev_bind _ _ _)).trans ?_
  rw [a, st0, ← e]; rfl
theorem ev_name (few : ρ.n ≤ 256) : ev (tab sess fips) (Controls.answer r x (.name (p0 C h F)) (st0 C h F)) = ((), st C h F [] []) := by
  have := toySeed_inj (n := ρ.n) few
  simp +contextual [Controls.answer, Model.answer, st0, st, p0, vk0, this]
theorem goes_starts (l₁ l₂ : List (Fin ρ.n)) (n : ∀ i ∈ l₂, i ∉ C) :
    Goes (tab sess fips) (Controls.answer r x) (st C h F (l₁.map fun i => (i, some (in1 C h F i))) []) (starts C h F l₂)
      (st C h F ((l₁ ++ l₂).map fun i => (i, some (in1 C h F i))) []) := by
  induction l₂ generalizing l₁ with
  | nil => rw [List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (l₁ ++ [i]) fun j hj => n j (by simp [hj])
    rw [List.append_assoc] at this
    refine goes_one ?_ this
    have := val_round1 (sess := sess) (fips := fips) (p0 C h F) (toySeed ρ.n i) i
    rw [Live.val] at this
    refine (congrArg (ev _) (if_pos (n i (by simp)))).trans ((ev_bind ..).trans ?_)
    simp [st, this]
theorem ev_step {l b k i a c o} (n : l[k]? = some (i, some a))
    (e : Live.val (tab sess fips) (Model.round x (p0 C h F) (toySeed ρ.n i) i a c) = o) :
    ev (tab sess fips) (Controls.answer r x (.deliver k c) (st C h F l b)) = (o.map (·.1), st C h F (l.set k (i, o.bind (·.2))) b) := by
  simp only [Controls.answer, Model.answer, st, n, ev_bind]; rw [Live.val] at e; rw [e]; rfl
theorem goes_steps {a : Fin ρ.n → Run (Gt C h F)} {a' : Fin ρ.n → Option (Run (Gt C h F))} {c m}
    (e : ∀ i, Live.val (tab sess fips) (Model.round x (p0 C h F) (toySeed ρ.n i) i (a i) (c i)) = some (m i, a' i)) (l₁ l₂ : List (Fin ρ.n)) :
    Goes (tab sess fips) (Controls.answer r x) (st C h F (l₁.map (fun i => (i, a' i)) ++ l₂.map (fun i => (i, some (a i)))) [])
      (steps C h F c m l₂ l₁.length) (st C h F ((l₁ ++ l₂).map fun i => (i, a' i)) []) := by
  induction l₂ generalizing l₁ with
  | nil => simp only [List.map_nil, List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (l₁ ++ [i])
    rw [List.append_assoc l₁, List.length_append] at this
    refine goes_one ((ev_step r x (i := i) (by simp) (e i)).trans ?_) this
    simp
theorem goes_stage {a : Fin ρ.n → Run (Gt C h F)} {a' c m}
    (e : ∀ i, Live.val (tab sess fips) (Model.round x (p0 C h F) (toySeed ρ.n i) i (a i) (c i)) = some (m i, a' i)) :
    Goes (tab sess fips) (Controls.answer r x) (st C h F (stage C h F fun i => some (a i)) []) (steps C h F c m (honest C) 0)
      (st C h F (stage C h F a') []) := by
  simpa [stage] using goes_steps r x e [] (honest C)
variable (hy : (rowToy ρ C h F).Fit)
include hy
theorem goes_recovers (a b) (l : List (Fin ρ.n)) (n : ∀ i ∈ l, i ∉ C) : Goes (tab sess fips) (Controls.answer r x) (st C h F a b)
    (recovers C h F l) (st C h F a (b ++ l.map fun i => (group0 C h F, held0 C h F i))) := by
  induction l generalizing b with
  | nil => simp only [List.map_nil, List.append_nil]; exact .nil _
  | cons i l ih =>
    have := ih (b ++ [(group0 C h F, held0 C h F i)]) fun j hj => n j (by simp [hj])
    rw [List.append_assoc] at this
    refine goes_one ?_ this
    have := recover' (sess := sess) (fips := fips) hy i
    rw [Live.val] at this; simp [Controls.answer, Model.answer, st, n i, this]
theorem goes_key : Goes (tab sess fips) (Controls.answer r x) (st0 C h F) (keyPlay C h F) (keyState C h F) :=
  ((((((goes_one (ev_name r x (hy.few.trans (by decide))) (goes_starts r x [] _ fun _ => mem_honest.1)).append
    (goes_stage r x (val_one x)))).append (goes_stage r x (val_two x hy))).append (goes_stage r x (val_three x))).append
    (goes_stage r x (val_four x hy))).append (goes_recovers r x hy _ [] _ fun _ => mem_honest.1)
omit hy
theorem keyed_key {l : Moves ρ (Wt C h F)} {s : Model.State ρ (Wt C h F)} (e : s.runs = (keyState C h F).runs) :
    Keyed (keyPlay C h F ++ l) s (rec0 C h F) := fun i hi => by
  have m := List.getElem?_idxOf (mem_honest.2 hi)
  refine ⟨⟨(honest C).idxOf i, .four (e4 C h F), by simp [e, keyState, st, stage, m], ?_⟩, ?_⟩
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(i, (honest C).idxOf i), ?_, rfl⟩)))
    exact List.mem_zipIdx_iff_getElem?.2 (by simpa using m)
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, mem_honest.2 hi, rfl⟩))
theorem key_bare {m y o} : (⟨.request m y, o⟩ : (c : Move ρ (Wt C h F)) × c.Reply) ∉ keyPlay C h F := by
  simp [keyPlay, starts, steps, recovers]
theorem proc0 {i : Fin ρ.n} (hi : i ∉ C) : (procs0 C h F)[(honest C).idxOf i]? = some (group0 C h F, held0 C h F i) := by
  simp [procs0, List.getElem?_idxOf (mem_honest.2 hi)]
end Rime.Mldsa87.MaskedForm.Witness
