import Rime.Estimates.Proof.Sums
import Rime.Estimates.Witness.Live.SignRestDealt
open Common Rime.Estimates.Rest Rime.Live.Sign
noncomputable section
namespace Rime.Estimates.Live.Sign.B
open Classical Function Common
open Finset hiding image_zero
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Goes onGame fixed_lower forged wins_of fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_map ev_call mem_bind mem_ev mem_unif goes_lower image_zero mem_each zero_mem_sampLaw ev_steer)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept pointOf sampleInBall fine take
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {y : List Pair}
def box0 (ρ : Row) (W : World ρ.n) : Rest.Sums.State ρ W := ⟨0, 0, none, none, fun _ => none, false, []⟩
def boxed (ρ : Row) (W : World ρ.n) (y : List Pair) (l : List (Fin ρ.n)) (c : List (Rest.Sums.Content ρ W)) : Rest.Sums.State ρ W :=
  ⟨0, 0, some (some (y, 0)), some fun _ => 0, fun i => if i ∈ l then some fun _ => 0 else none, false, c⟩
theorem box_first (weak) (tb : Bytes → Out) : ((0, 0), box0 ρ W) ∈ (fixed (onGame tb) ((triesMasked ρ W C' weak).first ())).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif (0, 0)) (mem_ev rfl)
theorem box_key (z : some (y, 0) ∈ (Rest.starLaw (Masked.setting ρ W) ρ.family).support) (tb : Bytes → Out) :
    Goes tb (Rest.Sums.answer C') (box0 ρ W) [⟨.tries, some y⟩, ⟨.deal fun _ => 0, some 0⟩] (boxed ρ W y [] []) := by
  refine .cons (s' := { box0 ρ W with star := some (some (y, 0)) }) ?_ (.cons (mem_ev ?_) (.nil _))
  · simp only [Rest.Sums.answer, box0, if_true, fixed_map, fixed_sample]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, z, rfl⟩
  · simp [Rest.Sums.answer, box0, boxed, Live.Sign.image_zero]
theorem box_wins (z : some (y, 0) ∈ (Rest.starLaw (Masked.setting ρ W) ρ.family).support) (weak) : ∃ B, 0 < (triesMasked ρ W C' weak).chance B := by
  refine wins_of (triesMasked ρ W C' weak) (fun _ => (0 : Out)) (fun _ => mem_unif (β := Out) _) ([], forged 0) (box_first C' weak _)
    (goes_lower (box_key C' z _)) ?_
  obtain ⟨x, hx⟩ := Rime.Live.ev_pointOf (V := fun _ => Out) (fun _ => 0) (hash := call) (o := 0) (fun _ => rfl)
    ⟨0, 0, high (∑ _C : PieceSet (Masked.setting ρ W), 0)⟩ []
  refine (congrArg PMF.support (fixed_lower (V := fun _ => Out) (fun _ => 0) _)).ge ?_
  simp only [boxed, Option.elim]
  exact mem_bind (x := some x) (hx ▸ Rime.Live.ev_mem _ _)
    (mem_ev (decide_eq_true ⟨Bool.false_ne_true, x, rfl, fun _ h => (List.not_mem_nil h).elim⟩))
theorem box_loads (k : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off 0 = true) (tb : Bytes → Out) (l l' : List (Fin ρ.n)) (h : ∀ i ∈ l', i ∉ W.C) (n : (l ++ l').Nodup) :
    Goes tb (Rest.Sums.answer C') (boxed ρ W y l []) (l'.map fun i => ⟨.load i fun _ => 0, true⟩) (boxed ρ W y (l ++ l') []) := by
  induction l' generalizing l with
  | nil => rw [List.append_nil]; exact .nil _
  | cons i l' ih =>
    have := ih (l ++ [i]) (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by simpa using n)
    rw [List.append_assoc] at this
    refine .cons (mem_ev ?_) this
    have hi : i ∉ l := fun m => List.disjoint_of_nodup_append n m List.mem_cons_self
    have e : (if i ∈ C'.1 then fun _ => 0 else update (fun _ : Rest.Slot (Masked.setting ρ W) => (0 : Pair)) C' 0) = fun _ => 0 := by
      split <;> simp
    simp only [Rest.Sums.answer, boxed, ev_pure, h i List.mem_cons_self, hi, if_false, and_self, if_true, e, not_false_eq_true,
      Live.Sign.image_zero, RD.shareOf_zero, k, implies_true, Prod.mk.injEq, true_and, Rest.Sums.State.mk.injEq, and_true]
    funext j; by_cases e : j = i <;> simp [e]
variable (S : SignerSet (Masked.setting ρ W))
def made (l : List (Fin ρ.n)) (p : Option (Fin ρ.K → Option Pick)) (f : List (Fin ρ.n)) : Rest.Sums.Content ρ W :=
  ⟨S, 0, fun i => if i ∈ l then some fun _ => 0 else none, p, false, fun i => if i ∈ f then some fun _ => true else none⟩
def picks0 (ρ : Row) (W : World ρ.n) : Fin ρ.K → Option Pick := ev (V := fun _ => Out) (fun _ => fine) (each ρ.K fun k =>
  steer call 0 (∑ _C : PieceSet (Masked.setting ρ W), 0) ρ.hidden (B.bytes (0 : Dig))
    (dec ρ.t ((0 : Rest.Masked.Wraps ρ) k + (encodeHigh (Common.image 0 0)).wrap)))
theorem picks0_some (k) : ∃ x, picks0 ρ W k = some x ∧ x.c = sampleInBall fine := by
  simp only [picks0, ev_each]; exact (ev_steer _ call (fun _ => rfl) ..).elim fun _ e => ⟨_, e, rfl⟩
theorem box_bind (hw : ∃ X, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X = some 0) (g l) (i) (hi : i ∈ S.1 \ W.C) (hl : i ∉ l) :
    (some fun _ => encodeHigh (Common.image 0 0), boxed ρ W y g [made S (l ++ [i])
      (if ∀ j ∈ S.1 \ W.C, j ∈ l ++ [i] then some (picks0 ρ W) else none) []]) ∈
    (fixed (V := fun _ => Out) (fun _ => fine) (Rest.Sums.answer C' (.bind 0 i 0) (boxed ρ W y g [made S l none []]))).support := by
  have e : update (fun j => if j ∈ l then some fun _ : Fin ρ.K => (0 : Pair) else none) i (some fun _ => 0) =
      fun j => if j ∈ l ++ [i] then some fun _ => 0 else none := by funext j; by_cases e : j = i <;> simp [e]
  simp only [Rest.Sums.answer, boxed, List.getElem?_cons_zero, made, Rest.Sums.Content.honest, hi, hl, if_false, and_self, if_true]
  refine mem_bind (by rw [fixed_sample]; exact mem_each _ (fun _ => 0) fun _ => zero_mem_sampLaw hw) ?_
  simp only [e, Bool.false_eq_true, not_false_eq_true, true_and, Option.isSome_ite]
  refine mem_ev ?_
  by_cases t : ∀ j ∈ S.1 \ W.C, j ∈ l ++ [i]
  · rw [if_pos t, if_pos t, ev_bind, ev_map]; rfl
  · rw [if_neg t, if_neg t]; rfl
theorem box_sign (hρ : accept ρ.Z ρ.L ρ.lnMZ (sampleInBall fine) 0 0 0 = true) (g l f) (i) (hg : i ∈ g) (hl : i ∈ l) (hf : i ∉ f) :
    ∃ r ∈ (fixed (V := fun _ => Out) (fun _ => fine)
      (Rest.Sums.answer C' (.sign 0 i fun _ => none) (boxed ρ W y g [made S l (some (picks0 ρ W)) f]))).support,
    r.2 = boxed ρ W y g [made S l (some (picks0 ρ W)) (f ++ [i])] ∧ ∃ o, r.1 = some o ∧
    ((∀ j ∈ S.1 \ W.C, j ∈ f ++ [i]) → ∀ k, (o k).2.2.isSome) := by
  have e : update (fun j => if j ∈ f then some fun _ : Fin ρ.K => true else none) i (some fun _ => true) =
      fun j => if j ∈ f ++ [i] then some fun _ => true else none := by funext j; by_cases e : j = i <;> simp [e]
  have a : (fun k => ((picks0 ρ W k).map (·.c)).any fun ch => accept ρ.Z ρ.L ρ.lnMZ ch 0 0 ((0 : Fin ρ.K → Fin 64 → B 8) k)) =
      fun _ => true := by
    funext k; obtain ⟨x, hx, hc⟩ := picks0_some (W := W) k; rw [← hc] at hρ; rw [hx]; exact hρ
  simp only [Rest.Sums.answer, boxed, List.getElem?_cons_zero, made, hg, hl, hf, if_true, if_false, Option.elim, RD.shareOf_zero]
  refine ⟨_, mem_bind (x := 0) (by rw [fixed_sample]; exact mem_unif _) (mem_ev (ev_pure _ _)), ?_, _, rfl, ?_⟩
  · rw [a, e]; rfl
  · rw [a, e]; intro t k
    obtain ⟨x, hx, -⟩ := picks0_some (W := W) k
    rw [if_pos ⟨rfl, fun j hj => ⟨fun _ => true, by simp only [t j hj, if_true]; rfl, rfl⟩⟩, hx]; rfl
theorem box_binds (hw : ∃ X, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X = some 0) (g) (l l' : List (Fin ρ.n)) (j) (hj : j ∈ S.1 \ W.C) (n : (l ++ l' ++ [j]).Nodup)
    (h : ∀ i ∈ l', i ∈ S.1 \ W.C) : ∃ p, Goes (V := fun _ => Out) (fun _ => fine) (Rest.Sums.answer C') (boxed ρ W y g [made S l none []]) p
      (boxed ρ W y g [made S (l ++ l') none []]) := by
  induction l' generalizing l with
  | nil => rw [List.append_nil]; exact ⟨_, .nil _⟩
  | cons i l' ih =>
    obtain ⟨p, go⟩ := ih (l ++ [i]) (by simpa using n) fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [List.append_assoc] at go
    have b := box_bind (y := y) C' S hw g l i (h i List.mem_cons_self) fun m =>
      List.disjoint_of_nodup_append (List.Nodup.of_append_left n) m List.mem_cons_self
    rw [if_neg fun t => List.disjoint_of_nodup_append n (by have := t j hj; simp at this ⊢; tauto) List.mem_cons_self] at b
    exact ⟨_, .cons b go⟩
theorem box_signs (hρ : accept ρ.Z ρ.L ρ.lnMZ (sampleInBall fine) 0 0 0 = true) (g l) (f f' : List (Fin ρ.n)) (n : (f ++ f').Nodup) (h : ∀ i ∈ f', i ∈ g ∧ i ∈ l) :
    ∃ p, Goes (V := fun _ => Out) (fun _ => fine) (Rest.Sums.answer C') (boxed ρ W y g [made S l (some (picks0 ρ W)) f]) p
      (boxed ρ W y g [made S l (some (picks0 ρ W)) (f ++ f')]) := by
  induction f' generalizing f with
  | nil => rw [List.append_nil]; exact ⟨_, .nil _⟩
  | cons i f' ih =>
    obtain ⟨p, go⟩ := ih (f ++ [i]) (by simpa using n) fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [List.append_assoc] at go
    obtain ⟨⟨r, s⟩, b, rfl, -⟩ := box_sign (y := y) C' S hρ g l f i (h i List.mem_cons_self).1 (h i List.mem_cons_self).2 fun m =>
      List.disjoint_of_nodup_append n m List.mem_cons_self
    exact ⟨_, .cons b go⟩
theorem box_plays (z : some (y, 0) ∈ (Rest.starLaw (Masked.setting ρ W) ρ.family).support)
    (kc : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off 0 = true) (hQ : 0 < W.qS) (hρ : accept ρ.Z ρ.L ρ.lnMZ (sampleInBall fine) 0 0 0 = true)
    (hw : ∃ X, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X = some 0) (k : Fin ρ.K) (g l : List (Fin ρ.n)) (j) (ng : g.Nodup)
    (hg : ∀ i, i ∈ g ↔ i ∉ W.C) (n : (l ++ [j]).Nodup) (mem : ∀ i, i ∈ S.1 \ W.C ↔ i ∈ l ++ [j]) (weak) :
    ∃ p, Plays (triesMasked ρ W C' weak) p ∧ ∃ m i c o k, ⟨.sign m i c, some o⟩ ∈ p ∧ (o k).2.2.isSome := by
  have ing (i) (hi : i ∈ l ++ [j]) : i ∈ g := (hg i).2 (mem_sdiff.1 ((mem i).2 hi)).2
  have g₁ := box_loads (y := y) C' kc (fun _ => fine) [] g (fun i => (hg i).1) ng
  have g₂ : Goes (V := fun _ => Out) (fun _ => fine) (Rest.Sums.answer C') (boxed ρ W y g []) [⟨.start S 0, true⟩]
      (boxed ρ W y g [made S [] none []]) := .cons (mem_ev (by simp +contextual [Rest.Sums.answer, boxed, made, hQ, hg])) (.nil _)
  obtain ⟨_, g₃⟩ := box_binds (y := y) C' S hw g [] l j ((mem j).2 (by simp)) n fun i hi => (mem i).2 (by simp [hi])
  have hj : j ∉ l := fun m => List.disjoint_of_nodup_append n m List.mem_cons_self
  have b := box_bind (y := y) C' S hw g l j ((mem j).2 (by simp)) hj
  rw [if_pos fun i => (mem i).1] at b
  obtain ⟨_, g₄⟩ := box_signs (y := y) C' S hρ g (l ++ [j]) [] l (List.Nodup.of_append_left n) fun i hi =>
    ⟨ing i (by simp [hi]), by simp [hi]⟩
  obtain ⟨⟨r, s⟩, b', -, o, rfl, ho⟩ := box_sign (y := y) C' S hρ g (l ++ [j]) l j (ing j (by simp)) (by simp) hj
  exact ⟨_, plays_of (triesMasked ρ W C' weak) (fun _ => fine) (fun _ => mem_unif (β := Out) _) (box_first C' weak _) (goes_lower
    ((box_key C' z _).append (g₁.append (g₂.append (g₃.append (.cons b (g₄.append (.cons b' (.nil _))))))))),
    0, j, fun _ => none, o, k, by simp, ho (fun i => (mem i).1) k⟩
end Rime.Estimates.Live.Sign.B
