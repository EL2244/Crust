import Rime.Mldsa87.Masked.Proof.SumsSpec
import Rime.Mldsa87.Masked.Witness.Live.Hash
import Rime.Mldsa87.Witness.Live.KeyWin
import Rime.Mldsa87.Witness.Live.SignDealt
open Rime.Mldsa87.Live.Sign
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds sizes)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each goes_lower free take_const msgOf byte)
open Rime.Mldsa87.Live (Width fine zeroStr toyF use_id use_piece use_nonce use_coins use_abort toyWorld toyTable Toy forged ev_pointOf game_wins group0 held0 keyState plays_key keyed_key)
open Rime.Mldsa87.Live.Sign (Move Handler Runs logOf ballOf chal w1_length key_length shareOf_zero image_zero Zero group zero_mem_pieceLaw plays_dealt tableOf)
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept pointOf verdict
theorem zero_mem_sampLaw {v₁ v₂ : ℕ × ℕ} (h : ∃ X, gaussianSample v₁ v₂ X = some 0) : 0 ∈ (sampLaw v₁ v₂).support := by
  obtain ⟨X, hX⟩ := h
  have m : some (0 : Pair) ∈ ((unif Strings).map (gaussianSample v₁ v₂)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨X, mem_unif X, hX⟩
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨some 0, ?_, rfl⟩
  rw [given, dif_pos ⟨some 0, rfl, m⟩, PMF.mem_support_filter_iff]; exact ⟨rfl, m⟩
namespace M
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
def box0 (ρ : Row) (W : World ρ.n) : Sums.State ρ W := ⟨0, 0, none, none, fun _ => none, false, []⟩
def boxed (ρ : Row) (W : World ρ.n) (l : List (Fin ρ.n)) (c : List (Sums.Content ρ W)) : Sums.State ρ W :=
  ⟨0, 0, some (some (0, 0)), some fun _ => 0, fun i => if i ∈ l then some fun _ => 0 else none, false, c⟩
theorem box_first (weak) (tb : Bytes → Out) : ((0, 0), box0 ρ W) ∈ (fixed (onGame tb) ((triesMasked ρ W C' weak).first ())).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif (0, 0)) (mem_ev rfl)
theorem box_key (z : Live.Sign.Zero (Masked.setting ρ W)) (tb : Bytes → Out) :
    Goes tb (Sums.answer C') (box0 ρ W) [⟨.tries, some 0⟩, ⟨.deal fun _ => 0, some 0⟩] (boxed ρ W [] []) := by
  refine .cons (s' := { box0 ρ W with star := some (some (0, 0)) }) ?_ (.cons (mem_ev ?_) (.nil _))
  · simp only [Sums.answer, box0, if_true, fixed_map, fixed_sample]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, zero_mem_pieceLaw z.piece z.redraw, rfl⟩
  · simp [Sums.answer, box0, boxed, Live.Sign.image_zero]
theorem box_wins (z : Live.Sign.Zero (Masked.setting ρ W)) (weak) : ∃ B, 0 < (triesMasked ρ W C' weak).chance B := by
  refine wins_of (triesMasked ρ W C' weak) (fun _ => (0 : Out)) (fun _ => mem_unif (β := Out) _) ([], forged 0) (box_first C' weak _)
    (goes_lower (box_key C' z _)) ?_
  obtain ⟨x, hx⟩ := ev_pointOf (V := fun _ => Out) (fun _ => 0) (hash := call) (o := 0) (fun _ => rfl)
    ⟨0, 0, high (∑ _C : PieceSet (Masked.setting ρ W), 0)⟩ []
  refine (congrArg PMF.support (fixed_lower (V := fun _ => Out) (fun _ => 0) _)).ge ?_
  simp only [boxed, Option.elim]
  exact mem_bind (x := some x) (hx ▸ Rime.Live.ev_mem _ _)
    (mem_ev (decide_eq_true ⟨Bool.false_ne_true, x, rfl, fun _ h => (List.not_mem_nil h).elim⟩))
theorem box_loads (z : Live.Sign.Zero (Masked.setting ρ W)) (tb : Bytes → Out) (l l' : List (Fin ρ.n)) (h : ∀ i ∈ l', i ∉ W.C) (n : (l ++ l').Nodup) :
    Goes tb (Sums.answer C') (boxed ρ W l []) (l'.map fun i => ⟨.load i fun _ => 0, true⟩) (boxed ρ W (l ++ l') []) := by
  induction l' generalizing l with
  | nil => rw [List.append_nil]; exact .nil _
  | cons i l' ih =>
    have := ih (l ++ [i]) (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by simpa using n)
    rw [List.append_assoc] at this
    refine .cons (mem_ev ?_) this
    have hi : i ∉ l := fun m => List.disjoint_of_nodup_append n m List.mem_cons_self
    have e : (if i ∈ C'.1 then fun _ => 0 else update (fun _ : PieceSet (Masked.setting ρ W) => (0 : Pair)) C' 0) = fun _ => 0 := by
      split <;> simp
    have k : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off 0 = true := z.check i ∅
    simp only [Sums.answer, boxed, ev_pure, h i List.mem_cons_self, hi, if_false, and_self, if_true, e, not_false_eq_true,
      Live.Sign.image_zero, shareOf_zero, k, implies_true, Prod.mk.injEq, true_and, Sums.State.mk.injEq, and_true]
    funext j; by_cases e : j = i <;> simp [e]
variable (S : SignerSet (Masked.setting ρ W))
def made (l : List (Fin ρ.n)) (p : Option (Fin ρ.K → Option Pick)) (f : List (Fin ρ.n)) : Sums.Content ρ W :=
  ⟨S, 0, fun i => if i ∈ l then some fun _ => 0 else none, p, false, fun i => if i ∈ f then some fun _ => true else none⟩
def picks0 (ρ : Row) (W : World ρ.n) : Fin ρ.K → Option Pick := ev (V := fun _ => Out) (fun _ => fine) (each ρ.K fun k =>
  steer call 0 (∑ _C : PieceSet (Masked.setting ρ W), 0) ρ.hidden (B.bytes (0 : Dig))
    (openSum ρ.t ((0 : Masked.Wraps ρ) k + (cellOf (image 0 0)).wrap)))
theorem picks0_some (k) : ∃ x, picks0 ρ W k = some x := by
  simp only [picks0, ev_each]; exact (ev_steer _ call (fun _ => rfl) ..).imp' _ fun _ => id
theorem box_bind (hw : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths) (g l) (i) (hi : i ∈ S.1 \ W.C) (hl : i ∉ l) :
    (some fun _ => cellOf (image 0 0), boxed ρ W g [made S (l ++ [i])
      (if ∀ j ∈ S.1 \ W.C, j ∈ l ++ [i] then some (picks0 ρ W) else none) []]) ∈
    (fixed (V := fun _ => Out) (fun _ => fine) (Sums.answer C' (.bind 0 i 0) (boxed ρ W g [made S l none []]))).support := by
  have e : update (fun j => if j ∈ l then some fun _ : Fin ρ.K => (0 : Pair) else none) i (some fun _ => 0) =
      fun j => if j ∈ l ++ [i] then some fun _ => 0 else none := by funext j; by_cases e : j = i <;> simp [e]
  simp only [Sums.answer, boxed, List.getElem?_cons_zero, made, Sums.Content.honest, hi, hl, if_false, and_self, if_true]
  refine mem_bind (by rw [fixed_sample]; exact mem_each _ (fun _ => 0) fun _ => zero_mem_sampLaw (samp_zero _ hw)) ?_
  simp only [e, Bool.false_eq_true, not_false_eq_true, true_and, Option.isSome_ite]
  refine mem_ev ?_
  by_cases t : ∀ j ∈ S.1 \ W.C, j ∈ l ++ [i]
  · rw [if_pos t, if_pos t, ev_bind, ev_map]; rfl
  · rw [if_neg t, if_neg t]; rfl
theorem box_sign (hρ : ρ ∈ rows.take 2) (g l f) (i) (hg : i ∈ g) (hl : i ∈ l) (hf : i ∉ f) :
    ∃ r ∈ (fixed (V := fun _ => Out) (fun _ => fine)
      (Sums.answer C' (.sign 0 i fun _ => none) (boxed ρ W g [made S l (some (picks0 ρ W)) f]))).support,
    r.2 = boxed ρ W g [made S l (some (picks0 ρ W)) (f ++ [i])] ∧ ∃ o, r.1 = some o ∧
    ((∀ j ∈ S.1 \ W.C, j ∈ f ++ [i]) → ∀ k, (o k).2.2.isSome) := by
  have e : update (fun j => if j ∈ f then some fun _ : Fin ρ.K => true else none) i (some fun _ => true) =
      fun j => if j ∈ f ++ [i] then some fun _ => true else none := by funext j; by_cases e : j = i <;> simp [e]
  have a : (fun k => ((picks0 ρ W k).map (·.c)).any fun ch => accept ρ.Z ρ.L ρ.lnMZ ch 0 0 ((0 : Fin ρ.K → Fin 64 → B 8) k)) =
      fun _ => true := by
    funext k; obtain ⟨x, hx⟩ := picks0_some (W := W) k; rw [hx]; exact accept_zero ρ hρ _
  simp only [Sums.answer, boxed, List.getElem?_cons_zero, made, hg, hl, hf, if_true, if_false, Option.elim, shareOf_zero]
  refine ⟨_, mem_bind (x := 0) (by rw [fixed_sample]; exact mem_unif _) (mem_ev (ev_pure _ _)), ?_, _, rfl, ?_⟩
  · rw [a, e]; rfl
  · rw [a, e]; intro t k
    obtain ⟨x, hx⟩ := picks0_some (W := W) k
    rw [if_pos ⟨rfl, fun j hj => ⟨fun _ => true, by simp only [t j hj, if_true]; rfl, rfl⟩⟩, hx]; rfl
theorem box_binds (hw : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths) (g) (l l' : List (Fin ρ.n)) (j) (hj : j ∈ S.1 \ W.C) (n : (l ++ l' ++ [j]).Nodup)
    (h : ∀ i ∈ l', i ∈ S.1 \ W.C) : ∃ y, Goes (V := fun _ => Out) (fun _ => fine) (Sums.answer C') (boxed ρ W g [made S l none []]) y
      (boxed ρ W g [made S (l ++ l') none []]) := by
  induction l' generalizing l with
  | nil => rw [List.append_nil]; exact ⟨_, .nil _⟩
  | cons i l' ih =>
    obtain ⟨y, go⟩ := ih (l ++ [i]) (by simpa using n) fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [List.append_assoc] at go
    have b := box_bind C' S hw g l i (h i List.mem_cons_self) fun m =>
      List.disjoint_of_nodup_append (List.Nodup.of_append_left n) m List.mem_cons_self
    rw [if_neg fun t => List.disjoint_of_nodup_append n (by have := t j hj; simp at this ⊢; tauto) List.mem_cons_self] at b
    exact ⟨_, .cons b go⟩
theorem box_signs (hρ : ρ ∈ rows.take 2) (g) (f f' : List (Fin ρ.n)) (n : (f ++ f').Nodup) (h : ∀ i ∈ f', i ∈ g) :
    ∃ y, Goes (V := fun _ => Out) (fun _ => fine) (Sums.answer C') (boxed ρ W g [made S g (some (picks0 ρ W)) f]) y
      (boxed ρ W g [made S g (some (picks0 ρ W)) (f ++ f')]) := by
  induction f' generalizing f with
  | nil => rw [List.append_nil]; exact ⟨_, .nil _⟩
  | cons i f' ih =>
    obtain ⟨y, go⟩ := ih (f ++ [i]) (by simpa using n) fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [List.append_assoc] at go
    obtain ⟨⟨r, s⟩, b, rfl, -⟩ := box_sign C' S hρ g g f i (h i List.mem_cons_self) (h i List.mem_cons_self) fun m =>
      List.disjoint_of_nodup_append n m List.mem_cons_self
    exact ⟨_, .cons b go⟩
theorem box_plays (z : Live.Sign.Zero (Masked.setting ρ W)) (hQ : 0 < W.qS) (hρ : ρ ∈ rows.take 2) (hw : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths)
    (k : Fin ρ.K) (l : List (Fin ρ.n)) (j) (n : (l ++ [j]).Nodup) (h : ∀ i, i ∈ l ++ [j] ↔ i ∉ W.C) (hS : ∀ i ∉ W.C, i ∈ S.1) (weak) :
    ∃ y, Plays (triesMasked ρ W C' weak) y ∧ ∃ m i c o k, ⟨.sign m i c, some o⟩ ∈ y ∧ (o k).2.2.isSome := by
  have mem (i) : i ∈ S.1 \ W.C ↔ i ∈ l ++ [j] := by rw [h, mem_sdiff]; exact ⟨(·.2), fun t => ⟨hS i t, t⟩⟩
  have g₁ := box_loads C' z (fun _ => fine) [] (l ++ [j]) (fun i => (h i).1) n
  have g₂ : Goes (V := fun _ => Out) (fun _ => fine) (Sums.answer C') (boxed ρ W (l ++ [j]) []) [⟨.start S 0, true⟩]
      (boxed ρ W (l ++ [j]) [made S [] none []]) := .cons (mem_ev (by simp +contextual [Sums.answer, boxed, made, hQ, h, -List.mem_append])) (.nil _)
  obtain ⟨_, g₃⟩ := box_binds C' S hw (l ++ [j]) [] l j ((mem j).2 (by simp)) n fun i hi => (mem i).2 (by simp [hi])
  have hj : j ∉ l := fun m => List.disjoint_of_nodup_append n m List.mem_cons_self
  have b := box_bind C' S hw (l ++ [j]) l j ((mem j).2 (by simp)) hj
  rw [if_pos fun i => (mem i).1] at b
  obtain ⟨_, g₄⟩ := box_signs C' S hρ (l ++ [j]) [] l (List.Nodup.of_append_left n) fun i hi => by simp [hi]
  obtain ⟨⟨r, s⟩, b', -, o, rfl, ho⟩ := box_sign C' S hρ (l ++ [j]) (l ++ [j]) l j (by simp) (by simp) hj
  exact ⟨_, plays_of (triesMasked ρ W C' weak) (fun _ => fine) (fun _ => mem_unif (β := Out) _) (box_first C' weak _) (goes_lower
    ((box_key C' z _).append (g₁.append (g₂.append (g₃.append (.cons b (g₄.append (.cons b' (.nil _))))))))),
    0, j, fun _ => none, o, k, by simp, ho (fun i => (mem i).1) k⟩
end M
end Rime.Mldsa87.MaskedForm.Live.Sign
