import Rime.Proof.Adaptive.Cost
import Rime.Proof.Adaptive.CostFaces
import Rime.Proof.Adaptive.LiftTree
import Rime.Reasons.Proof.Base
import Rime.Reasons.Statement.Shake.Claims
open Common.Hop Rime.Model Rime.Model.Adaptive Rime.Reasons
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Rime.Shake.Reasons
open Classical Finset Function Shared.Games Shared.GamesRime Common Quantum Rime.Keygen
open Rime.Model.Hosted (pointwise_one plain_kept tree_shadow)
open Rime.Model.Adaptive.Cost (serve_calls up_calls aside_up perStep full_thirty)
open Rime.Model.Adaptive.Lifting (under_bare under_skel under_live)
open Rime.Reasons (Why part cost_firstOf cost_last cost_attempt cost_orSay cost_naming cost_unnamed cost_loadWhy)
variable {ρ : Row} {W : World ρ.n} {σ α β : Type} {C : Whole.Coding (signer ρ W)} {S : Coded C.L W.identity.VK σ} {c n m : ℕ}

def Few (n : ℕ) (p : Step C α) : Prop := Law.Calls (fun _ => true) p.run n
theorem Few.up {u : Y (signer ρ W) α} (h : Cost n u) : Few (30 * n) (Shake.up C u) :=
  calls_via (k := 30) h fun z => by simpa using full_thirty C z
theorem Few.bind {p : Step C α} {f : α → Step C β} (h : Few n p) (h' : ∀ a, Few m (f a)) : Few (n + m) (p >>= f) := calls_optionBind h h'
theorem Few.lift {p : Code C.L α} (h : Law.Calls (fun _ => true) p n) : Few n (OptionT.lift p : Step C α) :=
  calls_add (m := 0) h fun _ => trivial
theorem Few.mono {p : Step C α} (h : Few n p) (l : n ≤ m) : Few m p := Law.calls_mono h l
theorem few_passes (ok : S.Ok c) (vk s d x) : Few c (passes C S vk s d x) :=
  (Few.bind (.lift (ok.costs.2.2 ..)) fun _ => .up (cost_test _)).mono (by omega)
theorem few_roundWhy (ok : S.Ok c) (p i) {k} (hk : ∀ a y, Cost (2 * (setting ρ W).width + 1) (k a y)) (a : Run ρ W σ) (r) :
    Few (30 * (50 * ((setting ρ W).width + 1) ^ 2) + ρ.n * c) (roundWhy C S p i k a r) := by
  have n : ρ.n ≤ (setting ρ W).width := Nat.le_add_right ..
  rcases a with ⟨_, _, vw, e₁, mine⟩ | a
  · cases r <;> try exact trivial
    rename_i e
    have one (v : Fin ρ.n → Option Unit) : Cost (2 * (setting ρ W).width) (firstOf [
        orSay .coordinator (test (e i = mine)), unnamed (parties _) fun j => need (v j),
        naming (parties _) fun j => test (W.kem.valid (e j).1.ek),
        naming (parties _) fun j => do test ((← H (.coin (← H (.description p)) j (e j).1.coin)) = (e₁ j).coin)] (pure .nobody)) := by
      apply Cost.mono
      repeat' first
        | with_reducible first
          | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
          | exact cost_need _ | exact cost_view .. | exact cost_loadWhy ..
          | exact len_parties | apply Cost.bind | apply Cost.ite | apply Cost.map | apply Cost.elim
          | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | apply cost_unnamed | intro _
        | split | dsimp only
      dsimp only [setting] at *; omega
    have two (j : Fin ρ.n) : Few (30 * 2 + c) (up C (roundDigest vw j (e j).1) >>= (passes C S (p.keys j) "round" · (e j).2)) :=
      Few.bind (.up (u := roundDigest vw j (e j).1) (n := 2) (Cost.bind (cost_H (.entry (.two (e j).1))) fun a =>
        cost_H (.round vw 2 (number (G := setting ρ W) j) a))) fun _ => few_passes ok ..
    refine (Few.bind (.lift (Hop.calls_each two)) fun v => .up (one v)).mono ?_
    nlinarith [Nat.zero_le (setting ρ W).width]
  · show Few _ ((unsigned r).elim _ _)
    cases unsigned r
    · trivial
    · refine (Few.up (Cost.bind (hk ..) fun _ => cost_roundWhy ..)).mono ?_
      nlinarith [Nat.zero_le (setting ρ W).width, Nat.zero_le (ρ.n * c)]
theorem cost_recoverWhy (i) (r : Rec ρ W σ) (b) : Cost (66 * (setting ρ W).width + 3) (recoverWhy i r b) := by
  unfold recoverWhy
  apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_view .. | exact cost_loadWhy ..
      | exact len_parties | apply Cost.bind | apply Cost.ite | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | intro _
    | split | dsimp only
  dsimp only [setting] at *; omega
theorem few_whyFrom (ok : S.Ok c) (d) (y : Move ρ W σ) (s) :
    Few (30 * (50 * ((setting ρ W).width + 1) ^ 2) + ρ.n * c) (whyFrom C S d y s) := by
  unfold whyFrom
  split
  · trivial
  cases y
  · trivial
  · exact (Few.up (cost_why ..)).mono (by omega)
  · refine (Few.bind (.up (cost_need _)) fun p => Few.bind (.up (cost_need _)) fun ⟨j, _⟩ => Few.bind (.up (cost_need _)) fun a =>
      Few.bind (.up (cost_test _)) fun _ => few_roundWhy ok p j (cost_spiltKeys d j) a _).mono (by omega)
  · refine (Few.bind (.up (cost_need _)) fun p => Few.bind (.up (cost_test _)) fun _ =>
      Few.bind (.lift (Few.up (Cost.bind (cost_test _) fun _ => .pure0 _))) fun _ => .up (cost_recoverWhy ..)).mono ?_
    nlinarith [Nat.zero_le (setting ρ W).width, Nat.zero_le (ρ.n * c)]
  · exact (Few.up (cost_why ..)).mono (by omega)
  · exact (Few.up (cost_why ..)).mono (by omega)
theorem cost_after (p) (a : Run ρ W σ) (r m) : Cost ((setting ρ W).width + 2) (after p a r m) := by
  unfold after
  split <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_view .. | exact cost_loadWhy ..
      | exact len_parties | apply Cost.bind | apply Cost.ite | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | intro _
    | split | dsimp only
  all_goals (dsimp only [setting] at *; omega)
theorem cost_track (y : Move ρ W σ) (r s) : Cost ((setting ρ W).width + 3) (track y r s) := by
  cases y <;> simp only [track, named] <;> (try exact .fail) <;> apply Cost.mono
  repeat' first
    | with_reducible first
      | exact Cost.pure0 _ | exact Cost.fail0 | exact Cost.pure _ | exact Cost.fail | exact cost_H _ | exact cost_expand _ | exact cost_test _
      | exact cost_need _ | exact cost_view .. | exact cost_loadWhy .. | exact cost_after .. | exact _root_.Rime.Reasons.cost_track ..
      | exact len_parties | apply Cost.bind | apply Cost.ite | apply Cost.map | apply Cost.elim
      | apply cost_firstOf | apply cost_last | apply cost_attempt | apply cost_orSay | apply cost_naming | intro _
    | split | dsimp only
  all_goals (dsimp only [setting] at *; omega)

abbrev each' (W : World ρ.n) (c : ℕ) : ℕ := 30 * work (setting ρ W) (Share.work ρ) + ρ.n * c
section
variable {k : Hash ⊕ Move ρ W σ → Bool} {a b : Bool} (ha : ∀ o, k (.inl o) = a) (hb : ∀ y, k (.inr y) = b)
include ha in
theorem here_calls {D : Type} {p : Code C.L β} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls k (here (D := D) p) (a.toNat * n) :=
  calls_via (k := a.toNat) h fun o => calls_call _ (by rw [ha]; simp)
include ha hb in
theorem explains_calls (ok : S.Ok c) (y : Move ρ W σ) (s : State ρ W σ) :
    Law.Calls k (explains C S (.inr y) s) (a.toNat * each' W c + b.toNat) := by
  have le : 30 * (50 * ((setting ρ W).width + 1) ^ 2) + ρ.n * c + 30 * ((setting ρ W).width + 3) ≤ each' W c := by
    unfold each' work; nlinarith [Nat.zero_le (setting ρ W).width]
  refine calls_le (n := b.toNat) (calls_call _ (by rw [hb])) (fun r => calls_add
    (calls_ite (here_calls ha (few_whyFrom ok r.2 y s)) (calls_pure _)) fun _ =>
      Law.calls_map.2 (here_calls ha (Few.up (cost_track y r.1 s)))) ?_
  rw [← mul_add, add_comm]
  gcongr
end
variable (C S) in
def layer (α : Type) : Layer (Model.Keys ρ W) (Replies ρ W σ C.L (Option Why)) α (Model.Keys ρ W) (Replies ρ W σ C.L ShownValues) α where
  σ := State ρ W σ
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, opened vk)
  host y s := Cost.up (explains C S y s)
  last f _ := pure f
theorem layer_run (A : Player ρ W σ C.L (Option Why) α) : (layer C S α).run A = explain C S A := funext fun vk => by
  rw [← aside_up (layer C S α).ν (explain C S A vk)]
  refine congrArg (aside _) ?_
  unfold explain Cost.up
  rw [Hop.via_map, Hop.via_serve]
  rfl
theorem layer_profile : (layer C S α).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
theorem counts (ok : S.Ok c) {k : Hash ⊕ Move ρ W σ → Bool} {a b : Bool} (ha : ∀ o, k (.inl o) = a) (hb : ∀ y, k (.inr y) = b) :
    (∀ y s, Sum.isLeft y → Law.Calls k (explains C S y s) a.toNat) ∧
    ∀ y s, ¬ Sum.isLeft y → Law.Calls k (explains C S y s) (a.toNat * each' W c + b.toNat) := by
  constructor <;> rintro (o | y) s u
  exacts [⟨by rw [ha], fun _ => trivial⟩, (nomatch u), (u rfl).elim, explains_calls ha hb ok y s]
theorem costs : Costs := fun ρ W σ C S c ok A N hN => by
  have left := counts ok (k := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) fun _ => rfl
  have right := counts ok (k := (!Sum.isLeft ·)) (a := false) (b := true) (fun _ => rfl) fun _ => rfl
  simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, zero_add] at left right
  refine ⟨fun vk => Law.calls_map.2 (Law.calls_mono (serve_calls right.1 right.2 _ _ 0 N (.inl rfl) (hN _)) (by omega)),
    fun q hq vk => Law.calls_map.2 (Law.calls_mono (serve_calls left.1 left.2 _ _ q N (.inr (hq _)) (hN _)) ?_), fun v hv => ?_⟩
  · show _ ≤ q + each' W c * (N + 2)
    rw [mul_add]; omega
  · have s : (layer C S (Output ρ W σ)).Steps Sum.isLeft (onBelow Sum.isLeft) (fun _ => True) (each' W c) :=
      ⟨fun _ => trivial, fun y k h _ => Law.spends_of_calls (up_calls (left.2 y k h)) le_rfl fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    have o := (Pass.owns _ _ _ _ _ _ _ _ (layer C S (Output ρ W σ)) Sum.isLeft (onBelow Sum.isLeft) A N hN).1 _ _ s
    rw [← layer_run]
    exact Pass.bounds_layer (L := layer C S (Output ρ W σ)) (opened fun _ => none) layer_profile o hv
theorem lifts : Lifts := fun ρ W σ C S c ok => by
  have one : ∀ y s, Sum.isLeft y → ∃ z, ∃ m : Replies ρ W σ C.L ShownValues z → Replies ρ W σ C.L (Option Why) y,
      Sum.isLeft z ∧ explains C S y s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s u
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases u]
  have left := counts ok (k := Sum.isLeft) (a := true) (b := false) (fun _ => rfl) fun _ => rfl
  have right := counts ok (k := (!Sum.isLeft ·)) (a := false) (b := true) (fun _ => rfl) fun _ => rfl
  simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero, zero_add] at left right
  refine ⟨pointwise_one _ one, fun F q d n cp => ?_⟩
  have plain f s (u : Law.Plain Sum.isLeft f 1) := plain_kept (γ := F.S.V) (o := Sum.isLeft) (o' := Sum.isLeft) _ one f s 1 u
  have le (N) : 1 * n + each' W c * N ≤ n + spent W c N := by
    show _ ≤ n + each' W c * (N + 2)
    rw [mul_add]; omega
  let t (vk : Model.Keys ρ W) := Lifting.under (S := F.S) (explains C S) id (F.tree vk) (opened vk)
  have calls (N) (hN : Sends Sum.isLeft (fun i => (F.tree i).skel) N) (i) : Law.Calls Sum.isLeft (t i).skel (n + spent W c N) :=
    Law.calls_mono (under_skel _ _ left.1 left.2 (fun f s u => (plain f s u).1) _ _ q d n N (cp.2 _) (hN _)) (le N)
  have bare (i) : (t i).Caps (fun _ => false) (Law.Plain Sum.isLeft · 1) q d 0 := under_bare _ _ plain _ _ _ _ _ (cp.2 _)
  refine ⟨funext fun i => tree_shadow .., ⟨cp.1, bare⟩, fun N hN i => ?_, fun N hN => ⟨fun i => ?_,
    ⟨cp.1, fun i => caps_of_skel (bare i) (calls N hN i)⟩, fun enc enc' code u => ⟨u.1, fun i => caps_of_skel (m := 0)
      (o := fun _ => false) (under_bare _ id (fun f s k => ?_) _ _ _ _ _ (u.2 _)) (calls N hN i)⟩⟩⟩
  · exact (under_live _ id left.1 left.2 (fun f s u => (plain f s u).1) _ _ q d n N _ (cp.2 _) (hN _)).mono (le N)
  · exact Law.calls_mono (under_skel _ id right.1 right.2 (fun f s u => (plain f s u).1) _ _ q d n N (cp.2 _) (hN _)) (by omega)
  · obtain ⟨z | y, k, rfl⟩ := k
    · exact ⟨rfl, .inl z, rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
    · cases k
end Rime.Shake.Reasons
