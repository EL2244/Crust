import Nunatak.Engine.Keygen.Statement.Wire
import Common.Tools.Calls
import Common.Tools.Prog
/-! # The asks and calls of `toLink`, and the tags that `toPrfMac` asks -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {Yb : Type} {L : ℕ} (C : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag)
  (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party)

/-- The call asks for the heads. -/
def isHeads : LCall G → Bool | .heads _ => true | _ => false
theorem travel_calls (sid : Str64) (o : Option (Msg G κ)) : (travel C nm sid o).Calls isHeads 0 := by
  unfold travel
  split
  · exact .map ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · trivial
theorem arrive_calls (ρ : Roles) (sid : Str64) (r : ℕ) (j i : Party) (o : Option Bytes) :
    (arrive (κ := κ) C nm ρ sid r j i o).Calls isHeads 1 := by
  rcases o with _ | x
  · trivial
  refine .map ?_
  unfold unwrap
  refine .ite (Prog.Calls.bind_le (a := 0) (b := 1) (.call _) (fun p => ?_) le_rfl) trivial
  dsimp only
  split
  · trivial
  refine Prog.Calls.bind_le (a := 1) (b := 0) (.call _) (fun o => ?_) le_rfl
  split
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
variable {o : Call G κ ⊕ Keygen.Ask G κ (Yb × Link L) → Bool} {e f : ℕ}
theorem foe_calls (he : ∀ x, (o (.inl x)).toNat ≤ e) (n : Note G κ) (l : Str64 × Str32) (r : ℕ) (i w : Party) (x : LCall G) :
    (foe Mac F c n l r i w x).Calls o (e * (isHeads x).toNat) := by
  rcases x with y | y | b
  · trivial
  · trivial
  simp only [foe, expected, isHeads, Bool.toNat_true, mul_one]
  split_ifs
  any_goals trivial
  all_goals
    refine Prog.Calls.bind_le (a := e) (b := 0) ?_ (fun _ => trivial) le_rfl
    first
      | exact .map ((Prog.Calls.call _).mono (he _))
      | (split
         exacts [.map ((Prog.Calls.call _).mono (he _)), trivial])
theorem deliver_calls (hl : ∀ k i, o (.inr (.link k i)) = false) (he : ∀ x, (o (.inl x)).toNat ≤ e)
    (hf : ∀ k i b h, (o (.inr (.deliver k i b h))).toNat ≤ f) (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (honest : Bool)
    (xs : Party → Option Bytes) (N : List (Note G κ)) :
    (layer C nm Mac F c (.inr (.deliver k i bad honest xs)) N).Calls o (e + f) := by
  have link : (askReal (.link k i) : Above G κ (Yb × Link L) _).Calls o 0 := .call_zero (hl k i) 0
  simp only [layer]
  split
  · trivial
  refine .ite trivial (Prog.Calls.bind_le (a := e) (b := f) ?_ (fun y => ?_) le_rfl)
  · unfold input
    refine .ite trivial (Prog.Calls.bind_le link (b := e) (fun l => ?_) (by omega))
    refine Prog.Calls.bind_le (a := e) (b := 0) ?_ (fun _ => trivial) le_rfl
    simpa using Prog.Calls.via (foe_calls Mac F c he _ _ _ _ _) (arrive_calls C nm ..)
  · refine Prog.Calls.bind_le (a := f) (b := 0) ((Prog.Calls.call _).mono (hf ..)) (fun v => ?_) le_rfl
    split
    · trivial
    refine Prog.Calls.bind_le link (b := 0) (fun l => ?_) le_rfl
    refine Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => fun _ => trivial) le_rfl
    simpa using Prog.Calls.via (foe_calls Mac F c he _ _ _ _ _) (travel_calls C nm ..)

/-! ## The tags that the solver against the MAC asks -/

section Tags
variable [Fintype Yb] [Nonempty Yb] (expandA : Rho → Mat)
omit [Fintype Yb] [Nonempty Yb] in
/-- The call asks for a tag. -/
def isTag : LCall G → Bool | .tag _ => true | _ => false
omit [Fintype Yb] [Nonempty Yb] in
/-- The outer call asks for a tag. -/
def asksTag : Call G κ ⊕ MacCall → Bool | .inr (.inr (.inr _)) => true | _ => false
omit [Fintype Yb] [Nonempty Yb] in
theorem travel_tags (sid : Str64) (o : Option (Msg G κ)) : (travel C nm sid o).Calls isTag 1 := by
  unfold travel
  split
  · exact .map ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · trivial
omit [Fintype Yb] [Nonempty Yb] in
theorem arrive_tags (ρ : Roles) (sid : Str64) (r : ℕ) (j i : Party) (o : Option Bytes) :
    (arrive (κ := κ) C nm ρ sid r j i o).Calls isTag 1 := by
  rcases o with _ | x
  · trivial
  refine .map ?_
  unfold unwrap
  refine .ite (Prog.Calls.bind_le (a := 0) (b := 1) (.call _) (fun p => ?_) le_rfl) trivial
  dsimp only
  split
  · trivial
  refine Prog.Calls.bind_le (a := 0) (b := 1) (.call _) (fun o => ?_) le_rfl
  split
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
variable {hid : Str64 → Name → GProg G κ MacCall (MacCall.Reply G Yb L) ((Yb × Link L) × KRec G)}
  (hh : ∀ s x, (hid s x).Calls asksTag 0)
include hh
theorem answer_tags {α : Type} (r : Run G κ (Yb × Link L)) (i : Party) (q : Prog (PCall G κ) PCall.Reply α) (T) :
    (q.serve (answer F c ⟨.uniform, .random, .outer hid⟩ r i) T).Calls asksTag 0 := by
  refine Prog.Calls.serve (k := 0) (m := 0) (fun x T => ?_) (.none q 0) T
  cases x with
  | oracle x => exact .map (.call _)
  | derive p ss s =>
    refine .ite (.map (.map ?_)) trivial
    unfold lookupRec
    split
    exacts [trivial, .map (.sample _ _)]
  | seed p key s => exact .ite (.map (.map (hh _ _))) trivial
  | decaps j ct => simp only [answer]; split <;> trivial
  | _ => trivial
theorem link_tags {α : Type} {tag pad} (ht : ∀ s pl y, (tag s pl y).Calls asksTag 1) (hp : ∀ s pl x, (pad s pl x).Calls asksTag 0)
    (r : Run G κ (Yb × Link L)) (i : Party) (rd : ℕ) (j w : Party) {q : LProg G L α} (hq : q.Calls isTag 1) (T) :
    (q.serve (linkHost Mac F c ⟨.uniform, .random, .outer hid⟩ (.outer tag pad) r i rd j w) T).Calls asksTag
      (if third i j = c then 1 else 0) := by
  rw [← mul_one (ite ..)]
  refine Prog.Calls.serve (fun x T => ?_) hq T
  rcases x with y | y | b
  · by_cases e : third i j = c <;> simp only [linkHost, linkAt, e, if_true, if_false, map_pure]
    exacts [.map (ht ..), trivial]
  · by_cases e : third i j = c <;> simp only [linkHost, linkAt, e, if_true, if_false, map_pure]
    exacts [.map (hp ..), trivial]
  · exact (answer_tags F c hh r i _ T).mono (Nat.zero_le _)
omit hh
theorem mac_tags {B : Adversary G κ Yb} {d : ℕ} (hd : B.Calls (fun x => x matches .inr (.deliver ..)) d) :
    (macPlay C nm Mac F c expandA B).Calls asksTag (2 * d) := by
  have hh (k : ℕ) (s : Str64) (x : Name) : (askMac (G := G) (κ := κ) (Yb := Yb) (L := L) (.inl ((k, s), x))).Calls asksTag 0 := .call _
  refine .map (Prog.Calls.serve (fun x s => ?_) hd _)
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact .map (.call _)
  · exact fun _ _ _ => trivial
  · simp only [host]
    split
    · trivial
    split
    · trivial
    rename_i r _ h
    have n₁ : third i c ≠ c := (by decide : ∀ i c : Party, i ≠ c → third i c ≠ c) _ _ fun e => h (.inl e)
    have lk {α : Type} (r : Run G κ (Yb × Link L)) (rd : ℕ) (j w : Party) {q : LProg G L α} (hq : q.Calls isTag 1) (T) :=
      link_tags Mac F c (hh k) (tag := fun s pl y => askMac (.inr (.inr ((k, s, pl), y))))
        (pad := fun s pl x => askMac (.inr (.inl ((k, s, pl), x)))) (fun _ _ _ => .call _) (fun _ _ _ => .call _) r i rd j w hq T
    refine .map (Prog.Calls.bind_le (a := 1) (b := 1) ?_ (fun y => Prog.Calls.bind_le (a := 0) (b := 1) ?_ (fun z => ?_) le_rfl) le_rfl)
    · refine .ite trivial (Prog.Calls.bind_le (a := 0) (b := 1) ?_ (fun _ => Prog.Calls.bind_le (a := 1) (b := 0) ?_
        (fun _ => trivial) le_rfl) le_rfl)
      exacts [(lk r _ c c (arrive_tags C nm ..) _).mono (if_neg n₁).le, (lk r _ _ _ (arrive_tags C nm ..) _).mono (by split <;> omega)]
    · rcases y with ⟨_ | ib, r'⟩
      exacts [trivial, .map (answer_tags F c (hh k) ..)]
    · rcases z with ⟨_ | x, r'⟩
      · trivial
      refine .map (Prog.Calls.bind_le (a := 0) (b := 1) ?_ (fun _ => Prog.Calls.bind_le (a := 1) (b := 0) ?_
        (fun _ => trivial) le_rfl) le_rfl)
      exacts [(lk _ _ c i (travel_tags C nm ..) _).mono (if_neg n₁).le, (lk _ _ _ _ (travel_tags C nm ..) _).mono (by split <;> omega)]
  · trivial
  · refine .map ?_
    simp only [Keygen.host]
    split
    · trivial
    split_ifs
    exacts [trivial, Prog.Calls.bind_le (a := 0) (b := 0) (.map (hh _ _ _)) (fun _ => trivial) le_rfl, trivial]
  · trivial
theorem toPrfMac_tags {B : Adversary G κ Yb} {d : ℕ} (hd : B.Calls (fun x => x matches .inr (.deliver ..)) d) :
    (toPrfMac C nm Mac F c expandA B).Calls Sum.isRight (2 * d) := by
  rw [← one_mul (2 * d), ← one_mul (1 * (2 * d))]
  refine .map (Prog.Calls.serve (o := Sum.isLeft) (fun x T => ?_) (Prog.Calls.via ?_ (mac_tags C nm Mac F c expandA hd)) _)
  · rcases x with x | x
    · exact .map (.call_one _)
    · simp only [keeps]
      split
      exacts [trivial, .map (.sample _ _)]
  · rintro (x | x | x | x) <;> exact .call _
end Tags

theorem counts : Counts := by
  intro G κ Yb _ _ L C nm Mac F expandA c B n d q hn hd hq
  refine ⟨.map ?_, .map ?_, .map ?_, toPrfMac_tags C nm Mac F c expandA hd⟩
  · rw [← one_mul n]
    refine Prog.Calls.serve (fun x N => ?_) hn _
    rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
    · exact .map (.call _)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact deliver_calls C nm Mac F c (e := 0) (f := 0) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) ..
    all_goals exact .map (.call _)
  · rw [← one_mul d]
    refine Prog.Calls.serve (fun x N => ?_) hd _
    rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
    · exact .map (.call _)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact deliver_calls C nm Mac F c (e := 0) (f := 1) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) ..
    all_goals exact .map (.call _)
  · have := Prog.Calls.serve_sum (o' := Sum.isLeft) (h := layer C nm Mac F c) (Finset.univ : Finset Bool)
      (fun b x => if b then x.isLeft else x matches .inr (.deliver ..)) (fun _ => 1) (fun x N => ?_)
      (m := fun b => if b then q else d) (p := B) (fun b _ => by cases b; exacts [hd, hq]) []
    · simpa using this
    rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
    · exact .map ((Prog.Calls.call _).mono (by simp))
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · exact (deliver_calls C nm Mac F c (e := 1) (f := 0) (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) ..).mono
        (by simp)
    all_goals exact .map (.call_zero rfl _)

end Nunatak.Engine.Keygen.Wire
