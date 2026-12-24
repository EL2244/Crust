import Rime.Estimates.Proof.Costs.AskPrf
import Rime.Estimates.Proof.Costs.AskUp
import Rime.Estimates.Repair.Proof.Costs.AskBox
import Rime.Estimates.Repair.Proof.Costs.StepMask
open Common.Hop Rime.Estimates.Costs Rime.Estimates.Repair.Still.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen hiding Profiled readsOf toDealt
open Rime.Estimates.Repair.Still.Keygen.Shape
variable {G : Setting} {T : Signer G} {α β : Type} {C' : PieceSet G} {ld : Party G} {b w : ℕ} {rank : T.Link → ℕ} {κ : ℕ → Bool}
export Rime.Estimates.Costs (spends_then)
def spare (κ : ℕ → Bool) (s : Box' T) : ℕ :=
  (if s.piece = none then 64 * (κ 7).toNat else 0) + if s.group = none then G.n * (G.n * (κ 9).toNat) else 0
def held' (κ : ℕ → Bool) (b w : ℕ) (rank : T.Link → ℕ) (s : Box' T) : ℕ :=
  if s.lost ∨ s.won then 0 else purse b w rank s.log s.links + spare κ s
def Kept (κ : ℕ → Bool) (b w : ℕ) (rank : T.Link → ℕ) (m : ℕ) (s : Box' T) (n : ℕ) : Prop := Costs.Few rank s.links ∧ held' κ b w rank s + m ≤ n
theorem held_le {s s' : Box' T} {d : ℕ} (h : ¬ (s.lost ∨ s.won)) (e : s'.log = s.log ∧ s'.links = s.links) (e' : spare κ s' + d ≤ spare κ s) :
    held' κ b w rank s' + d ≤ held' κ b w rank s := by
  unfold held'; rw [if_neg h, e.1, e.2]; split_ifs <;> omega
export Rime.Estimates.Costs (asksF)
theorem serves_uses (lv : ℕ) (s : Box' T) (i k) (x : Ask G T.P) : Law.Calls (usesF κ) (serves C' lv s i k x) (asksF κ x).toNat := by
  cases x <;> simp only [serves]
  case h => exact calls_call _ le_rfl
  case f => exact calls_call _ le_rfl
  case own => exact Shape.calls_map (one_own ..)
  case pair => split; exacts [Shape.calls_map (one_both ..), trivial]
theorem name_uses (lv : ℕ) (s : Box' T) (gid vs) : Shape.Few (usesF κ) (if s.group = none then G.n * (G.n * (κ 9).toNat) else 0)
    (act C' ld lv s (.name gid vs)) := by
  rw [act]
  refine few_then (no_got _) fun _ => few_then (no_got _) fun _ => ?_
  by_cases e : s.group = none
  · rw [if_pos e]
    refine few_then (no_must _) fun _ => few_then (no_settled _) fun _ =>
      few_first (few_list Costs.len_parties fun i => few_ite (fun _ => few_then (no_got _) fun a => few_then (few_discard (no_star ..)) fun _ =>
        few_first (few_lift ?_) fun _ => trivial) fun _ => trivial) fun _ => few_then (no_must _) fun _ => trivial
    exact Law.calls_mono (calls_via (k := 1) (noise_marked (c := asksF κ) (h := 0) (d := (κ 9).toNat) _ _ i le_rfl (fun _ => le_rfl)
      fun _ _ => le_rfl) fun x => by simpa using serves_uses lv s i a.2 x) (by omega)
  · rw [if_neg e]
    dsimp only; rw [must, if_neg fun u => e u.1]; trivial
theorem name_sets (lv : ℕ) (s : Box' T) (gid vs) : Gives (fun r => r.2.group ≠ none) (act C' ld lv s (.name gid vs)) := by
  rw [act]
  exact gives_any fun _ => gives_any fun _ => gives_any fun _ => gives_any fun _ => gives_any fun _ => gives_any fun _ => gives_pure nofun
variable (st : ∀ g a room x l, Settles (asksF κ) room b w (rank l) (T.step g a room x l) (rank ·.2.1) (·.2.2))
include st
theorem request_pays (lv : ℕ) (s : Box' T) (m : ℕ) (i : Costs.Few rank s.links) (h : ¬ (s.lost ∨ s.won)) (j l free y) :
    Law.Spends (usesF κ) (act C' ld lv s (.request j l free y)).run (0 + held' κ b w rank s + m) fun z n =>
      Kept κ b w rank m ((z.map Prod.snd).getD { s with lost := true }) n := by
  have gone : held' κ b w rank { s with lost := true } = 0 := if_pos (.inl rfl)
  have stop : Kept κ b w rank m { s with lost := true } (0 + held' κ b w rank s + m) := ⟨i, by omega⟩
  rw [act]
  refine spends_then (fun _ _ _ u v => ⟨u.1, u.2.trans v⟩) stop (no_got _) fun g =>
    spends_then (fun _ _ _ u v => ⟨u.1, u.2.trans v⟩) stop (no_got _) fun ⟨E, k⟩ =>
      spends_then (fun _ _ _ u v => ⟨u.1, u.2.trans v⟩) stop (no_must _) fun _ =>
        spends_then (fun _ _ _ u v => ⟨u.1, u.2.trans v⟩) stop (no_settled _) fun _ => ?_
  have := settle (c := usesF κ) (link := fun z : Option (T.Rep y) × T.Link × List (Note G) => z.2.1) (notes := (·.2.2))
    (log := s.log) (gid := g.gid) (free := free) (k := (j, l)) (i := j) (fun _ => 0) i (spare κ s + m)
    (Settles.via (r := serves C' lv s j k) (serves_uses lv s j k) (st g ⟨j, 0, E⟩ _ y _))
  refine Law.spends_bind.2 (Law.spends_bind.2 (Pass.spends_up this (by simp only [held', if_neg h]; omega) fun z _ n u v => ?_))
  rw [Nat.add_zero] at u
  show Kept κ b w rank m { s with links := update s.links (j, l) z.2.1, log := z.2.2.map (j, ·) ++ s.log } n
  refine ⟨by convert u.1, le_trans ?_ (u.2.trans (Nat.le.intro v))⟩
  simp only [held', spare, if_neg h, ← Nat.add_assoc]
  exact le_of_eq (by congr!)
theorem refuse_pays (lv : ℕ) (x : Keygen.Op T) (hx : isTries x = false) (s : Box' T) (m : ℕ) (i : Costs.Few rank s.links) :
    Law.Spends (usesF κ) (refuse C' ld lv s x) (0 + held' κ b w rank s + m) fun r j =>
      Costs.Few rank r.2.links ∧ held' κ b w rank r.2 + m ≤ j := by
  unfold refuse; split_ifs with h
  · exact ⟨i, by show held' κ b w rank s + m ≤ _; omega⟩
  have gone : held' κ b w rank { s with lost := true } = 0 := if_pos (.inl rfl)
  refine Law.spends_map.2 ?_
  by_cases e' : isName x = false
  swap
  · cases x <;> first | exact absurd rfl e' | skip
    rename_i gid vs
    have v : (if s.group = none then G.n * (G.n * (κ 9).toNat) else 0) ≤ held' κ b w rank s := by simp only [held', if_neg h, spare]; omega
    refine Pass.spends_up (spends_and (spends_of (name_uses (κ := κ) lv s gid vs) (act_frame C' ld lv s _)) (name_sets lv s gid vs))
      (by omega) fun y _ _ u l => ?_
    cases y with
    | none => exact ⟨i, by show held' κ b w rank { s with lost := true } + m ≤ _; omega⟩
    | some y =>
      obtain ⟨-, u₂, u₃, -⟩ := u.1 y rfl
      have u₂ := u₂.resolve_left nofun
      have := held_le (κ := κ) (b := b) (w := w) (rank := rank) (d := if s.group = none then G.n * (G.n * (κ 9).toNat) else 0) h u₂
        (by simp only [spare, u₃.resolve_left nofun, if_neg (u.2 y rfl)]; omega)
      exact ⟨show Costs.Few rank y.2.links from u₂.2 ▸ i, by show held' κ b w rank y.2 + m ≤ _; omega⟩
  by_cases e : isRequest x = false
  · refine Pass.spends_up (spends_of (act_uses C' ld lv s x e e') (act_frame C' ld lv s x)) (by omega) fun y _ _ u l => ?_
    cases y with
    | none => exact ⟨i, by show held' κ b w rank { s with lost := true } + m ≤ _; omega⟩
    | some y =>
      obtain ⟨-, u₂, u₃, u₄⟩ := u y rfl
      have u₂ := u₂.resolve_left (by simp [e])
      have := held_le (κ := κ) (b := b) (w := w) (rank := rank) (d := 0) h u₂
        (by simp only [spare, u₃.resolve_left (by simp [hx]), u₄.resolve_left (by simp [e'])]; omega)
      exact ⟨show Costs.Few rank y.2.links from u₂.2 ▸ i, by show held' κ b w rank y.2 + m ≤ _; omega⟩
  · cases x <;> first | exact absurd rfl e | skip
    rename_i j l free y
    exact request_pays st lv s m i h j l free y
omit st in
theorem random_uses (z : Ora T ⊕ Cell G) : Law.Calls (onBelow fun x => κ (purpose x.2)) (toRandom z) (usesF κ z).toNat := by
  unfold toRandom; split
  · split; exacts [calls_call _ le_rfl, calls_call _ (Nat.zero_le _)]
  · split; exacts [calls_call _ le_rfl, calls_call _ (Nat.zero_le _)]
  · exact calls_call _ (Nat.zero_le _)
omit st in
theorem side_none {Q : Type} {R : Q → Type} (c : Q → Bool) (p : Low T α) : Law.Calls (onBelow c) (kemSide (R := R) p) 0 :=
  calls_via (k := 0) (Shape.calls_none p) fun _ => calls_call _ le_rfl
omit st in
theorem tries_few {Z : Type} {V : Z → Type} {c : Z → Bool} {lab : Fin 64 → Prog Z V Dig} {str : Dig → Prog Z V Strings} {e : ℕ}
    (h : ∀ r, Law.Calls c (lab r) 0) (h' : ∀ x, Law.Calls c (str x) e) (l used) :
    Shape.Few c (l.length * e) (triesBy (G := G) lab str l used) := by
  induction l generalizing used with
  | nil => trivial
  | cons r l ih =>
    refine few_then (few_lift (h r)) fun x => few_ite (fun _ => trivial) fun _ =>
      (few_bind (m := l.length * e) (few_lift (h' x)) fun y => ?_).mono (by simp [Nat.add_mul]; omega)
    split
    exacts [trivial, few_ite (fun _ => trivial) fun _ => ih _]
theorem prf_pays : Pays (prfAnswer (T := T) C' ld) (fun _ => false) (onBelow fun x => κ (purpose x.2)) (Costs.Few rank ·.links) (held' κ b w rank) := fun x s m i => by
  show Law.Spends _ _ (0 + held' κ b w rank s + m) _
  have k (y : Keygen.Op T) (e : isTries y = false) := (spends_via random_uses (refuse_pays (C' := C') (ld := ld) st 10 y e s m i) le_rfl).imp
    (P' := fun r j => Costs.Few rank r.2.links ∧ held' κ b w rank r.2 + m ≤ j) fun _ _ ⟨_, u, l⟩ => ⟨u.1, u.2.trans l⟩
  cases x
  case pub z =>
    have : Law.Spends (usesF κ) (Still.Keygen.answer C' ld 10 (.pub z) s) (held' κ b w rank s + m) fun r j => Kept κ b w rank m r.2 j :=
      Law.spends_map.2 (Law.spends_of_calls (no_ask' ld 10 s z) (Nat.zero_le _) fun _ _ l => ⟨i, l⟩)
    exact (spends_via random_uses this (by omega)).imp fun _ _ ⟨_, u, l⟩ => ⟨u.1, u.2.trans l⟩
  case tries =>
    rw [prfAnswer]
    have gone : held' κ b w rank { s with lost := true } = 0 := if_pos (.inl rfl)
    unfold triesWith; split_ifs with h
    · exact ⟨i, by show held' κ b w rank s + m ≤ _; omega⟩
    split
    · rename_i e _ _
      have v : 64 * (κ 7).toNat ≤ held' κ b w rank s := by simp only [held', if_neg h, spare, e, if_true]; omega
      refine Law.spends_map.2 (Law.spends_of_calls (tries_few (e := (κ 7).toNat) (fun _ => side_none _ _) (fun _ => calls_call _ le_rfl) _ _)
        (by simp only [List.length_finRange]; omega) fun y j l => ?_)
      simp only [List.length_finRange] at l
      cases y with
      | none => exact ⟨i, by show held' κ b w rank { s with lost := true } + m ≤ _; omega⟩
      | some y =>
        have := held_le (κ := κ) (b := b) (w := w) (rank := rank) (s' := { s with piece := some y }) (d := 64 * (κ 7).toNat) h ⟨rfl, rfl⟩
          (by simp [spare, e]; omega)
        exact ⟨i, by show held' κ b w rank { s with piece := some y } + m ≤ _; omega⟩
    · exact ⟨i, by show held' κ b w rank { s with lost := true } + m ≤ _; omega⟩
  all_goals exact k _ rfl
theorem uses_of (e : rank T.empty = 0) (c C' ld r) :
    Within (fun A => (toPrf T c C' ld).run ((Still.Keygen.upper C' ld T r).run A)) (fun x => κ (purpose x.2))
      (b * G.W.qOff + w * G.W.qC + (64 * (κ 7).toNat + G.n * (G.n * (κ 9).toNat))) := fun A y => by
  have ids j : Law.Calls (fun _ => false) ((Still.Keygen.upper C' ld T r).run A j) 0 := Shape.calls_none _
  simpa using run_pays (toPrf T c C' ld) (a := fun _ => false) (c := fun x => κ (purpose x.2))
    (n₀ := b * G.W.qOff + w * G.W.qC + (64 * (κ 7).toNat + G.n * (G.n * (κ 9).toNat)))
    (fun _ _ _ => ⟨(few_start e).1, by simp only [held', purse_start e]; simp [spare]⟩) (prf_pays st)
    (fun _ _ _ => Law.calls_mono (side_none _ _) (Nat.zero_le _)) ids y
export Rime.Estimates.Costs (key_uses)
omit st in
theorem prfs : Prfs := fun ρ W c C' ld r s => by
  let κ (k : ℕ) := decide (k ∈ s); let a (k : ℕ) := (κ k).toNat
  have m : Marks (ρ := ρ) (W := W) (asksF κ) 0 a := ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
  suffices h : _ from ⟨h, fun i A y => key_uses (G := Masked.setting ρ W) (κ := κ) (h A) i y⟩
  intro A y
  have e₀ : (Keygen.upper C' ld (Masked.signer ρ W) r).run A =
      (Still.Keygen.upper C' ld (Masked.signer ρ W) r).run ((Moves.toStill _).run A) := composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  show Law.Calls _ ((toPrf _ c C' ld).run ((Keygen.upper C' ld (Masked.signer ρ W) r).run A) y) _
  rw [e₀]
  refine Law.calls_mono (uses_of (T := Masked.signer ρ W) (κ := κ) (rank := owes _ _ _) (fun g x room =>
    maskedSettles ρ W g x room _ _ _ _ _ _ (mark_offer m) (mark_step m g x room)) rfl c C' ld r _ y) ?_
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset (Finset.inter_subset_right (s₁ := {2, 3, 4, 5, 7, 9})))
  have e (k : ℕ) : (if k ∈ s then uses ρ W k else 0) = a k * uses ρ W k := by simp only [a, κ]; split_ifs with h <;> simp [h]
  rw [← Finset.sum_ite_mem]
  simp only [e]
  simp [uses]
  ring
end Rime.Estimates.Repair.Costs
