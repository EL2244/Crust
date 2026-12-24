import Rime.Proof.Costs.AskServe
import Rime.Proof.Costs.AskSpec
import Rime.Proof.Costs.StepMask
import Rime.Proof.Costs.StepMsis
import Rime.Proof.Costs.StepOpen
open Common.Hop Rime.Keygen
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shape
variable {G : Setting} {T : Signer G} {α β : Type} {C' : PieceSet G} {ld : Party G} {b w : ℕ} {rank : T.Link → ℕ}
theorem spends_then {Q : Type} {R : Q → Type} {c : Q → Bool} {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {n : ℕ}
    {P : Option β → ℕ → Prop} (up : ∀ y j j', P y j → j ≤ j' → P y j') (e : P none n) (h : Shape.Few c 0 p)
    (h' : ∀ a, Law.Spends c (f a).run n P) : Law.Spends c (p >>= f).run n P :=
  Law.spends_bind.2 (Law.spends_of_calls h (Nat.zero_le _) fun
    | none, _, l => up _ _ _ e l
    | some a, _, l => Pass.spends_up (h' a) l fun _ _ _ u v => up _ _ _ u (Nat.le.intro v))
def held' (b w : ℕ) (rank : T.Link → ℕ) (s : Box' T) : ℕ :=
  if s.lost ∨ s.won then 0 else purse b w rank s.log s.links + if s.piece = none then 64 else 0
def Kept (b w : ℕ) (rank : T.Link → ℕ) (m : ℕ) (s : Box' T) (n : ℕ) : Prop := Few rank s.links ∧ held' b w rank s + m ≤ n
theorem held_le {s s' : Box' T} (h : ¬ (s.lost ∨ s.won)) (e : s'.log = s.log ∧ s'.links = s.links) (e' : s'.piece = s.piece) :
    held' b w rank s' ≤ held' b w rank s := by
  unfold held'; rw [if_neg h, e.1, e.2, e']; split_ifs <;> omega
def asksF {P : Type} : Ask G P → Bool | .own _ | .pair .. => true | _ => false
theorem serves_uses (lv : ℕ) (s : Box' T) (i k) (x : Ask G T.P) : Law.Calls usesF (serves lv s i k x) (asksF x).toNat := by
  cases x <;> simp only [serves]
  case h => exact calls_call _ le_rfl
  case f => exact calls_call _ le_rfl
  case own => exact Shape.calls_map (one_own ..)
  case pair => split; exacts [Shape.calls_map (one_both ..), trivial]
variable (st : ∀ g a room x l, Settles asksF room b w (rank l) (T.step g a room x l) (rank ·.2.1) (·.2.2))
include st
theorem request_pays (lv : ℕ) (s : Box' T) (m : ℕ) (i : Few rank s.links) (h : ¬ (s.lost ∨ s.won)) (j l free y) :
    Law.Spends usesF (act C' ld lv s (.request j l free y)).run (0 + held' b w rank s + m) fun z n =>
      Kept b w rank m ((z.map Prod.snd).getD { s with lost := true }) n := by
  have gone : held' b w rank { s with lost := true } = 0 := if_pos (.inl rfl)
  have stop : Kept b w rank m { s with lost := true } (0 + held' b w rank s + m) := ⟨i, by omega⟩
  rw [act]
  refine spends_then (fun _ _ _ u v => ⟨u.1, u.2.trans v⟩) stop (no_got _) fun g =>
    spends_then (fun _ _ _ u v => ⟨u.1, u.2.trans v⟩) stop (no_got _) fun ⟨E, k⟩ =>
      spends_then (fun _ _ _ u v => ⟨u.1, u.2.trans v⟩) stop (no_key ..) fun ks => ?_
  have := settle (c := usesF) (link := fun z : Option (T.Rep y) × T.Link × List (Note G) => z.2.1) (notes := (·.2.2))
    (log := s.log) (gid := g.gid) (free := free) (k := (j, l)) (i := j) i ((if s.piece = none then 64 else 0) + m)
    (Settles.via (r := serves lv s j k) (serves_uses lv s j k) (st g ⟨j, ks.2, E⟩ _ y _))
  refine Law.spends_bind.2 (Law.spends_bind.2 (Pass.spends_up this (by simp only [held', if_neg h]; omega) fun z _ n u v => ?_))
  show Kept b w rank m { s with links := update s.links (j, l) z.2.1, log := z.2.2.map (j, ·) ++ s.log } n
  refine ⟨by convert u.1, le_trans ?_ (u.2.trans (Nat.le.intro v))⟩
  simp only [held', if_neg h, ← Nat.add_assoc]
  exact le_of_eq (by congr!)
theorem refuse_pays (lv : ℕ) (x : Keygen.Op T) (hx : isTries x = false) (s : Box' T) (m : ℕ) (i : Few rank s.links) :
    Law.Spends usesF (refuse C' ld lv s x) ((keyIds x).toNat + held' b w rank s + m) fun r j =>
      Few rank r.2.links ∧ held' b w rank r.2 + m ≤ j := by
  unfold refuse; split_ifs with h
  · exact ⟨i, by show held' b w rank s + m ≤ _; omega⟩
  have gone : held' b w rank { s with lost := true } = 0 := if_pos (.inl rfl)
  refine Law.spends_map.2 ?_
  by_cases e : isRequest x = false
  · refine Pass.spends_up (spends_of (act_uses C' ld lv s x e) (act_frame C' ld lv s x)) (by omega) fun y _ _ u l => ?_
    cases y with
    | none => exact ⟨i, by show held' b w rank { s with lost := true } + m ≤ _; omega⟩
    | some y =>
      obtain ⟨-, u₂, u₃⟩ := u y rfl
      have u₂ := u₂.resolve_left (by simp [e]); have := held_le (b := b) (w := w) (rank := rank) h u₂ (u₃.resolve_left (by simp [hx]))
      exact ⟨show Few rank y.2.links from u₂.2 ▸ i, by show held' b w rank y.2 + m ≤ _; omega⟩
  · cases x <;> first | exact absurd rfl e | skip
    rename_i j l free y
    exact request_pays st lv s m i h j l free y
omit st in
theorem random_uses (z : Ora T ⊕ Cell G) : Law.Calls (onBelow fun _ => true) (toRandom z) (usesF z).toNat := by
  unfold toRandom; split
  · split; exacts [calls_one _, calls_one _]
  · split; exacts [calls_one _, calls_one _]
  · exact calls_call _ (Nat.zero_le _)
omit st in
theorem side_none {Q : Type} {R : Q → Type} (c : Q → Bool) (p : Low T α) : Law.Calls (onBelow c) (kemSide (R := R) p) 0 :=
  calls_via (k := 0) (Shape.calls_none p) fun _ => calls_call _ le_rfl
omit st in
theorem tries_calls {Z : Type} {V : Z → Type} {c : Z → Bool} {lab : Fin 64 → Prog Z V Dig} {str : Dig → Prog Z V Strings}
    (h : ∀ r, Law.Calls c (lab r) 0) (h' : ∀ x, Law.Calls c (str x) 1) (l used) : Shape.Few c l.length (triesBy (G := G) lab str l used) := by
  induction l generalizing used with
  | nil => trivial
  | cons r l ih =>
    refine few_then (few_lift (h r)) fun x => few_ite (fun _ => trivial) fun _ => (few_bind (m := l.length) (few_lift (h' x)) fun y => ?_).mono (by simp; omega)
    split
    exacts [trivial, few_ite (fun _ => trivial) fun _ => ih _]
theorem prf_pays : Pays (prfAnswer (T := T) C' ld) keyIds (onBelow fun _ => true) (Few rank ·.links) (held' b w rank) := fun x s m i => by
  have k (y : Keygen.Op T) (e : isTries y = false) := (spends_via random_uses (refuse_pays (C' := C') (ld := ld) st 10 y e s m i) le_rfl).imp
    (P' := fun r j => Few rank r.2.links ∧ held' b w rank r.2 + m ≤ j) fun _ _ ⟨_, u, l⟩ => ⟨u.1, u.2.trans l⟩
  cases x
  case pub z =>
    have : Law.Spends usesF (Keygen.answer C' ld 10 (.pub z) s) (held' b w rank s + m) fun r j => Kept b w rank m r.2 j :=
      Law.spends_map.2 (Law.spends_of_calls (no_ask' C' ld 10 s z) (Nat.zero_le _) fun _ _ l => ⟨i, l⟩)
    exact (spends_via random_uses this (by omega)).imp fun _ _ ⟨_, u, l⟩ => ⟨u.1, u.2.trans l⟩
  case tries =>
    rw [prfAnswer]
    have gone : held' b w rank { s with lost := true } = 0 := if_pos (.inl rfl)
    unfold triesWith; split_ifs with h
    · exact ⟨i, by show held' b w rank s + m ≤ _; omega⟩
    split
    · rename_i e _ _
      have v : held' b w rank s = purse b w rank s.log s.links + 64 := by simp only [held', if_neg h, e, if_true]
      refine Law.spends_map.2 (Law.spends_of_calls (tries_calls (fun _ => side_none _ _) (fun _ => calls_one _) _ _)
        (by simp only [List.length_finRange]; omega) fun y j l => ?_)
      simp only [List.length_finRange] at l
      cases y with
      | none => exact ⟨i, by show held' b w rank { s with lost := true } + m ≤ _; omega⟩
      | some y =>
        have : held' b w rank { s with piece := some y } = purse b w rank s.log s.links := by simp [held', if_neg h]
        exact ⟨i, by show held' b w rank { s with piece := some y } + m ≤ _; omega⟩
    · exact ⟨i, by show held' b w rank { s with lost := true } + m ≤ _; omega⟩
  all_goals exact k _ rfl
theorem uses_of (e : rank T.empty = 0) : Uses T b w := fun c C' ld r i A y => by
  have one := fun j => run_pays (toPrf T c C' ld) (a := keyIds) (c := fun _ => true) (n₀ := b * G.W.qOff + 3 * w * G.W.qC + 64)
    (fun _ _ _ => ⟨(few_start e).1, by simp only [held', purse_start e]; simp⟩) (prf_pays st)
    (fun _ _ _ => Law.calls_mono (side_none _ _) (Nat.zero_le _)) (upper_ids (C' := C') (ld := ld) (r := r) A) j
  have := run_pays (toKey G.W.prf i) (a := fun _ => true) (c := fun _ => true) (Inv := fun _ => True) (Φ := fun _ => 0) (n₀ := 0)
    (fun _ _ _ => ⟨trivial, le_rfl⟩) (fun x s m _ => ?_) (fun _ _ _ => trivial) one y
  · exact Law.calls_mono this (by omega)
  · simp only [toKey]; split_ifs
    exacts [⟨by simp, fun _ => ⟨trivial, by simp⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨trivial, by simp⟩⟩, ⟨trivial, by simp⟩]
omit st in
theorem prfs : Prfs :=
  ⟨fun ℓ W => uses_of (rank := fun l => rankOf l.other) (fun g a room x l => by
      convert (openSettles ℓ W g a room x l).2.2 using 2 with z; cases z <;> rfl) rfl,
    fun ρ W => uses_of (rank := fun l => rankOf l.other) (fun g a room x l => by
      convert (maskedSettles ρ W g a room x l).2.2 using 2 with z; cases z <;> rfl) rfl⟩
end Rime.Costs
