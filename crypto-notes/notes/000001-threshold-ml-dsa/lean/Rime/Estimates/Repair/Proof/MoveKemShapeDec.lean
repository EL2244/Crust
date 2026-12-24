import Rime.Estimates.Repair.Proof.MoveKemShape
import Rime.Estimates.Repair.Proof.OverUp
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Shape
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.Count
open Rime.Estimates.Repair.Keygen (calls_right' calls_congr calls_serveW)
variable {G : Setting} {T : Signer G} [M : Caps] {α β ι : Type}

section
variable {Q : Type} {R : Q → Type}
theorem leaves_up {P : α → Prop} {p : Mid T α} (h : Leaves P p) : Leaves P (up p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => rcases y with x | z <;> exact fun r => ih r (h r)
theorem leaves_elim' {P : α → Prop} {o : Option ι} {p : Prog Q R α} {f : ι → Prog Q R α} (h : Leaves P p)
    (h' : ∀ a, Leaves P (f a)) : Leaves P (o.elim p f) := by
  cases o
  exacts [h, h' _]
theorem leaves_ite {P : α → Prop} {b : Prop} [Decidable b] {p p' : Prog Q R α} (h : Leaves P p) (h' : Leaves P p') :
    Leaves P (if b then p else p') := by
  split_ifs <;> assumption
theorem leaves_map' {P : β → Prop} {P' : α → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves P' p) (hf : ∀ a, P' a → P (f a)) :
    Leaves P (f <$> p) := leaves_bind h fun a ha => hf a ha
theorem spends_calls_leaves {c : Q → Bool} {p : Prog Q R α} {k n : ℕ} {P : α → Prop} (h : Law.Calls c p k) (hl : Leaves P p)
    (l : k ≤ n) : Law.Spends c p n fun a m => P a ∧ n - k ≤ m := by
  induction p generalizing k n with
  | ret a => exact ⟨hl, by omega⟩
  | draw q g ih => exact fun b hb => ih b (h b hb) (hl b) l
  | ask x g ih =>
    exact ⟨h.1.trans l, fun r => (ih r (h.2 r) (hl r) (Nat.sub_le_sub_right l _)).imp fun a m ⟨hp, hm⟩ =>
      ⟨hp, by have := h.1; omega⟩⟩
theorem spends_budget {c : Q → Bool} {p : Prog Q R α} {n n' : ℕ} {P : α → ℕ → Prop} (h : Law.Spends c p n P) (l : n ≤ n')
    (mono : ∀ a m m', m ≤ m' → P a m → P a m') : Law.Spends c p n' P := by
  induction p generalizing n n' with
  | ret a => exact mono a n n' l h
  | draw q g ih => exact fun b hb => ih b (h b hb) l
  | ask x g ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
end

theorem join_takes (s : Over G) (ok : Bool) (h : Home G) (gid : Dig) (i : Party G) : (s.join ok h gid i).takes = s.takes := by
  unfold Over.join; cases ok <;> rfl
theorem keeps_shut (lv : ℕ) (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) {t : ℕ} (e : s.takes = t) :
    Leaves (fun y => y.2.takes = t) (shut (T := T) lv s k gid j secret) := by
  subst e
  unfold shut
  repeat' first
    | exact rfl
    | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
    | dsimp only
theorem keeps_cover (lv : ℕ) (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) {t : ℕ} (e : s.takes = t) :
    Leaves (fun y => y.2.takes = t) (cover' (T := T) lv s k gid q n) := by
  subst e
  unfold cover'
  split
  · repeat' first
      | exact rfl
      | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
      | split
      | dsimp only
  · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (keeps_shut lv s k gid (number q) _ rfl) fun y hy => ?_
    try dsimp only
    split
    · exact hy
    · exact hy
theorem keeps_labour (lv : ℕ) (s : Over G) (hm : Home G) (gid : Dig) (x : Work G) {t : ℕ} (e : s.takes = t) :
    Leaves (fun y => y.2.takes = t) (labour (T := T) lv s hm gid x) := by
  cases x
  · exact leaves_map _ fun _ => e
  · exact leaves_map' (P' := fun y => y.2.takes = t) (keeps_shut lv s _ gid _ _ e) fun _ h => h
  · exact leaves_map _ fun _ => e
theorem keeps_give (lv : ℕ) (s : Over G) (n : ℕ) (hm : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (g k : ℕ) {t : ℕ}
    (e : s.takes = t) : Leaves (fun y => y.2.takes = t) (give (T := T) lv s n hm gid i q ek g k) := by
  subst e
  unfold give
  repeat' first
    | exact rfl
    | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
    | split
    | dsimp only
theorem keeps_checked (lv : ℕ) (s : Over G) (r : RecoveryData G) (no : β) {f : Dig → Over G → Mid T (β × Over G)} {t : ℕ}
    (e : s.takes = t) (hf : ∀ gid s', s'.takes = t → Leaves (fun y => y.2.takes = t) (f gid s')) :
    Leaves (fun y => y.2.takes = t) (checked lv s r no f) := by
  unfold checked
  refine leaves_bind (leaves_true _) fun o _ => ?_
  split
  · split
    · exact e
    · exact hf _ _ e
  · exact e
theorem keeps_act (lv : ℕ) (x : Call T) (hx : (x matches .take ..) = false) (s : Over G) :
    Leaves (fun y => y.2.takes = s.takes) (act lv x s) := by
  cases x
  case take => simp at hx
  case recover i r =>
    dsimp only [act]
    split
    · exact keeps_checked lv s r _ rfl fun gid s' e => leaves_map _ fun _ => (join_takes ..).trans e
    · exact rfl
  case publish k r q =>
    dsimp only [act]
    split
    · exact keeps_checked lv s r _ rfl fun gid s' e => leaves_elim' e fun _ => leaves_map _ fun _ => e
    · exact rfl
  case give n q ek =>
    dsimp only [act]
    split
    · split
      · split
        · exact keeps_give lv _ _ _ _ _ _ _ _ _ rfl
        · exact rfl
      · exact keeps_give lv s _ _ _ _ _ _ _ _ rfl
    · exact rfl
  case reload k r q b =>
    dsimp only [act]
    split
    · refine keeps_checked lv s r _ rfl fun gid s' e => ?_
      split
      · exact e
      · split
        · exact leaves_elim' e fun _ => leaves_map _ fun _ => (join_takes ..).trans e
        · exact leaves_bind (leaves_true _) fun _ _ => leaves_elim' e fun _ => leaves_map _ fun _ => (join_takes ..).trans e
    · exact rfl
  case other hm w wk =>
    dsimp only [act]
    exact leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_ite rfl (keeps_labour lv _ hm _ wk rfl)) rfl
  case name p =>
    dsimp only [act]
    split
    · exact leaves_map _ fun _ => rfl
    · exact rfl
  case away i y =>
    refine leaves_map _ fun _ => ?_
    dsimp only
    split <;> rfl
  all_goals exact leaves_map _ fun _ => rfl

def decs : (Last G ⊕ Still.Call T) ⊕ Spot G → Bool
  | .inl (.inl x) => (x matches .dec ..)
  | _ => false
abbrev pot (s : Over G) : ℕ := G.n * (M.restores - s.takes)
theorem calls_up0 (p : Mid T α) : Law.Calls (decs (T := T)) (up p) 0 :=
  calls_up (calls_congr (c := fun _ => false) (fun y => by cases y <;> rfl) (calls_false p))
theorem spends_ite {Q : Type} {R : Q → Type} {c : Q → Bool} {b : Prop} [Decidable b] {p p' : Prog Q R α} {n : ℕ}
    {P : α → ℕ → Prop} (h : Law.Spends c p n P) (h' : Law.Spends c p' n P) : Law.Spends c (if b then p else p') n P := by
  split_ifs <;> assumption
theorem decs_lastChecked (s : Over G) (r : RecoveryData G) (no : β) {f : Dig → Over G → Top T (β × Over G)} {K : ℕ}
    (hf : ∀ gid s', Law.Calls decs (f gid s') K) : Law.Calls decs (lastChecked s r no f) K := by
  unfold lastChecked
  refine Law.calls_mono (calls_add (n := 0) (m := K) (calls_up0 _) fun o => ?_) (by omega)
  split
  · split
    · exact calls_pure _
    · exact hf _ _
  · exact calls_pure _
theorem keeps_lastChecked (s : Over G) (r : RecoveryData G) (no : β) {f : Dig → Over G → Top T (β × Over G)} {t : ℕ}
    (e : s.takes = t) (hf : ∀ gid s', s'.takes = t → Leaves (fun y => y.2.takes = t) (f gid s')) :
    Leaves (fun y => y.2.takes = t) (lastChecked s r no f) := by
  unfold lastChecked
  refine leaves_bind (leaves_true _) fun o _ => ?_
  split
  · split
    · exact e
    · exact hf _ _ e
  · exact e
theorem decs_lastGive (s : Over G) (n : ℕ) (hm : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (g k : ℕ) {t : ℕ}
    (e : s.takes = t) : Law.Calls decs (lastGive (T := T) s n hm gid i q ek g k) 0 ∧
      Leaves (fun y => y.2.takes = t) (lastGive (T := T) s n hm gid i q ek g k) := by
  subst e
  unfold lastGive
  split
  · dsimp only
    split
    · refine ⟨calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun c => ?_, leaves_bind (leaves_true _) fun c _ => ?_⟩
      · split
        · exact Law.calls_mono (calls_add (n := 0) (m := 0) (calls_up0 _) fun _ => calls_add (n := 0) (m := 0) (calls_up0 _) fun _ =>
            calls_pure _) (by simp)
        · exact calls_pure _
      · split
        · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
          repeat' first | exact rfl | split
        · rfl
    · refine ⟨calls_add (n := 0) (m := 0) (calls_up0 _) fun c => ?_, leaves_bind (leaves_true _) fun c _ => ?_⟩
      · split
        · exact Law.calls_mono (calls_add (n := 0) (m := 0) (calls_up0 _) fun _ => calls_add (n := 0) (m := 0) (calls_up0 _) fun _ =>
            calls_pure _) (by simp)
        · exact calls_pure _
      · split
        · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
          repeat' first | exact rfl | split
        · rfl
  · exact ⟨calls_pure _, rfl⟩
theorem decs_lastAct (x : Call T) (hx : (x matches .take ..) = false) (s : Over G) :
    Law.Calls decs (lastAct x s) 0 ∧ Leaves (fun y => y.2.takes = s.takes) (lastAct x s) := by
  cases x
  case take => simp at hx
  case publish k r q =>
    dsimp only [lastAct]
    split
    · refine ⟨decs_lastChecked s r _ fun gid s' => ?_, keeps_lastChecked s r _ rfl fun gid s' e => ?_⟩
      · refine calls_elim' (calls_pure _) fun l => calls_add (n := 0) (m := 0) (calls_call _ le_rfl) fun o => ?_
        split <;> exact calls_pure _
      · refine leaves_elim' e fun l => leaves_bind (leaves_true _) fun o _ => ?_
        split <;> exact e
    · exact ⟨calls_pure _, rfl⟩
  case give n q ek =>
    dsimp only [lastAct]
    split
    · split
      · split
        · exact decs_lastGive _ _ _ _ _ _ _ _ _ rfl
        · exact ⟨calls_pure _, rfl⟩
      · exact decs_lastGive _ _ _ _ _ _ _ _ _ rfl
    · exact ⟨calls_pure _, rfl⟩
  all_goals exact ⟨calls_up0 _, leaves_up (keeps_act 1 _ rfl s)⟩
theorem dec_take (k : ℕ) (r : RecoveryData G) (q : Party G) (l : List (Party G × Parcel G)) (s : Over G) :
    Law.Spends (decs (T := T)) (lastAct (T := T) (.take k r q l) s) (pot s) fun y m => pot y.2 ≤ m := by
  dsimp only [lastAct]
  refine spends_ite ?_ le_rfl
  unfold lastChecked
  refine Law.spends_bind.2 (Law.spends_of_calls (calls_up0 _) (Nat.zero_le _) fun o m hm => ?_)
  simp only [Nat.sub_zero] at hm
  split
  · split
    · exact hm
    · try dsimp only
      split
      · rename_i cc heq
        have h1 : l.length ≤ G.n ∧ s.takes < M.restores := by
          split at heq
          · rename_i hc; exact hc
          · cases heq
        have e : M.restores - s.takes = (M.restores - (s.takes + 1)) + 1 := by omega
        have hm' : G.n * (M.restores - (s.takes + 1)) + G.n ≤ m := by
          have := hm; simp only [pot] at this; rw [e, Nat.mul_add, Nat.mul_one] at this; exact this
        refine (spends_calls_leaves (k := G.n) (P := fun y => y.2.takes = s.takes + 1) ?_ ?_ (by omega)).imp fun y m' h => ?_
        · refine Law.calls_mono (calls_add (n := 0) (calls_call _ le_rfl) fun _ => calls_add (Law.calls_mono (calls_mapM' fun b _ => ?_)
            (Nat.mul_le_mul ((List.length_filter_le _ _).trans h1.1) (le_refl 1))) fun _ => calls_add (n := 0) (calls_up0 _) fun _ =>
              calls_ite (Law.calls_map.2 (calls_up0 _)) (calls_pure _)) (by omega)
          unfold lastOffers
          refine Law.calls_mono (calls_add (n := 1) (m := 0) (calls_call _ le_rfl) fun o => ?_) (by omega)
          split
          · exact Law.calls_map.2 (calls_up0 _)
          · exact calls_pure _
        · refine leaves_bind (leaves_true _) fun _ _ => ?_
          refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_ite ?_ rfl
          exact leaves_map' (leaves_up (keeps_cover 1 _ k _ q _ rfl)) fun z hz => hz
        · show G.n * (M.restores - y.2.takes) ≤ m'
          rw [h.1]; omega
      · exact hm
  · exact hm
theorem host_dec (x : Call T) (s : Over G) : Law.Spends decs ((lastMoves T).host x s) (pot s) fun y m => pot y.2 ≤ m := by
  have zero {β : Type} {p : Top T (β × Over G)} (h : Law.Calls decs p 0) (hl : Leaves (fun y => y.2.takes = s.takes) p) :
      Law.Spends decs p (pot s) fun y m => pot y.2 ≤ m :=
    (spends_calls_leaves h hl (Nat.zero_le _)).imp fun y m hy => by
      show G.n * (M.restores - y.2.takes) ≤ m
      rw [hy.1]; have := hy.2; simp only [pot] at this; omega
  show Law.Spends decs (if s.lost then _ else _) _ _
  refine spends_ite (zero (Law.calls_map.2 (calls_up0 _)) (leaves_map _ fun _ => rfl)) ?_
  cases hx : (x matches .take ..)
  · exact zero (decs_lastAct x hx s).1 (decs_lastAct x hx s).2
  · cases x <;> simp at hx
    exact dec_take ..
end Rime.Estimates.Repair.Moves.Shape
