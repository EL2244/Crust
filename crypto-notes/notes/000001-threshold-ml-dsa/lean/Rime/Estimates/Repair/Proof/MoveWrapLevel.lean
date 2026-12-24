import Rime.Estimates.Repair.Proof.MoveWrapQuiet
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind asks_via via_congr via_via via_ite via_call)
variable {G : Setting} {T : Signer G} {β : Type} {lv lv' : ℕ}
variable {R : (y : Still.Call T ⊕ Spot G) → Mid T (Two Still.Call.Reply Spot.Ans y)}

theorem checked_congr (h : 1 ≤ lv ↔ 1 ≤ lv') (s : Over G) (r : RecoveryData G) (no : β) (f : Dig → Over G → Mid T (β × Over G)) :
    checked lv s r no f = checked lv' s r no f := by simp only [checked, h]
theorem shut_congr (h : lv = 6 ↔ lv' = 6) (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) :
    (shut lv s k gid j secret : Mid T _) = shut lv' s k gid j secret := by simp only [shut, h]
theorem unshut_congr (h : 6 ≤ lv ↔ 6 ≤ lv') (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (b : Box) (tail : Bytes) :
    (unshut lv s k gid j b tail : Mid T _) = unshut lv' s k gid j b tail := by simp only [unshut, h]
theorem cover_congr (h : lv = 6 ↔ lv' = 6) (h' : 7 ≤ lv ↔ 7 ≤ lv') (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    (cover' lv s k gid q n : Mid T _) = cover' lv' s k gid q n := by simp only [cover', h', shut_congr h]
theorem labour_congr (h : lv = 6 ↔ lv' = 6) (h' : 6 ≤ lv ↔ 6 ≤ lv') (s : Over G) (hm : Home G) (gid : Dig) (x : Work G) :
    (labour lv s hm gid x : Mid T _) = labour lv' s hm gid x := by
  cases x <;> simp only [labour, shut_congr h, unshut_congr h']
structure Alike (lv lv' : ℕ) : Prop where
  (one : 1 ≤ lv ↔ 1 ≤ lv') (six : 6 ≤ lv ↔ 6 ≤ lv') (eq6 : lv = 6 ↔ lv' = 6) (seven : 7 ≤ lv ↔ 7 ≤ lv')

theorem checked_via (hR : Keeps R) (s : Over G) (r : RecoveryData G) (no : β) (f : Dig → Over G → Mid T (β × Over G)) :
    (checked lv s r no f).via R = checked lv s r no fun g s => (f g s).via R := by
  unfold checked
  rw [Hop.via_bind, via_quiet hR (by cases s.params <;> first | trivial | exact asks_text _ _)]
  congr 1; funext o; rcases o with _ | g
  · rfl
  · dsimp only; split_ifs <;> rfl
theorem plain_quiet (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) : Asks Quiet (plain key gid j q ct : Mid T _) :=
  asks_map _ (asks_text _ _)

def unwrap : (y : Still.Call T ⊕ Spot G) → Mid T (Two Still.Call.Reply Spot.Ans y)
  | .inr (.wrap m gid j q ct) => do hash (.wrap (← side (.key m)) gid j q ct)
  | y => call y
theorem keeps_unwrap : Keeps (T := T) unwrap := by
  rintro (x | c) hy
  · rfl
  · cases c <;> first | rfl | exact hy.elim
theorem streamOf_unwrap (o : Sent G) (j : Party G) : (streamOf 3 o j : Mid T _).via unwrap = streamOf 2 o j := by
  simp only [streamOf, show ¬ 4 ≤ 3 by decide, show ¬ 4 ≤ 2 by decide, show ¬ 3 ≤ 2 by decide, le_refl, false_and, if_false,
    if_true, Hop.via_bind, Keygen.via_call, hash, below, side, unwrap, LawfulMonad.bind_assoc]
theorem plain_unwrap (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) :
    (plain key gid j q ct : Mid T _).via unwrap = plain key gid j q ct := via_quiet keeps_unwrap (plain_quiet ..)
theorem give_unwrap (s : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) :
    (give 3 s n h gid i q ek m k : Mid T _).via unwrap = give 2 s n h gid i q ek m k := by
  unfold give
  by_cases hv : G.W.kem.valid ek
  · simp only [hv, if_true, show ¬ 5 ≤ 3 by decide, show ¬ 5 ≤ 2 by decide, false_and, if_false, show 2 ≤ 3 by decide,
      show 2 ≤ 2 by decide, true_and, Hop.via_bind, Hop.via_pure, Keygen.via_ite, Keygen.via_call, streamOf_unwrap, plain_unwrap, side, below, unwrap]
  · simp only [hv, Bool.false_eq_true, if_false]; rfl
theorem offers_unwrap (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    (offers 3 s k gid q dk b : Mid T _).via unwrap = offers 2 s k gid q dk b := by
  simp only [offers, show 2 ≤ 3 by decide, show 2 ≤ 2 by decide, if_true]
  split
  next => simp only [show ¬ 5 ≤ 3 by decide, show ¬ 5 ≤ 2 by decide, false_and, if_false, Hop.via_map, streamOf_unwrap]
  next => simp only [Hop.via_map, plain_unwrap]
theorem pairOf_unwrap (k : ℕ) (gid : Dig) (q : Party G) : (pairOf k gid q : Mid T _).via unwrap = pairOf k gid q :=
  via_quiet keeps_unwrap (asks_pairOf ..)
theorem cover_unwrap (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    (cover' lv s k gid q n : Mid T _).via unwrap = cover' lv s k gid q n := via_quiet keeps_unwrap (asks_cover ..)
variable [M : Caps]
theorem act_alike (h : Alike lv lv') (x : Call T) (hx : ∀ n q ek, x ≠ .give n q ek) (hx' : ∀ k r q l, x ≠ .take k r q l)
    (s : Over G) : act lv x s = act lv' x s := by
  cases x with
  | give n q ek => exact (hx n q ek rfl).elim
  | take k r q l => exact (hx' k r q l rfl).elim
  | recover i r => unfold act; dsimp only; rw [checked_congr h.one]
  | publish k r q => unfold act; dsimp only; rw [checked_congr h.one]
  | reload k r q b => unfold act; dsimp only; rw [checked_congr h.one]; simp only [unshut_congr h.six, h.seven]
  | other hm w y => unfold act; dsimp only; simp only [labour_congr h.eq6 h.six, h.one]
  | _ => rfl
omit M in
theorem asks_ite {c : Prop} [Decidable c] {C : Still.Call T ⊕ Spot G → Prop} {p q : Mid T β} (hp : c → Asks C p)
    (hq : ¬ c → Asks C q) : Asks C (if c then p else q) := by
  by_cases h : c
  · rw [if_pos h]; exact hp h
  · rw [if_neg h]; exact hq h
omit M in
theorem asks_elim {α : Type} {c : Still.Call T ⊕ Spot G → Prop} {o : Option α} {a : Mid T β} {f : α → Mid T β} (ha : Asks c a)
    (hf : ∀ x, Asks c (f x)) : Asks c (o.elim a f) := by cases o; exacts [ha, hf _]
theorem asks_act (x : Call T) (hx : ∀ n q ek, x ≠ .give n q ek) (hx' : ∀ k r q l, x ≠ .take k r q l) (s : Over G) :
    Asks Quiet (act lv x s) := by
  cases x with
  | give n q ek => exact (hx n q ek rfl).elim
  | take k r q l => exact (hx' k r q l rfl).elim
  | ora z => exact asks_map _ (asks_below _)
  | name p => unfold act; dsimp only; split_ifs; exacts [asks_map _ (asks_below _), trivial]
  | start i => exact asks_map _ (asks_below _)
  | step m r => exact asks_map _ (asks_below _)
  | recover i r =>
    unfold act; dsimp only; split_ifs
    · exact asks_checked _ _ fun _ _ => asks_map _ (asks_below _)
    · trivial
  | request n l y => refine asks_map _ ?_; cases s.signers[n]? <;> first | trivial | exact asks_below _
  | away i y => exact asks_map _ (asks_below _)
  | publish k r q =>
    unfold act; dsimp only; split_ifs
    · refine asks_checked _ _ fun g s => ?_
      cases addPair s.pairs (k, g, q) <;> first | trivial | exact asks_map _ (asks_pairOf ..)
    · trivial
  | reload k r q b =>
    unfold act; dsimp only; split
    · refine asks_checked _ _ fun g s => ?_
      split
      · trivial
      · split
        · exact asks_elim trivial fun _ => asks_map _ (asks_below _)
        · exact asks_bind (asks_unshut ..) fun _ => asks_elim trivial fun _ => asks_map _ (asks_below _)
    · trivial
  | other hm w y =>
    unfold act; dsimp only
    exact asks_ite (fun _ => asks_bind (asks_text _ _) fun _ => asks_ite (fun _ => trivial) fun _ => asks_labour ..)
      fun _ => trivial
  | bare k y => refine asks_map _ ?_; split_ifs; exacts [asks_text _ _, trivial]
theorem act_unwrap (x : Call T) (s : Over G) : (act 3 x s).via unwrap = act 2 x s := by
  have al : Alike 3 2 := ⟨by decide, by decide, by decide, by decide⟩
  cases x with
  | give n q ek =>
    unfold act; dsimp only
    split
    · split_ifs
      · split
        · exact give_unwrap ..
        · rfl
      · exact give_unwrap ..
    · rfl
  | take k r q l =>
    unfold act; dsimp only; split
    · rw [checked_via keeps_unwrap, checked_congr al.one]
      congr 1; funext g s'
      split
      next => simp only [Hop.via_bind, pairOf_unwrap, via_mapM, offers_unwrap, Keygen.via_call, below, unwrap, Keygen.via_ite, Hop.via_map,
          cover_unwrap, cover_congr al.eq6 al.seven, Hop.via_pure]
      next => rfl
    · rfl
  | _ =>
    exact (via_quiet keeps_unwrap (asks_act _ (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) s)).trans
      (act_alike al _ (by intro _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) s)
end Rime.Estimates.Repair.Moves
