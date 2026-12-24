import Rime.Estimates.Proof.KeyGeneration.NameTool
import Rime.Estimates.Repair.Proof.MovePlan
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks asks_bind leaves_mono leaves_fmap)
variable {G : Setting} {T : Signer G} {β : Type} {lv : ℕ}

def Gifted (s s' : Over G) : Prop := s'.gifts = s.gifts ∧ s'.sent = s.sent
theorem Gifted.trans {s s' s'' : Over G} (h : Gifted s s') (h' : Gifted s' s'') : Gifted s s'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
theorem leaves_if {P : β → Prop} {c : Prop} [Decidable c] {p q : Mid T β} (hp : c → Leaves P p) (hq : ¬ c → Leaves P q) :
    Leaves P (if c then p else q) := by
  by_cases h : c
  · rw [if_pos h]; exact hp h
  · rw [if_neg h]; exact hq h
theorem leaves_elim {α : Type} {P : β → Prop} {o : Option α} {a : Mid T β} {f : α → Mid T β} (ha : Leaves P a)
    (hf : ∀ x, Leaves P (f x)) : Leaves P (o.elim a f) := by cases o; exacts [ha, hf _]
theorem gifted_join (s : Over G) (ok : Bool) (h : Home G) (gid : Dig) (i : Party G) : Gifted s (s.join ok h gid i) := by
  unfold Over.join; split <;> exact ⟨rfl, rfl⟩
theorem leaves_checked {s : Over G} {r : RecoveryData G} {no : β} {f : Dig → Over G → Mid T (β × Over G)}
    (hf : ∀ g s', Gifted s s' → Leaves (fun y => Gifted s y.2) (f g s')) :
    Leaves (fun y => Gifted s y.2) (checked lv s r no f) := by
  unfold checked
  refine leaves_bind (leaves_true _) fun o _ => ?_
  rcases o with _ | g
  · exact ⟨rfl, rfl⟩
  · exact leaves_if (fun _ => ⟨rfl, rfl⟩) fun _ => hf _ _ ⟨rfl, rfl⟩
theorem leaves_shut (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) :
    Leaves (fun y => Gifted s y.2) (shut lv s k gid j secret : Mid T _) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩
theorem leaves_cover (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    Leaves (fun y => Gifted s y.2) (cover' lv s k gid q n : Mid T _) := by
  unfold cover'; split_ifs
  · dsimp only; split <;> exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl⟩
  · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_shut _ _ _ _ _) fun y hy => ?_
    dsimp only; split <;> exact hy
theorem leaves_labour (s : Over G) (h : Home G) (gid : Dig) (x : Work G) :
    Leaves (fun y => Gifted s y.2) (labour lv s h gid x : Mid T _) := by
  cases x with
  | mend y => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | shut j secret => exact leaves_fmap (leaves_shut _ _ _ _ _)
  | unshut j b tail => exact leaves_map _ fun _ => ⟨rfl, rfl⟩

variable [M : Caps]
structure Small (s : Over G) : Prop where (len : s.gifts.length ≤ M.messages) (sent : ∀ o ∈ s.sent, o.m < M.messages)
theorem Small.of {s s' : Over G} (h : Small s) (g : Gifted s s') : Small s' := ⟨g.1 ▸ h.len, g.2 ▸ h.sent⟩
theorem act_gifted (x : Call T) (hx : ∀ n q ek, x ≠ .give n q ek) (s : Over G) :
    Leaves (fun y => Gifted s y.2) (act lv x s) := by
  cases x with
  | give n q ek => exact (hx n q ek rfl).elim
  | ora z => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | name p => unfold act; dsimp only; exact leaves_if (fun _ => leaves_map _ fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  | start i => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | step m r => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | recover i r =>
    unfold act; dsimp only
    exact leaves_if (fun _ => leaves_checked fun g s' hs => leaves_map _ fun _ => hs.trans (gifted_join _ _ _ _ _))
      fun _ => ⟨rfl, rfl⟩
  | request n l y => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | away i y => exact leaves_map _ fun _ => by dsimp only; split <;> exact ⟨rfl, rfl⟩
  | publish k r q =>
    unfold act; dsimp only
    exact leaves_if (fun _ => leaves_checked fun g s' hs => leaves_elim hs fun _ => leaves_map _ fun _ => hs) fun _ => ⟨rfl, rfl⟩
  | take k r q l =>
    unfold act; dsimp only
    refine leaves_if (fun _ => leaves_checked fun g s' hs => ?_) fun _ => ⟨rfl, rfl⟩
    split
    · refine leaves_bind (leaves_true _) fun e _ => ?_
      refine leaves_bind (leaves_true _) fun xs _ => leaves_bind (leaves_true _) fun y _ => ?_
      exact leaves_if (fun _ => leaves_fmap (leaves_mono (leaves_cover _ _ _ _ _) fun z hz => hs.trans hz)) fun _ => hs
    · exact hs
  | reload k r q b =>
    unfold act; dsimp only
    refine leaves_if (fun _ => leaves_checked fun g s' hs => ?_) fun _ => ⟨rfl, rfl⟩
    exact leaves_if (fun _ => hs) fun _ => leaves_if
      (fun _ => leaves_elim hs fun _ => leaves_map _ fun _ => hs.trans (gifted_join _ _ _ _ _))
      fun _ => leaves_bind (leaves_true _) fun _ _ => leaves_elim hs fun _ => leaves_map _ fun _ => hs.trans (gifted_join _ _ _ _ _)
  | other hm w y =>
    unfold act; dsimp only
    refine leaves_if (fun _ => leaves_bind (leaves_true _) fun _ _ => ?_) fun _ => ⟨rfl, rfl⟩
    exact leaves_if (fun _ => ⟨rfl, rfl⟩) fun _ => leaves_mono (leaves_labour _ _ _ _) fun z hz => Gifted.trans ⟨rfl, rfl⟩ hz
  | bare k y => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
theorem small_step {s : Over G} (hs : Small s) {m k : ℕ} {gid : Dig} {i q : Party G} {ct : G.W.kem.CT} {n : ℕ}
    (hm : Honest q → m < M.messages) : Small (if Honest q ∧ (s.sent.find? (·.m = m)).isNone then
      { s with sent := s.sent ++ [(s.sent.find? (·.m = m)).getD ⟨m, k, gid, i, q, ct, n⟩] } else s) := by
  split_ifs with h
  · refine ⟨hs.len, fun o ho => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact hs.sent o ho
    · rw [List.mem_singleton.1 ho, Option.isNone_iff_eq_none.1 h.2]; exact hm h.1
  · exact hs
theorem give_small {s : Over G} (hs : Small s) {n : ℕ} {h : Home G} {gid : Dig} {i q : Party G} {ek : G.W.kem.EK} {m k : ℕ}
    (hm : Honest q → m < M.messages) : Leaves (fun y => Small y.2) (give lv s n h gid i q ek m k : Mid T _) := by
  unfold give
  refine leaves_if (fun _ => leaves_bind (leaves_true _) fun _ _ => ?_) fun _ => hs
  dsimp only
  repeat' first
    | exact small_step hs hm
    | (refine leaves_if (fun _ => ?_) fun _ => ?_)
    | (refine leaves_bind (leaves_true _) fun _ _ => ?_)
theorem addGift_some {l l' : List (Gift G)} {x : Gift G} (h : addGift l x = some l') (hl : l.length ≤ M.messages) :
    l'.length ≤ M.messages ∧ x ∈ l' := by
  unfold addGift within at h
  split_ifs at h with h1 h2
  · cases h; exact ⟨hl, h1⟩
  · cases h; exact ⟨by simp only [List.length_append, List.length_singleton]; omega, by simp⟩
omit M in
theorem beq_gift (x : Gift G) : (x == x) = true := by
  rcases x with ⟨h | h, d, i, j, e⟩ <;> simp only [BEq.beq, decide_true, Bool.and_true] <;> exact beq_self_eq_true h
omit M in
theorem idxOf_lt {l : List (Gift G)} {x : Gift G} (h : x ∈ l) : l.idxOf x < l.length := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.idxOf_cons, List.length_cons]
    rcases List.mem_cons.1 h with e | h'
    · subst e; rw [beq_gift]; simp
    · rcases a == x <;> simp [ih h']
theorem act_small (x : Call T) {s : Over G} (hs : Small s) : Leaves (fun y => Small y.2) (act lv x s) := by
  cases x with
  | give n q ek =>
    unfold act; dsimp only
    split
    · refine leaves_if (fun hq => ?_) fun hq => give_small hs fun h => (hq h).elim
      split
      · rename_i l y hl _
        have a := addGift_some hl hs.len
        exact give_small (s := { s with gifts := l }) ⟨a.1, hs.sent⟩ fun _ => (idxOf_lt a.2).trans_le a.1
      · exact hs
    · exact hs
  | _ => exact leaves_mono (act_gifted _ (by intro _ _ _ h; cases h) s) fun y hy => hs.of hy
end Rime.Estimates.Repair.Moves
