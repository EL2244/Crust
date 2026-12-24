import Refine.OgiveGame.Proof.Holds
import Refine.OgiveGame.Proof.Bytes
import Refine.OgiveGame.Proof.Flags.Out
/-! # The walk along a chain -/
noncomputable section
namespace Refine.Ogive.Play.Flags
open Classical Common Function
open Common.Hop (eval eval_bind eval_pure eval_map)
open Rust (le)
open Fips204 (part)
open _root_.Ogive (Bits Hash Key Bodies Point H pack20)
open _root_.Ogive.Pairs (groupOf seat keys taken partOf)

variable {slots : Bool} {Y : Pairs.Setup slots}
theorem eval_H (g : Y.Tables) (x : Point (.pairs slots) Y.Γ) : eval g (H x) = g (.inr (.inl x)) := rfl
/-- What the text and the model keep of each place. -/
def Keeps (all : List _root_.Ogive.Attempt) (places : List Body) (kept : ℕ → Option Ogive.Pairs.Kept) : Prop :=
  ∀ n, Option.Rel (fun x y => x.shown = bits y.shown ∧ x.flag = y.flag ∧ x.sent = y.sent ∧ PickIs x.pick y.pick ∧ all[n]? = some y.x)
    (places.find? (·.k = n)) (kept n)
variable (g : Y.Tables) (φ : Fns) (n : ℕ) (R : Reads φ n g) (G : Group) (hG : G.τ = Y.τ) (x : Pool) (l : Listing) (pid : Hash)
  (S : Ogive.Pairs.Seats slots Y.Γ) (p : Fin 4) (z : Key) (d : Hash)
  (hi : x.i = S p + 1) (ht : x.taken = bits z) (hd : l.opened = bits d)
  (hf : l.chain.far = [bits (eval g (Ogive.Pairs.link pid S (seat (groupOf p + 1) 0))),
    bits (eval g (Ogive.Pairs.link pid S (seat (groupOf p + 1) 1)))])
include R hG hd hf in
theorem far_keys {k : ℕ} (hk : k < 2 ^ 16) (b : Bool) : farKeys φ G l k b.toNat =
    bits (eval g (keys pid S (groupOf p) d k b)).1 ++ bits (eval g (keys pid S (groupOf p) d k b)).2 := by
  simp only [farKeys, hf, hd, hG, keys, Ogive.Pairs.both, eval_bind, eval_pure, eval_H, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  exact congrArg₂ _ (R.1 (.key _ d k b) hk) (R.1 (.key _ d k b) hk)
/-- A place with its pick, its flag and its part of the response. -/
def Placed (all : List _root_.Ogive.Attempt) (how : ℕ × _root_.Ogive.Attempt × _root_.Ogive.Pick →
    Ogive.Pairs.Code slots Y.Γ (Bool × Vec 5 ℤ)) (u : ℕ × Pick) (y : ℕ × _root_.Ogive.Attempt × _root_.Ogive.Pick) : Prop :=
  u.1 = y.1 ∧ y.1 < 2 ^ 16 ∧ PickIs u.2 y.2.2 ∧ all[y.1]? = some y.2.1 ∧ flagAt G x l u.1 u.2.c = (eval g (how y)).1 ∧
    responsePart x l u.1 u.2.c = bits (pack20 (partOf p (eval g (how y)).2))
theorem bodies_cons (w how y places m used out) (c : Ogive.Pairs.Chain) :
    eval g (Ogive.Pairs.bodies pid S p z w how (y :: places) m used out c) =
      let fz := eval g (how y); let sent : Bool := w = 0 ∨ used < w; let full : Bool := 0 < w ∧ sent ∧ fz.1
      let pad : ZMod 2 × Key := g (.inr (.inl (.body c.ch (S p) z)))
      let key : Key := g (.inr (.inl (.key (eval g (taken pid S p z)) c.d y.1 fz.1)))
      let shown : Key := g (.inr (.inl (.shows c.ch (eval g (keys pid S (groupOf p) c.d y.1 true)))))
      let cover : Ogive.Slot := g (.inr (.inl (.slot c.ch shown (S p) z)))
      let ch : Hash := g (.inr (.inl (.chain c.ch fz.1 (if fz.1 then eval g (keys pid S (groupOf p) c.d y.1 false) else 0))))
      eval g (Ogive.Pairs.bodies pid S p z w how places (m + 1) (if full then used + 1 else used)
        (fun e => if sent ∧ e.val = m then (if fz.1 then 1 else 0) + pad.1 else out.1 e, fun e => if sent ∧ e.val = m then key + pad.2 else out.2.1 e,
          fun e => if full ∧ e.val = used then pack20 (partOf p fz.2) + cover else out.2.2 e)
        { c with ch := ch, kept := update c.kept y.1 (some ⟨shown, fz.1, sent, y.2.1, y.2.2⟩) }) := by
  rw [Ogive.Pairs.bodies]
  simp only [eval_bind]
  generalize eval g (how y) = fz
  obtain ⟨_ | _, _⟩ := fz
  · simp only [Bool.false_eq_true, if_false, eval_bind, eval_pure]; rfl
  · simp only [if_true, eval_bind]; rfl
include R hG hi ht hd hf in
theorem walk_bodies (all how) (s : ℕ) {picks : List (ℕ × Pick)} {places} (h : List.Forall₂ (Placed g G x l p all how) picks places) :
    ∀ m (w : Walk) out (c : Ogive.Pairs.Chain), m + picks.length = s → (picks.map (·.1)).Pairwise (· < ·) →
      (∀ b ∈ w.places, ∀ u ∈ picks, b.k < u.1) → Out s l.slots w.out out → w.ch = bits c.ch → c.d = d → Keeps all w.places c.kept →
      let w' := (picks.zipIdx m).foldl (walk φ G x (bits (eval g (taken pid S p z))) l s) w
      let r := eval g (Ogive.Pairs.bodies pid S p z l.slots how places m w.used out c)
      Out s l.slots w'.out r.1 ∧ w'.ch = bits r.2.ch ∧ Keeps all w'.places r.2.kept ∧ r.2.coin = c.coin ∧ r.2.d = d := by
  induction h with
  | nil => exact fun m w out c _ _ _ o ch e k => ⟨o, ch, k, rfl, e⟩
  | @cons u y picks places hy _ ih =>
    intro m w out c hm up old o ch e kp
    obtain ⟨k, pick⟩ := u
    obtain ⟨e1, lt, pk, at', fl, rp⟩ := hy
    dsimp only at e1 fl rp pk
    subst e1 e
    rw [List.map_cons, List.pairwise_cons] at up
    rw [List.length_cons] at hm
    have form : G.τ.form = formOf (.pairs slots) := by rw [hG]; rfl
    obtain ⟨b1, b2⟩ := R.1 (.body c.ch (S p) z)
    have sh := R.1 (.shows c.ch (eval g (keys pid S (groupOf p) c.d y.1 true)))
    have key := R.1 (.key (eval g (taken pid S p z)) c.d y.1 (eval g (how y)).1) lt
    have f1 := far_keys g φ n R G hG l pid S p c.d hd hf lt true
    have f0 := far_keys g φ n R G hG l pid S p c.d hd hf lt false
    simp only [List.zipIdx_cons, List.foldl_cons, bodies_cons]
    generalize hw : walk φ G x _ l s w ((y.1, pick), m) = w₁
    generalize hs : g (.inr (.inl (.shows c.ch _))) = shown at sh
    have sl := R.1 (.slot c.ch shown (S p) z)
    generalize g (.inr (.inl (.slot c.ch shown (S p) z))) = cover at sl
    generalize g (.inr (.inl (.body c.ch (S p) z))) = pad at b1 b2
    generalize g (.inr (.inl (.key _ c.d y.1 _))) = kk at key
    have nx := R.1 (.chain c.ch (eval g (how y)).1 (if (eval g (how y)).1 then eval g (keys pid S (groupOf p) c.d y.1 false) else 0))
    generalize g (.inr (.inl (.chain c.ch _ _))) = ch' at nx
    simp only [walk, fl, rp, form, hi, ht, ch, hd] at hw
    dsimp only [Bool.toNat_true, Bool.toNat_false] at f1 f0
    rw [f1, f0, show showing φ _ _ _ = bits shown from sh, show slotPad φ _ _ _ _ _ = bits cover from sl,
      show chainKey φ _ _ _ _ _ = bits kk from key, show List.drop 1 _ = bits pad.2 from b2, xor_bits, xor_bits] at hw
    generalize eval g (how y) = fz at hw nx ⊢
    obtain ⟨flag, zz⟩ := fz
    have used : w₁.used = if (decide (0 < l.slots ∧ decide (l.slots = 0 ∨ w.used < l.slots) = true ∧ flag = true)) = true then w.used + 1 else w.used := by
      rw [← hw]; simp
    dsimp only
    rw [← used]
    refine ih (m + 1) w₁ _ _ (by omega) up.2 ?_ ?_ ?_ rfl ?_
    · intro b hb u hu
      rw [← hw] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact old b hb u (List.mem_cons_of_mem _ hu)
      · obtain rfl := List.mem_singleton.1 hb
        exact up.1 _ (List.mem_map_of_mem hu)
    · rw [← hw]
      have bit : (flag ^^ bitAt (bodyPad φ (formOf (.pairs slots)) (bits c.ch) (S p + 1) (bits z)) 0) = true ↔ (if flag then 1 else 0) + pad.1 = 1 := by
        have : bitAt (bodyPad φ (formOf (.pairs slots)) (bits c.ch) (S p + 1) (bits z)) 0 = decide (pad.1 = 1) :=
          Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff]; exact b1)
        rw [this]
        exact (by decide : ∀ (b : Bool) (v : ZMod 2), (b ^^ decide (v = 1)) = true ↔ (if b then 1 else 0) + v = 1) _ _
      by_cases sent : l.slots = 0 ∨ w.used < l.slots
      · have one := o.body (show m < s by omega) _ _ bit (pad.2 + kk)
        by_cases fill : 0 < l.slots ∧ flag = true
        · have two := one.slot (show w.used < l.slots by omega) (cover + pack20 (partOf p zz))
          simpa only [sent, fill, decide_true, true_and, and_self, if_true, add_comm pad.2, add_comm cover] using two
        · have no : ¬ (0 < l.slots ∧ True ∧ flag = true) := fun c => fill ⟨c.1, c.2.2⟩
          simpa only [sent, decide_true, true_and, if_true, add_comm pad.2, no, fill, decide_false, Bool.false_eq_true, false_and, if_false] using one
      · simpa only [sent, decide_false, Bool.false_eq_true, false_and, and_false, if_false] using o
    · rw [← hw]
      cases flag
      · have : chainNext φ _ _ _ (bits (0 : Key) ++ bits (0 : Key)) = _ := nx
        rwa [bits_zero, zeros, List.replicate_append_replicate] at this
      · exact nx
    · intro j
      rw [← hw]
      dsimp only
      rw [List.find?_append]
      by_cases c1 : j = y.1
      · subst c1
        rw [update_self, List.find?_eq_none.2 fun b hb => by simpa using (old b hb _ List.mem_cons_self).ne]
        simpa using ⟨pk, at'⟩
      · rw [update_of_ne c1, show List.find? _ [_] = none by simpa using Ne.symm c1, Option.or_none]
        exact kp j
theorem walk_len (lk s) (picks : List ((ℕ × Pick) × ℕ)) : ∀ w : Walk,
    (picks.foldl (walk φ G x lk l s) w).places.length = w.places.length + picks.length := by
  induction picks with
  | nil => exact fun _ => rfl
  | cons u picks ih => intro w; rw [List.foldl_cons, ih]; simp only [walk, List.length_append, List.length_cons, List.length_nil]; omega
end Refine.Ogive.Play.Flags
