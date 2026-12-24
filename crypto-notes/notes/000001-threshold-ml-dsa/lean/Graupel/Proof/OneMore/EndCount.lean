import Graupel.Proof.OneMore.EndBox
import Graupel.Proof.OneMore.Plan
open Common.Hop Graupel.OneMore
/-! # Graupel: reading the true hash in place of fresh values costs one redraw -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Games
open Common (Layer Gains)
open Graupel.Proof.Sign.SetAt hiding boxed kept after left listed room serve_eq proj calls_opens serve_spends worth
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) {k : Plain}

theorem calls_opens (x mu b s) : Law.Calls asks ((boxing C E k).opens x mu b s) 64 := by
  intro d _
  show Law.Calls asks (branch E k x mu b s d >>= mending asking k x mu s) 64
  refine calls_add (n := 32) (m := 32) ?_ fun a => calls_add (n := 16 * 1) (m := 16) (calls_each fun _ => calls_hash _) fun u =>
    Law.calls_map.2 (calls_balls ..)
  cases d
  · show Law.Calls asks (SetAt.drawn (End.listed x k.pk.A mu) >>= fun y => unwritten E asking k x mu s (modq y.2)) 32
    refine calls_add (n := 0) (m := 32) (calls_drawn _) fun _ => calls_add (n := 16 * 1) (m := 16)
      (calls_each fun _ => calls_hash _) fun o => calls_add (n := 16) (m := 0) (calls_balls ..) fun c =>
        calls_add (n := 0) (m := 0) ?_ fun _ => trivial
    cases firstGood c
    exacts [trivial, fun _ _ => trivial]
  · intro o _
    show Law.Calls asks (balls (read asking s) o >>= fun c => _ <$> drawing E k x mu b o c) 32
    refine calls_le (n := 16) (m := 0) (calls_balls ..) (fun c => Law.calls_map.2 ?_) (by omega)
    unfold drawing
    cases firstGood c
    · exact Law.calls_map.2 (calls_drawn _)
    · exact fun l _ acc _ => calls_ite (Law.calls_map.2 (calls_drawn _)) (Law.calls_map.2 (calls_drawn _))
def left (t : Tries E.Block) : ℕ := (C.tries - t.used.length) * 66 + 6
theorem serve_spends (x) (s : Tries E.Block × Cover) (n : ℕ) (hx : ¬ x.isOra) (h : left C E s.1 ≤ n) :
    Law.Spends asks ((boxing C E k).serve C k.pk x s) n fun r m => left C E r.2.1 ≤ m := by
  obtain ⟨t, s⟩ := s
  have calm {β ρ : Type} {p : Prog SetAt.Below SetAt.Below.Ans β} (c : Law.Calls asks p 0) {f : β → ρ × Tries E.Block × Cover}
      (e : ∀ b, left C E (f b).2.1 ≤ left C E t) : Law.Spends asks (f <$> p) n fun r m => left C E r.2.1 ≤ m :=
    Law.spends_map.2 (Law.spends_of_calls c (Nat.zero_le _) fun b _ l => (e b).trans (h.trans l))
  rcases x with z | nb | x | x
  · exact (hx rfl).elim
  · rw [serve_more]
    refine calm ?_ fun b => by cases b <;> exact le_rfl
    show Law.Calls asks (fresh C E nb _ s) 0
    unfold fresh; split_ifs; exacts [fun _ _ => trivial, trivial]
  · by_cases r : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 r)]; exact h
    obtain ⟨b, r⟩ := r
    have room := r.2.2.2
    cases e : x.m with
    | none =>
      rw [serve_split _ C _ _ r e]
      refine calm (calls_add (n := 0) (m := 0) (calls_drawn _) fun _ => calls_sample _) fun _ => ?_
      simp only [left, Tries.shut, List.length_cons]; omega
    | some m =>
      rw [serve_opens _ C _ _ r e]
      dsimp only at h
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_digest (calls_read s) ..) (by unfold left at h; omega) fun mu j l => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_opens C E x mu b s) (by unfold left at h; omega) fun y i l' => ?_)
      show left C E (t.opened x mu y.2.1) ≤ i
      simp only [left, Tries.opened, List.length_cons] at h ⊢; omega
  · by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    swap; · rw [serve_locked _ C _ _ fun n a z e => r ⟨n, a, z, e⟩]; exact h
    obtain ⟨_, _, _, r⟩ := r
    rw [serve_lock _ C _ _ r]
    refine calm ?_ fun _ => le_rfl
    exact fun _ _ _ _ => Law.calls_map.2 (calls_ite (calls_sample _) (Law.calls_map.2 (calls_call _ le_rfl)))
theorem profile : (toBox C E).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
  rcases x with z | _ | _ <;> try cases hx
  exact End.profile C E (.ora z) s rfl
theorem owned (B) : (toBox C E).Own Call.isOra asks B (OneMore.own C) := by
  refine own_of (toBox C E) _ _ (fun s => left C E s.2.1) _ (fun _ k _ => ?_)
    (fun x s n hx h => Law.spends_map.2 (serve_spends C E x s.2 n hx h))
    (fun o s => Law.calls_map.2 (Law.calls_mono (calls_tested ..) (by unfold left; omega))) B
  show (C.tries - 0) * 66 + 6 ≤ OneMore.own C - 0
  unfold OneMore.own; omega
theorem near (B) (v : Gains) (bounds : v.Bounds Call.isOra B) :
    Near ((paired C E true).chance B) ((paired C E false).chance B)
      (v.freshX 1 (OneMore.own C) C.tries eCell) (v.freshE 1 (OneMore.own C) C.tries eCell) := by
  have T := Hops.tools
  have pass := (T.passes _ _ _ _ _ _ _ _ (toBox C E) Call.isOra isAsk _ (profile C E)).1
    ⟨((Graupel.Key.keys C).support_nonempty.some, .start, fun _ => none)⟩ B v _ (owned C E B) bounds
  have := T.redraws Bytes Pair Out ((toBox C E).run B) (v.under (max · 1) (OneMore.own C)) C.tries eCell true
    (by unfold eCell; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  rw [chance_eq C E true T, chance_eq C E (!true) T] at this
  simp only [Gains.under, max_self, one_mul, zero_add] at this; exact this
end Graupel.Proof.Sign.Once
