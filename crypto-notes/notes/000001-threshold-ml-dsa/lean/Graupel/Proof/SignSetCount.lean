import Graupel.Proof.SignSetLayer
open Common.Hop
noncomputable section
namespace Graupel.Proof.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Common (Layer Gains onBelow)
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps) (E : Engine)
attribute [local irreducible] Signer.least offsetPoint firstGood

theorem own_of (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (left : L.σ → ℕ) (n : ℕ)
    (first : ∀ i, Law.Spends c (L.first i) n fun y m => left y.2 ≤ m)
    (step : ∀ x s k, ¬ o x → left s ≤ k → Law.Spends c (L.host x s) k fun r m => left r.2 ≤ m)
    (last : ∀ a s, Law.Calls c (L.last a s) (left s)) (A : I → Prog Q R α) : L.Own o c A n := by
  have mine (p : Prog Q R α) : ∀ s k, left s ≤ k → L.Mine o c p s k := by
    induction p with
    | ret a => exact fun s k u => Law.calls_mono (last a s) u
    | draw q f ih => exact fun s k u b _ => ih b s k u
    | ask x f ih =>
      intro s k u; by_cases hx : o x = true
      · exact (if_pos hx).mpr fun r => ih r s k u
      · exact (if_neg hx).mpr ((step x s k hx u).imp fun r j l => ih r.1 r.2 j l)
  exact fun i => (first i).imp fun y m l => mine _ _ _ l

def isAsk : Boxed → Bool | .ask _ => true | .set _ => false
abbrev asks : Below → Bool := onBelow isAsk
section
variable {c : Q → Bool} {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1)
include h
theorem calls_digest (k m) : Law.Calls c (digest H k m) 2 :=
  calls_add (n := 1) (m := 1) (h _) fun _ => calls_add (m := 0) (h _) fun _ => trivial
theorem calls_verify (k m y) : Law.Calls c (verify H k m y) 4 :=
  calls_add (n := 3) (m := 1) (calls_add (n := 2) (m := 1) (calls_digest h ..) fun _ => calls_add (m := 0) (h _) fun _ => trivial)
    fun ⟨_, _, _⟩ => calls_add (m := 0) (h _) fun _ => trivial
theorem calls_arm (b k s γ o) : Law.Calls c (arm E H b k s γ o) 16 :=
  Law.calls_map.2 (calls_each (n := 1) fun _ => Law.calls_map.2 (h _))
theorem calls_keep (s y o a) : Law.Calls c (keep H s y o a) 1 := by
  cases a; exacts [trivial, Law.calls_map.2 (h _)]
end
theorem calls_hash (y) : Law.Calls asks (asking (.inl (.h y))) 1 := calls_one _
theorem calls_drawn (p) : Law.Calls asks (drawn p) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem calls_opens (k x mu b) : Law.Calls asks ((setting C E k).opens x mu b ()) 33 :=
  calls_add (n := 0) (m := 33) (calls_drawn _) fun _ => calls_add (n := 16 * 1) (m := 17) (calls_each fun _ => calls_hash _)
    fun _ => calls_add (n := 16) (m := 1) (calls_arm E calls_hash ..) fun _ => Law.calls_map.2 (calls_keep calls_hash ..)
theorem calls_locked (D x h) : Law.Calls asks (locked C asking D x h) 0 :=
  calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 5 * 0) (m := 0)
    (calls_each fun _ => calls_call _ le_rfl) fun _ => calls_add (n := 0) (m := 0) (calls_sample _) fun _ =>
      ⟨le_rfl, fun _ => trivial⟩
theorem calls_forges (k o s) : Law.Calls asks ((setting C E k).forges k.pk o s) 6 := by
  cases o
  · trivial
  · exact calls_add (n := 4) (m := 2) (calls_verify calls_hash ..) fun _ =>
      calls_add (m := 0) (calls_digest calls_hash ..) fun _ => trivial
def left (t : Tries E.Block) : ℕ := (C.tries - t.used.length) * 35 + 6
theorem serve_spends (k : Holder) (x) (t : Tries E.Block) (n : ℕ) (hx : ¬ x.isOra) (h : left C E t ≤ n) :
    Law.Spends asks ((setting C E k).serve C k.pk x (t, ())) n fun r m => left C E r.2.1 ≤ m := by
  have calm {β ρ : Type} {p : Prog Below Below.Ans β} (c : Law.Calls asks p 0) {f : β → ρ × Tries E.Block × Unit}
      (e : ∀ b, left C E (f b).2.1 ≤ left C E t) : Law.Spends asks (f <$> p) n fun r m => left C E r.2.1 ≤ m :=
    Law.spends_map.2 (Law.spends_of_calls c (Nat.zero_le _) fun b _ l => (e b).trans (h.trans l))
  rcases x with z | nb | x | x
  · exact (hx rfl).elim
  · rw [serve_more]
    refine calm ?_ fun b => by cases b <;> exact le_rfl
    show Law.Calls asks (fresh C E nb _ ()) 0
    unfold fresh; split_ifs; exacts [fun _ _ => trivial, trivial]
  · by_cases r : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 r)]; exact h
    obtain ⟨b, r⟩ := r
    have room := r.2.2.2
    cases e : x.m with
    | none =>
      rw [serve_split _ C _ _ r e]
      refine calm (Law.calls_map.2 (calls_drawn _)) fun _ => ?_
      simp only [left, Tries.shut, List.length_cons]; omega
    | some m =>
      rw [serve_opens _ C _ _ r e]
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_digest calls_hash ..) (by unfold left at h; omega) fun mu j l => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_opens C E ..) (by unfold left at h; omega) fun y i l' => ?_)
      show left C E (t.opened x mu y.2.1) ≤ i
      simp only [left, Tries.opened, List.length_cons] at h ⊢; omega
  · by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    swap; · rw [serve_locked _ C _ _ fun n a z e => r ⟨n, a, z, e⟩]; exact h
    obtain ⟨_, _, _, r⟩ := r
    rw [serve_lock _ C _ _ r]
    exact calm (calls_locked C k.D x _) fun _ => le_rfl

end Graupel.Proof.Sign.SetAt
