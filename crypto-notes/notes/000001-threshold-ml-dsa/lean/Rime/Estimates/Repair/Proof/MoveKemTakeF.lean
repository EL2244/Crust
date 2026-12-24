import Rime.Estimates.Repair.Proof.MoveKemCallsP
import Rime.Estimates.Repair.Proof.MoveKemRelF
import Rime.Estimates.Repair.Proof.MoveKemTake
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β γ : Type} [M : Caps] (c : Win)
omit M in
theorem find_relF {a b : Type} {R : a → b → Prop} {p : a → Bool} {q : b → Bool} {l : List a} {l' : List b}
    (h : List.Forall₂ R l l') (e : ∀ x y, R x y → p x = q y) :
    (l.find? p = none ∧ l'.find? q = none) ∨ ∃ x y, l.find? p = some x ∧ l'.find? q = some y ∧ R x y := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons x y l l' r _ ih =>
    rw [List.find?_cons, List.find?_cons, e x y r]
    cases q y
    · exact ih
    · exact .inr ⟨x, y, rfl, rfl, r⟩
omit M in
theorem streamOf_twoF (o : Sent G) (j : Party G) :
    streamOf (T := T) 2 o j = side (.key o.m) >>= fun key => plain key o.gid j o.q o.ct := by
  unfold streamOf
  rw [if_neg (by omega), if_neg (by omega)]
  rfl
theorem GoodF.seen {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) (x : List (Lab G × G.W.kem.CT)) :
    GoodF s { bk with seen := x } A B :=
  ⟨g.keys, g.same, g.seed, g.coin, g.seedNone, g.coinMade, g.made, g.nodup, g.fresh, g.pairs, g.gifts, g.signers, g.shown,
    g.cap, g.giftsNodup, g.disj, g.sent, g.keyFresh, g.keyNone⟩
theorem downL_decF (l : Lab G) (ct : G.W.kem.CT) (t₁ : Still.State T) (b : Bk G × Unit) (h : l ∈ b.1.keys) :
    downL false c (.inl (.inl (.dec l ct))) (t₁, b) = (fun y => (y, t₁, ({ b.1 with seen := (l, ct) :: b.1.seen }, ()))) <$>
      (match b.1.given l ct with
        | some y => (pure (some y) : Prog (Z5 T) (V5 T) (Option Key))
        | none => (fun x => some (G.W.kem.dec (G.W.kem.gen x).2 ct)) <$> (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig)) := by
  obtain ⟨bk, ⟨⟩⟩ := b
  rw [downL_last]
  unfold lastHost lastingG lasting
  simp only [Lasting.serve]
  rw [if_pos h]
  cases e : bk.given l ct <;> simp only [Bool.false_eq_true, if_false, e] <;> rfl
theorem dec_serve_someF (l : Lab G) (ct : G.W.kem.CT) (t₁ : Still.State T) (b : Bk G × Unit) (K : Option Key → Top T β)
    (h : l ∈ b.1.keys) {y : Key} (e : b.1.given l ct = some y) :
    (kem (.dec l ct) >>= K).serve (downL false c) (t₁, b) =
      (K (some y)).serve (downL false c) (t₁, ({ b.1 with seen := (l, ct) :: b.1.seen }, ())) := by
  rw [Keygen.serve_bind']; unfold kem
  rw [serve_call, downL_decF c l ct t₁ b h, e]
  rfl
theorem dec_serve_noneF (l : Lab G) (ct : G.W.kem.CT) (t₁ : Still.State T) (b : Bk G × Unit) (K : Option Key → Top T β)
    (h : l ∈ b.1.keys) (e : b.1.given l ct = none) :
    (kem (.dec l ct) >>= K).serve (downL false c) (t₁, b) = (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig) >>=
      fun x => (K (some (G.W.kem.dec (G.W.kem.gen x).2 ct))).serve (downL false c) (t₁, ({ b.1 with seen := (l, ct) :: b.1.seen }, ())) := by
  rw [Keygen.serve_bind']; unfold kem
  rw [serve_call, downL_decF c l ct t₁ b h, e]
  rfl
theorem couple_plainF {s : Over G} {l₀ : Lab G} {v : Dig} (b₀ : Party G × Parcel G) (key : Key) (t : Still.State T)
    (A : Tab (V3 T)) (bk : Bk G × Unit) (B : Tab (V5 T)) (g : GoodF s bk.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o)))
    (hv : B (.inr (.inl l₀)) = some v) (hk : l₀ ∈ bk.1.keys) :
    LC law3 law5 (((fun y => (common b₀.1 l₀.2.2).zip ((hide b₀.2.2 y).map .inl)) <$>
        plain key l₀.2.1 b₀.1 l₀.2.2 b₀.2.1 : Mid T (List (Still.Offer G))).serve down t) A
      (((fun y => (common b₀.1 l₀.2.2).zip ((hide b₀.2.2 y).map .inl)) <$>
        up (plain key l₀.2.1 b₀.1 l₀.2.2 b₀.2.1) : Top T (List (Still.Offer G))).serve (downL false c) (t, bk)) B
      fun r A' r' B' => r.1 = r'.1 ∧ r.2 = r'.2.1 ∧
        (GoodF s r'.2.2.1 A' B' ∧ (∀ o, A' (.inr o) = B' (.inl (.inr o))) ∧ B' (.inr (.inl l₀)) = some v ∧
          l₀ ∈ r'.2.2.1.keys) := by
  rw [up_map, serve_up]
  refine (LC.left (μ := Lasting.law) markF _ A B ?_ fun z hz => ?_).mapR fun r A' r' B' ⟨e, ha, hb, hw⟩ => ?_
  · exact calls_serve_down (fun sp => (Shaped sp).isSome || isKey sp)
      (calls_fmap _ (calls_fmap _ (calls_textP _ (fun _ _ => rfl) _ (calls_stream ..)))) t
  · rcases z with sp | o
    · exact g.same sp fun hm => by simp [g.moved hm] at hz
    · exact ag o
  · subst e
    exact ⟨rfl, rfl, g.kept (Calm.refl s) rfl ha hb hw, fun o => ha (.inr o) rfl, by rw [hw]; exact hv, hk⟩
theorem couple_offerF {s : Over G} {l₀ : Lab G} {v : Dig} (b₀ : Party G × Parcel G) (t : Still.State T) (A : Tab (V3 T))
    (bk : Bk G × Unit) (B : Tab (V5 T)) (g : GoodF s bk.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o)))
    (hv : B (.inr (.inl l₀)) = some v) (hk : l₀ ∈ bk.1.keys) :
    LC law3 law5 ((offers 2 s l₀.1 l₀.2.1 l₀.2.2 (G.W.kem.gen v).2 b₀).serve down t) A
      ((lastOffers l₀.1 l₀.2.1 l₀.2.2 b₀).serve (downL false c) (t, bk)) B fun r A' r' B' => r.1 = r'.1 ∧ r.2 = r'.2.1 ∧
        (GoodF s r'.2.2.1 A' B' ∧ (∀ o, A' (.inr o) = B' (.inl (.inr o))) ∧ B' (.inr (.inl l₀)) = some v ∧
          l₀ ∈ r'.2.2.1.keys) := by
  have hk' : l₀ ∈ ({ bk.1 with seen := (l₀, b₀.2.1) :: bk.1.seen }, ()).1.keys := hk
  rcases find_relF g.sent (p := fun o => o.k = l₀.1 ∧ o.gid = l₀.2.1 ∧ o.q = l₀.2.2 ∧ o.ct = b₀.2.1)
    (q := fun y => decide (y.1 = l₀ ∧ y.2.2.1 = b₀.2.1)) (fun o e r => by
      obtain ⟨r1, -, -, r4, -⟩ := r
      simp only [r1, r4, Prod.ext_iff]
      exact decide_eq_decide.2 (by simp only [and_assoc])) with ⟨h1, h2⟩ | ⟨o, e, h1, h2, r⟩
  · have e0 : bk.1.given l₀ b₀.2.1 = none := by
      unfold Lasting.Book.given; convert congrArg (Option.map fun x : Lab G × Gift G × G.W.kem.CT × Key => x.2.2.2) h2 <;> rfl
    unfold offers lastOffers
    rw [if_pos (le_refl 2), h1, dec_serve_noneF c l₀ b₀.2.1 t bk _ hk e0]
    refine LC.readR hv ?_
    exact couple_plainF c b₀ _ t A _ B (g.seen _) ag hv hk'
  · have e0 : bk.1.given l₀ b₀.2.1 = some e.2.2.2 := by
      unfold Lasting.Book.given; convert congrArg (Option.map fun x : Lab G × Gift G × G.W.kem.CT × Key => x.2.2.2) h2 <;> rfl
    have k := List.find?_some h1
    simp only [decide_eq_true_eq] at k
    obtain ⟨k1, k2, k3, k4⟩ := k
    unfold offers lastOffers
    rw [if_pos (le_refl 2), h1, dec_serve_someF c l₀ b₀.2.1 t bk _ hk e0]
    dsimp only
    rw [if_neg fun h => absurd h.1 (by omega), streamOf_twoF, _root_.map_bind]
    refine LC.readL r.2.2.2.2 ?_
    rw [k2, k3, k4]
    exact couple_plainF c b₀ _ t A _ B (g.seen _) ag hv hk'
end Rime.Estimates.Repair.Moves.Kem
