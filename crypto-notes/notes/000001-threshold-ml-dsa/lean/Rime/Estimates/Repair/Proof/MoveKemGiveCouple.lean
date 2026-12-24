import Rime.Estimates.Repair.Proof.MoveKemCheck
import Rime.Estimates.Repair.Proof.MoveKemGiveStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps] (c : Win)
section
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
omit M in
theorem LC.mapR {γ : Type} {p : Prog Z V α} {p' : Prog Z' V' β} {A : Tab V} {B : Tab V'} {I : α → Tab V → β → Tab V' → Prop}
    {J : α → Tab V → γ → Tab V' → Prop} {f' : β → γ} (h : LC ν ν' p A p' B I) (k : ∀ a t a' t', I a t a' t' → J a t (f' a') t') :
    LC ν ν' p A (f' <$> p') B J := fun F F' le => by
  rw [lazyT_map, avg_map]
  exact h F (fun r => F' (f' r.1, r.2)) fun a t a' t' i => le a t (f' a') t' (k a t a' t' i)
end
theorem couple_rest (s₁ : Over G) (n : ℕ) (gid : Dig) (i q : Party G) (m k : ℕ) (cc : G.W.kem.CT × Key) (t₁ : Still.State T)
    (b₁ : Bk G × Unit) (A₁ : Tab (V3 T)) (B₁ : Tab (V5 T)) (g₁ : Good s₁ b₁.1 A₁ B₁) (ag₁ : ∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) :
    LC law3 law5 ((restL s₁ n gid i q m k cc).serve down t₁) A₁ ((up (restL s₁ n gid i q m k cc)).serve (downL true c) (t₁, b₁))
      B₁ Post := by
  rw [serve_up]
  have calls : Law.Calls markShaped ((restL s₁ n gid i q m k cc).serve down t₁) 0 := by
    refine calls_serve_down (fun sp => (Shaped sp).isSome) ?_ t₁
    unfold restL
    exact calls_add (n := 0) (m := 0) (calls_below _) fun _ => calls_add (n := 0) (m := 0)
      (calls_add (n := 0) (m := 0) (calls_text _ (calls_stream ..)) fun _ => trivial) fun _ => trivial
  have lv : Leaves (fun y => Calm s₁ y.1.2) ((restL s₁ n gid i q m k cc).serve down t₁) := by
    refine leaves_serve (P := fun y : Option (Parcel G) × Over G => Calm s₁ y.2) ?_ t₁
    unfold restL; dsimp only
    refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
    show Calm s₁ (if _ then _ else _)
    split
    · exact ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h h' => ⟨h, h'⟩⟩
    · exact Calm.refl s₁
  refine ((LC.left (ν := law3) (μ := Lasting.law) markShaped _ A₁ B₁ calls fun z hz => ?_).leaves lv).mapR
    fun r A₂ r' B₂ ⟨⟨e, ha, hb, hw⟩, hs⟩ => ?_
  · rcases z with sp | o
    · exact g₁.same sp fun hm => by obtain ⟨gid, e, -⟩ := g₁.moved hm; simp [markShaped, e] at hz
    · exact ag₁ o
  · subst e
    exact ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun _ => g₁.kept hs ha hb hw⟩
omit M in
theorem side_bind_serve (z : Spot G) (f : Spot.Ans z → Mid T α) (t₁ : Still.State T) :
    (side z >>= f).serve down t₁ = (call (Sum.inl z) : Prog (Z3 T) (V3 T) _) >>= fun v => (f v).serve down t₁ := rfl
theorem kem_bind_serve (x : Last G) (f : Lasting.Reply x → Top T α) (t₁ : Still.State T) (b₁ : Bk G × Unit) :
    (kem x >>= f).serve (downL true c) (t₁, b₁) = downL true c (.inl (.inl x)) (t₁, b₁) >>= fun r => (f r.1).serve (downL true c) r.2 := by
  rw [Keygen.serve_bind']; unfold kem; rw [serve_call]
theorem Good.ek {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {d : Gift G} {l : Lab G}
    (hl : label s d = some l) : ∃ x, B (.inr (.inl l)) = some x ∧ (G.W.kem.gen x).1 = d.2.2.2.2 := by
  obtain ⟨y, hy, a, b', c', rfl⟩ := label_some hl
  obtain ⟨-, x, hx, k⟩ := g.shown y hy
  rw [a, b'] at hx
  exact ⟨x, hx, k.trans c'⟩
theorem Good.setSame {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {z : Spot G}
    (hz : Shaped z = none) (v : Spot.Ans z) : Good s bk (update A (.inl z) (some v)) (update B (.inl (.inl z)) (some v)) := by
  have nm : ∀ z', Moved s z' → z' ≠ z := fun z' h e => by
    obtain ⟨gid, e', -⟩ := g.moved h; rw [e] at e'; rw [hz] at e'; cases e'
  refine ⟨g.keys, fun z' hz' => ?_, fun l hl => ?_, fun d hd => ?_, fun l hl => ?_, fun l d hn => ?_, fun e he => ?_, g.nodup,
    fun z' gid e hf hm => ?_, g.pairs, g.gifts, g.signers, fun y hy => ?_, g.cap, g.giftsNodup, g.disj⟩
  · by_cases e : z' = z
    · subst e; simp only [update_self]
    · rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e)]; exact g.same z' hz'
  · rw [update_of_ne (by simpa using nm _ (.inl ⟨l, hl, rfl⟩)), update_of_ne (by simp)]; exact g.seed l hl
  · obtain ⟨l, e, h⟩ := g.coin d hd
    exact ⟨l, e, by rw [update_of_ne (by simpa using nm _ (.inr ⟨d, hd, rfl⟩)), update_of_ne (by simp)]; exact h⟩
  · rw [update_of_ne (by simp)]; exact g.seedNone l hl
  · rw [update_of_ne (by simp)] at hn; exact g.coinMade l d hn
  · obtain ⟨h1, h2, x, m, h3, h4, h5⟩ := g.made e he
    exact ⟨h1, h2, x, m, by rw [update_of_ne (by simp)]; exact h3, by rw [update_of_ne (by simp)]; exact h4, h5⟩
  · have : z' ≠ z := fun h => by rw [h, hz] at e; cases e
    rw [update_of_ne (by simpa using this)]; exact g.fresh z' gid e hf hm
  · obtain ⟨h1, x, h2, h3⟩ := g.shown y hy
    exact ⟨h1, x, by rw [update_of_ne (by simp)]; exact h2, h3⟩
theorem couple_give_corrupt (s : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ)
    (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T)) (g : Good s b.1 A B)
    (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) (hq : ¬ Honest q) :
    LC law3 law5 ((side (.mend h gid (.coin (number i) (number q) ek)) >>= fun v => restL s n gid i q m k (G.W.kem.enc ek v)).serve down t)
      A ((up ((some ∘ G.W.kem.enc ek) <$> side (.mend h gid (.coin (number i) (number q) ek))) >>= fun c' => match c' with
        | some c' => up (restL s n gid i q m k c') | none => pure (none, s)).serve (downL true c) (t, b)) B Post := by
  have hz : Shaped (.mend h gid (.coin (number i) (number q) ek) : Spot G) = none := by
    simp only [Shaped]; rw [if_neg]; rintro ⟨-, q', hq', e⟩
    have : q' = q := Fin.ext (by unfold number at e; omega)
    exact hq (this ▸ hq')
  have same : A (.inl (.mend h gid (.coin (number i) (number q) ek))) = B (.inl (.inl (.mend h gid (.coin (number i) (number q) ek)))) :=
    g.same _ fun hm => by obtain ⟨gid', e, -⟩ := g.moved hm; rw [hz] at e; cases e
  rw [side_bind_serve]
  show LC law3 law5 _ A ((call (Sum.inl (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek)))) : Prog (Z5 T) (V5 T) Key) >>=
    fun v => (up (restL s n gid i q m k (G.W.kem.enc ek v))).serve (downL true c) (t, b)) B Post
  cases e : A (.inl (.mend h gid (.coin (number i) (number q) ek))) with
  | some v =>
    exact (LC.set (z := (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek)) : Z3 T))
      (z' := (Sum.inl (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek))) : Z5 T))
      (I := fun v₁ t₁ v₁' t₁' => v = v₁ ∧ v = v₁' ∧ A = t₁ ∧ B = t₁') e (same ▸ e) ⟨rfl, rfl, rfl, rfl⟩).bind
      fun _ _ _ _ ⟨e1, e2, e3, e4⟩ => by subst e1 e2 e3 e4; exact couple_rest c s n gid i q m k _ t b A B g ag
  | none =>
    refine (LC.fresh (z := (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek)) : Z3 T))
      (z' := (Sum.inl (Sum.inl (Spot.mend h gid (.coin (number i) (number q) ek))) : Z5 T)) (f := fun v : Key => v) e (same ▸ e)
      (by exact PMF.map_id _) (I := fun v₁ t₁ v₁' t₁' => v₁ = v₁' ∧ t₁ = update A (.inl (Spot.mend h gid (.coin (number i) (number q) ek))) (some v₁) ∧
        t₁' = update B (.inl (.inl (Spot.mend h gid (.coin (number i) (number q) ek)))) (some v₁')) fun v => ⟨rfl, by convert rfl, by convert rfl⟩).bind
      fun v A₁ v' B₁ ⟨e1, e2, e3⟩ => ?_
    subst e1 e2 e3
    refine couple_rest c s n gid i q m k _ t b _ _ (g.setSame hz v) fun o => ?_
    rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ag o
end Rime.Estimates.Repair.Moves.Kem
