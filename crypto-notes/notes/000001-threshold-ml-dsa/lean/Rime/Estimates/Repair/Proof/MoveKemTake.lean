import Rime.Estimates.Repair.Proof.MoveKemGive
import Rime.Estimates.Repair.Proof.MoveKemGiveCouple
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β γ : Type} [M : Caps] (c : Win)
omit M in
theorem pairOf_bind_serve (k : ℕ) (gid : Dig) (q : Party G) (K : G.W.kem.EK × G.W.kem.DK → Mid T β) (t₁ : Still.State T) :
    (pairOf k gid q >>= K).serve down t₁ =
      (call (Sum.inl (kemCell (k, gid, q))) : Prog (Z3 T) (V3 T) Dig) >>= fun v => (K (G.W.kem.gen v)).serve down t₁ := rfl
theorem downL_dec (l : Lab G) (ct : G.W.kem.CT) (t₁ : Still.State T) (b : Bk G × Unit) (h : l ∈ b.1.keys) :
    downL true c (.inl (.inl (.dec l ct))) (t₁, b) = (fun x => (some (G.W.kem.dec (G.W.kem.gen x).2 ct), t₁,
      ({ b.1 with seen := (l, ct) :: b.1.seen }, ()))) <$> (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig) := by
  obtain ⟨bk, ⟨⟩⟩ := b
  rw [downL_last]
  unfold lastHost lastingG lasting
  simp only [Lasting.serve]
  rw [if_pos h]; rfl
theorem dec_serve (l : Lab G) (ct : G.W.kem.CT) (t₁ : Still.State T) (b : Bk G × Unit) (K : Option Key → Top T β)
    (h : l ∈ b.1.keys) :
    (kem (.dec l ct) >>= K).serve (downL true c) (t₁, b) = (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig) >>=
      fun x => (K (some (G.W.kem.dec (G.W.kem.gen x).2 ct))).serve (downL true c) (t₁, ({ b.1 with seen := (l, ct) :: b.1.seen }, ())) := by
  rw [Keygen.serve_bind']; unfold kem
  rw [serve_call, downL_dec c l ct t₁ b h, bind_map_left]
theorem Good.pairOnly {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) {l₀ : Lab G}
    {pl : List (Lab G)} (hp : addPair s.pairs l₀ = some pl) (hn : l₀.2.1 ∈ s.near.map (·.1)) (hq : Honest l₀.2.2) (v : Dig)
    (hv : B (.inr (.inl l₀)) = none ∨ B (.inr (.inl l₀)) = some v) :
    Good { s with pairs := pl } (bk.add l₀) (update A (.inl (kemCell l₀)) (some v)) (update B (.inr (.inl l₀)) (some v)) := by
  obtain ⟨epl, _⟩ := addPair_some hp
  have mem : ∀ l, l ∈ pl ↔ l ∈ s.pairs ∨ l = l₀ := fun l => by
    rw [epl]; split_ifs with h
    · exact ⟨.inl, fun h' => h'.elim id fun e => e ▸ h⟩
    · simp
  have ml : ∀ z, Moved s z → Moved { s with pairs := pl } z :=
    fun z h => h.elim (fun ⟨l, hl, e⟩ => .inl ⟨l, (mem l).2 (.inl hl), e⟩) .inr
  have m0 : Moved { s with pairs := pl } (kemCell l₀) := .inl ⟨l₀, (mem l₀).2 (.inr rfl), rfl⟩
  have seedv : ∀ x, B (.inr (.inl l₀)) = some x → x = v := fun x h => by
    rcases hv with h' | h' <;> rw [h'] at h <;> simp_all
  refine ⟨?_, fun z hz => ?_, fun l hl => ?_, fun d hd => ?_, fun l hl => ?_, fun l d hn' => ?_, fun e he => ?_, g.nodup,
    fun z gid e hf hm => ?_, fun l hl => ?_, g.gifts, g.signers, fun y hy => ?_, g.cap, g.giftsNodup, g.disj⟩
  · show (Lasting.Book.add bk l₀).keys = pl
    unfold Lasting.Book.add; dsimp only; rw [g.keys, epl]
    by_cases h : l₀ ∈ s.pairs <;> simp [h]
  · have ne : z ≠ kemCell l₀ := fun e => hz (e ▸ m0)
    rw [update_of_ne (by simpa using ne), update_of_ne (by simp)]
    exact g.same z fun h => hz (ml z h)
  · by_cases e : l = l₀
    · subst e; simp only [update_self]; rfl
    · rw [update_of_ne (by simpa using fun h => e (kemCell_inj h)), update_of_ne (by simpa using e)]
      exact g.seed l (((mem l).1 hl).resolve_right e)
  · obtain ⟨l, e, h⟩ := g.coin d hd
    refine ⟨l, e, ?_⟩
    rw [update_of_ne (by simpa using coin_ne_kem d l₀), update_of_ne (by simp)]; exact h
  · have h1 : l ∉ s.pairs := fun h => hl ((mem l).2 (.inl h))
    have h2 : l ≠ l₀ := fun h => hl ((mem l).2 (.inr h))
    rw [update_of_ne (by simpa using h2)]; exact g.seedNone l h1
  · rw [update_of_ne (by simp)] at hn'; exact g.coinMade l d hn'
  · obtain ⟨h1, h2, x, m, h3, h4, h5⟩ := g.made e he
    refine ⟨h1, h2, x, m, ?_, by rw [update_of_ne (by simp)]; exact h4, h5⟩
    by_cases el : e.1 = l₀
    · rw [el] at h3 ⊢; rw [update_self, seedv x h3]
    · rw [update_of_ne (by simpa using el)]; exact h3
  · rw [update_of_ne (by simp)]; exact g.fresh z gid e hf fun h => hm (ml z h)
  · rcases (mem l).1 hl with h | h
    · exact g.pairs l h
    · subst h; exact ⟨hn, hq⟩
  · obtain ⟨h1, x, h2, h3⟩ := g.shown y hy
    refine ⟨(mem _).2 (.inl h1), x, ?_, h3⟩
    by_cases el : (y.2.2.2, y.1, y.2.1) = l₀
    · rw [el] at h2 ⊢; rw [update_self, seedv x h2]
    · rw [update_of_ne (by simpa using el)]; exact h2
theorem LC.mapM {ι : Type} (f : ι → Mid T γ) (f' : ι → Top T γ)
    (Inv : Still.State T → Tab (V3 T) → Bk G × Unit → Tab (V5 T) → Prop)
    (h : ∀ i t A bk B, Inv t A bk B → LC law3 law5 ((f i).serve down t) A ((f' i).serve (downL true c) (t, bk)) B
      fun r A' r' B' => r.1 = r'.1 ∧ r.2 = r'.2.1 ∧ Inv r.2 A' r'.2.2 B') :
    ∀ (F : List ι) t A bk B, Inv t A bk B → LC law3 law5 ((F.mapM f).serve down t) A ((F.mapM f').serve (downL true c) (t, bk)) B
      fun r A' r' B' => r.1 = r'.1 ∧ r.2 = r'.2.1 ∧ Inv r.2 A' r'.2.2 B' := by
  intro F
  induction F with
  | nil => intro t A bk B hi; exact .pure ⟨rfl, rfl, hi⟩
  | cons i F ih =>
    intro t A bk B hi
    rw [List.mapM_cons, List.mapM_cons, Keygen.serve_bind', Keygen.serve_bind']
    refine (h i t A bk B hi).bind fun r A' r' B' ⟨e1, e2, hi'⟩ => ?_
    obtain ⟨r1, r2⟩ := r; obtain ⟨r1', r2', r3'⟩ := r'
    simp only at e1 e2 hi'; subst e1 e2
    rw [Keygen.serve_bind', Keygen.serve_bind']
    exact (ih r2 A' r3' B' hi').bind fun u A'' u' B'' ⟨f1, f2, hi''⟩ => .pure ⟨by rw [f1], f2, hi''⟩
omit M in
theorem offers_one (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (b : Party G × Parcel G) :
    offers 1 s k gid q dk b = (fun y => (common b.1 q).zip ((hide b.2.2 y).map .inl)) <$>
      (plain (G.W.kem.dec dk b.2.1) gid b.1 q b.2.1 : Mid T _) := rfl
omit M in
theorem calls_fmap {Q : Type} {R : Q → Type} {m : Q → Bool} {p : Prog Q R α} (f : α → β) (h : Law.Calls m p 0) :
    Law.Calls m (f <$> p) 0 := calls_add (n := 0) (m := 0) h fun _ => trivial
omit M in
theorem calls_plain (key : Key) (gid : Dig) (j q : Party G) (ct : G.W.kem.CT) : Law.Calls onShaped (plain (T := T) key gid j q ct) 0 :=
  calls_fmap _ (calls_text _ (calls_stream ..))
omit M in
theorem up_map (f : α → β) (p : Mid T α) : (f <$> up p : Top T β) = up (f <$> p) := (Hop.via_map ..).symm
theorem Good.seen {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) (x : List (Lab G × G.W.kem.CT)) :
    Good s { bk with seen := x } A B :=
  ⟨g.keys, g.same, g.seed, g.coin, g.seedNone, g.coinMade, g.made, g.nodup, g.fresh, g.pairs, g.gifts, g.signers, g.shown,
    g.cap, g.giftsNodup, g.disj⟩
theorem couple_offer {s : Over G} {l₀ : Lab G} {v : Dig} (b₀ : Party G × Parcel G) (t : Still.State T) (A : Tab (V3 T))
    (bk : Bk G × Unit) (B : Tab (V5 T)) (g : Good s bk.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o)))
    (hv : B (.inr (.inl l₀)) = some v) (hk : l₀ ∈ bk.1.keys) :
    LC law3 law5 ((offers 1 s l₀.1 l₀.2.1 l₀.2.2 (G.W.kem.gen v).2 b₀).serve down t) A
      ((lastOffers l₀.1 l₀.2.1 l₀.2.2 b₀).serve (downL true c) (t, bk)) B fun r A' r' B' => r.1 = r'.1 ∧ r.2 = r'.2.1 ∧
        (Good s r'.2.2.1 A' B' ∧ (∀ o, A' (.inr o) = B' (.inl (.inr o))) ∧ B' (.inr (.inl l₀)) = some v ∧ l₀ ∈ r'.2.2.1.keys) := by
  rw [offers_one]
  unfold lastOffers
  rw [dec_serve c l₀ b₀.2.1 t bk _ hk]
  refine LC.readR hv ?_
  dsimp only
  rw [up_map, serve_up]
  refine (LC.left (μ := Lasting.law) markShaped _ A B ?_ fun z hz => ?_).mapR fun r A' r' B' ⟨e, ha, hb, hw⟩ => ?_
  · exact calls_serve_down (fun sp => (Shaped sp).isSome) (calls_fmap _ (calls_plain ..)) t
  · rcases z with sp | o
    · exact g.same sp fun hm => by obtain ⟨gid, e, -⟩ := g.moved hm; simp [markShaped, e] at hz
    · exact ag o
  · subst e
    exact ⟨rfl, rfl, (g.kept (Calm.refl s) ha hb hw).seen _, fun o => ha (.inr o) rfl, by rw [hw]; exact hv, hk⟩
end Rime.Estimates.Repair.Moves.Kem
