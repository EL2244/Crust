import Rime.Estimates.Repair.Proof.MoveKemCallsP
import Rime.Estimates.Repair.Proof.MoveKemRelF
import Rime.Estimates.Repair.Proof.MoveKemTake2
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β γ : Type} [M : Caps] (c : Win)
theorem LC.mapMF {ι : Type} (f : ι → Mid T γ) (f' : ι → Top T γ)
    (Inv : Still.State T → Tab (V3 T) → Bk G × Unit → Tab (V5 T) → Prop)
    (h : ∀ i t A bk B, Inv t A bk B → LC law3 law5 ((f i).serve down t) A ((f' i).serve (downL false c) (t, bk)) B
      fun r A' r' B' => r.1 = r'.1 ∧ r.2 = r'.2.1 ∧ Inv r.2 A' r'.2.2 B') :
    ∀ (F : List ι) t A bk B, Inv t A bk B → LC law3 law5 ((F.mapM f).serve down t) A ((F.mapM f').serve (downL false c) (t, bk)) B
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
theorem GoodF.takes {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) (n : ℕ) :
    GoodF { s with takes := n } bk A B :=
  ⟨g.keys, g.same, g.seed, g.coin, g.seedNone, g.coinMade, g.made, g.nodup, g.fresh, g.pairs, g.gifts, g.signers, g.shown,
    g.cap, g.giftsNodup, g.disj, g.sent, g.keyFresh, g.keyNone⟩
omit M in
theorem cover'_twoF (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    cover' (T := T) 2 s k gid q n = cover' 1 s k gid q n := by
  unfold cover'; rw [if_neg (by decide), if_neg (by decide)]; simp only [shut_two]
omit M in
theorem calls_cover_oneF (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    Law.Calls (midMark (T := T) fun sp => (Shaped sp).isSome || isKey sp) (cover' 1 s k gid q n) 0 := by
  unfold cover'; rw [if_neg (by decide)]
  refine calls_add (n := 0) (m := 0) (calls_below' _ _) fun _ => calls_add (n := 0) (m := 0) ?_ fun _ => trivial
  exact calls_add (n := 0) (m := 0) (calls_call _ (Nat.le_refl 0)) fun _ =>
    calls_add (n := 0) (m := 0) (calls_call _ (Nat.le_refl 0)) fun _ => trivial
omit M in
theorem leaves_shut_oneF (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) :
    Leaves (fun y => Calm s y.2 ∧ y.2.sent = s.sent) (shut (T := T) 1 s k gid j secret) := by
  unfold shut
  refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
  exact ⟨⟨rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h h' => ⟨h, h'⟩⟩, rfl⟩
omit M in
theorem leaves_cover_oneF (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    Leaves (fun y => Calm s y.2 ∧ y.2.sent = s.sent) (cover' (T := T) 1 s k gid q n) := by
  unfold cover'; rw [if_neg (by decide)]
  refine leaves_bind (leaves_true _) fun x _ => leaves_bind (leaves_shut_oneF s k gid (number q) _) fun y hy => ?_
  show (fun y : (Option Box × List Key) × Over G => Calm s y.2 ∧ y.2.sent = s.sent) (if _ then _ else _)
  split
  · exact hy
  · exact hy
theorem couple_tailF (s₂ : Over G) (k : ℕ) (r : RecoveryData G) (gid : Dig) (q : Party G) (x : List (List (Still.Offer G)))
    (t₁ : Still.State T) (b₁ : Bk G × Unit) (A₁ : Tab (V3 T)) (B₁ : Tab (V5 T)) (g₁ : GoodF s₂ b₁.1 A₁ B₁)
    (ag₁ : ∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) :
    LC law3 law5 ((tailL s₂ k r gid q x).serve down t₁) A₁ ((up (tailL s₂ k r gid q x)).serve (downL false c) (t₁, b₁)) B₁
      PostF := by
  rw [serve_up]
  have calls : Law.Calls markF ((tailL (T := T) s₂ k r gid q x).serve down t₁) 0 := by
    refine calls_serve_down (fun sp => (Shaped sp).isSome || isKey sp) ?_ t₁
    unfold tailL
    refine calls_add (n := 0) (m := 0) (calls_below' _ _) fun y => ?_
    split
    · exact calls_fmap _ (calls_cover_oneF ..)
    · trivial
  have lv : Leaves (fun y => Calm s₂ y.1.2 ∧ y.1.2.sent = s₂.sent) ((tailL (T := T) s₂ k r gid q x).serve down t₁) := by
    refine leaves_serve (P := fun y : (Option Box × List Bool × List Key) × Over G => Calm s₂ y.2 ∧ y.2.sent = s₂.sent) ?_ t₁
    unfold tailL
    refine leaves_bind (leaves_true _) fun y _ => ?_
    split
    · exact leaves_bind (leaves_cover_oneF { s₂ with count := s₂.count + 1 } k gid q s₂.count) fun _ h => h
    · exact ⟨Calm.refl s₂, rfl⟩
  refine ((LC.left (ν := law3) (μ := Lasting.law) markF _ A₁ B₁ calls fun z hz => ?_).leaves lv).mapR
    fun u A₂ u' B₂ ⟨⟨e, ha, hb, hw⟩, hs⟩ => ?_
  · rcases z with sp | o
    · exact g₁.same sp fun hm => by simp [g₁.moved hm] at hz
    · exact ag₁ o
  · subst e
    exact ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun _ => g₁.kept hs.1 hs.2 ha hb hw⟩
theorem GoodF.pairOnly {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {l₀ : Lab G}
    {pl : List (Lab G)} (hp : addPair s.pairs l₀ = some pl) (hn : l₀.2.1 ∈ s.near.map (·.1)) (hq : Honest l₀.2.2) (v : Dig)
    (hv : B (.inr (.inl l₀)) = none ∨ B (.inr (.inl l₀)) = some v) :
    GoodF { s with pairs := pl } (bk.add l₀) (update A (.inl (kemCell l₀)) (some v)) (update B (.inr (.inl l₀)) (some v)) := by
  obtain ⟨epl, _⟩ := addPair_some hp
  have mem : ∀ l, l ∈ pl ↔ l ∈ s.pairs ∨ l = l₀ := fun l => by
    rw [epl]; split_ifs with h
    · exact ⟨.inl, fun h' => h'.elim id fun e => e ▸ h⟩
    · simp
  have ml : ∀ z, Moved s z → Moved { s with pairs := pl } z :=
    fun z h => h.elim (fun ⟨l, hl, e⟩ => .inl ⟨l, (mem l).2 (.inl hl), e⟩) .inr
  have mlF : ∀ z, MovedF s z → MovedF { s with pairs := pl } z := fun z h => h.elim (fun h => .inl (ml z h)) .inr
  have m0 : MovedF { s with pairs := pl } (kemCell l₀) := .inl (.inl ⟨l₀, (mem l₀).2 (.inr rfl), rfl⟩)
  have seedv : ∀ x, B (.inr (.inl l₀)) = some x → x = v := fun x h => by
    rcases hv with h' | h' <;> rw [h'] at h <;> simp_all
  have keyA : ∀ m, update A (.inl (kemCell l₀)) (some v) (.inl (.key m)) = A (.inl (.key m)) :=
    fun m => update_of_ne (by simp [kemCell]) ..
  refine ⟨?_, fun z hz => ?_, fun l hl => ?_, fun d hd => ?_, fun l hl => ?_, fun l d hn' => ?_, fun e he => ?_, g.nodup,
    fun z gid e hf hm => ?_, fun l hl => ?_, g.gifts, g.signers, fun y hy => ?_, g.cap, g.giftsNodup, g.disj,
    g.sent.imp fun {o e} ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, by rw [keyA]; exact h5⟩,
    fun m hm => by rw [keyA]; exact g.keyFresh m hm, fun m => by rw [update_of_ne (by simp)]; exact g.keyNone m⟩
  · show (Lasting.Book.add bk l₀).keys = pl
    unfold Lasting.Book.add; dsimp only; rw [g.keys, epl]
    by_cases h : l₀ ∈ s.pairs <;> simp [h]
  · have ne : z ≠ kemCell l₀ := fun e => hz (e ▸ m0)
    rw [update_of_ne (by simpa using ne), update_of_ne (by simp)]
    exact g.same z fun h => hz (mlF z h)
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
end Rime.Estimates.Repair.Moves.Kem
