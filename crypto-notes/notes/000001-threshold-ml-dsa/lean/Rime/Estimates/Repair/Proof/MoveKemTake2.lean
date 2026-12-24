import Rime.Estimates.Repair.Proof.MoveKemTake
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
theorem Good.takes {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : Good s bk A B) (n : ℕ) :
    Good { s with takes := n } bk A B :=
  ⟨g.keys, g.same, g.seed, g.coin, g.seedNone, g.coinMade, g.made, g.nodup, g.fresh, g.pairs, g.gifts, g.signers, g.shown,
    g.cap, g.giftsNodup, g.disj⟩
omit M in
theorem calls_cover_one (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    Law.Calls onShaped (cover' (T := T) 1 s k gid q n) 0 := by
  unfold cover'; rw [if_neg (by decide)]
  refine calls_add (n := 0) (m := 0) (calls_below _) fun _ => calls_add (n := 0) (m := 0) ?_ fun _ => trivial
  exact calls_add (n := 0) (m := 0) (calls_fresh _ _) fun _ => calls_add (n := 0) (m := 0) (calls_fresh _ _) fun _ => trivial
omit M in
theorem leaves_shut_one (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) :
    Leaves (fun y => Calm s y.2 ∧ y.2.lost = s.lost) (shut (T := T) 1 s k gid j secret) := by
  unfold shut
  refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
  exact ⟨⟨rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h h' => ⟨h, h'⟩⟩, by simp⟩
omit M in
theorem leaves_cover_one (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    Leaves (fun y => Calm s y.2 ∧ y.2.lost = s.lost) (cover' (T := T) 1 s k gid q n) := by
  unfold cover'; rw [if_neg (by decide)]
  refine leaves_bind (leaves_true _) fun x _ => leaves_bind (leaves_shut_one s k gid (number q) _) fun y hy => ?_
  show (fun y : (Option Box × List Key) × Over G => Calm s y.2 ∧ y.2.lost = s.lost) (if _ then _ else _)
  split
  · exact hy
  · exact hy
def tailL (s₂ : Over G) (k : ℕ) (r : RecoveryData G) (gid : Dig) (q : Party G) (x : List (List (Still.Offer G))) :
    Mid T ((Option Box × List Bool × List Key) × Over G) := do
  let y ← below (.adopt r q x.flatten)
  if y.1 then (fun z => ((z.1.1, y.2.1, z.1.2), z.2)) <$> cover' 1 { s₂ with count := s₂.count + 1 } k gid q s₂.count
  else pure ((none, y.2), s₂)
omit M in
theorem tail_up (s₂ : Over G) (k : ℕ) (r : RecoveryData G) (gid : Dig) (q : Party G) (x : List (List (Still.Offer G))) :
    (up (below (.adopt r q x.flatten)) >>= fun y => if y.1 then (fun z => ((z.1.1, y.2.1, z.1.2), z.2)) <$>
      up (cover' 1 { s₂ with count := s₂.count + 1 } k gid q s₂.count) else pure ((none, y.2), s₂) : Top T _) =
    up (tailL s₂ k r gid q x) := by
  unfold tailL
  refine Eq.trans ?_ (Hop.via_bind ..).symm
  refine congrArg _ (funext fun y => ?_)
  cases y.1
  · rfl
  · exact up_map ..
theorem couple_tail (s₂ : Over G) (k : ℕ) (r : RecoveryData G) (gid : Dig) (q : Party G) (x : List (List (Still.Offer G)))
    (t₁ : Still.State T) (b₁ : Bk G × Unit) (A₁ : Tab (V3 T)) (B₁ : Tab (V5 T)) (g₁ : Good s₂ b₁.1 A₁ B₁)
    (ag₁ : ∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) :
    LC law3 law5 ((tailL s₂ k r gid q x).serve down t₁) A₁ ((up (tailL s₂ k r gid q x)).serve (downL true c) (t₁, b₁)) B₁ Post := by
  rw [serve_up]
  have calls : Law.Calls markShaped ((tailL (T := T) s₂ k r gid q x).serve down t₁) 0 := by
    refine calls_serve_down (fun sp => (Shaped sp).isSome) ?_ t₁
    unfold tailL
    refine calls_add (n := 0) (m := 0) (calls_below _) fun y => ?_
    split
    · exact calls_fmap _ (calls_cover_one ..)
    · trivial
  have lv : Leaves (fun y => Calm s₂ y.1.2) ((tailL (T := T) s₂ k r gid q x).serve down t₁) := by
    refine leaves_serve (P := fun y : (Option Box × List Bool × List Key) × Over G => Calm s₂ y.2) ?_ t₁
    unfold tailL
    refine leaves_bind (leaves_true _) fun y _ => ?_
    split
    · exact leaves_bind (leaves_cover_one { s₂ with count := s₂.count + 1 } k gid q s₂.count) fun _ h => h.1
    · exact Calm.refl s₂
  refine ((LC.left (ν := law3) (μ := Lasting.law) markShaped _ A₁ B₁ calls fun z hz => ?_).leaves lv).mapR
    fun u A₂ u' B₂ ⟨⟨e, ha, hb, hw⟩, hs⟩ => ?_
  · rcases z with sp | o
    · exact g₁.same sp fun hm => by obtain ⟨gid, e, -⟩ := g₁.moved hm; simp [markShaped, e] at hz
    · exact ag₁ o
  · subst e
    exact ⟨rfl, rfl, fun o => ha (.inr o) rfl, fun _ => g₁.kept hs ha hb hw⟩
theorem couple_take_some (k : ℕ) (r : RecoveryData G) (q : Party G) (gid : Dig) (F : List (Party G × Parcel G)) {s₁ s₂ : Over G}
    {pl : List (Lab G)} (hp : addPair s₁.pairs (k, gid, q) = some pl) (e₂ : s₂ = { s₁ with pairs := pl, takes := s₁.takes + 1 })
    (hq : Honest q) (hn : gid ∈ s₁.near.map (·.1)) (hfar : gid ∉ s₁.far) (t₁ : Still.State T) (b : Bk G × Unit)
    (A₁ : Tab (V3 T)) (B₁ : Tab (V5 T)) (g₁ : Good s₁ b.1 A₁ B₁) (ag₁ : ∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) :
    LC law3 law5 ((pairOf k gid q >>= fun e => F.mapM (offers 1 s₂ k gid q e.2) >>= tailL s₂ k r gid q).serve down t₁) A₁
      ((kem (.key (k, gid, q)) >>= fun _ => F.mapM (lastOffers k gid q) >>= fun x => up (below (.adopt r q x.flatten)) >>=
        fun y => if y.1 then (fun z => ((z.1.1, y.2.1, z.1.2), z.2)) <$>
          up (cover' 1 { s₂ with count := s₂.count + 1 } k gid q s₂.count) else pure ((none, y.2), s₂)).serve
        (downL true c) (t₁, b)) B₁ Post := by
  obtain ⟨epl, room⟩ := addPair_some hp
  have hroom : (k, gid, q) ∈ b.1.keys ∨ b.1.keys.length < M.keys := by
    rw [g₁.keys]; by_cases h : (k, gid, q) ∈ s₁.pairs
    · exact .inl h
    · exact .inr (room h)
  have hAB : A₁ (.inl (kemCell (k, gid, q))) = B₁ (.inr (.inl (k, gid, q))) := by
    by_cases h : (k, gid, q) ∈ s₁.pairs
    · exact g₁.seed _ h
    · have nm : ¬ Moved s₁ (kemCell (k, gid, q)) := by
        rintro (⟨l, hl, e⟩ | ⟨d, _, e⟩)
        · exact h (kemCell_inj e ▸ hl)
        · exact coin_ne_kem d _ e.symm
      rw [g₁.same _ nm, g₁.fresh _ gid (shaped_kem hq) hfar nm, g₁.seedNone _ h]; rfl
  rw [pairOf_bind_serve, key_serve c _ _ _ _ hroom]
  refine LC.bind (I := fun v A₂ v' B₂ => v = v' ∧ A₂ = update A₁ (.inl (kemCell (k, gid, q))) (some v) ∧
      B₂ = update B₁ (.inr (.inl (k, gid, q))) (some v) ∧
      (B₁ (.inr (.inl (k, gid, q))) = none ∨ B₁ (.inr (.inl (k, gid, q))) = some v)) ?_
    fun v A₂ v' B₂ ⟨e1, e2, e3, e4⟩ => ?_
  · cases e : B₁ (.inr (.inl (k, gid, q))) with
    | some v => exact LC.set (hAB.trans e) e ⟨rfl, (update_eq_self_iff.2 (hAB.trans e).symm).symm,
        (update_eq_self_iff.2 e.symm).symm, .inr rfl⟩
    | none =>
      exact LC.fresh (z := (Sum.inl (kemCell (k, gid, q)) : Z3 T)) (z' := (Sum.inr (Sum.inl (k, gid, q)) : Z5 T))
        (f := fun v : Dig => v) (hAB.trans e) e (by exact law_seed (k, gid, q))
        fun v => ⟨rfl, by convert rfl, by convert rfl, .inl rfl⟩
  · subst e1 e2 e3
    have g₂ : Good s₂ (b.1.add (k, gid, q)) _ _ := e₂ ▸ (g₁.pairOnly hp hn hq v e4).takes (s₁.takes + 1)
    have hk : (k, gid, q) ∈ (b.1.add (k, gid, q)).keys := by
      rw [g₂.keys, e₂]; show _ ∈ pl; rw [epl]; split_ifs with h
      · exact h
      · simp
    rw [Keygen.serve_bind', Keygen.serve_bind']
    refine (LC.mapM c (offers 1 s₂ k gid q (G.W.kem.gen v).2) (lastOffers k gid q) (fun _ A bk B => Good s₂ bk.1 A B ∧
        (∀ o, A (.inr o) = B (.inl (.inr o))) ∧ B (.inr (.inl (k, gid, q))) = some v ∧ (k, gid, q) ∈ bk.1.keys)
      (fun b₀ t A bk B ⟨h1, h2, h3, h4⟩ => couple_offer c (l₀ := (k, gid, q)) b₀ t A bk B h1 h2 h3 h4) F t₁ _
      (b.1.add (k, gid, q), ()) _ ⟨g₂, fun o => ?_, by simp only [update_self]; rfl, hk⟩).bind
      fun u A₃ u' B₃ ⟨f1, f2, h1, h2, _⟩ => ?_
    · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ag₁ o
    · obtain ⟨x, t₃⟩ := u; obtain ⟨x', t₃', b₃⟩ := u'
      simp only at f1 f2 h1; subst f1 f2
      dsimp only; rw [tail_up]
      exact couple_tail c s₂ k r gid q x t₃ b₃ A₃ B₃ h1 h2
theorem couple_take (k : ℕ) (r : RecoveryData G) (q : Party G) (l : List (Party G × Parcel G)) {s : Over G} (t : Still.State T)
    (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T)) (hl : s.lost = false) (g : Good s b.1 A B)
    (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) : Couple c (.take k r q l) ((s, t), A) (((s, t), b), B) := by
  refine couple_special c t b A B hl ?_
  show LC law3 law5 ((if _ then _ else _ : Mid T _).serve down t) A ((if _ then _ else _ : Top T _).serve (downL true c) (t, b)) B Post
  split_ifs with hk
  · refine couple_checked c r (none, [], []) _ _ t b A B g ag fun gid pub t₁ A₁ B₁ hfar g₁ ag₁ => ?_
    cases hp : (if l.length ≤ G.n ∧ s.takes < M.restores then addPair s.pairs (k, gid, q) else none) with
    | none => exact .pure ⟨rfl, rfl, ag₁, fun _ => g₁⟩
    | some pl =>
      have hp' : addPair s.pairs (k, gid, q) = some pl := by
        split_ifs at hp; exact hp
      exact couple_take_some c k r q gid _ (s₁ := { s with near := (gid, pub) :: s.near }) hp' rfl hk.2 (by simp) hfar
        t₁ b A₁ B₁ g₁ ag₁
  · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
end Rime.Estimates.Repair.Moves.Kem
