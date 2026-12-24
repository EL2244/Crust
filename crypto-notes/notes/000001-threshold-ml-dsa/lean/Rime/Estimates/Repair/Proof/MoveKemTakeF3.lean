import Rime.Estimates.Repair.Proof.MoveKemPubF
import Rime.Estimates.Repair.Proof.MoveKemTakeF
import Rime.Estimates.Repair.Proof.MoveKemTakeF2
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
theorem couple_take_someF (k : ℕ) (r : RecoveryData G) (q : Party G) (gid : Dig) (F : List (Party G × Parcel G)) {s₁ s₂ : Over G}
    {pl : List (Lab G)} (hp : addPair s₁.pairs (k, gid, q) = some pl) (e₂ : s₂ = { s₁ with pairs := pl, takes := s₁.takes + 1 })
    (hq : Honest q) (hn : gid ∈ s₁.near.map (·.1)) (hfar : gid ∉ s₁.far) (t₁ : Still.State T) (b : Bk G × Unit)
    (A₁ : Tab (V3 T)) (B₁ : Tab (V5 T)) (g₁ : GoodF s₁ b.1 A₁ B₁) (ag₁ : ∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) :
    LC law3 law5 ((pairOf k gid q >>= fun e => F.mapM (offers 2 s₂ k gid q e.2) >>= tailL s₂ k r gid q).serve down t₁) A₁
      ((kem (.key (k, gid, q)) >>= fun _ => F.mapM (lastOffers k gid q) >>= fun x => up (below (.adopt r q x.flatten)) >>=
        fun y => if y.1 then (fun z => ((z.1.1, y.2.1, z.1.2), z.2)) <$>
          up (cover' 1 { s₂ with count := s₂.count + 1 } k gid q s₂.count) else pure ((none, y.2), s₂)).serve
        (downL false c) (t₁, b)) B₁ PostF := by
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
      have nmF : ¬ MovedF s₁ (kemCell (k, gid, q)) := fun h' => h'.elim nm fun ⟨_, _, e⟩ => by simp [kemCell] at e
      rw [g₁.same _ nmF, g₁.fresh _ gid (shaped_kem hq) hfar nm, g₁.seedNone _ h]; rfl
  rw [pairOf_bind_serve, key_serveF c _ _ _ _ hroom]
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
    have g₂ : GoodF s₂ (b.1.add (k, gid, q)) _ _ := e₂ ▸ (g₁.pairOnly hp hn hq v e4).takes (s₁.takes + 1)
    have hk : (k, gid, q) ∈ (b.1.add (k, gid, q)).keys := by
      rw [g₂.keys, e₂]; show _ ∈ pl; rw [epl]; split_ifs with h
      · exact h
      · simp
    rw [Keygen.serve_bind', Keygen.serve_bind']
    refine (LC.mapMF c (offers 2 s₂ k gid q (G.W.kem.gen v).2) (lastOffers k gid q) (fun _ A bk B => GoodF s₂ bk.1 A B ∧
        (∀ o, A (.inr o) = B (.inl (.inr o))) ∧ B (.inr (.inl (k, gid, q))) = some v ∧ (k, gid, q) ∈ bk.1.keys)
      (fun b₀ t A bk B ⟨h1, h2, h3, h4⟩ => couple_offerF c (l₀ := (k, gid, q)) b₀ t A bk B h1 h2 h3 h4) F t₁ _
      (b.1.add (k, gid, q), ()) _ ⟨g₂, fun o => ?_, by simp only [update_self]; rfl, hk⟩).bind
      fun u A₃ u' B₃ ⟨f1, f2, h1, h2, _⟩ => ?_
    · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ag₁ o
    · obtain ⟨x, t₃⟩ := u; obtain ⟨x', t₃', b₃⟩ := u'
      simp only at f1 f2 h1; subst f1 f2
      dsimp only; rw [tail_up]
      exact couple_tailF c s₂ k r gid q x t₃ b₃ A₃ B₃ h1 h2
theorem couple_takeF (k : ℕ) (r : RecoveryData G) (q : Party G) (l : List (Party G × Parcel G)) {s : Over G} (t : Still.State T)
    (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T)) (hl : s.lost = false) (g : GoodF s b.1 A B)
    (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) : CoupleF c (.take k r q l) ((s, t), A) (((s, t), b), B) := by
  refine couple_specialF c t b A B hl ?_
  show LC law3 law5 ((if _ then _ else _ : Mid T _).serve down t) A ((if _ then _ else _ : Top T _).serve (downL false c) (t, b)) B
    PostF
  split_ifs with hk
  · refine couple_checkedF c r (none, [], []) _ _ t b A B g ag fun gid pub t₁ A₁ B₁ hfar g₁ ag₁ => ?_
    cases hp : (if l.length ≤ G.n ∧ s.takes < M.restores then addPair s.pairs (k, gid, q) else none) with
    | none => exact .pure ⟨rfl, rfl, ag₁, fun _ => g₁⟩
    | some pl =>
      have hp' : addPair s.pairs (k, gid, q) = some pl := by
        split_ifs at hp; exact hp
      simp only [cover'_twoF]
      exact couple_take_someF c k r q gid _ (s₁ := { s with near := (gid, pub) :: s.near }) hp' rfl hk.2 (by simp) hfar
        t₁ b A₁ B₁ g₁ ag₁
  · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
end Rime.Estimates.Repair.Moves.Kem
