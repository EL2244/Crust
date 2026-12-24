import Pingo.Game.Honest.Pool

/-! # Pingo, an honest run: steps 5 to 7 -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {Y : Crew Γ} {w w' : World Γ} {x : Ready Γ} {z : Ideal Γ} {b : Serial}
instance : Nonempty (Secret Γ) := let ⟨a, _⟩ := Γ.draws.fix.support_nonempty; ⟨{ leaf := a.1, salt := 0, held := a.2 }⟩
namespace Crew
/-- The digest `μ` of the message. -/
abbrev mu (Y : Crew Γ) : Bytes := muOf (hashOf Y.g) Y.p.key.pk (format Y.J.msg)
variable (Y x z b) in
/-- Block `b` is as Roots left it. -/
def Fresh (w : World Γ) : Prop := ∀ j, (Y.X j).Rooted z.tapes x.pid b ((x.m j).root b) (Y.B w j b) (Y.V w j)
variable (Y x z b) in
/-- Block `b` after Score. -/
structure Scored (u : Opened Γ) (w : World Γ) (y : Slot Γ → Serial → Dig) (r : Slot Γ → Picks) : Prop where
  idle : ∀ j, ¬ Γ.Active b j → Y.B w j b = .approved u.ct
  state : ∀ i, Y.B w (Y.J.seat b i) b = .scored (y i) u.ct (r i)
  root : ∀ i, (x.m (Y.J.seat b i)).root b = some (treeOf (nodeAt Y.g x.pid b (Y.J.party b i)) (placed Y.J.L (y i)) Y.J.L.depth 1)
  o : ∀ k i, u.o k i = (r i k).elim 0 (·.2)
  none : ∀ k, ¬ k < Y.J.L.size → u.pick k = none
  each : ∀ k < Y.J.L.size, u.pick k = chooseOf (hashOf Y.g) Γ.rules Y.p.key Y.mu (u.sum k) ∧ ∃ a : Slot Γ → Secret Γ,
    u.sum k = ∑ i, JointTest.cells (image Y.p.key.1.2 (JointTest.parts (a i).nonce)) ∧ ∀ i, (Y.V w (Y.J.seat b i)).att b k = some (a i) ∧
      ∃ h, (Y.X (Y.J.seat b i)).Nonced z.tapes x.pid x.tr b (y i) k (a i) h ∧
        (Y.X (Y.J.seat b i)).Scored z.tapes x.pid x.tr b k ((u.pick k).map (·.2)) h (a i) (r i k)
theorem can_reveal {j : Place Γ} {pool : Pool Γ} {ok cm sum u s o t} (h : ok 1 = some (univ.map Y.J.L.S.toEmbedding, Y.J.msg))
    (c : Can (Y.X j).rel (blocking Y.p.key Y.J.L j pool x.m x.tr b ok (.reveal 1 b cm sum) u) s o t) :
    Can (Y.X j).rel (reveal Y.J.L j pool x.tr b Y.mu cm sum u) s o t := by
  rw [blocking, h, Option.elim_some, if_pos rfl] at c
  exact (gives_fips (X := Y.X j) (gives_digest _ _ _)).seq.1 c
theorem sum_idle (few : Γ.row.active ≤ Γ.row.T) (j : Place Γ) (i : Slot Γ) (f : Place Γ → Sd) (sd : Sd) :
    (sd + ∑ p, (if Γ.seat j b i ∈ Γ.keepers b ∧ ¬ Γ.Active b p then f p else 0)) -
      (∑ p : {j // ¬ Γ.Active b j}, if Keeps i then f p else 0) = sd := by
  rw [sub_eq_iff_eq_add, add_right_inj]
  by_cases h : Keeps i
  · simp only [h, (keepers_seat few j b i).2 h, true_and, if_true]
    rw [← sum_filter, sum_subtype (p := fun j => ¬ Γ.Active b j) _ (by simp)]
  · simp [h, keepers_seat few]
theorem can_opening (few : Γ.row.active ≤ Γ.row.T) (f : Y.Fleet x z w) (hb : b < Y.J.L.blocks) (fresh : Y.Fresh x z b w) {o}
    (c : Can Y.rel (Y.J.opening Y.p x b) w o w') :
    Y.Fleet x z w' ∧ Y.Frame b w w' ∧ ∃ u y r, o = some u ∧ Y.Scored x z b u w' y r := by
  have inj := seat_inj few Y.J.j b
  have apart (j : {j // ¬ Γ.Active b j}) (a) : Y.J.seat b a ≠ j := fun e => j.2 (e ▸ active_seat Y.J.j b a)
  choose y B₀ root leafed using fun i => (fresh (Y.J.seat b i)).1 (active_seat Y.J.j b i)
  rw [Job.opening] at c
  -- Commit
  obtain ⟨v₁, w₁, r₁, c₁⟩ := can_bind.1 c
  obtain ⟨f₁, F₁, o₁, p₁⟩ := round_block inj f rfl hb
    (Step := fun i o u v => ∃ cl : Cells, let cm := digOf Y.g (.commit x.pid b (Y.J.party b i) (v.sd b))
      o = some (.commit cm cl) ∧ u = .committed (y i) cm ∧ (∀ k, ¬ k < Y.J.L.size → cl k = 0) ∧ ∀ k < Y.J.L.size, ∃ a,
        v.att b k = some a ∧ (Y.X (Y.J.seat b i)).Nonced z.tapes x.pid x.tr b (y i) k a a.held ∧
        cl k = JointTest.cells (image Y.p.key.1.2 (JointTest.parts a.nonce)) + padOf Y.g x.pid b (Y.J.party b i) (v.sd b) k)
    (fun i ok o u t _ k => by rw [B₀] at k; exact can_committing (X := Y.X _) (leafed i) k) r₁
  choose _ q₁ cl e₁ B₁ zero each using p₁
  choose! a att nonced cells using each
  generalize hsd : (fun i => (Y.V w₁ (Y.J.seat b i)).sd b) = sd
  replace hsd i := congrFun hsd i
  simp only [hsd] at e₁ B₁ cells
  rw [needs_some (u := fun i => (digOf Y.g (.commit x.pid b (Y.J.party b i) (sd i)), cl i)) fun j => by rw [q₁, e₁]; rfl] at c₁
  replace c₁ := (gives_oracle _).seq.1 ((gives_standard (gives_digest _ _ _)).seq.1 ((gives_oracle _).seq.1 c₁))
  generalize hct : digOf Y.g (.content x.tr b Y.mu (fun i => digOf Y.g (.commit x.pid b (Y.J.party b i) (sd i)))
    (digOf Y.g (.sum x.pid b (∑ i, cl i)))) = ct
  rw [show Y.g (.other (.digest _)) = ct from hct] at c₁
  -- Reveal
  obtain ⟨v₂, w₂, r₂, c₂⟩ := can_bind.1 c₁
  obtain ⟨f₂, F₂, o₂, p₂⟩ := round_block Subtype.val_injective f₁ rfl hb
    (Step := fun j o u _ => o = some (.gates fun a => if Keeps a then
      some (z.tapes {Y.J.L.S j, Y.J.party b a} (.gate ct (Y.J.L.S j) (Y.J.party b a))) else .none) ∧ u = .approved ct)
    (fun j ok o u t h k => by
      rw [(o₁ j (apart j)).1, ((fresh j).2 j.2).1] at k
      obtain ⟨e, rfl⟩ := (gives_idle (X := Y.X j) _ _ _).1 (can_reveal h k)
      exact ⟨rfl, by rw [(o₁ j (apart j)).2]; exact .refl _ _, hct ▸ congrArg Prod.fst e, hct ▸ congrArg Prod.snd e⟩) r₂
  choose _ q₂ e₂ B₂ using p₂
  rw [needs_some fun j => by rw [q₂, e₂]; rfl] at c₂
  replace o₂ i := o₂ (Y.J.seat b i) fun j => (apart j i).symm
  obtain ⟨v₃, w₃, r₃, c₃⟩ := can_bind.1 c₂
  obtain ⟨f₃, F₃, o₃, p₃⟩ := round_block inj f₂ rfl hb
    (Step := fun i o u v => o = some (.sd (sd i + ∑ p, if Y.J.seat b i ∈ Γ.keepers b ∧ ¬ Γ.Active b p then
      coverOf Y.g z.tapes Y.J.L ct p (Y.J.seat b i) else 0)) ∧
      u = .bound (y i) ct Y.mu (fun i => digOf Y.g (.commit x.pid b (Y.J.party b i) (sd i))) (∑ i, cl i) ∧ v = Y.V w₁ (Y.J.seat b i))
    (fun i ok o u t h k => by
      rw [(o₂ i).1, B₁, (o₂ i).2] at k
      obtain ⟨e, rfl⟩ := (gives_bound (X := Y.X _) (fun i' e => by rw [inj e])
        (fun k hk => by simp [zero _ k (not_lt.2 hk)]) _ _).1 (can_reveal h k)
      exact ⟨rfl, by rw [(o₂ i).2]; exact .refl _ _, hct ▸ hsd i ▸ congrArg Prod.fst e, hct ▸ congrArg Prod.snd e, rfl⟩) r₃
  choose _ q₃ e₃ B₃ V₃ using p₃
  rw [needs_some fun j => by rw [q₃, e₃]; rfl] at c₃
  have cover (i) (j : {j // ¬ Γ.Active b j}) : Gives Y.rel (if Keeps i then oracle (.cover ct (Y.J.L.S j) (Y.J.party b i) ((if Keeps i then
      some (z.tapes {Y.J.L.S j, Y.J.party b i} (.gate ct (Y.J.L.S j) (Y.J.party b i))) else .none).getD 0)) else pure (0 : Sd)) w₃
      (if Keeps i then coverOf Y.g z.tapes Y.J.L ct j (Y.J.seat b i) else (0 : Sd)) :=
    Gives.ite (fun k => by rw [if_pos k]; exact gives_oracle _) fun _ => .pure _
  replace c₃ := (Gives.every fun i => Gives.every (cover i)).seq.1 c₃
  have strip i := sum_idle (b := b) few Y.J.j i (fun p => coverOf Y.g z.tapes Y.J.L ct p (Y.J.seat b i)) (sd i)
  beta_reduce at c₃
  extract_lets sd' at c₃
  rw [show sd' = sd from funext strip] at c₃
  -- Score
  obtain ⟨v₄, w₄, r₄, c₄⟩ := can_bind.1 c₃
  obtain ⟨f₄, F₄, o₄, p₄⟩ := round_block inj f₃ rfl hb
    (Step := fun i o u v => ∃ r : Picks, o = some (.scores fun k => (r k).elim 0 (·.2)) ∧ u = .scored (y i) ct r ∧
      ∀ k < Y.J.L.size, ∃ a', v.att b k = some a' ∧ a'.leaf = (a i k).leaf ∧ a'.salt = (a i k).salt ∧ a'.nonce = (a i k).nonce ∧
        (Y.X (Y.J.seat b i)).Scored z.tapes x.pid x.tr b k ((chooseOf (hashOf Y.g) Γ.rules Y.p.key Y.mu
          ((∑ i, cl i) k - ∑ p, padOf Y.g x.pid b (Y.J.party b p) (sd p) k)).map (·.2)) (a i k).held a' (r k))
    (fun i ok o u t _ k => by
      rw [B₃] at k
      exact can_scoring (X := Y.X _) (fun _ => rfl) (fun k hk => by rw [V₃]; exact att i k hk) k) r₄
  choose _ q₄ r e₄ B₄ each using p₄
  choose! a' att' l₁ l₂ l₃ scored using each
  rw [needs_some fun j => by rw [q₄, e₄]; rfl] at c₄
  replace c₄ := (Gives.below (v := fun k => let s := (∑ i, cl i) k - ∑ p, padOf Y.g x.pid b (Y.J.party b p) (sd p) k
      (s, chooseOf (hashOf Y.g) Γ.rules Y.p.key Y.mu s)) fun k _ =>
    (Gives.every (α := Pad 10) fun p => gives_oracle (.pad x.pid b (Y.J.party b p) (sd p) k)).bind
      ((gives_standard (gives_choose _ _ _ _ _)).map _)).seq.1 c₄
  obtain ⟨rfl, rfl⟩ := can_pure.1 c₄
  refine ⟨f₄, F₁.trans (F₂.trans (F₃.trans F₄)), _, y, r, rfl, fun j n => ?_, B₄, root, fun _ _ => rfl, fun k n => by simp [n],
    fun k hk => ?_⟩
  · rw [(o₄ j (apart ⟨j, n⟩)).1, (o₃ j (apart ⟨j, n⟩)).1]; exact B₂ ⟨j, n⟩
  · simp only [if_pos hk]
    refine ⟨trivial, (a' · k), ?_, fun i => ⟨att' i k hk, (a i k).held, ?_, scored i k hk⟩⟩
    · simp only [Finset.sum_apply, cells _ k hk, l₃ _ k hk, sum_add_distrib, add_sub_cancel_right]
    · have := nonced i k hk
      simp only [Ctx.Nonced, Ctx.leaf, l₁ i k hk, l₂ i k hk, l₃ i k hk] at this ⊢
      exact this
end Crew
end Pingo.Honest
