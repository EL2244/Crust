import Rime.Mldsa87.Proof.KeyGeneration.EndRel
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}
section Worth
variable (g : (z : _) → Below T z)
def worthO (p : Act T α) (φ : α → ℝ≥0∞) : ℝ≥0∞ := avg (fixed g p.run) fun o => o.elim 0 φ
variable {g} {φ : β → ℝ≥0∞} {c : ℝ≥0∞}
theorem worthO_bind (p : Act T α) (f : α → Act T β) : worthO g (p >>= f) φ = worthO g p fun a => worthO g (f a) φ := by
  unfold worthO
  refine (congrArg (avg · _) (fixed_bind g p.run _)).trans ((avg_bind ..).trans (congrArg (avg _) (funext fun o => ?_)))
  cases o
  exacts [avg_pure .., rfl]
theorem worthO_pure (a : β) : worthO g (pure a) φ = φ a := avg_pure ..
theorem worthO_eval {p : Act T β} (h : NoDraw p.run) : worthO g p φ = (Hop.eval g p.run).elim 0 φ := by
  unfold worthO; rw [fixed_eval g h, avg_pure]
theorem worthO_got (x : Option β) : worthO g (got x) φ = x.elim 0 φ := avg_pure ..
theorem worthO_must (b : Prop) {φ : Unit → ℝ≥0∞} : worthO g (must b) φ = if b then φ () else 0 := by
  unfold must; split_ifs <;> exact avg_pure ..
theorem worthO_up (p : Low T β) : worthO g (up p) φ = avg (fixed g p) φ :=
  (congrArg (avg · _) (fixed_bind g p _)).trans ((avg_bind ..).trans (congrArg (avg _) (funext fun _ => avg_pure ..)))
theorem worthO_sure {p : Act T α} (h : NoDraw p.run) {f : α → Act T β} (le : ∀ a, Hop.eval g p.run = some a → worthO g (f a) φ ≤ c) :
    worthO g (p >>= f) φ ≤ c := by
  rw [worthO_bind, worthO_eval h]
  rcases e : Hop.eval g p.run with _ | a
  · exact zero_le
  · exact le a e
theorem worthO_got_le {x : Option α} {f : α → Act T β} (le : ∀ a, x = some a → worthO g (f a) φ ≤ c) : worthO g (got x >>= f) φ ≤ c :=
  worthO_sure (p := got x) trivial le
theorem worthO_must_le {b : Prop} {f : Unit → Act T β} (le : b → worthO g (f ()) φ ≤ c) : worthO g (must b >>= f) φ ≤ c := by
  rw [worthO_bind, worthO_must]; split_ifs with e
  exacts [le e, zero_le]
end Worth
theorem Twin.fixed' {Z : Type} {V : Z → Type} {c : Z → Bool} {Rl : α → β → Prop} {p : Prog Z V α} {p' : Prog Z V β} (h : Twin c Rl p p')
    {g g' : (z : Z) → V z} (e : ∀ z, c z = false → g z = g' z) {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞}
    (le : ∀ a b, Rl a b → b ∈ (fixed g' p').support → F a ≤ F' b) : avg (fixed g p) F ≤ avg (fixed g' p') F' := by
  induction h with
  | ret r => simpa [fixed, avg_pure] using le _ _ r (by simp [fixed])
  | draw q _ ih =>
    simp only [fixed, avg_bind]
    exact avg_le_avg fun b hb => ih b hb fun x y r m => le x y r ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩)
  | ask z m _ ih => simp only [fixed, ← e z m] at le ⊢; exact ih _ le
variable (C' : PieceSet G) (ld : Party G) (g₁ : (z : _) → Below T z) (g : (z : _) → Both T z)
structure Inv (b : Box' T) (vs : Party G → G.W.identity.VK) (d : Dealt.State T) : Prop where
  (rho : d.rho = b.rho₀) (A : d.A = b.A₀) (ok : d.lost = false) (lost : b.lost = false) (won : b.won = false)
  (vs : ∀ a, vs a = (G.W.identity.gen (d.ks a)).1) (ks : ∀ a, d.ks a = (g₁ (.inr (.rootKey a))).2)
  (piece : b.piece = d.star.map (·.map fun x => (x.1, 0))) (seen : ∀ x ∈ b.seen, x.2.1 = b.rho₀ ∧ x.2.2.2 = b.A₀)
  (image : ∀ x ∈ b.image, (∃ E, d.star = some (some E)) ∧ x.2.1.length = (dealtBy ld).length ∧ x.2.2.2.length = (dealtBy ld).length)
  (hid : b.si = none → d.img = none)
  (shown : b.si.isSome → ∃ x l img, b.image = some x ∧ b.listed = some l ∧ l ld = some x.2.2 ∧ d.img = some img ∧
    x.2.1.set ((dealtBy ld).idxOf C') (starImage d) = x.2.1 ∧ ∀ C, img C = if dealer C = some ld then x.2.1.getD ((dealtBy ld).idxOf C) 0
      else (imageAt l (Hop.eval (fun z => g (.inl z)) (padsOf x.1 l)) C).getD 0)
  (img : ∀ y ∈ b.img, d.img = some y)
  (sent : d.group.isSome → ∀ a j, Honest a → Honest j → a < j → (b.sent a j).isSome)
variable {C' ld g₁ g} {b b' : Box' T} {vs : Party G → G.W.identity.VK} {d : Dealt.State T}
theorem Inv.frame (I : Inv C' ld g₁ g b vs d) (f : Frame b b') : Inv C' ld g₁ g b' vs d := by
  obtain ⟨a, a', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := f
  exact ⟨a ▸ I.rho, a' ▸ I.A, I.ok, a₇ ▸ I.lost, a₈ ▸ I.won, I.vs, I.ks, a₂ ▸ I.piece, by rw [a₁, a, a']; exact I.seen, a₃ ▸ I.image,
    a₄ ▸ I.hid, by rw [a₄, a₃, a₅]; exact I.shown, a₆ ▸ I.img, fun h x j u v w => a₉ _ _ (I.sent h x j u v w)⟩
variable (C' ld g₁ g vs d) in
def Sim (p : Low T (α × Box' T)) (p' : End T (α × Last T)) : Prop := ∀ (F : α × Box' T → ℝ≥0∞) (F' : (α × Last T) × Dealt.State T → ℝ≥0∞),
  (∀ r s, s.lost ∧ ¬ s.won → F (r, s) = 0) → (∀ r b' d', Inv C' ld g₁ g b' vs d' → F (r, merge C' ld b' d') ≤ F' ((r, b', vs), d')) →
  avg (fixed g₁ p) F ≤ avg (ran C' g p' d) F'
theorem refuse_worth (g₁ : (z : _) → Below T z) (s : Box' T) (l : s.lost = false) (w : s.won = false) (x : Op T) (F : Option x.Value × Box' T → ℝ≥0∞) :
    avg (fixed g₁ (refuse C' ld 13 s x)) F =
      avg (fixed g₁ (act C' ld 13 s x).run) fun o => F (o.map (·.1), (o.map (·.2)).getD { s with lost := true }) := by
  unfold refuse; rw [if_neg (by simp [l, w]), fixed_map, avg_map]; rfl
theorem sim_of (I : Inv C' ld g₁ g b vs d) (x : Op T) {p' : End T (Option x.Value × Last T)}
    (h : ∀ (F : Option x.Value × Box' T → ℝ≥0∞) F', (∀ r b' d', Inv C' ld g₁ g b' vs d' → F (r, merge C' ld b' d') ≤ F' ((r, b', vs), d')) →
      worthO g₁ (act C' ld 13 (merge C' ld b d) x) (fun r => F (some r.1, r.2)) ≤ avg (ran C' g p' d) F') :
    Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) x) p' := fun F F' z le => by
  refine le_trans (le_of_eq ?_) (h F F' le)
  rw [refuse_worth g₁ (merge C' ld b d) I.lost I.won]
  exact congrArg (avg _) (funext fun o => by
    cases o
    exacts [z _ _ ⟨rfl, by simpa [merge] using I.won⟩, rfl])
theorem side_worth (I : Inv C' ld g₁ g b vs d) (x : Op T) (F' : (Option x.Value × Last T) × Dealt.State T → ℝ≥0∞) :
    worthO (fun z => g (.inl z)) (act C' ld 13 b x) (fun r => F' ((some r.1, r.2, vs), d)) ≤
      avg (ran C' g ((fun r => (r.1, r.2, vs)) <$> side (refuse C' ld 13 b x)) d) F' := by
  rw [ran_map, ran_side, avg_map, avg_map, refuse_worth _ _ I.lost I.won]
  exact avg_le_avg fun | none, _ => zero_le | some _, _ => le_rfl
theorem sim_twin (L : Link g₁ (fun z => g (.inl z)) fun z => g (.inr z)) (I : Inv C' ld g₁ g b vs d) (x : Op T)
    {Rl : x.Value × Box' T → x.Value × Box' T → Prop} (h : TwinO given Rl (act C' ld 13 (merge C' ld b d) x) (act C' ld 13 b x))
    (k : ∀ r r', Rl r r' → some r' ∈ (fixed (fun z => g (.inl z)) (act C' ld 13 b x).run).support →
      r = (r'.1, merge C' ld r'.2 d) ∧ Inv C' ld g₁ g r'.2 vs d) :
    Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) x) ((fun r => (r.1, r.2, vs)) <$> side (refuse C' ld 13 b x)) :=
  sim_of I x fun F F' le => le_trans (Twin.fixed' h L.rest fun _ _ r m => by
    cases r with
    | none => exact le_rfl
    | some r => obtain ⟨rfl, i⟩ := k _ _ r m; exact le _ _ _ i) (side_worth I x F')
theorem sim_plain (L : Link g₁ (fun z => g (.inl z)) fun z => g (.inr z)) (I : Inv C' ld g₁ g b vs d) (x : Op T)
    (h : TwinO given (Kept C' ld b d) (act C' ld 13 (merge C' ld b d) x) (act C' ld 13 b x)) :
    Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) x) ((fun r => (r.1, r.2, vs)) <$> side (refuse C' ld 13 b x)) :=
  sim_twin L I x h fun _ _ r _ => ⟨Prod.ext r.1 r.2.1, I.frame r.2.2⟩
end Rime.Mldsa87.Keygen.Ending
