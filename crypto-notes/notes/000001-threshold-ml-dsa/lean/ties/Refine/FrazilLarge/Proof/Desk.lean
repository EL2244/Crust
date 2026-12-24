import Refine.FrazilLarge.Statement.Desk
import Refine.FrazilLarge.Proof.Rules.Moves
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical Holder.Rule
open Common (Bytes)
open Fips204 (ml65 real verifyMu)
open Refine.Mldsa (used)
variable {g : key.Group} {b : Board} {S : List ℕ} {μ : Bytes} {m : List Bytes}

theorem Paired.fold {α : Type} (f : Board → α → Board) (h : ∀ b x, Paired b → Paired (f b x)) : ∀ (l : List α) b, Paired b → Paired (l.foldl f b)
  | [], _, z => z
  | x :: l, b, z => Paired.fold f h l _ (h b x z)
theorem Paired.owe (h : Paired b) (γ p) : Paired (b.owe γ p) := h
theorem Paired.oweDrop (h : Paired b) (γ) : Paired (b.oweDrop γ) := by
  unfold Board.oweDrop
  cases (b.seats.findIdx? (·.1 = γ)).bind fun i => b.seats[i]?.map (i, ·) <;> exact h
theorem Paired.forget (h : Paired b) (γ) : Paired (b.forget γ) := by
  unfold Board.forget
  apply Paired.oweDrop
  exact ⟨h.1, by simp only [h.2.1, List.filter_map]; rfl, h.2.2⟩
theorem Paired.ends (h : Paired b) (f) : Paired (b.ends g f none) := by
  refine Paired.fold _ (fun b γ z => ?_) _ _ ⟨h.1, by simpa using h.2.1, h.2.2⟩
  split <;> rename_i c
  · exact z
  · apply Paired.oweDrop
    refine ⟨z.1, ?_, z.2.2⟩
    rw [← z.2.1]
    refine List.filter_eq_self.2 fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (z.2.1 ▸ hx)
    simpa using fun e => c (.inl ⟨y, hy, e⟩)
theorem Paired.idle (h : Paired b) : Paired { b with run := none } := ⟨h.1, h.2.1, by simp⟩
theorem Paired.abandon (h : Paired b) : Paired (b.abandon g) := by
  unfold Board.abandon
  cases b.run
  exacts [h, h.idle.ends _]
theorem Paired.fail (h : Paired b) : Paired b.fail := by
  unfold Board.fail
  cases b.work
  · exact h
  · dsimp only [Option.elim]; split <;> exact h
theorem Paired.unload (h : Paired b) (γ) : Paired (b.unload g γ) := by
  unfold Board.unload
  cases (b.loads.findIdx? (·.1 = γ)).bind fun i => b.loads[i]?.map (i, ·)
  · exact h
  · refine Paired.fold _ (fun _ _ z => z.forget _) _ _ ?_
    split
    exacts [h.abandon.fail, h.abandon]
theorem map_without {α β : Type} (f : α → β) (c : β → Bool) : ∀ n (l : List α), (Board.without (fun x => c (f x)) n l).map f = Board.without c n (l.map f)
  | 0, l => by simp [Board.without]
  | _ + 1, [] => by simp [Board.without]
  | n + 1, x :: l => by
    simp only [Board.without, List.map_cons]
    split <;> simp [map_without f c]
theorem Paired.resume (h : Paired b) : Paired (b.resume g).2 := by
  unfold Board.resume
  split
  · rename_i S μ _ _
    dsimp only
    split
    · exact h
    · rename_i coin e
      obtain ⟨e, ne⟩ := Option.filter_eq_some_iff.1 e
      rw [h.2.1, List.find?_map, ← List.head?_filter] at e
      rw [h.1] at ne ⊢
      rcases a : b.attempts.filter (fun x => decide (b.Serving S x.1.1)) with _ | ⟨x, l⟩
      · simp [a] at ne
      rcases k : b.kits.filter (fun x => decide (b.Serving S x.1)) with _ | ⟨y, l'⟩
      · simp [k] at ne
      obtain rfl : x.1 = coin := by simpa [Function.comp_def, a] using e
      exact ⟨h.1, by simp [h.2.1, ← map_without, a, k], by rintro _ ⟨⟩; simp only [a, k]; rfl⟩
  · exact h
theorem opens_keeps (f a) : let x := b.opens g S μ f m a
    (∃ c, x.2.2 = { b with counts := c }) ∧ x.2.1.positions = f.positions ∧ x.2.1.coin = f.coin ∧
      ∀ y ∈ x.1, (g.profile.chain = false → y.1 = none) ∧ ∀ s ∈ y.2, verifyMu ml65 real used (bytes g.pk.val) μ s = some true := by
  unfold Board.opens
  dsimp only
  split
  · refine ⟨⟨_, rfl⟩, rfl, rfl, ?_⟩
    rintro _ ⟨⟩
    refine ⟨fun c => if_neg fun z => by simp [Board.onAt, onSlots, c] at z, fun s e => ?_⟩
    obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
    simpa using (Option.filter_eq_some_iff.1 e).2
  · exact ⟨⟨_, rfl⟩, rfl, rfl, by simp⟩
theorem opensAll_keeps : ∀ n a f b, let x := Board.opensAll g S μ m n a f b
    (∃ c, x.2.2 = { b with counts := c }) ∧ x.2.1.positions = f.positions ∧ x.2.1.coin = f.coin ∧
      ∀ y ∈ x.1, (g.profile.chain = false → y.1 = none) ∧ ∀ s ∈ y.2, verifyMu ml65 real used (bytes g.pk.val) μ s = some true
  | 0, _, _, _ => ⟨⟨_, rfl⟩, rfl, rfl, by simp [Board.opensAll]⟩
  | n + 1, a, f, b => by
    have h := opens_keeps (g := g) (b := b) (S := S) (μ := μ) (m := m) f a
    unfold Board.opensAll
    split
    · rename_i f' b' e
      rw [e] at h
      obtain ⟨⟨c, h1⟩, h2, h3, h4⟩ := opensAll_keeps n (a + bodyBytes (Board.onAt g f f.opened)) f' b'
      obtain ⟨c', h0⟩ := h.1
      exact ⟨⟨c, by rw [h1, show b' = _ from h0]⟩, h2.trans h.2.1, h3.trans h.2.2.1, h4⟩
    · exact h
theorem resume_unsigned {sig b'} : b.resume g ≠ (.ok (.signed sig), b') := by
  unfold Board.resume
  split
  · dsimp only; split
    · split <;> simp
    · simp
  · simp
theorem steps_keep {f x} (e : (if f.picks = [] then Board.number g μ f m else some <$> sure (b.release g S f m)).run = some (.ok (some x))) :
    x.2.positions = f.positions ∧ x.2.coin = f.coin := by
  split at e
  · unfold Board.number at e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨y, -, e⟩ := bind_ok e
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 (pure_ok e).symm
    exact ⟨rfl, rfl⟩
  · rw [map_eq_pure_bind] at e
    obtain ⟨y, r, e⟩ := bind_ok e
    cases pure_ok e
    obtain ⟨_, -, r⟩ := ebind (Option.some.inj r)
    cases r
    exact ⟨rfl, rfl⟩
theorem verifies_holds : Verifies := by
  intro g b m sig b' e
  unfold Board.round at e
  split at e
  · rename_i S μ f t _
    refine ⟨S, μ, t, ?_⟩
    dsimp only at e
    split at e
    · have h := opensAll_keeps (g := g) (S := S) (μ := μ) (m := m) f.asked 0 f { b with run := none, counts := { b.counts with bodies := b.counts.bodies + f.asked } }
      unfold Board.bodies at e
      split at e
      · split at e <;> rename_i z <;> rw [z] at h
        · cases e; exact (h.2.2.2 _ rfl).2 _ rfl
        · exact absurd (Option.some.inj e) resume_unsigned
        · dsimp only at e
          split at e
          · exact absurd (Option.some.inj e) resume_unsigned
          · cases e
      · cases e
    · obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 e
      rcases y with _ | _ | _
      · cases e
      · exact absurd e resume_unsigned
      · cases e
  · cases e
theorem Paired.round (c : g.profile.chain = false) (h : Paired b) {x} (e : b.round g m = some x) : Paired x.2 := by
  unfold Board.round at e
  split at e
  · rename_i S μ f _ r
    have on := h.2.2 f r
    have i := h.idle
    dsimp only at e
    split at e
    · have k := opensAll_keeps (g := g) (S := S) (μ := μ) (m := m) f.asked 0 f { b with run := none, counts := { b.counts with bodies := b.counts.bodies + f.asked } }
      cases e
      unfold Board.bodies
      split
      · split <;> rename_i z <;> rw [z] at k <;> obtain ⟨⟨n, k1⟩, k2, k3, k4⟩ := k <;> dsimp only at k1 k2 k3 <;> subst k1
        · obtain rfl := (k4 _ rfl).1 c
          exact Paired.ends (b := { b with run := none, counts := n }) i _
        · obtain rfl := (k4 _ rfl).1 c
          exact (Paired.ends (b := { b with run := none, counts := n }) i _).resume
        · dsimp only
          split
          · exact (Paired.ends (b := { b with run := none, counts := n }) i _).resume
          · exact ⟨h.1, h.2.1, by rintro _ ⟨⟩; exact k2 ▸ k3 ▸ on⟩
      · exact i.ends _
    · obtain ⟨y, r, rfl⟩ := Option.map_eq_some_iff.1 e
      rcases y with _ | _ | y
      · exact i.ends _
      · exact (i.ends _).resume
      · obtain ⟨k2, k3⟩ := steps_keep r
        exact ⟨h.1, h.2.1, by rintro _ ⟨⟩; exact k2 ▸ k3 ▸ on⟩
  · cases e; exact h
theorem pairs_holds : Pairs := fun g c => ⟨⟨by simp [fresh, c], rfl, by simp [fresh]⟩, fun b h =>
  ⟨h.resume, fun S ctx M => by
    unfold Board.begin
    split
    · exact h
    · split
      exacts [Paired.resume (b := { b.abandon g with task := _ }) h.abandon, h], fun m x e => h.round c e, fun m => by
    unfold Board.committed
    dsimp only
    split
    · exact h
    · split <;> rename_i z
      · unfold Board.add at z
        obtain ⟨_, -, z⟩ := ebind z
        obtain ⟨_, -, z⟩ := ebind z
        obtain ⟨_, -, z⟩ := ebind z
        cases z
        exact ⟨h.1, by simp [h.2.1], h.2.2⟩
      · split <;> exact h,
  h.abandon, h.fail, h.unload, fun l => Paired.fold _ (fun _ _ z => z.unload _) _ _ (Paired.fold _ (fun _ _ z => z.forget _) _ _ h.abandon), fun _ => h,
  fun _ => ⟨rfl, h.2⟩, fun _ => h, fun _ => h, ⟨h.1, rfl, by simp [fresh]⟩⟩⟩

end Refine.FrazilLarge.Desk
