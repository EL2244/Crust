import Moulin.Proof.Engine.TossShapeMember
open Common Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {γ : Type} {old : Prop} {n : ℕ} {left : Set Echo}

def Three : Option γ → ℕ → Set Echo → Prop := fun o n l => o.isSome → 2 ≤ n ∧ Echo.three ∈ l

theorem Shp.fly_toss' {post : Option γ → ℕ → Set Echo → Prop} {D : Scene G} {j : Party G} {k : ℕ} {M : Coins G → Sent G}
    (c₀ : Coins G) (hM : ∀ v, M v = { M c₀ with coin := some v }) {e : Echo} {f : Got G × Scene G → Steps G γ}
    (ho : old) (he : (M c₀).echo = some e) (hc : e = .one ∧ n = 1 ∨ (e = .two ∨ e = .three) ∧ e ∈ left ∧ 2 ≤ n)
    (h0 : post none (n + 1) (left \ {e}))
    (hf : ∀ r, Replied j k (M c₀) r → Shp old post (n + 1) (left \ {e}) (f (r, D.took k r)).run) :
    Shp old post n left (OptionT.lift (Coin.unif (Coins G)) >>= fun v => D.exchange j k (M v) >>= f).run := by
  have : (fun v => D.exchange j k (M v) >>= f) = fun v => D.exchange j k { M c₀ with coin := some v } >>= f :=
    funext fun v => by rw [hM v]
  rw [this]
  exact Shp.fly_toss (m := M c₀) ho he hc h0 hf

theorem Shp.each_fly_steps {β : Type} {post : Option β → ℕ → Set Echo → Prop} (k : ℕ) {X : Steps G β} (hn : 2 ≤ n)
    (hX : ∀ n', n ≤ n' → Shp old post n' left X.run) :
    Shp old post n left (each k (fun _ => OptionT.lift (Coin.call (Port.send ({} : Sent G)))) >>= fun _ => X).run := by
  induction k generalizing n with
  | zero => exact hX n le_rfl
  | succ k ih =>
    simp only [each, LawfulMonad.bind_assoc, pure_bind]
    rw [run_lift_bind]
    exact .calm rfl (fun _ _ => rfl) (.inl ⟨rfl, by omega⟩) fun _ => ih (by omega) fun n' h => hX n' (by omega)

variable (j : Party G)
theorem shp_middle (D : Scene G) (σ : Var → Fq) (given : Dealt) (lo : Inputs) (r : Got G) (ho : old) (hn : 2 ≤ n)
    (h2 : Echo.two ∈ left) (h3 : Echo.three ∈ left) : Shp old Three n left (D.middle j σ given lo r).run := by
  unfold Scene.middle
  refine Shp.run_bind (post₀ := fun _ n' l' => 2 ≤ n' ∧ l' = left)
    (Shp.shows D j σ given _ _ _ n hn fun n' h _ => ⟨by omega, rfl⟩) (fun a n' l' ha => ?_) (fun _ _ _ => by simp [Three])
  obtain ⟨hn', rfl⟩ := ha
  rcases a with ⟨_ | out, h, seen⟩
  · exact .ret (by simp [Three])
  · exact Shp.opening ho ⟨.inl rfl, h2, hn'⟩ fun r => .ret fun _ => ⟨by omega, h3, by simp⟩

theorem shp_front (D : Scene G) (x : FirstDraws G) (m : Field G → O) (ho : old) (h2 : Echo.two ∈ left) (h3 : Echo.three ∈ left) :
    Shp old Three 0 left (D.front j x m).run := by
  unfold Scene.front
  refine Shp.fly rfl (.inl ⟨rfl, by omega⟩) (fun r v => rfl) (by simp [Three]) fun r1 _ => ?_
  refine Shp.lift_bind (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun ga => ?_
  refine Shp.fly_toss' (0, 0, 1, 0) (fun v => rfl) ho rfl (.inl ⟨rfl, rfl⟩) (by simp [Three]) fun r2 _ => ?_
  refine Shp.guard_bind _ (by simp [Three]) fun _ => ?_
  refine Shp.lift_bind (Quiet.unif _) fun u => ?_
  refine Shp.lift_bind (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun pm => ?_
  unfold Scene.products
  simp only [LawfulMonad.bind_assoc]
  refine Shp.guard_bind _ (by simp [Three]) fun _ => ?_
  refine Shp.fly rfl ?_ (fun r v => by simp only [pure_bind]; rfl) (by simp [Three]) fun r3 _ => ?_
  · split_ifs
    · exact .inr (.inr ⟨rfl, le_rfl⟩)
    · exact .inl ⟨rfl, by omega⟩
  refine Shp.guard_bind _ (by simp [Three]) fun _ => ?_
  simp only [pure_bind]
  have h2' : Echo.two ∈ left \ {.one} := ⟨h2, by simp⟩
  have h3' : Echo.three ∈ left \ {.one} := ⟨h3, by simp⟩
  exact Shp.run_bind (shp_middle j _ _ _ _ _ ho (by omega) h2' h3') (fun a n' l' h => .ret h) fun _ _ h => h

theorem shp_back (Fr : Front G) (x : FirstDraws G) (m : Field G → O) (mw : Part G → O) (me : Relation G → O) (ho : old) (hn : 2 ≤ n)
    (h3 : Echo.three ∈ left) : Shp old (fun _ _ _ => True) n left (Fr.back j x m mw me toss).run := by
  unfold Front.back
  refine Shp.guard_bind _ trivial fun _ => ?_
  refine Shp.lift_bind (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.cube _)) fun cu => ?_
  refine Shp.lift_bind (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _)) fun ga => ?_
  refine Shp.fly rfl (.inl ⟨rfl, by omega⟩) (fun r v => rfl) trivial fun r6 _ => ?_
  refine Shp.opening ho ⟨.inr rfl, h3, by omega⟩ fun r => ?_
  refine Shp.guard_bind _ trivial fun _ => ?_
  unfold Scene.finish
  simp only [LawfulMonad.bind_assoc]
  refine Shp.guard_bind _ trivial fun _ => ?_
  refine Shp.fly rfl (.inl ⟨rfl, by omega⟩) (fun r v => rfl) trivial fun r8 _ => ?_
  refine Shp.guard_bind _ trivial fun _ => ?_
  exact .ret trivial

theorem shp_member (D : Scene G) (x : FirstDraws G) (ho : old) (h2 : Echo.two ∈ left) (h3 : Echo.three ∈ left) :
    Shp old (fun _ _ _ => True) 0 left (D.party j x).run := by
  unfold Scene.party
  refine Shp.run_bind (shp_front j D x _ ho h2 h3) (fun Fr n' l' h => ?_) fun _ _ _ => trivial
  obtain ⟨hn, h3'⟩ := h rfl
  refine Shp.lift_bind (Quiet.secrets j _) fun y => ?_
  rcases y with ⟨mw, me⟩
  exact shp_back j Fr x _ _ _ ho hn h3'

theorem shp_newcomer (hn : ¬ old) (r : ℕ) : Shp old (fun _ _ _ => True) 0 left (newcomer j r).run := by
  unfold newcomer
  refine Shp.call_fly rfl (.inl ⟨rfl, by omega⟩) (fun _ _ => rfl) fun _ => ?_
  refine Shp.call_fly rfl (.inr (.inl ⟨rfl, rfl, hn⟩)) (fun _ _ => rfl) fun r2 => ?_
  refine Shp.call_fly rfl (.inr (.inr ⟨rfl, by omega⟩)) (fun _ _ => rfl) fun r4 => ?_
  refine Shp.call_fly rfl (.inl ⟨rfl, by omega⟩) (fun _ _ => rfl) fun r5 => ?_
  refine Shp.guard_bind _ trivial fun _ => ?_
  exact Shp.each_fly_steps 5 (by omega) fun _ _ => .ret trivial

theorem four_mem_left {t : Task G} : Echo.four ∈ t.left ↔ t.to.isSome = true := by
  simp [Task.left]
theorem mem_old_of_head {t : Task G} {i : Party G} (h : (honest t.old).head? = some i) : i ∈ t.old := by
  have := List.mem_of_mem_head? h
  unfold honest at this
  rw [Finset.mem_sort] at this
  exact (Finset.mem_sdiff.1 this).1
theorem to_of_new {t : Task G} {i : Party G} (h : i ∈ t.new) : t.to.isSome = true := by
  unfold Task.new at h
  cases ht : t.to with
  | none => simp [ht] at h
  | some ρ => rfl

theorem shaped_steps (ρ : Rules G) (s : Crs G) (c : ℕ) {j : Party G} {t : Task G} (x : FirstDraws G) (ht : (ρ.lay t).Fits t)
    (hj : j ∈ t.old ∪ t.new) : Shaped (j ∈ t.old) 0 t.left ((real (F := F) ρ s).steps ρ s c j t x).run := by
  have h2 : Echo.two ∈ t.left := Or.inl rfl
  have h3 : Echo.three ∈ t.left := Or.inr (Or.inl rfl)
  have hif : (if Echo.four ∈ t.left then 1 else 0) = if t.to.isSome then 1 else 0 := by
    by_cases h : t.to.isSome <;> simp [four_mem_left, h]
  have hf := fours_member (scene ρ s t) j x ht
  rw [show (scene ρ s t).t = t from rfl, ← hif] at hf
  unfold Mode.steps
  split_ifs with hh hold
  · exact ⟨(shp_member j (scene ρ s t) x (mem_old_of_head hh) h2 h3).shape, hf⟩
  · exact ⟨(shp_member j (scene ρ s t) x hold h2 h3).shape, hf⟩
  · have hnew : j ∈ t.new := by
      rcases Finset.mem_union.1 hj with h | h
      · exact absurd h hold
      · exact h
    have h1 : (if Echo.four ∈ t.left then 1 else 0) = 1 := by simp [four_mem_left, to_of_new hnew]
    refine ⟨(shp_newcomer j hold _).shape, ?_⟩
    rw [h1]; exact fours_newcomer j _
end Moulin.Engine
