import Common.Channels.Proof.IdealEmit
/-! # Inside a step: the board answers acts as the list of acts does -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}
  {i : τ.Id} {b : Board ρ} {v : Prop} {e : Γ.Proof}

/-- The board after the simulator's offer, for the verdict `v` on the reply `e`. -/
structure Ready (bad : τ.Id → Prop) (i : τ.Id) (v : Prop) (e : Γ.Proof) (b : Board ρ) : Prop where
  sound : b.Sound
  offer : ∀ a, (∃ σ, b.offer i = some (a, σ)) ↔ v ∧ e.releases = some a
  room : v → ∀ a ∈ e.releases, (b.vowed a i).isSome ∧ b.counted a i = none
  leave : ∀ a, b.leave i = some a ∧ b.Passes bad a ↔ v ∧ e.passes = some a
  one : ∀ a a', b.leave i = some a → b.offer i ≠ some a'
/-- The acts of the step so far. -/
structure Listed' (bad : τ.Id → Prop) (i : τ.Id) (v : Prop) (e : Γ.Proof) (b : Board ρ) (t : List (Act ρ ρ.V ρ.D)) : Prop where
  heads : (b.acts bad i t).heads = t.map (Act.head ρ)
  release : ∀ a, .release a ∈ t → v ∧ e.releases = some a ∧ ((b.acts bad i t).counted a i).isSome
  passes : ∀ a, .passes a ∈ t → v ∧ e.passes = some a
  once : t.Pairwise fun x y => ∀ a, x = .release a → y ≠ .release a
theorem Listed'.snoc {t} (h : Listed' bad i v e b t) {x : Act ρ ρ.V ρ.D}
    (hh : ((b.acts bad i t).act bad i x).2.heads = (b.acts bad i t).heads ++ [x.head])
    (hr : ∀ a, x = .release a → .release a ∉ t ∧ v ∧ e.releases = some a ∧ (((b.acts bad i t).act bad i x).2.counted a i).isSome)
    (hp : ∀ a, x = .passes a → v ∧ e.passes = some a) : Listed' bad i v e b (t ++ [x]) := by
  refine ⟨by rw [acts_snoc, hh, h.heads, List.map_append]; rfl, fun a k => ?_, fun a k => ?_, ?_⟩
  · rw [acts_snoc]
    rcases List.mem_append.1 k with k | k
    · exact ⟨(h.release a k).1, (h.release a k).2.1, act_counted_some x (h.release a k).2.2⟩
    · exact (hr a (List.mem_singleton.1 k).symm).2
  · rcases List.mem_append.1 k with k | k
    exacts [h.passes a k, hp a (List.mem_singleton.1 k).symm]
  · refine List.pairwise_append.2 ⟨h.once, List.pairwise_singleton _ _, fun y hy z hz a c d => ?_⟩
    exact (hr a ((List.mem_singleton.1 hz).symm.trans d)).1 (c ▸ hy)
theorem act_answer (r : Ready bad i v e b) {t} (h : Listed' bad i v e b t) (x : Act ρ ρ.V ρ.D) :
    (b.acts bad i t).act bad i x = ((answer v e x t).1, b.acts bad i (answer v e x t).2) ∧
      Listed' bad i v e b (answer v e x t).2 := by
  cases x with
  | send a y => exact ⟨by simp only [answer, acts_snoc], h.snoc rfl nofun nofun⟩
  | commit a y => exact ⟨by simp only [answer, acts_snoc], h.snoc rfl nofun nofun⟩
  | follow m => exact ⟨by simp only [answer, acts_snoc], h.snoc rfl nofun nofun⟩
  | release a =>
    simp only [answer]
    split_ifs with k
    · obtain ⟨σ, o⟩ := (r.offer a).2 ⟨k.1, k.2.1⟩
      have room := r.room k.1 a k.2.1
      have acc : (b.acts bad i t).act bad i (.release a) = (True, { b.acts bad i t with
          counted := put (b.acts bad i t).counted a i σ, heads := (b.acts bad i t).heads ++ [.release a] }) := by
        simp only [Board.act, (acts_offer t).1, o]
        exact if_pos ⟨trivial, by rw [acts_vowed t r.sound (.inl room.1)]; exact room.1, by rw [acts_counted t k.2.2]; exact room.2⟩
      refine ⟨by rw [acts_snoc, acc], h.snoc (by rw [acc]; rfl) (fun a' c => ?_) nofun⟩
      obtain rfl : a = a' := Act.release.inj c
      exact ⟨k.2.2, k.1, k.2.1, by rw [acc]; dsimp only; rw [put_self]; rfl⟩
    · refine ⟨?_, h⟩
      simp only [Board.act, (acts_offer t).1]
      split
      · next a' σ o =>
        refine if_neg fun c => k ?_
        have := (r.offer a').1 ⟨σ, o⟩
        refine ⟨this.1, c.1 ▸ this.2, fun m => ?_⟩
        have s := (h.release a m).2.2
        rw [c.2.2] at s; cases s
      · rfl
  | passes a =>
    have same (l : b.leave i = some a) : (b.acts bad i t).Passes bad a ↔ b.Passes bad a :=
      acts_passes t r.sound fun m => by
        obtain ⟨σ, o⟩ := (r.offer a).2 ⟨(h.release a m).1, (h.release a m).2.1⟩
        exact r.one a _ l o
    simp only [answer]
    split_ifs with k
    · have l := (r.leave a).2 k
      have acc : (b.acts bad i t).act bad i (.passes a) = (True, { b.acts bad i t with
          heads := (b.acts bad i t).heads ++ [.passes a] }) := by
        simp only [Board.act, (acts_offer t).2]
        exact if_pos ⟨l.1, (same l.1).2 l.2⟩
      refine ⟨by rw [acts_snoc, acc], h.snoc (by rw [acc]; rfl) nofun fun a' c => ?_⟩
      obtain rfl : a = a' := Act.passes.inj c
      exact k
    · refine ⟨?_, h⟩
      simp only [Board.act, (acts_offer t).2]
      exact if_neg fun c => k ((r.leave a).1 ⟨c.1, (same c.1).1 c.2⟩)

variable {P : Protocol τ O RO ρ} (E : Env O RO) {Q σ β : Type} {R : Q → Type}
theorem law_lift (h : (x : Core Γ) → σ → Draws (x.Ans × σ)) (p : Prog O RO β) (u : E.σ) (s : σ) :
    lawWith (beside E h) (lift p) (u, s) = (lawWith E.answer p u).map fun r => (r.1, r.2, s) := by
  induction p generalizing u with
  | ret a => show PMF.pure _ = PMF.map _ (PMF.pure _); rw [PMF.pure_map]
  | draw p k ih => rw [lawWith, PMF.map_bind]; exact congrArg _ (funext fun a => ih a u)
  | ask x k ih =>
    rw [lawWith, PMF.map_bind]
    show PMF.bind (PMF.map _ _) _ = _
    rw [PMF.bind_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem step_phase (hi : ¬ bad i) (r : Ready bad i v e b) (hb : b.heads = [])
    (p : Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) β) (z : P.Shared) (u : E.σ) (s : IdealSt Γ) :
    Cp (fun x y => x.1.1 = y.1.1 ∧ x.2 = (y.2, s) ∧ x.1.2.2 = y.1.2.1 ∧ y.1.2.2 = b.acts bad i x.1.2.1 ∧
        Listed' bad i v e b x.1.2.1)
      (lawWith (beside E (idealCore bad)) (p.serve (inner bad P i v e) ([], z)) (u, s))
      (lawWith E.answer ((p.via P.route).serve (P.onBoard.link bad i) (z, b)) u) := by
  rw [serve_via, lawWith_serve, lawWith_serve]
  refine Coupled.map ((Cp.run (I := fun (x : (List (Act ρ ρ.V ρ.D) × P.Shared) × E.σ × IdealSt Γ) (y : (P.Shared × Board ρ) × E.σ) =>
    x.2 = (y.2, s) ∧ x.1.2 = y.1.1 ∧ y.1.2 = b.acts bad i x.1.1 ∧ Listed' bad i v e b x.1.1) ?_ (Only.all p) (s := (([], z), u, s)) (t := ((z, b), u))
    ⟨rfl, rfl, rfl, hb, nofun, nofun, .nil⟩).imp fun x y k => ⟨k.1, k.2⟩)
  rintro y ⟨⟨t, z⟩, w⟩ ⟨⟨z', b'⟩, u⟩ - ⟨e1, e2, e3, l⟩
  dsimp only at e1 e2 e3 l
  subst e1 e2 e3
  refine Coupled.map ?_
  rcases y with (y | y) | y
  · show Cp _ (PMF.bind (PMF.map _ _) _) (lawWith _ (((·, _) <$> call y).bind _) _)
    rw [PMF.bind_map, ← Prog.bind_eq, lawWith_seq, lawWith_map, lawWith_call, PMF.bind_map]
    exact Cp.same _ fun r => Coupled.pure ⟨rfl, rfl, rfl, rfl, l⟩
  · show Cp _ (lawWith _ (_ <$> lift _) _) (lawWith _ ((_ <$> P.ideal bad (some i) y z).bind _) _)
    rw [lawWith_map, law_lift, PMF.map_comp, ← Prog.bind_eq, lawWith_seq, lawWith_map, PMF.bind_map, ← PMF.bind_pure_comp]
    exact Cp.same _ fun r => Coupled.pure ⟨rfl, rfl, rfl, rfl, l⟩
  · have a := act_answer r l y
    show Cp _ (PMF.pure _) (lawWith _ (Prog.bind (pure (if bad i then _ else _)) _) _)
    rw [if_neg hi, a.1]
    exact Coupled.pure ⟨rfl, rfl, rfl, rfl, a.2⟩
end Common.Channels
