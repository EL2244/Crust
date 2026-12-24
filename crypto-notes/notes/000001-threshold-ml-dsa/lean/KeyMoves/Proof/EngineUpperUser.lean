import KeyMoves.Proof.EngineUpperFunc

/-! # The side of honest parties on stored keys that differ in upper digits -/
noncomputable section
namespace KeyMoves.OnEngine.Upper
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame MoulinTables.Run.Kernel
open MoulinCores (coupled_seq coupled_binds)
attribute [local instance] exactDraws

section Tie
variable {Y Y' α β γ δ σ τ : Type} {A : Y → Type} {A' : Y' → Type} {R : α → β → Prop} {R' : γ → δ → Prop}
/-- Under each host the two programs give related results and one last state. -/
def Tie (R : α → β → Prop) (x : Prog Y A α) (x' : Prog Y A β) : Prop :=
  ∀ (σ : Type) (h : (y : Y) → σ → PMF (A y × σ)) s, Coupled (fun a b => R a.1 b.1 ∧ a.2 = b.2) 1 0 (lawWith h x s) (lawWith h x' s)
theorem Tie.pure {a b} (r : R a b) : Tie R (pure a : Prog Y A α) (pure b) := fun _ _ _ => Coupled.pure ⟨r, rfl⟩
theorem Tie.bind {x : Prog Y A α} {x' : Prog Y A β} {k : α → Prog Y A γ} {k' : β → Prog Y A δ} (t : Tie R x x') (u : ∀ a b, R a b → Tie R' (k a) (k' b)) :
    Tie R' (x >>= k) (x' >>= k') := fun σ h s => by
  rw [lawWith_seq, lawWith_seq]
  exact coupled_seq (t σ h s) fun a b e => by rw [← e.2]; exact u _ _ e.1 σ h _
theorem Tie.map {x : Prog Y A α} {x' : Prog Y A β} {k : α → γ} {k' : β → δ} (t : Tie R x x') (u : ∀ a b, R a b → R' (k a) (k' b)) :
    Tie R' (k <$> x) (k' <$> x') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact t.bind fun a b r => .pure (u a b r)
theorem Tie.same {P : α → Prop} {x : Prog Y A α} (l : Leaves P x) : Tie (fun a b => a = b ∧ P b) x x := fun σ h s F F' _ e => by
  rw [one_mul, add_zero]
  exact mean_mono _ fun r hr => e r r ⟨⟨rfl, lawWith_leaves l s r hr⟩, rfl⟩
theorem Tie.of_map {P : β → Prop} {x : Prog Y A β} {k : β → α} (l : Leaves P x) (u : ∀ b, P b → R (k b) b) : Tie R (k <$> x) x := by
  have := (Tie.same l).map (R' := R) (k := k) (k' := id) fun a b e => e.1 ▸ u a (e.1 ▸ e.2)
  rwa [id_map] at this
theorem Tie.via {x : Prog Y A α} {x' : Prog Y A β} (t : Tie R x x') (k : (y : Y) → Prog Y' A' (A y)) : Tie R (x.via k) (x'.via k) := fun σ h s => by
  rw [lawWith_via, lawWith_via]; exact t _ _ s
theorem Tie.serve {o : Y → Bool} {S : σ → τ → Prop} {k : (y : Y) → σ → Prog Y' A' (A y × σ)} {k' : (y : Y) → τ → Prog Y' A' (A y × τ)}
    (e : ∀ y s t, o y = false → S s t → Tie (fun a b => a.1 = b.1 ∧ S a.2 b.2) (k y s) (k' y t)) {x : Prog Y A α} (c : x.Calls o 0) {s t} (r : S s t) :
    Tie (fun a b => a.1 = b.1 ∧ S a.2 b.2) (x.serve k s) (x.serve k' t) := by
  induction x generalizing s t with
  | ret a => exact .pure ⟨rfl, r⟩
  | draw l f ih => exact fun σ h u => coupled_binds l fun b _ => ih b (c b) r σ h u
  | ask y f ih =>
    have hy : o y = false := by simpa using c.1
    exact (e y s t hy r).bind fun a b d => by
      obtain ⟨v, s⟩ := a; obtain ⟨_, t⟩ := b; obtain ⟨rfl, d⟩ := d
      exact ih v (by simpa [hy] using c.2 v) d
end Tie

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') {f f' : (F.setting C C').Func}
theorem adv_up (u : Up f f') (z : (F.setting C C').Adv) : Tie (fun a b => a.1 = b.1 ∧ Up a.2 b.2) (adversary matching z f) (adversary matching z f') := by
  obtain ⟨st, sd, a, rfl, g⟩ := u
  rw [adv_relaid g]
  exact .of_map (adv_stays z) fun r s => ⟨rfl, st, sd, a, rfl, g.stays s⟩
theorem user_up (u : Up f f') (c : (F.setting C C').User) (hc : ∀ k l v y, c ≠ .store k l v y) :
    Tie (fun a b => a.1 = b.1 ∧ Up a.2 b.2) (user X.profile c f) (user X.profile c f') := by
  obtain ⟨st, sd, a, rfl, g⟩ := u
  cases c with
  | store k l v y => exact (hc k l v y rfl).elim
  | give i n y => exact .pure ⟨rfl, st, sd, a, rfl, g.stays (.refl _)⟩
  | result i n => exact .pure ⟨rfl, st, sd, a, rfl, g⟩
  | peek i n late =>
    refine .pure ⟨?_, st, sd, a, rfl, g⟩
    have e (rid) : (∃ B, (relaid st sd a f').records rid = some B ∧ B.first.isSome) ↔ ∃ B, f'.records rid = some B ∧ B.first.isSome := by
      show (∃ B, Option.map _ (f'.records rid) = some B ∧ _) ↔ _
      cases f'.records rid <;> simp
    simp only [e]; rfl
  | draw i =>
    simp only [user, show (relaid st sd a f').known = f'.known from rfl]
    split_ifs
    · refine (Tie.same (leaves_true _)).map fun s _ e => ⟨congrArg some e.1, st, update sd i st, a, e.1 ▸ rfl, g.stored, g.points, g.values, fun j k l => ?_, g.records⟩
      by_cases d : j = i
      · subst d; simp only [update_self]; exact g.stored k l
      · simp only [update_of_ne d]; exact g.stood j k l
    · exact .pure ⟨rfl, st, sd, a, rfl, g⟩
  | start i x priv =>
    simp only [user]
    rcases hx : X.profile.parse x with _ | y
    · exact .pure ⟨rfl, st, sd, a, rfl, g⟩
    have q : ∃ o L, y.prog = Order.program o L := by
      rcases x with o | _
      · simp only [Rules.profile] at hx
        split at hx
        · cases hx; exact ⟨_, _, rfl⟩
        · cases hx
      · cases hx
    have fits (s ad) : y.Fits i s priv ad (sd i) ↔ y.Fits i s priv ad (f'.stood i) := by simp only [Request.Fits, g.stood]
    dsimp only
    split_ifs with b b' b'
    · refine (Tie.same (leaves_true _)).bind ?_
      rintro rid _ ⟨rfl, -⟩
      refine .pure ?_
      rcases e : f'.records rid with _ | B
      · have e' : (relaid st sd a f').records rid = none := congrArg (Option.map _) e
        simp only [e', Option.getD_none, and_self, if_true]
        refine ⟨rfl, st, sd, update a rid (st.at none), ?_, g.stored, g.points, g.values, g.stood, fun r D d => ?_⟩
        · simp only [Func.note, relaid]
          congr 1
          funext r
          by_cases d : r = rid
          · subst d; simp only [update_self, Option.map_some]
          · simp only [update_of_ne d]
        · by_cases c : r = rid
          · subst c
            simp only [Func.note, update_self, Option.some.injEq] at d ⊢
            subst d; exact ⟨g.values, q⟩
          · simp only [Func.note, update_of_ne c] at d ⊢
            exact g.records r D d
      · have e' : (relaid st sd a f').records rid = some { B with las := a rid } := congrArg (Option.map _) e
        simp only [e', Option.getD_some]
        split_ifs
        · refine ⟨rfl, st, sd, a, ?_, g.stays (Stays.note e { B with priv := update B.priv i (some priv) } rfl rfl)⟩
          exact congrArg (fun s : (F.setting C C').Func => { s with stand := put f'.stand i (f'.count i) (.joined rid) })
            (relaid_note st sd a { f' with salt := update f'.salt i none } rid { B with priv := update B.priv i (some priv) }).symm
        · exact ⟨rfl, st, sd, a, rfl, g.stays (.refl _)⟩
    · exact (b' ((fits ..).1 b)).elim
    · exact (b ((fits ..).2 b')).elim
    · exact .pure ⟨rfl, st, sd, a, rfl, g⟩
section Put
variable {G : Setting} (t : G.Store) (s : G.S) (l : G.Las s) (v : (G.kind s).P) (y : G.H → (G.kind s).P)
theorem put_other {l'} (d : l' ≠ l) : t.put s l v y s l' = t s l' := by
  unfold Store.put; split_ifs
  exacts [by rw [update_self, update_of_ne d], rfl]
theorem put_kind {s'} (d : s' ≠ s) (l') : t.put s l v y s' l' = t s' l' := by
  unfold Store.put; split_ifs
  exacts [by rw [update_of_ne d], rfl]
theorem put_here (h : t s l = none ∧ v ∈ (G.kind s).W ∧ (G.kind s).pts.Shares ((G.kind s).slot (G.lasSlot s l)) Set.univ G.f y v) :
    t.put s l v y s l = some (v, y) := by rw [Store.put, if_pos h, update_self, update_self]
end Put
/-- A value is stored, with upper digits on the first side. -/
theorem store_up (hC : C ⊆ C'.1) (u : Up f f') (l : F.R.Slot × Entry) (v : ℤ) (y : p.Party → F.words.R) (c : ZMod (2 ^ (21 + 1))) :
    let w : F.words.R := 2 ^ l.2.elim (fun _ => 17) (fun _ => 16) * F.words.alg c
    let z := F.words.pts.fill (F.words.slot l.1) C'.1 (v : F.words.R) y
    Up { f with store := f.store.put (.ring 16) l (v + w) fun j => z j + F.words.pts.fill (F.words.slot l.1) C'.1 w 0 j }
      { f' with store := f'.store.put (.ring 16) l v z } := by
  intro w z
  obtain ⟨st, sd, a, rfl, g⟩ := u
  have fill (v y) := fills _ _ F.words.pts _ (F.words.isSlot l.1) C'.1 v y
  have s₁ : F.words.pts.Shares (F.words.slot l.1) Set.univ p.f z v := C'.2 ▸ (fill v y).1
  have s₂ : F.words.pts.Shares (F.words.slot l.1) Set.univ p.f (fun j => z j + F.words.pts.fill (F.words.slot l.1) C'.1 w 0 j) (v + w) := by
    obtain ⟨r, a₁, a₂, a₃⟩ := s₁
    obtain ⟨r', b₁, b₂, b₃⟩ := (fill w 0).1
    exact ⟨r + r', (Polynomial.natDegree_add_le _ _).trans (max_le a₁ (C'.2 ▸ b₁)), by rw [Polynomial.eval_add, a₂, b₂],
      fun j hj => by rw [Polynomial.eval_add, a₃ j hj, b₃ j hj]⟩
  have m₁ : (v : F.words.R) ∈ (F.kind (.ring 16)).W := intCast_mem _ v
  have m₂ : (v : F.words.R) + w ∈ (F.kind (.ring 16)).W := add_mem m₁ (mul_mem (pow_mem (ofNat_mem _ 2) _) ⟨c, rfl⟩)
  have no : st (.ring 16) l = none ↔ f'.store (.ring 16) l = none := by
    rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, g.stored]
  refine ⟨_, sd, a, rfl, ?_⟩
  show Good (Store.put st _ _ _ _) sd a _
  by_cases n : st (.ring 16) l = none
  swap
  · rw [Store.put, if_neg fun d => n d.1, Store.put, if_neg fun d => n (no.2 d.1)]
    exact g.stays (.refl _)
  have h₂ := put_here (G := F.setting C C') st (.ring 16) l _ _ ⟨n, m₂, s₂⟩
  have h₁ := put_here (G := F.setting C C') f'.store (.ring 16) l _ _ ⟨no.1 n, m₁, s₁⟩
  have cases {P : (k : Sort' p) → F.Las k → Prop} (a : P (.ring 16) l) (b : ∀ l', l' ≠ l → P (.ring 16) l') (c : ∀ k l', k ≠ .ring 16 → P k l') (k l') : P k l' := by
    by_cases d : k = .ring 16
    · subst d
      by_cases d' : l' = l
      exacts [d' ▸ a, b l' d']
    · exact c k l' d
  refine ⟨cases ?_ (fun l' d => ?_) fun k l' d => ?_, fun j hj => funext₂ (cases ?_ (fun l' d => ?_) fun k l' d => ?_), fun l' => ?_, g.stood, g.records⟩
  · simp only [h₁, h₂, Option.isSome_some]
  · simp only [put_other (G := F.setting C C') _ (.ring 16) l _ _ d, g.stored]
  · simp only [put_kind (G := F.setting C C') _ _ _ _ _ d, g.stored]
  · simp only [Store.at, h₁, h₂, Option.map_some, Option.getD_some, (fill w 0).2.1 j (hC hj), Pi.zero_apply, add_zero]
  · simpa only [Store.at, put_other (G := F.setting C C') _ (.ring 16) l _ _ d] using congrFun₂ (g.points j hj) (.ring 16) l'
  · simpa only [Store.at, put_kind (G := F.setting C C') _ _ _ _ _ d] using congrFun₂ (g.points j hj) k l'
  · by_cases d : l' = l
    · subst d
      exact ⟨F.words.alg c, by simp only [Store.at, h₁, h₂, Option.map_some, Option.map_none, Option.getD_none, Option.getD_some]; rfl⟩
    · simpa only [Store.at, put_other (G := F.setting C C') _ (.ring 16) l _ _ d] using g.values l'

end KeyMoves.OnEngine.Upper
