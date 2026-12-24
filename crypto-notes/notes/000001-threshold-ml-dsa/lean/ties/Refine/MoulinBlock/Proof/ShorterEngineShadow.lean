import Refine.MoulinBlock.Proof.ShorterEngineScene
import Refine.MoulinBlock.Proof.Engine.Path
/-! # Shadows of programs: binds, tests, draws and messages -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function Common _root_.Moulin _root_.MoulinBlock.Engine
open Refine.MoulinBlock.Engine (PathBy Can can_draw can_unif can_family can_elt coins_many)
open Refine.MoulinUnaided.Engine (Rule Frees)
variable {G : Setup} {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {A : Rule}

theorem bind_inv {p : Moulin.Engine.PartyProg G α} {f : α → Moulin.Engine.PartyProg G β} {t b} (h : MoulinUnaided.Engine.PathBy A (p >>= f) t b) :
    ∃ t₁ t₂ a, t = t₁ ++ t₂ ∧ MoulinUnaided.Engine.PathBy A p t₁ a ∧ MoulinUnaided.Engine.PathBy A (f a) t₂ b := by
  induction p generalizing t with
  | ret a => exact ⟨[], t, a, rfl, .ret a, h⟩
  | coin n k ih =>
    change MoulinUnaided.Engine.PathBy A (.coin n fun i => (k i).bind f) t b at h
    cases h with | coin i c h => obtain ⟨t₁, t₂, a, e, h1, h2⟩ := ih i h; exact ⟨t₁, t₂, a, e, .coin i c h1, h2⟩
  | ask x k ih =>
    change MoulinUnaided.Engine.PathBy A (.ask x fun i => (k i).bind f) t b at h
    cases x with
    | draw l => cases h with | draw z c h => obtain ⟨t₁, t₂, a, e, h1, h2⟩ := ih z h; exact ⟨t₁, t₂, a, e, .draw z c h1, h2⟩
    | send m => cases h with | send r h => obtain ⟨t₁, t₂, a, e, h1, h2⟩ := ih r h; exact ⟨(m, r) :: t₁, t₂, a, by rw [e]; rfl, .send r h1, h2⟩
theorem ret_inv {a b : α} {t} (h : MoulinUnaided.Engine.PathBy (G := G) A (pure a) t b) : t = [] ∧ b = a := by cases h; exact ⟨rfl, rfl⟩

theorem bind_inv' {p : PartyProg G α} {f : α → PartyProg G β} {t b} (h : PathBy A (p >>= f) t b) :
    ∃ t₁ t₂ a, t = t₁ ++ t₂ ∧ PathBy A p t₁ a ∧ PathBy A (f a) t₂ b := by
  induction p generalizing t with
  | ret a => exact ⟨[], t, a, rfl, .ret a, h⟩
  | coin n k ih =>
    change PathBy A (.coin n fun i => (k i).bind f) t b at h
    cases h with | coin i c h => obtain ⟨t₁, t₂, a, e, h1, h2⟩ := ih i h; exact ⟨t₁, t₂, a, e, .coin i c h1, h2⟩
  | ask x k ih =>
    change PathBy A (.ask x fun i => (k i).bind f) t b at h
    cases x with
    | draw l => cases h with | draw z c h => obtain ⟨t₁, t₂, a, e, h1, h2⟩ := ih z h; exact ⟨t₁, t₂, a, e, .draw z c h1, h2⟩
    | send m => cases h with | send r h => obtain ⟨t₁, t₂, a, e, h1, h2⟩ := ih r h; exact ⟨(m, r) :: t₁, t₂, a, by rw [e]; rfl, .send r h1, h2⟩
theorem ret_inv' {a b : α} {t} (h : PathBy (G := G) A (pure a) t b) : t = [] ∧ b = a := by cases h; exact ⟨rfl, rfl⟩

theorem each_inv : ∀ (n : ℕ) (p : Fin n → PartyProg G α) (v), Can A (each n p) v → ∀ i, Can A (p i) (v i)
  | 0, _, _, _, i => i.elim0
  | n + 1, p, v, h, i => by
    obtain ⟨t₁, t₂, a, e, h1, h2⟩ := bind_inv' (p := p 0) h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    obtain ⟨t₁, t₂, w, e, h4, h3⟩ := bind_inv' (p := each n fun i => p i.succ) h2
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    obtain ⟨-, rfl⟩ := ret_inv' h3
    exact Fin.cases h1 (each_inv n _ w h4) i
theorem family_inv {ι : Type} [Fintype ι] {p : PartyProg G α} {v : ι → α} (h : Can A (family fun _ : ι => p) v) (i) : Can A p (v i) := by
  obtain ⟨t₁, t₂, w, e, h1, h2⟩ := bind_inv' (p := each _ fun _ => p) h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
  obtain ⟨-, rfl⟩ := ret_inv' h2
  exact each_inv _ _ w h1 _

/-! ## Programs that may stop -/
theorem Shadows.bind {p : Steps G α} {p' : Moulin.Engine.Steps G β} {f : α → Steps G γ} {f' : β → Moulin.Engine.Steps G δ}
    (h : Shadows R p p') (k : ∀ a b, R a b → Shadows S (f a) (f' b)) : Shadows S (p >>= f) (p' >>= f') := fun A F t' c hp rs e => by
  obtain ⟨t₁, t₂, o, rfl, h1, h2⟩ := bind_inv (p := p'.run) hp
  rw [List.map_append] at e
  obtain ⟨r₁, r₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.1 e
  obtain ⟨u₁, a, g1, a1, b1, c1, hR⟩ := h A F t₁ o h1 r₁ e₁
  cases hR with
  | none =>
    obtain ⟨rfl, rfl⟩ := ret_inv h2
    obtain rfl := List.map_eq_nil_iff.1 e₂
    exact ⟨u₁ ++ [], none, g1.bind (.ret _), by rw [List.map_append, a1]; rfl, by rw [List.map_append, List.map_append, b1]; rfl,
      by rwa [List.append_nil], .none⟩
  | some hR =>
    obtain ⟨u₂, a', g2, a2, b2, c2, hS⟩ := k _ _ hR A F t₂ c h2 r₂ e₂
    exact ⟨u₁ ++ u₂, a', g1.step g2, by rw [List.map_append, a1, a2], by rw [List.map_append, List.map_append, b1, b2],
      fun x hx => (List.mem_append.1 hx).elim (c1 x) (c2 x), hS⟩
theorem Shadows.pure {a b} (h : R a b) : Shadows (G := G) R (pure a) (pure b) := fun A F t' c hp rs e => by
  obtain ⟨rfl, rfl⟩ := ret_inv hp
  exact ⟨[], some a, .ret _, (List.map_eq_nil_iff.1 e).symm, rfl, nofun, .some h⟩
theorem Shadows.failure : Shadows (G := G) R failure failure := fun A F t' c hp rs e => by
  obtain ⟨rfl, rfl⟩ := ret_inv hp
  exact ⟨[], none, .ret _, (List.map_eq_nil_iff.1 e).symm, rfl, nofun, .none⟩
theorem Shadows.guard {p q : Prop} {i : Decidable p} {k : Decidable q} {f : Unit → Steps G γ} {f' : Unit → Moulin.Engine.Steps G δ}
    (h : q ↔ p) (next : q → Shadows S (f ()) (f' ())) : Shadows S (@guard _ _ p i >>= f) (@guard _ _ q k >>= f') := by
  refine Shadows.bind (R := fun _ _ => q) ?_ fun _ _ => next
  unfold _root_.guard
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.1 hq)]; exact .pure hq
  · rw [if_neg hq, if_neg (mt h.2 hq)]; exact .failure
theorem Shadows.mono {p : Steps G α} {p' : Moulin.Engine.Steps G β} {R' : α → β → Prop} (h : Shadows R p p') (k : ∀ a b, R a b → R' a b) :
    Shadows R' p p' := fun A F t' b hp rs e => by
  obtain ⟨t, a, h1, h2, h3, h4, h5⟩ := h A F t' b hp rs e
  refine ⟨t, a, h1, h2, h3, h4, ?_⟩
  cases h5 with
  | none => exact .none
  | some r => exact .some (k _ _ r)
/-- One message, and a function of the reply. -/
theorem Shadows.send {m : Sent G} {m'} (e : sentDown m = m') (q : Silent m) {f : Got G → α} {f' : _ → β} (h : ∀ r, R (f r) (f' (gotDown r))) :
    Shadows R (.lift (.ask (.send m) fun r => .ret (f r))) (.lift (.ask (.send m') fun r => .ret (f' r))) := fun A F t' b hp rs er => by
  change MoulinUnaided.Engine.PathBy A (.ask (.send m') fun r => .ret (some (f' r))) t' b at hp
  cases hp with | send r' hp =>
  obtain ⟨rfl, rfl⟩ := ret_inv hp
  obtain ⟨r, rfl, rfl⟩ := List.map_eq_singleton_iff.1 er
  exact ⟨[(m, r)], some (f r), .send r (.ret _), rfl, by rw [← e]; rfl, by simpa using q, .some (h r)⟩

theorem Shadows.call {m : Sent G} {m'} (e : sentDown m = m') (q : Silent m) {f : Got G → Steps G γ} {f' : _ → Moulin.Engine.Steps G δ}
    (k : ∀ r, Shadows S (f r) (f' (gotDown r))) : Shadows S (monadLift (Coin.call (Port.send m) : PartyProg G _) >>= f)
      (monadLift (Coin.call (Moulin.Engine.Port.send m') : Moulin.Engine.PartyProg G _) >>= f') :=
  (Shadows.send (R := (gotDown · = ·)) (f := id) (f' := id) e q fun _ => rfl).bind fun r _ er => er ▸ k r

/-! ## Programs that only draw -/
/-- The program p' sends nothing, and p can give a value for each of its values. -/
def Draws (R : α → β → Prop) (p : PartyProg G α) (p' : Moulin.Engine.PartyProg G β) : Prop :=
  ∀ A : Rule, (∀ n z, 2 ^ 1000 ≤ n → A.coin n z) → ∀ t b, MoulinUnaided.Engine.PathBy A p' t b → t = [] ∧ ∃ a, Can A p a ∧ R a b
theorem Draws.lift {p : PartyProg G α} {p' : Moulin.Engine.PartyProg G β} (h : Draws R p p') : Shadows R (.lift p) (.lift p') := fun A F t' b hp rs e => by
  obtain ⟨t₁, t₂, o, rfl, h1, h2⟩ := bind_inv (p := p') hp
  obtain ⟨rfl, rfl⟩ := ret_inv h2
  obtain ⟨rfl, a, c, r⟩ := h A F _ _ h1
  exact ⟨[], some a, PathBy.bind (t := []) (t' := []) c (.ret _), (List.map_eq_nil_iff.1 e).symm, rfl, nofun, .some r⟩
theorem Draws.bind {p : PartyProg G α} {p' : Moulin.Engine.PartyProg G β} {f : α → PartyProg G γ} {f' : β → Moulin.Engine.PartyProg G δ}
    (h : Draws R p p') (k : ∀ a b, R a b → Draws S (f a) (f' b)) : Draws S (p >>= f) (p' >>= f') := fun A F t c hp => by
  obtain ⟨t₁, t₂, b, rfl, h1, h2⟩ := bind_inv hp
  obtain ⟨rfl, a, c1, r⟩ := h A F _ _ h1
  obtain ⟨rfl, a', c2, s⟩ := k a b r A F _ _ h2
  exact ⟨rfl, a', PathBy.bind (t := []) (t' := []) c1 c2, s⟩
theorem Draws.pure {a b} (h : R a b) : Draws (G := G) R (pure a) (pure b) := fun _ _ _ _ hp => by
  obtain ⟨rfl, rfl⟩ := ret_inv hp; exact ⟨rfl, a, .ret _, h⟩
theorem Draws.same {p : PartyProg G α} {p'} {f : α → PartyProg G γ} {f' : α → Moulin.Engine.PartyProg G δ} (h : Draws Eq p p')
    (k : ∀ a, Draws S (f a) (f' a)) : Draws S (p >>= f) (p' >>= f') := h.bind fun a _ e => e ▸ k a
theorem Draws.map {p : PartyProg G α} {p'} (h : Draws Eq p p') (f : α → γ) : Draws Eq (f <$> p) (f <$> p') := h.same fun _ => .pure rfl
theorem draws_draw (l) : Draws (G := G) Eq (draw l) (Moulin.Engine.draw l) := fun _ _ _ _ hp => by
  cases hp with | draw z c hp => obtain ⟨rfl, rfl⟩ := ret_inv hp; exact ⟨rfl, _, can_draw c, rfl⟩
theorem draws_coin (n) (f : Fin (n + 1) → α) : Draws (G := G) Eq (.coin n fun i => .ret (f i)) (.coin n fun i => .ret (f i)) := fun _ _ _ _ hp => by
  cases hp with | coin i c hp => obtain ⟨rfl, rfl⟩ := ret_inv hp; exact ⟨rfl, _, .coin i c (.ret _), rfl⟩
theorem draws_same {i : Fintype α} {n : Nonempty α} : Draws (G := G) Eq (Coin.unif α) (Coin.unif α) := draws_coin _ _
theorem draws_interval (Λ) : Draws (G := G) Eq (interval Λ) (Moulin.Engine.interval Λ) := (draws_coin _ _).map _
theorem draws_each : ∀ (n : ℕ) (p : Fin n → PartyProg G α) (p'), (∀ i, Draws Eq (p i) (p' i)) → Draws Eq (each n p) (each n p')
  | 0, _, _, _ => .pure rfl
  | n + 1, _, _, h => (h 0).same fun _ => (draws_each n _ _ fun i => h i.succ).same fun _ => .pure rfl
theorem draws_family {ι : Type} [Fintype ι] {p : ι → PartyProg G α} {p'} (h : ∀ i, Draws Eq (p i) (p' i)) : Draws Eq (family p) (family p') :=
  (draws_each _ _ _ fun _ => h _).map _
theorem draws_elt (d) {p : PartyProg G ℤ} {p'} (h : Draws Eq p p') : Draws Eq (elt d p) (elt d p') := (draws_each _ _ _ fun _ => h).map _
/-- A uniform value is cut down to any value. -/
theorem draws_unif {i : Fintype α} {n : Nonempty α} {i' : Fintype β} {n' : Nonempty β} {f : α → β} (onto : Surjective f)
    (big : 2 ^ 1000 ≤ Fintype.card α - 1 + 1) : Draws (G := G) (f · = ·) (Coin.unif α) (Coin.unif β) := fun A F t b hp =>
  ⟨(draws_coin _ _ A F t b hp).1, let ⟨a, e⟩ := onto b; ⟨a, can_unif (F := ⟨F⟩) big a, e⟩⟩
/-- Elements of the whole ring, for more places, which repeat the first value. -/
theorem draws_more {ι κ : Type} [Fintype ι] [Fintype κ] [Zero ι] {u : ι → κ} (inj : Injective u) (l) :
    Draws (G := G) (· ∘ u = ·) (family fun _ : κ => elt 1 (draw l)) (family fun _ : ι => elt 1 (Moulin.Engine.draw l)) := fun A F t b hp => by
  obtain ⟨e, w, c, rfl⟩ := draws_family (fun _ => draws_elt 1 (draws_draw l)) A F t b hp
  refine ⟨e, extend u w fun _ => w 0, can_family _ _ fun k => ?_, funext fun i => inj.extend_apply ..⟩
  rw [extend_def]; split
  exacts [family_inv c _, family_inv c 0]
theorem draws_secrets (j : Party G) (l) : Draws Eq (secrets j l) (Moulin.Engine.secrets j l) := by
  have one (d) (p : Prop) : Draws (G := G) Eq (if p then elt d (draw l) else Pure.pure 0) (if p then elt d (Moulin.Engine.draw l) else Pure.pure 0) := by
    split
    · exact draws_elt d (draws_draw l)
    · exact .pure rfl
  unfold secrets Moulin.Engine.secrets
  refine (draws_family fun x => ?_).same fun _ => (draws_family fun x => ?_).same fun _ => .pure rfl <;> cases x <;> exact one _ _
theorem draws_first (j : Party G) : Draws (drawsDown · = ·) (drawn j false) (Moulin.Engine.drawn j) := by
  refine (draws_secrets j _).same fun ⟨w, e⟩ => (draws_more upCt_inj _).bind fun nz _ en => ?_
  subst en
  refine (draws_family fun _ => draws_elt 1 (draws_draw _)).same fun _ => (draws_family fun _ => draws_elt 1 (draws_draw _)).same fun _ => ?_
  refine (draws_family fun _ => draws_family fun _ => draws_draw _).same fun _ => ?_
  refine (draws_family fun _ => draws_family fun _ => draws_interval _).same fun _ => ?_
  refine (draws_family fun _ => draws_family fun _ => draws_draw _).same fun _ => ?_
  refine (draws_family fun _ => draws_elt 128 (draws_coin _ _)).same fun _ => ?_
  have loose : Draws (G := G) Eq drawLoose Moulin.Engine.drawLoose :=
    draws_same.same fun _ => (draws_family fun _ => draws_draw _).same fun _ => .pure rfl
  exact loose.same fun _ => .pure rfl

/-! ## Tosses -/
theorem columnUp_inj : Injective (columnUp (G := G)) := fun a b e => by
  cases a <;> cases b <;> simp only [columnUp, reduceCtorEq, Column.ph.injEq, Column.e0.injEq, Column.e1.injEq, Column.rk.injEq,
    Column.e2.injEq, Column.e3.injEq, upCt_inj.eq_iff] at e <;> simp_all
theorem cell_inj : Injective fun y : Fin 192 × Cell => (upPair y.1, y.2) :=
  fun _ _ e => Prod.ext (upPair_inj (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
theorem coins_onto : Surjective (coinsDown (G := G)) := fun c => by
  choose a ha using fun r => columnUp_inj.surjective_comp_right (γ := Fin 16384 → Fin 4) (c.1 r)
  choose w hw using fun l => (Sum.map_injective.2 ⟨cell_inj, Fin.castLE_injective (show 2097152 ≤ 8388608 by decide)⟩).surjective_comp_right
    (γ := Fp) (c.2.1.2 l)
  exact ⟨((a, 0), (c.2.1.1, w), c.2.2), Prod.ext (funext ha) (Prod.ext (Prod.ext rfl (funext hw)) rfl)⟩
theorem shadows_toss : Shadows (G := G) (coinsDown · = ·) toss Moulin.Engine.toss := (draws_unif coins_onto coins_many).lift
theorem shadows_opening (e) (c : Coins G) : Shadows (coinsDown · = ·) (opening e c) (Moulin.Engine.opening (echoDown e) (coinsDown c)) :=
  .send (f := (·.coin)) (f' := (·.coin)) rfl ⟨fun _ _ => rfl, rfl⟩ fun _ => rfl
end Refine.MoulinBlock.Shorter
