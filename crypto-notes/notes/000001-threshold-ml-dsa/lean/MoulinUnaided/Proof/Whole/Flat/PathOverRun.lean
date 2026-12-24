import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Shared.LinkWitDig
import MoulinUnaided.Proof.Whole.Committees.LinesNetDraws
import MoulinUnaided.Proof.Whole.Committees.PathGateRun
import MoulinUnaided.Proof.Whole.Committees.Stay
open Common Common.Coin MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Even
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Nothing)
variable {G : Moulin.Engine.Setup} {It Pad Share Long σ₀ Q α β β' γ γ' ι : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

structure Site (B : Stack G It Pad Share Long σ₀ R) (α : Type) (n : ℕ) where
  (N : OnHosts.Hosts G) (A : Public N → Codes G It Pad Share Long) (nb : ℕ) (route : ℕ → ℕ → Option (Fin (n + 1))) (Λ : Many n R α)
  (S : ∀ x, Reach B (Λ.σ x)) (l : Fin (n + 1)) (K : Kem) (F : Public N → Prf G (chained G It Pad Share Long))
  (d : OnHosts.Drawn N) (N₀ : Pairwise.Hosts G) (dr : Pairwise.Drawn N₀) (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y) (h : Moulin.Engine.Party G → Option (Host N))
variable {B : Stack G It Pad Share Long σ₀ R} (π : Site B α n)
abbrev Site.T (_ : Site B α n) := chained G It Pad Share Long
abbrev Site.one := on B (π.S π.l)
abbrev Site.Γ := DigestLayer.game (π.A π.d.pk) π.nb (π.Λ.at π.l) π.one
abbrev Site.net₀ := DigestLayer.net (I := Unit) (π.A π.d.pk) π.one
abbrev Site.see₀ := DigestLayer.sight (I := Unit) (π.A π.d.pk) π.one
abbrev Site.Δ := Stay.game B π.A π.nb π.route π.Λ
abbrev Site.net := Lines.net (n := n) B π.A
abbrev Site.see := Stay.sight B π.A π.Λ π.S
abbrev Site.Old := Pairwise.Path.St π.net₀ π.Γ
abbrev Site.Run₀ (p : Pairwise.Lay π.net₀ π.N₀ β) := Pairwise.Path.Run (Λ := π.Γ) π.O π.see₀ π.K (π.F π.d.pk) π.dr p
abbrev Site.Run (p : OnHosts.Lay π.net π.N β) := OnHosts.Path.Run (Λ := π.Δ) π.O π.see π.K (π.F π.d.pk) π.d p
def Site.rows (born : List ℕ) (z : Book G It × π.Λ.σ π.l) : π.Δ.σ := (π.d.pk, ⟨born, Function.update (start π.Λ) π.l z⟩)
def Site.store (v : Pairwise.Vault G π.T) : OnHosts.Vault π.N π.T := ⟨v.keys, v.sent, v.lost, π.h⟩
def Site.up (born : List ℕ) (s : π.Old) : OnHosts.Path.St π.T π.net π.Δ := (π.d.pk, π.rows born s.2.1, π.store s.2.2)
variable (born : List ℕ)
def Sim (p : Pairwise.Lay π.net₀ π.N₀ β) (p' : OnHosts.Lay π.net π.N β') (P : β → β' → Prop) : Prop := ∀ s a s₁, π.Run₀ p s a s₁ →
  s₁.2.1.1.runs = s.2.1.1.runs ∧ ∃ a', π.Run p' (π.up born s) a' (π.up born s₁) ∧ P a a'
variable {π born} {p : Pairwise.Lay π.net₀ π.N₀ β} {p' : OnHosts.Lay π.net π.N β'} {P : β → β' → Prop} {P' : γ → γ' → Prop}
theorem Sim.pure {a a'} (h : P a a') : Sim π born (Pure.pure a) (Pure.pure a') P := fun _ _ _ w => by
  obtain ⟨rfl, rfl⟩ := under_cpure.1 w
  exact ⟨rfl, _, .pure _, h⟩
theorem Sim.bind {f : β → Pairwise.Lay π.net₀ π.N₀ γ} {f'} (h : Sim π born p p' P) (hf : ∀ a a', P a a' → Sim π born (f a) (f' a') P') :
    Sim π born (p >>= f) (p' >>= f') P' := fun s b s₂ w => by
  obtain ⟨a, s₁, w₁, w₂⟩ := under_cbind.1 w
  obtain ⟨e₁, a', r₁, q₁⟩ := h s a s₁ w₁
  obtain ⟨e₂, b', r₂, q₂⟩ := hf a a' q₁ s₁ b s₂ w₂
  exact ⟨e₂.trans e₁, b', r₁.bind r₂, q₂⟩
theorem Sim.next {p' : OnHosts.Lay π.net π.N β} {f : β → Pairwise.Lay π.net₀ π.N₀ γ} {f'} (h : Sim π born p p' Eq)
    (hf : ∀ a, Sim π born (f a) (f' a) P') : Sim π born (p >>= f) (p' >>= f') P' := h.bind fun a _ e => e ▸ hf a
theorem Sim.same (a : β) : Sim π born (Pure.pure a) (Pure.pure a) Eq := .pure rfl
theorem Sim.ite {c : Prop} [Decidable c] {q q'} (h : Sim π born p p' P) (h' : Sim π born q q' P) :
    Sim π born (if c then p else q) (if c then p' else q') P := by
  split
  exacts [h, h']
theorem sim_each {m} {f : Fin m → Pairwise.Lay π.net₀ π.N₀ β} {f'} (h : ∀ i, Sim π born (f i) (f' i) Eq) :
    Sim π born (each m f) (each m f') Eq := by
  induction m with
  | zero => exact .same _
  | succ m ih => exact (h 0).next fun _ => (ih fun i => h i.succ).next fun _ => .same _
theorem sim_family [Fintype ι] {f : ι → Pairwise.Lay π.net₀ π.N₀ β} {f'} (h : ∀ i, Sim π born (f i) (f' i) Eq) :
    Sim π born (Moulin.Engine.family f) (Moulin.Engine.family f') Eq := (sim_each fun _ => h _).next fun _ => .same _
theorem sim_pairs {X} {d : β} {f : Moulin.Engine.Party G → Moulin.Engine.Party G → Pairwise.Lay π.net₀ π.N₀ β} {f'} (h : ∀ a b, Sim π born (f a b) (f' a b) Eq) :
    Sim π born (Pairwise.pairs X d f) (OnHosts.pairs X d f') Eq := sim_family fun a => sim_family fun b => (h a b).ite (.same _)
theorem sim_all {f : ι → Pairwise.Lay π.net₀ π.N₀ Bool} {f'} (h : ∀ i, Sim π born (f i) (f' i) Eq) (l : List ι) :
    Sim π born (l.allM f) (l.allM f') Eq := by
  induction l with
  | nil => exact .same _
  | cons a l ih => exact (h a).next fun | true => ih | false => .same _

theorem sim_eval (h x) : Sim π born (Pairwise.svc (.eval h x)) (OnHosts.svc (.eval h x)) Eq := by
  rintro ⟨m, z, v⟩ a s₁ w
  have w := under_ccall.1 w
  rcases e : v.key h with κ | k <;> simp only [Pairwise.Path.server, Pairwise.vault, Pairwise.Vault.value, e] at w <;> cases x <;>
    cases walk_pure.1 w <;> refine ⟨rfl, _, Under.call ?_, rfl⟩ <;>
    simp only [Site.up, OnHosts.Path.server, OnHosts.vault, OnHosts.Vault.value, show (π.store v).key h = _ from e] <;> exact .ret _
theorem sim_test (h x t) : Sim π born (Pairwise.svc (.test h x t)) (OnHosts.svc (.test h x t)) Eq := by
  rintro ⟨m, z, v⟩ a s₁ w
  have w := under_ccall.1 w
  rcases e : v.key h with κ | k <;>
    simp only [Pairwise.Path.server, Pairwise.vault, Pairwise.Vault.value, e, if_neg fun q : v.Unsent 0 h x => absurd q.1 (by decide)] at w <;>
    cases walk_pure.1 w <;> refine ⟨rfl, _, Under.call ?_, rfl⟩ <;>
    simp only [Site.up, OnHosts.Path.server, OnHosts.vault, OnHosts.Vault.value, show (π.store v).key h = _ from e,
      if_neg fun q : (π.store v).Unsent 0 h x => absurd q.1 (by decide)] <;> exact .ret _
theorem sim_agree (h h') : Sim π born (Pairwise.svc (.agree h h')) (OnHosts.svc (.agree h h')) Eq := by
  rintro ⟨m, z, v⟩ a s₁ w
  cases walk_pure.1 (under_ccall.1 w)
  exact ⟨rfl, _, Under.call (.ret _), rfl⟩
theorem sim_lose : Sim π born (Pairwise.svc .lose) (OnHosts.svc .lose) Eq := by
  rintro ⟨m, z, v⟩ a s₁ w
  cases walk_pure.1 (under_ccall.1 w)
  exact ⟨rfl, _, Under.call (.ret _), rfl⟩
variable (π) in
structure Match (s : Pairwise.Slot π.N₀) (U : Use π.N) : Prop where
  ends : U.sender = s.sender ∧ U.receiver = s.receiver
  table : π.d.table U.slot = π.dr.table s
  receiver : π.h s.receiver = some U.slot.1
  sender : ∃ b, π.h s.sender = some b ∧ π.d.sk b = π.dr.sk (π.N₀.host s.sender)
theorem sim_pair {s U} (h : Match π s U) (label ct) : Sim π born (Pairwise.svc (.pair s label ct)) (OnHosts.svc (.pair U label ct)) Eq := by
  rintro ⟨m, z, v⟩ a s₁ w
  have w := under_ccall.1 w
  simp only [Pairwise.Path.server, Pairwise.vault, Pairwise.opened, if_neg (by decide : ¬ 2 ≤ 0),
    dif_neg fun h : 1 ≤ 0 ∧ _ => absurd h.1 (by decide)] at w
  cases walk_pure.1 w
  obtain ⟨b, hb, e⟩ := h.sender
  refine ⟨rfl, _, ?_, rfl⟩
  have := OnHosts.Path.run_pair (Λ := π.Δ) (O := π.O) (S := π.see) (K := π.K) (f := π.F π.d.pk) (k := π.d) (s := π.up born (m, z, v)) U label ct
    (b := b) (h.ends.1 ▸ hb) (h.ends.2 ▸ h.receiver)
  rw [h.table, e, h.ends.1, h.ends.2] at this
  exact this

theorem sim_logged (i e d y) : Sim π born (Coin.call (Pairwise.Low.logged i e d y)) (Coin.call (OnHosts.Low.logged i e d y)) Eq := by
  rintro ⟨m, z, v⟩ a s₁ w
  cases walk_pure.1 (under_ccall.1 w)
  refine ⟨rfl, _, Under.call (.ret _), decide_eq_decide.2 ⟨fun q => ⟨π.l, ?_⟩, fun ⟨x, q⟩ => ?_⟩⟩
  · simpa only [Site.up, Site.rows, Function.update_self] using q
  · by_cases e : x = π.l
    · subst e
      simpa only [Site.up, Site.rows, Function.update_self] using q
    · simp only [Site.up, Site.rows, Function.update_of_ne e] at q
      obtain ⟨_, ⟨⟩, -⟩ := q
theorem sim_sealed (d i j) : Sim π born (Coin.call (Pairwise.Low.sealed d i j)) (Coin.call (OnHosts.Low.sealed d i j)) Eq := by
  rintro ⟨m, z, v⟩ a s₁ w
  cases walk_pure.1 (under_ccall.1 w)
  refine ⟨rfl, _, Under.call (.ret _), Eq.symm ((sum_eq_single π.l (fun x _ ne => ?_) fun q => absurd (mem_univ _) q).trans ?_)⟩
  · simp only [Site.up, Site.rows, Function.update_of_ne ne]; rfl
  · simp only [Site.up, Site.rows, Function.update_self]
theorem sim_refit (x t k pads r) : Sim π born (Coin.call (Pairwise.Low.refit x t k pads r))
    (Coin.call (OnHosts.Low.refit (B := π.net) (π.l, x) (apart π.l t) k pads r)) Eq := by
  rintro ⟨m, z, v⟩ a s₁ w
  cases walk_pure.1 (under_ccall.1 w)
  have e : π.see.refit (π.l, x) (apart π.l t) k pads (r, π.rows born z) =
      ((π.see₀.refit x t k pads (r, z)).1, π.rows born (π.see₀.refit x t k pads (r, z)).2) := by
    simp only [Stay.sight, Lines.sight, Site.rows, Function.update_self, Function.update_idem]
    simp only [DigestLayer.sight, merge_apart, apart_old]
  refine ⟨?_, _, Under.call ?_, rfl⟩
  · obtain ⟨b, z⟩ := z
    rcases k with _ | k
    · rfl
    · rcases e : b.step with _ | ⟨j, g, L⟩ <;> simp only [DigestLayer.sight, e]
  · show Walk _ (pure ((π.see.refit (π.l, x) (apart π.l t) k pads (r, π.rows born z)).1, _,
      (π.see.refit (π.l, x) (apart π.l t) k pads (r, π.rows born z)).2, _)) _
    rw [e]
    exact .ret _
variable {z z₁ : Book G It × π.Λ.σ π.l}
theorem book_up {r} (w : Walk π.O (π.Γ.host .book z) (r, z₁)) :
    r.1 = z.1 ∧ z₁.1 = z.1 ∧ Walk π.O (π.Δ.host (.book π.l) (π.rows born z)) (r, π.rows born z₁) := by
  have w := (Carry.walk_game (Λ := π.Λ.at π.l) (B := π.one) (O := π.O)).1 w
  obtain ⟨v, -, e⟩ := under_cmap.1 w
  refine ⟨congrArg (·.1.1) e, congrArg (·.2) e, Walk.map (a := (r, ⟨born, Function.update (start π.Λ) π.l z₁⟩))
    (fun r : _ × Stay.All G It π.Λ => (r.1, π.d.pk, r.2)) ?_⟩
  simp only [Stay.host, Site.rows, Function.update_self]
  have := Walk.map (fun r : ((Book G It × View G It) × Book G It) × π.Λ.σ π.l => (r.1.1,
    (⟨born, Function.update (Function.update (start π.Λ) π.l z) π.l (r.1.2, r.2)⟩ : Stay.All G It π.Λ))) w
  rwa [Function.update_idem] at this
theorem pass_up {x off r} (w : Walk π.O (π.Γ.host (.pass x off) z) (r, z₁))
    (ad : Stay.Admits B π.A π.route π.Λ π.d.pk (π.rows born z).2 π.l x) :
    Walk π.O (π.Δ.host (.pass π.l x off) (π.rows born z)) ((r.1, widen π.l r.2), π.rows (Stay.births B born x r.2) z₁) := by
  have w := (Carry.walk_game (Λ := π.Λ.at π.l) (B := π.one) (O := π.O)).1 w
  rw [← pass_on] at w
  refine Walk.map (a := ((r.1, widen π.l r.2), ⟨Stay.births B born x r.2, Function.update (start π.Λ) π.l z₁⟩))
    (fun r : _ × Stay.All G It π.Λ => (r.1, π.d.pk, r.2)) ?_
  simp only [Site.rows] at ad
  simp only [Stay.host, Site.rows, if_pos ad, Function.update_self]
  have := (Walk.map (fun r : (DigestLayer.Call.Reply B (.pass x off) × Book G It) × π.Λ.σ π.l => (r.1.1,
    (⟨born, Function.update (Function.update (start π.Λ) π.l z) π.l (r.1.2, r.2)⟩ : Stay.All G It π.Λ))) w).map
      fun r => ((r.1.1, widen π.l r.1.2), ({ r.2 with born := Stay.births B born x r.1.2 } : Stay.All G It π.Λ))
  simp only [Function.update_idem] at this ⊢
  exact this
end MoulinUnaided.Whole.DigestLayer.Lines.Even
