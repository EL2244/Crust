import Common.Tools.Prog
import Rime.Proof.Box.Tries
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.Base
import Rime.Witness.Live.Text
noncomputable section
namespace Rime.Live.Sign
open Classical Function Common Shared.Games.Lifted
open Shared.Games Shared.GamesRime
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}
def any (p : PMF α) : α := p.support_nonempty.some
theorem any_mem (p : PMF α) : any p ∈ p.support := p.support_nonempty.some_mem
def ev (g : (z : Z) → V z) : Prog Z V α → α
  | .ret a => a
  | .draw p k => ev g (k (any p))
  | .ask z k => ev g (k (g z))
variable (g : (z : Z) → V z)
theorem ev_mem (p : Prog Z V α) : ev g p ∈ (fixed g p).support := by
  induction p with
  | ret a => exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw p k ih => exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, any_mem p, ih _⟩
  | ask z k ih => exact ih _
@[simp] theorem ev_pure (a : α) : ev g (pure a : Prog Z V α) = a := rfl
@[simp] theorem ev_bind (p : Prog Z V α) (f : α → Prog Z V β) : ev g (p >>= f) = ev g (f (ev g p)) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask z k ih => exact ih _
@[simp] theorem ev_map (f : α → β) (p : Prog Z V α) : ev g (f <$> p) = f (ev g p) := ev_bind g p _
@[simp] theorem ev_call (z : Z) : ev g (call z) = g z := rfl
@[simp] theorem ev_sample (p : PMF α) : ev g (sample p : Prog Z V α) = any p := rfl
@[simp] theorem ev_each : ∀ (n : ℕ) (f : Fin n → Prog Z V α), ev g (each n f) = fun i => ev g (f i)
  | 0, _ => funext fun i => i.elim0
  | n + 1, f => by
    simp only [each, ev_bind, ev_pure, ev_each n]
    funext i; refine Fin.cases rfl (fun _ => rfl) i
theorem ev_ite (c : Prop) [Decidable c] (p q : Prog Z V α) : ev g (if c then p else q) = if c then ev g p else ev g q := by
  split <;> rfl
theorem fixed_via {h : (x : Z') → Prog Z V (V' x)} {v : (x : Z') → V' x} (hv : ∀ x, fixed g (h x) = PMF.pure (v x))
    (p : Prog Z' V' α) : fixed g (p.via h) = fixed v p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih =>
    change fixed g (h x >>= fun r => (k r).via h) = fixed v (k (v x))
    rw [fixed_bind, hv, PMF.pure_bind]; exact ih _
theorem fixed_noDraw {p : Prog Z V α} (h : NoDraw p) : fixed g p = PMF.pure (ev g p) := by
  induction p with
  | ret a => rfl
  | draw p k _ => exact h.elim
  | ask z k ih => exact ih _ (h _)
theorem nd_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem nd_call (z : Z) : NoDraw (call z : Prog Z V (V z)) := fun _ => trivial
theorem nd_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw p k _ => exact hp.elim
  | ask z k ih => exact fun r => ih r (hp r)
theorem nd_map {p : Prog Z V α} (f : α → β) (hp : NoDraw p) : NoDraw (f <$> p) := nd_bind hp fun _ => trivial
theorem nd_each : ∀ (n : ℕ) (f : Fin n → Prog Z V α), (∀ i, NoDraw (f i)) → NoDraw (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => nd_bind (h 0) fun _ => nd_bind (nd_each n _ fun _ => h _) fun _ => trivial
theorem nd_ite (c : Prop) [Decidable c] {p q : Prog Z V α} (hp : NoDraw p) (hq : NoDraw q) : NoDraw (if c then p else q) := by
  split <;> assumption
theorem nd_digest {hash : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (hash y)) (k m) : NoDraw (digest hash k m) :=
  nd_bind (h _) fun _ => nd_bind (h _) fun _ => trivial
theorem all_bind {p : Prog Z V α} {f : α → Prog Z V β} {P : β → Prop} (h : NoDraw p)
    (h' : ∀ o ∈ (fixed g (f (ev g p))).support, P o) : ∀ o ∈ (fixed g (p >>= f)).support, P o := by
  rw [fixed_bind, fixed_noDraw g h, PMF.pure_bind]; exact h'
theorem all_pure {a : α} {P : α → Prop} (h : P a) : ∀ o ∈ (fixed g (pure a : Prog Z V α)).support, P o :=
  fun _ ho => (PMF.mem_support_pure_iff _ _).1 ho ▸ h
theorem mem_bind {g : (z : Z) → V z} {p : Prog Z V α} {f : α → Prog Z V β} {x y}
    (h : x ∈ (fixed g p).support) (h' : y ∈ (fixed g (f x)).support) : y ∈ (fixed g (p >>= f)).support := by
  rw [fixed_bind]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨x, h, h'⟩
theorem mem_ev {g : (z : Z) → V z} {p : Prog Z V α} {x} (h : ev g p = x) : x ∈ (fixed g p).support := h ▸ ev_mem g p
theorem ev_digest (hash : Bytes → Prog Z V Out) (hf : ∀ y, ev g (hash y) = fine) (k : PK) (m : Bytes) :
    ev g (digest hash k m) = take 64 fine := by simp [digest, hf]
theorem ev_steer (hash : Bytes → Prog Z V Out) (hf : ∀ y, ev g (hash y) = fine) (A t hidden mu W) :
    ∃ x, ev g (steer hash A t hidden mu W) = some ⟨x, take 48 fine, sampleInBall fine⟩ := by
  obtain ⟨j, hj⟩ := choose_fine hidden t (cells A hidden W)
  exact ⟨_, by simp only [steer, ev_bind, ev_each, ev_map, ev_pure, hf, hj, Option.map_some]; rfl⟩
theorem scaled_zero : scaled 0 = 0 := by ext i <;> simp [scaled]
theorem shareOf_zero {G : Setting} (i : Party G) (S : SignerSet G) : shareOf (fun _ => 0) i S = 0 := by
  simp [shareOf, scaled_zero]
theorem scale_zero {n : ℕ} {S : Type} [CommRing S] (c : Fin 256 → ℤ) : scale c (0 : Vec n S) = 0 := by
  funext i; simp [scale, ringMul]
theorem app_zero (A : Mat) : A.app 0 = 0 := by funext i; simp [Mat.app, ringMul]
theorem modq_zero {n : ℕ} : modq (0 : Vec n ℤ) = 0 := by funext i; simp [modq]
theorem image_zero (A : Mat) : image A 0 = 0 := by
  simp only [image, Prod.fst_zero, Prod.snd_zero, modq_zero, app_zero, add_zero]
theorem mem_unif {β : Type} [Fintype β] [Nonempty β] (b : β) : b ∈ (unif β).support := PMF.mem_support_uniformOfFintype b
theorem mem_each {n : ℕ} (p : Fin n → PMF α) (v : Fin n → α) (h : ∀ i, v i ∈ (p i).support) : v ∈ (each n p).support := by
  rw [PMF.mem_support_iff, each_apply]; exact Finset.prod_ne_zero_iff.2 fun i _ => h i
theorem zero_mem_sampLaw {v₁ v₂ : ℕ × ℕ} (h : ∃ X, gaussianSample v₁ v₂ X = some 0) : 0 ∈ (sampLaw v₁ v₂).support := by
  obtain ⟨X, hX⟩ := h
  have m : some (0 : Pair) ∈ ((unif Strings).map (gaussianSample v₁ v₂)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨X, mem_unif X, hX⟩
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨some 0, ?_, rfl⟩
  rw [given, dif_pos ⟨some 0, rfl, m⟩, PMF.mem_support_filter_iff]; exact ⟨rfl, m⟩
theorem zero_mem_pieceLaw {G : Setting} (h : ∃ X, G.dist.draw X = some 0) (h' : G.redraw 0 = true) :
    some (0, 0) ∈ (pieceLaw G (List.finRange 64)).support := by
  obtain ⟨X, hX⟩ := h
  rw [show List.finRange 64 = 0 :: (List.finRange 64).tail from rfl, pieceLaw]
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨some 0, (PMF.mem_support_map_iff _ _ _).2 ⟨X, mem_unif X, hX⟩, ?_⟩
  simp only [scaled_zero, h', or_true, if_true]; exact (PMF.mem_support_pure_iff _ _).2 rfl
end Rime.Live.Sign
