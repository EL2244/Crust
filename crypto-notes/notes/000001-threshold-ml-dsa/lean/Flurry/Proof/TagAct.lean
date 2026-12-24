import Flurry.Proof.TagSim
import Flurry.Proof.Base
import Common.Basic
import Common.MLDSA
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Acts that agree but for blind tests, and the points that the history holds -/
noncomputable section
open Common
namespace Flurry.Tag
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β σ : Type}
abbrev Pt (G : Setting) := Bytes ⊕ Own G
abbrev Given (G : Setting) := List (Dig × Party G × Party G × Note)
abbrev S (P : α → List (Pt G) → Prop) := Sim (V := Plain G) plainLaw (1 / 2 ^ 256) P
/-- From each state and list that meet Pre, the two acts agree but for n blind tests, and each result meets Post. -/
def ASim (n : ℕ) (Pre : σ → List (Pt G) → Prop) (p p' : Act σ (Plain G) α) (Post : Option α → σ → List (Pt G) → Prop) : Prop :=
  ∀ s l, Pre s l → S (fun r l => Post r.1 r.2 l) n l (p.run s) (p'.run s)
abbrev Stays (n : ℕ) (I : σ → List (Pt G) → Prop) (p p' : Act σ (Plain G) α) := ASim n I p p' fun _ => I
variable {n m : ℕ} {I Pre : σ → List (Pt G) → Prop} {p p' : Act σ (Plain G) α} {f f' : α → Act σ (Plain G) β}
theorem ASim.bind {Mid : Option α → σ → List (Pt G) → Prop} {Post : Option β → σ → List (Pt G) → Prop}
    (hp : ASim n Pre p p' Mid) (hf : ∀ a, ASim m (Mid (some a)) (f a) (f' a) Post)
    (hn : ∀ s l, Mid none s l → Post none s l) : ASim (m + n) Pre (p >>= f) (p' >>= f') Post := fun s l hs => by
  rw [act_run_bind, act_run_bind]
  refine (hp s l hs).bind ?_
  rintro ⟨_ | a, s'⟩ l' h
  · exact .ret (hn s' l' h)
  · exact hf a s' l' h
theorem ASim.conseq {Pre' : σ → List (Pt G) → Prop} {Post Post' : Option α → σ → List (Pt G) → Prop}
    (h : ASim n Pre p p' Post) (k : n ≤ m) (i : ∀ s l, Pre' s l → Pre s l) (j : ∀ a s l, Post a s l → Post' a s l) :
    ASim m Pre' p p' Post' := fun s l hs => ((h s l (i s l hs)).imp fun _ _ => j _ _ _).upTo k
theorem Stays.bind (hp : Stays n I p p') (hf : ∀ a, Stays m I (f a) (f' a)) : Stays (m + n) I (p >>= f) (p' >>= f') :=
  ASim.bind hp hf fun _ _ h => h
theorem Stays.each {k : ℕ} {g g' : Fin k → Act σ (Plain G) α} (h : ∀ i, Stays n I (g i) (g' i)) :
    Stays (k * n) I (each k g) (each k g') := by
  induction k with
  | zero => exact fun _ _ h => .ret h
  | succ k ih =>
    exact ASim.conseq (Stays.bind (h 0) fun _ => Stays.bind (m := 0) (ih fun i => h i.succ) fun _ _ _ h => .ret h)
      (by rw [Nat.succ_mul]; omega) (fun _ _ h => h) fun _ _ _ h => h
/-- One act that keeps I. -/
def Calm (I : σ → List (Pt G) → Prop) (p : Act σ (Plain G) α) : Prop := Stays 0 I p p
theorem Calm.bind (hp : Calm I p) (hf : ∀ a, Calm I (f a)) : Calm I (p >>= f) := Stays.bind (m := 0) (n := 0) hp hf
theorem Calm.pure (a : α) : Calm I (pure a) := fun _ _ h => .ret h
theorem Calm.map (hp : Calm I p) (g : α → β) : Calm I (g <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem Calm.need (o : Option α) : Calm I (need o) := fun _ _ h => .ret h
theorem Calm.test (c : Prop) : Calm I (test c) := fun _ _ h => .ret h
theorem Calm.get : Calm I get := fun _ _ h => .ret h
theorem Calm.modify {g : σ → σ} (h : ∀ s l, I s l → I (g s) l) : Calm I (modify g : Act σ (Plain G) PUnit) :=
  fun s l i => .ret (h s l i)
theorem Calm.sample (q : PMF α) : Calm I (up (sample q)) := fun _ _ h => (Sim.sample (P := fun _ l => I _ l) q fun _ => h).map _ fun _ _ h => h
theorem Calm.ite (c : Prop) [Decidable c] (h : c → Calm I p) (h' : ¬ c → Calm I p') : Calm I (if c then p else p') := by
  split_ifs with hc; exacts [h hc, h' hc]
theorem Calm.each {k : ℕ} {g : Fin k → Act σ (Plain G) α} (h : ∀ i, Calm I (g i)) : Calm I (each k g) :=
  Stays.each (n := 0) h

/-! ## The points that the history holds -/
/-- A point of keep is among those kept, and a point of tag among those given. -/
def Known (K : Mid G) (giv : Given G) : Pt G → Prop
  | .inr (.hidden i _ (.keep _ grp r ds F)) => (i, grp, r, ds, F) ∈ K.kept
  | .inr (.hidden _ _ (.tag kid a b x)) => (kid, a, b, x) ∈ giv
  | _ => True
def Holds (giv : Given G) (K : Mid G) (l : List (Pt G)) : Prop := ∀ z ∈ l, Known K giv z
theorem Known.mono {K K' : Mid G} {giv giv' : Given G} (h : K.kept ⊆ K'.kept) (h' : giv ⊆ giv') :
    ∀ z, Known K giv z → Known K' giv' z
  | .inr (.hidden _ _ (.keep ..)), k => h k
  | .inr (.hidden _ _ (.tag ..)), k => h' k
  | .inr (.hidden _ _ (.deal ..)), _ | .inr (.hidden _ _ (.mask ..)), _ | .inr (.hidden _ _ (.key ..)), _ | .inr (.g _), _ | .inr (.pad ..), _ | .inl _, _ => trivial
theorem Holds.mono {K K' : Mid G} {giv giv' : Given G} {l} (i : Holds giv K l) (h : K.kept ⊆ K'.kept) (h' : giv ⊆ giv') :
    Holds giv' K' l := fun z hz => Known.mono h h' z (i z hz)
theorem Holds.cons {K : Mid G} {giv : Given G} {l z} (i : Holds giv K l) (k : Known K giv z) : Holds giv K (z :: l) :=
  fun _ hz => (List.mem_cons.1 hz).elim (fun e => e ▸ k) (i _)
variable {giv : Given G}
/-- A call at a point that the history holds after it. -/
theorem reads (z : Own G) {giv' : Given G} {Pre : Mid G → List (Pt G) → Prop}
    (h : ∀ K l, Pre K l → Holds giv' K l ∧ Known K giv' (.inr z)) : ASim 0 Pre (up (own z)) (up (own z)) fun _ => Holds giv' :=
  fun K l i => (Sim.call (P := fun _ l => Holds giv' K l) fun _ => (h K l i).1.cons (h K l i).2).map _ fun _ _ h => h
theorem Calm.own (z : Own G) (h : ∀ K, Known K giv (.inr z)) : Calm (Holds giv) (up (own z)) := reads z fun K _ i => ⟨i, h K⟩
theorem Calm.byPair (m : Mem G) (i j : Party G) (x : Paired G)
    (h : j ∉ G.C → ∀ K, Known K giv (.inr (.hidden (min i j) (max i j) x))) :
    Calm (Holds giv) (byPair m i j x : MidAct G _) := by
  unfold Flurry.byPair
  split_ifs with c
  exacts [.own _ fun _ => trivial, .own _ (h c)]
theorem Calm.keeps {g : Mid G → Mid G} (h : ∀ K, K.kept ⊆ (g K).kept) : Calm (Holds giv) (_root_.modify g : MidAct G PUnit) :=
  .modify fun K _ i => i.mono (h K) fun _ h => h

/-! ## The history in Mem -/
/-- The list is held by tags that Mem has. -/
def Within (giv : Given G) (x : Mem G × Mid G) (l : List (Pt G)) : Prop := giv ⊆ x.1.given ∧ Holds giv x.2 l
def Inv (x : Mem G × Mid G) (l : List (Pt G)) : Prop := Holds x.1.given x.2 l
theorem ASim.sec {p p' : MidAct G α} {giv' : Given G} (h : ASim n (Holds giv) p p' fun _ => Holds giv') :
    ASim n (Within giv) (sec p) (sec p') fun _ x l => giv ⊆ x.1.given ∧ Holds giv' x.2 l :=
  fun x l i => (h x.2 l i.2).map _ fun _ _ h => ⟨i.1, h⟩
theorem Calm.sec {p : MidAct G α} (h : Calm (Holds giv) p) : Calm (Within giv) (sec p) := ASim.sec h
theorem Calm.put {m : Mem G} (h : giv ⊆ m.given) : Calm (Within giv) (put m) := fun _ _ i => .ret ⟨h, i.2⟩
theorem ASim.mem {f f' : Mem G → Act (Mem G × Mid G) (Plain G) α} (h : ∀ m, ASim n (Within m.given) (f m) (f' m) fun _ => Inv) :
    Stays n Inv (mem >>= f) (mem >>= f') := fun x l i => by
  rw [act_run_bind, act_run_bind]
  exact h x.1 x l ⟨fun _ h => h, i⟩
theorem Within.inv {x : Mem G × Mid G} {l} (h : Within giv x l) : Inv x l := h.2.mono (fun _ h => h) h.1
theorem Stays.mem {f f' : Mem G → Act (Mem G × Mid G) (Plain G) α} (h : ∀ m, Stays n (Within m.given) (f m) (f' m)) :
    Stays n Inv (mem >>= f) (mem >>= f') := ASim.mem fun m => (h m).conseq le_rfl (fun _ _ h => h) fun _ _ _ h => h.inv
end Flurry.Tag
