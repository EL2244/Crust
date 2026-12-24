import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesFrame
import Refine.GyreHelped.Proof.OracleChain
import Refine.GyreHelped.Proof.OracleKeys
/-! # Each spot is used once: parts of the rounds of signing -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

variable {t₁ t₂ : Trace c} {w : Where c}

theorem osign_each {α : Type} {n : ℕ} {f : Fin n → Traced c α} (I : ℕ → Trace c → Prop)
    (h : ∀ i : Fin n, ∀ t v t', I i t → Go D.u false (f i) t v t' → I (i + 1) t') {v} (i : I 0 t) (g : Go D.u false (each n f) t v t') : I n t' := by
  induction n generalizing I t with
  | zero => exact (go_pure.1 g).2 ▸ i
  | succ n ih =>
    obtain ⟨a, t₁, g1, g⟩ := go_bind.1 g
    obtain ⟨r, t₂, g2, g⟩ := go_bind.1 g
    obtain ⟨-, rfl⟩ := go_pure.1 g
    exact ih (fun m => I (m + 1)) (fun j => h j.succ) (h 0 _ _ _ i g1) g2
/-- Only digests, MACs and backs of streams were read. -/
structure Barely (D : Lot c) (t t' : Trace c) : Prop where
  later : Later D.u t t'
  fresh : t'.fresh = t.fresh
  front : ∀ x, Spot.front x ∈ t'.read → Spot.front x ∈ t.read
  upto : ∀ k' t'' B', Upto D k' t'' B' t → Upto D k' t'' B' t'
theorem Barely.refl (t : Trace c) : Barely D t t := ⟨.refl t, rfl, fun _ h => h, fun _ _ _ h => h⟩
theorem Barely.trans (h : Barely D t t₁) (h' : Barely D t₁ t₂) : Barely D t t₂ :=
  ⟨h.later.trans h'.later, h'.fresh.trans h.fresh, fun x m => h.front x (h'.front x m), fun _ _ _ u => h'.upto _ _ _ (h.upto _ _ _ u)⟩
theorem Barely.used {s : Spot c} (h : ∀ r z, s ≠ .hid r z) (h' : ∀ x, s ≠ .front x) : Barely D t (t.used D.u s) :=
  ⟨steady_later.used _ _, rfl, fun x m => (List.mem_cons.1 m).resolve_left (h' x).symm, fun _ _ _ u => u.usedPub h fun x e => (h' x e).elim⟩
theorem osign_linkAt {n msg l d} (g : Go D.u false (linkAt n msg l) t d t') : d = linkOf D n msg l ∧ Chained D t' n msg l ∧ Barely D t t' := by
  induction l generalizing d t' with
  | nil =>
    obtain ⟨v, g', rfl⟩ := go_map.1 g
    obtain ⟨rfl, rfl⟩ := go_use.1 g'
    exact ⟨rfl, List.mem_cons_self, .used nofun nofun⟩
  | cons x l ih =>
    obtain ⟨d₁, t₁, g1, g⟩ := go_bind.1 g
    obtain ⟨rfl, ch, p⟩ := ih g1
    obtain ⟨v, g', rfl⟩ := go_map.1 g
    obtain ⟨rfl, rfl⟩ := go_use.1 g'
    exact ⟨rfl, ⟨ch.mono (List.subset_cons_self _ _), List.mem_cons_self⟩, p.trans (.used nofun nofun)⟩
theorem osign_hashed {z v B₁} (g : Go D.u false (serveT (serve ω w) (hashed k z) B) t ((v, k'), B₁) t') :
    B₁ = B ∧ k' = { k with seen := (z, v) :: k.seen } ∧ Barely D t t' := by
  obtain ⟨a, B₂, t₂, g1, g⟩ := serves_bind.1 g
  obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g
  obtain ⟨rfl, g2⟩ := serves_own.1 g1
  obtain ⟨-, rfl⟩ := go_use.1 g2
  cases e
  exact ⟨rfl, rfl, .used nofun nofun⟩
theorem osign_linked {n msg l d B₁} (g : Go D.u false (serveT (serve ω w) (linked k n msg l) B) t ((d, k'), B₁) t') :
    B₁ = B ∧ (∃ sn, k' = { k with seen := sn }) ∧ Barely D t t' := by
  induction l generalizing d k' B₁ t' with
  | nil =>
    obtain ⟨⟨v, k₁⟩, B₂, t₂, g1, g⟩ := serves_bind.1 g
    obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g
    obtain ⟨rfl, rfl, p⟩ := osign_hashed g1
    cases e
    exact ⟨rfl, ⟨_, rfl⟩, p⟩
  | cons x l ih =>
    obtain ⟨⟨d₁, k₁⟩, B₂, t₂, g1, g⟩ := serves_bind.1 g
    obtain ⟨rfl, ⟨sn, rfl⟩, p⟩ := ih g1
    obtain ⟨⟨v, k₂⟩, B₃, t₃, g2, g⟩ := serves_bind.1 g
    obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g
    obtain ⟨rfl, rfl, p'⟩ := osign_hashed g2
    cases e
    exact ⟨rfl, ⟨_, rfl⟩, p.trans p'⟩
/-- The parts of a request. -/
theorem osign_step {q v} (g : Go D.u false (step ω D.zero q (k, B)) t (v, k', B') t') : ∃ t₀ t₁, Go D.u false (probes D.zero k q) t () t₀ ∧
    Go D.u false (served ω D.zero k q B) t₀ ((v, k'), B') t₁ ∧ Later D.u t₁ t' ∧ k'.strange.drop k.strange.length ⊆ t'.named ∧
    ∃ nm bd, t' = { t₁ with named := nm, bad := bd } := by
  obtain ⟨_, t₀, g0, g⟩ := go_bind.1 g
  obtain ⟨⟨⟨v₁, k₁⟩, B₁⟩, t₁, g1, g⟩ := go_bind.1 g
  obtain ⟨_, t₂, g2, g⟩ := go_bind.1 g
  obtain ⟨_, t₃, g3, g⟩ := go_bind.1 g
  obtain ⟨e, rfl⟩ := go_pure.1 g
  cases e
  refine ⟨t₀, t₁, g0, g1, (steady_later.note _ _ _ _ g2).trans (steady_later.flag _ _ _ _ g3), ?_⟩
  obtain rfl := go_note.1 g2
  obtain rfl := go_flag.1 g3
  exact ⟨List.subset_append_right _ _, _, _, rfl⟩
theorem osign_firm (e1 : k'.procs = k.procs) (e2 : k'.echoes = k.echoes) (e3 : k.asked ⊆ k'.asked ∧ ∀ x ∈ k'.asked, x ∈ k.asked ∨ Spot.front x ∉ t.fresh)
    (e4 : ∀ i r, ∀ z' ∈ k'.signers i r, ∃ z ∈ k.signers i r, z'.live = z.live) : Firm k t k' :=
  ⟨fun _ e he f => ⟨e, e1 ▸ he, rfl, f⟩, fun _ e he => ⟨e, e1 ▸ he, rfl⟩, fun s i r _ _ no z' hz => let ⟨z, h, e⟩ := e4 i r z' hz; e ▸ no z h,
    e2 ▸ List.Subset.refl _, e3⟩
theorem osign_put {i r z held sn} (hz : k.signers i r = some z) :
    Firm k t (({ k with seen := sn } : Notes c).put i r { z with held := held }) := by
  refine osign_firm rfl rfl ⟨List.Subset.refl _, fun _ h => .inl h⟩ fun i' r' z' h => ?_
  change update k.signers i (update (k.signers i) r (some _)) i' r' = some z' at h
  by_cases e : i' = i
  · subst e
    rw [update_self] at h
    by_cases e' : r' = r
    · subst e'; rw [update_self] at h; cases h; exact ⟨z, hz, rfl⟩
    · rw [update_of_ne e'] at h; exact ⟨z', h, rfl⟩
  · rw [update_of_ne e] at h; exact ⟨z', h, rfl⟩
/-- A request that changes neither notes nor the model's side. -/
theorem osign_idle (o : Once D k t B) (l : Later D.u t t') {nm bd} (e : t' = { t with named := nm, bad := bd }) (st : Stable k k) : Once D k t' B := by
  have u := o.upto st (osign_firm rfl rfl ⟨List.Subset.refl _, fun _ h => .inl h⟩ fun _ _ z h => ⟨z, h, rfl⟩) l.toGrows ⟨.refl _, .refl _, .refl _⟩
  exact Upto.once (by have := u.flags nm bd; rwa [← e] at this) o st l (.refl _) rfl o.echoes
theorem osign_cut {s} {i a : Fin c.N} {d} : cut (padInp s i a d) = 0 := by
  unfold cut padInp; rw [if_neg (by dsimp only; decide), if_neg (by dsimp only; decide)]
theorem osign_fetch {r L T B₁} (g : Go D.u false (serveT (serve ω w) (fetch r L) B) t (T, B₁) t') : B₁ = B := by
  induction L generalizing T t t' B₁ with
  | nil => exact (serves_pure.1 g).2.1.symm
  | cons x L ih =>
    obtain ⟨x, b⟩ := x
    obtain ⟨y, B₄, t₅, h1, h2⟩ := serves_bind.1 g
    obtain ⟨_, h2, -⟩ := serves_map.1 h2
    obtain rfl : B₄ = B := by cases b <;> exact (serves_own.1 h1).1
    exact ih h2
/-- A round on an attempt: the move, the digests and the pad toward corrupt signers. -/
theorem osign_forward (m : Mirror D ω k t B) (m' : Mirror D ω k' t' B') (st : Stable k k') (o : Once D k t B) {i r z n S msg l mv held out goes v nm bd}
    (hz : k.signers i r = some z)
    (g : Go D.u false (serveT (serve ω w) (forward D.zero i r z k n S msg l mv held out goes) B) t ((v, k'), B') t₁) (l' : Later D.u t₁ t')
    (e : t' = { t₁ with named := nm, bad := bd }) (W : Steady.Places D.u false (Later D.u) w)
    (move : ∀ u t₂, k'.asked = k.asked → Go D.u false (back ω w mv B) t (u, B') t₂ → Later D.u t₂ t' → Upto D k' t' B' t → Upto D k' t' B' t₂) :
    Once D k' t' B' := by
  obtain ⟨u, B₁, t₂, g1, g⟩ := serves_bind.1 g
  replace g1 := serves_play.1 g1
  have l1 : Later D.u t t₂ := steady_later.back W _ _ _ _ _ _ g1
  have le : B.Le B₁ := ⟨(back_under g1).1, (back_under g1).2.1, (m.solid.back g1).2⟩
  have fin (sn) (ek : k' = ({ k with seen := sn } : Notes c).put i r { z with held := held }) (eb : B' = B₁) (l2 : Later D.u t₂ t₁)
      (up : Upto D k' t' B' t₂ → Upto D k' t' B' t₁) : Once D k' t' B' := by
    subst eb
    have all := l1.trans (l2.trans l')
    have u0 := o.upto st (ek ▸ osign_put hz) all.toGrows le
    have u1 := (up (move u t₂ (by rw [ek]; rfl) g1 (l2.trans l') u0)).flags nm bd
    rw [← e] at u1
    exact u1.once o st all le.1 (by rw [ek]; rfl) (by rw [ek]; exact o.echoes)
  dsimp only at g
  split_ifs at g
  · obtain ⟨⟨d, k₁⟩, B₂, t₃, g2, g⟩ := serves_bind.1 g
    obtain ⟨rfl, ⟨sn, rfl⟩, p⟩ := osign_linked g2
    obtain ⟨T, B₃, t₄, g3, g⟩ := serves_bind.1 g
    obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g
    have l3 : Later D.u t₃ t₄ := steady_later.serve (steady_later.serve' W ω) _ _ _ _ _ g3
    have ok : ∀ x ∈ (S.filter (· ∈ c.Cs)).map fun a => (Point.val (padInp (ofFn (D.zero r (.inr i) (.inr a))) i a d), false),
        (∃ z, x = (.val z, false) ∧ cut z = 0) ∨ (∃ z, x = (.mac z, false)) ∨
        ∃ z, x = (.mac z, true) ∧ (Shaped c z ∧ z.2.head? = some zeroKey) ∧ Used D k' t' B₃.T r (.mac z) := fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact .inl ⟨_, rfl, osign_cut⟩
    have same : B₃ = B₂ := osign_fetch g3
    exact fin sn (Prod.mk.inj e').2.symm same (p.later.trans l3) fun u => (Upto.fetch m' ok (p.upto _ _ _ u) g3).1
  · obtain ⟨e', rfl, rfl⟩ := serves_pure.1 g
    exact fin k.seen (Prod.mk.inj e').2.symm rfl (.refl _) id
end Refine.GyreHelpedBatch.Play.Hashed
