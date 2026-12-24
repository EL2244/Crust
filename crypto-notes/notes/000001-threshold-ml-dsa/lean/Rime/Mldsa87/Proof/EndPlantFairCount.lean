import Common.Hops.Proof.Basic
import Rime.Mldsa87.Proof.EndPlantDefs
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open Rime.Mldsa87.Box (head Named)
variable {ρ : Row} {T : ℕ} {Cn Q Q' α β γ : Type} [Fintype Cn] [Nonempty Cn] {R : Q → Type} {R' : Q' → Type} (O : Opener ρ Cn)

theorem map_twice (f : β → γ) (g : α → β) (p : Prog Q R α) : f <$> g <$> p = (fun a => f (g a)) <$> p := by
  show (p.bind _).bind _ = p.bind _
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem calls_mapped {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (f : α → β) (h : Law.Calls c p n) : Law.Calls c (f <$> p) n :=
  calls_add (m := 0) h fun _ => trivial
theorem leaves_fmap {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} (f : α → β) (hp : Leaves P p) (h : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_bind hp fun a ha => h a ha
theorem leaves_routed {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun a _ => ih a (h a)
theorem spends_free {c : Q → Bool} {P : α → Prop} {p : Prog Q R α} (h : Law.Calls c p 0) (l : Leaves P p) {E : α → ℕ → Prop}
    {n : ℕ} (e : ∀ a, P a → E a n) : Law.Spends c p n E := by
  induction p with
  | ret a => exact e a l
  | draw q k ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x k ih =>
    have z : (c x).toNat = 0 := Nat.le_zero.1 h.1
    refine ⟨z ▸ Nat.zero_le _, fun r => ?_⟩
    rw [z]; exact ih r (by simpa [z] using h.2 r) (l r)

structure Light (S : Src ρ T Q R) (c : Q → Bool) : Prop where
  γ : ∀ h, Law.Calls c (S.γ h) 1
  read : ∀ s y, Law.Calls c (S.read s y) 1
  hit : ∀ s y, Law.Calls c (S.hit s y) 1
  u : ∀ d tk mu, Law.Calls c (S.u d tk mu) 1
  offs : ∀ d tk mu, Law.Calls c (S.offs d tk mu) 1
  coins : ∀ d tk mu, Law.Calls c (S.coins d tk mu) 1
  halt : ∀ d tk mu l, Law.Calls c (S.halt d tk mu l) 1
  sums : ∀ d tk mu p, Law.Calls c (S.sums d tk mu p) 1
  opens : ∀ tk d, Law.Calls c (S.opens tk d) 1
variable {S : Src ρ T Q R} {c : Q → Bool}
theorem calls_pick {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1) (filt x) : Law.Calls c (Stamped.pick H filt x) 2 :=
  calls_le (calls_mapped _ (h _)) (fun _ => calls_add (m := 0) (h _) fun _ => trivial) le_rfl
theorem calls_accepted {H : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (H y) 1) (k mu y) : Law.Calls c (accepted H k mu y) 2 := by
  unfold accepted
  cases Strong.sigDecode y with
  | none => trivial
  | some s => exact calls_le (h _) (fun _ => calls_add (m := 0) (h _) fun _ => trivial) le_rfl
theorem calls_engine (h : Light S c) (hK : 1 ≤ ρ.K) (x : Call ρ T) (o : ¬ x.isOra) (s : State ρ T) :
    Law.Calls c (engine O S x s) (4 * (ρ.K + 1)) := by
  cases x with
  | deal rest => trivial
  | plant tk a =>
    dsimp only [engine]; split
    · exact Law.calls_mono (calls_mapped _ (h.opens ..)) (by omega)
    · trivial
  | peek tk mu i =>
    dsimp only [engine]; split
    · refine calls_ite (calls_le (m := ρ.K * 2 + 5) (h.γ _) (fun _ => calls_ite (calls_le (m := ρ.K * 2 + 4) (h.halt ..)
        (fun _ => calls_ite trivial (calls_le (m := ρ.K * 2 + 3) (h.offs ..) (fun _ => calls_le (m := ρ.K * 2 + 2) (h.u ..)
          (fun _ => calls_le (m := 2) (calls_each fun _ => calls_pick (h.read _) _ _) (fun _ => calls_le (m := 1) (h.coins ..)
            (fun _ => calls_ite trivial (calls_mapped _ (h.sums ..))) le_rfl) le_rfl) (by omega)) (by omega))) (by omega)) trivial)
        (by omega)) trivial
    · trivial
  | _ => exact (o rfl).elim
theorem calls_close (h : Light S c) (w o) (s : State ρ T) : Law.Calls c (close S w o s) (4 * (ρ.K + 1)) := by
  unfold close
  cases s.dealt with
  | none => trivial
  | some t =>
    refine calls_le (m := 1) (calls_accepted (h.read _) _ _ _) (fun r => ?_) (by omega)
    cases r with
    | none => trivial
    | some x => cases w; exacts [trivial, calls_mapped _ (h.hit ..)]
theorem leaves_engine (x : Call ρ T) (o : ¬ x.isOra) (n : ∀ tk a, x ≠ .plant tk a) (s : State ρ T) :
    Leaves (·.2.slots = s.slots) (engine O S x s) := by
  cases x with
  | deal rest => show (s.deal rest).2.slots = _; unfold State.deal; split_ifs <;> rfl
  | plant tk a => exact (n tk a rfl).elim
  | peek tk mu i =>
    dsimp only [engine]; split
    · split_ifs
      · refine leaves_bind (leaves_true _) fun _ _ => ?_
        split_ifs
        · refine leaves_bind (leaves_true _) fun _ _ => ?_
          split_ifs
          · exact rfl
          · refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
              leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
            split_ifs
            · exact rfl
            · exact leaves_map _ fun _ => rfl
        · exact rfl
      · exact rfl
    · exact rfl
  | _ => exact (o rfl).elim
theorem engine_ora (x : Call ρ T) (o : x.isOra) (s : State ρ T) (P : {α : Type} → Prog Q R α → Prop)
    (none : ∀ {α : Type} (a : α), P (pure a)) (map : ∀ {α β : Type} (f : α → β) p, P p → P (f <$> p)) (γ : ∀ h, P (S.γ h))
    (read : ∀ y, P (S.read s.slots y)) (u : ∀ d tk mu, P (S.u d tk mu)) (offs : ∀ d tk mu, P (S.offs d tk mu)) :
    ∃ f, engine O S x s = (·, s) <$> f ∧ P f := by
  cases x with
  | f y => exact ⟨_, rfl, read y⟩
  | gm h => exact ⟨_, rfl, γ h⟩
  | digits tk mu k => refine ⟨_, rfl, ?_⟩; cases s.slots tk; exacts [none _, map _ _ (u ..)]
  | offset tk mu k => refine ⟨_, rfl, ?_⟩; cases s.slots tk; exacts [none _, map _ _ (offs ..)]
  | _ => cases o
theorem calls_start {c : Q → Bool} (real guard : Bool) {n : ℕ} :
    Law.Calls c (startOf T real guard : Prog Q R ((Key × Mat) × Whole × State ρ T)) n := fun _ _ _ _ _ _ => trivial
instance : Nonempty (Whole × State ρ T) := ⟨(Classical.arbitrary _, blank 0 (Classical.arbitrary _) id false)⟩

theorem light_ent (ω : Whole) : Light (entSrc (T := T) O ω) (onBelow fun _ => true) := by
  have side (y) {n} : Law.Calls (onBelow fun _ => true) (eSide y : EProg ρ T Out) n := ⟨Nat.zero_le _, fun _ => trivial⟩
  have entry (tk d mu) : Law.Calls (onBelow fun _ => true) (eEntry ω tk d mu : EProg ρ T _) 1 := calls_one _
  refine ⟨fun _ => trivial, fun s y => calls_ite trivial (calls_ite ?_ (side _)), fun s y => calls_ite ?_ trivial,
    fun _ _ _ => calls_mapped _ (entry ..), fun _ _ _ => calls_mapped _ (entry ..), fun _ _ _ => calls_mapped _ (entry ..),
    fun _ _ _ _ => calls_add (m := 0) (entry ..) fun _ => calls_mapped _ (calls_sample _),
    fun _ _ _ _ => calls_add (m := 0) (entry ..) fun _ => calls_sample _, fun _ _ => trivial⟩
  · cases named ω.1 s (toDig y) with
    | none => exact side _
    | some a => refine calls_add (m := 0) (entry ..) fun e => ?_; cases spotE a.2 (toDig y) e y; exacts [side _, trivial]
  · cases named ω.1 s (toDig y) with
    | none => trivial
    | some a => exact calls_mapped _ (entry ..)
theorem profile_ent (real guard w) : (toEntries T O real guard w).Profile Call.isOra (fun _ => true) (· + 1) := fun x s o => by
  have entry (k tk d mu) : Weigh (fun _ => true) k (eEntry s.1 tk d mu : EProg ρ T _) k := weigh_below rfl le_rfl
  have side (k y) : Weigh (fun _ => true) k (eSide y : EProg ρ T _) 1 := weigh_side _ le_rfl
  obtain ⟨f, e, h⟩ := engine_ora O (S := entSrc O s.1) x o s.2 (fun p => ∀ k, Weigh (fun _ => true) k p (k + 1))
    (fun _ _ => trivial) (fun f _ h k => weigh_map f (h k)) (fun _ _ => trivial) (fun y k => by
      show Weigh _ k (if _ then _ else if _ then _ else _) _
      split_ifs
      · trivial
      · cases named s.1.1 s.2.slots (toDig y) with
        | none => exact weigh_mono (side ..) (by omega)
        | some a => refine weigh_bind (entry ..) fun e => ?_; cases spotE a.2 (toDig y) e y; exacts [side .., trivial]
      · exact weigh_mono (side ..) (by omega))
    (fun _ _ _ k => weigh_map _ (weigh_mono (entry ..) (by omega))) fun _ _ _ k => weigh_map _ (weigh_mono (entry ..) (by omega))
  exact ⟨f, (congrArg _ e).trans (map_twice ..), h⟩
theorem steps_ent (hK : 1 ≤ ρ.K) (real guard w) :
    (toEntries T O real guard w).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) (4 * (ρ.K + 1)) :=
  ⟨fun _ => spends_of (calls_start real guard) (leaves_true _),
    fun x s o _ => spends_of (calls_mapped _ (calls_engine O (light_ent O s.1) hK x o s.2)) (leaves_true _),
    fun a s _ => calls_close (light_ent O s.1) w a s.2⟩

def isOpen : PCall ρ T → Bool | .open .. => true | _ => false
theorem light_plant (ω : Whole) : Light (plantSrc (T := T) O ω) fun _ => true := by
  have entry (tk d mu) : Law.Calls (fun _ => true) (pEntry ω tk d mu : PProg ρ T _) 1 := calls_mapped _ (calls_one _)
  refine ⟨fun _ => trivial, fun s y => calls_ite trivial ?_, fun s y => calls_ite ?_ trivial,
    fun _ _ _ => calls_mapped _ (entry ..), fun _ _ _ => calls_mapped _ (entry ..), fun _ _ _ => calls_mapped _ (entry ..),
    fun _ _ _ _ => calls_mapped _ (calls_sample _), fun _ _ _ _ => calls_add (m := 0) (entry ..) fun _ => calls_sample _,
    fun _ _ => trivial⟩
  · cases pointOf (ρ := ρ) y; exacts [calls_one _, calls_one _]
  · cases named ω.1 s (toDig y) with
    | none => trivial
    | some a => exact calls_ite (calls_mapped _ (entry ..)) trivial
theorem calls_pVia {p : PProg ρ T α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (onBelow (!isOpen ·)) (p.via pVia) n ∧ Law.Calls (onBelow (!!isOpen ·)) (p.via pVia) 0 :=
  ⟨Nat.one_mul n ▸ calls_via (k := 1) h fun x => by cases x <;> exact calls_one _,
    Nat.zero_mul n ▸ calls_via (k := 0) h fun x => by cases x <;> exact ⟨Nat.zero_le _, fun _ => trivial⟩⟩
theorem profile_plant (real guard w) : (toPlant T O real guard w).Profile Call.isOra (!isOpen ·) (· + 1) := fun x s o => by
  have entry (k tk d mu) : Weigh (!isOpen ·) k ((pEntry s.1 tk d mu : PProg ρ T _).via pVia) (k + 1) :=
    ⟨rfl, Nat.le_succ k, fun _ => trivial⟩
  have map {α β : Type} (f : α → β) (p : PProg ρ T α) (h : ∀ k, Weigh (!isOpen ·) k (p.via pVia) (k + 1)) (k) :
      Weigh (!isOpen ·) k ((f <$> p).via pVia) (k + 1) := by rw [Hop.via_map]; exact weigh_map f (h k)
  obtain ⟨f, e, h⟩ := engine_ora O (S := plantSrc O s.1) x o s.2 (fun p => ∀ k, Weigh (!isOpen ·) k (p.via pVia) (k + 1))
    (fun _ _ => trivial) map (fun _ _ => trivial) (fun y k => by
      show Weigh _ k (Prog.via _ (if _ then _ else _)) _
      split_ifs
      · trivial
      · cases pointOf (ρ := ρ) y with
        | none => exact ⟨Nat.le_add_left 1 k, fun _ => trivial⟩
        | some x => exact ⟨rfl, Nat.le_succ k, fun _ => trivial⟩)
    (fun _ _ _ => map _ _ fun k => entry ..) fun _ _ _ => map _ _ fun k => entry ..
  refine ⟨f.via pVia, Eq.trans (b := (fun r => (r.1, (s.1, r.2))) <$> (engine O (plantSrc O s.1) x s.2).via pVia) ?_ ?_, h⟩
  · cases x <;> first | rfl | cases o
  · rw [e, Hop.via_map]; exact map_twice ..
theorem steps_plant (hK : 1 ≤ ρ.K) (real guard w) :
    (toPlant T O real guard w).Steps Call.isOra (onBelow (!isOpen ·)) (fun _ => True) (4 * (ρ.K + 1)) := by
  refine ⟨fun _ => spends_of (calls_start real guard) (leaves_true _), fun x s o _ => spends_of ?_ (leaves_true _),
    fun a s _ => (calls_pVia (calls_close (light_plant O s.1) w a s.2)).1⟩
  cases x with
  | plant tk a =>
    simp only [toPlant]; split
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · trivial
  | deal rest => exact calls_mapped _ (calls_pVia (calls_engine O (light_plant O s.1) hK _ o s.2)).1
  | peek tk mu i => exact calls_mapped _ (calls_pVia (calls_engine O (light_plant O s.1) hK _ o s.2)).1
  | _ => exact (o rfl).elim
def unplanted (s : Whole × State ρ T) : ℕ := #(univ.filter fun tk => s.2.slots tk = none)
theorem plant_less {s s' : State ρ T} {tk a} (h : s.plant O tk a = (true, s')) (ω : Whole) : unplanted (ω, s') < unplanted (ω, s) := by
  unfold State.plant at h
  split at h
  · split_ifs at h with c
    · cases h
      refine card_lt_card ⟨fun j hj => ?_, fun k => ?_⟩
      · have := (mem_filter.1 hj).2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        by_cases e : j = tk
        · exact e ▸ c.1
        · exact (update_of_ne e ..).symm.trans this
      · simpa using (mem_filter.1 (k (mem_filter.2 ⟨mem_univ tk, c.1⟩))).2
    · cases h
  · cases h
theorem plant_same {s : State ρ T} {tk a} (h : ∀ t s', s.dealt = some t → s.plant O tk a ≠ (true, s')) : (s.plant O tk a).2 = s := by
  unfold State.plant at h ⊢
  split
  · rename_i t e
    split_ifs with c
    · exact (h t _ e (by rw [e]; exact if_pos c)).elim
    · rfl
  · rfl
theorem budget_plant (hK : 1 ≤ ρ.K) (real guard w) (N : ℕ) :
    (toPlant T O real guard w).Budget Call.isOra (onBelow (!!isOpen ·)) (fun s _ => unplanted s) N T := by
  have rest (x : Call ρ T) (s : Whole × State ρ T) (o : ¬ x.isOra) (n : ∀ tk a, x ≠ .plant tk a) : Law.Spends (onBelow (!!isOpen ·))
      ((fun r => (r.1, (s.1, r.2))) <$> (engine O (plantSrc O s.1) x s.2).via pVia) (unplanted s) fun y r => unplanted y.2 ≤ r :=
    spends_free (P := fun y => y.2.2.slots = s.2.slots)
      (calls_mapped _ (calls_pVia (calls_engine O (light_plant O s.1) hK x o s.2)).2)
      (leaves_fmap _ (leaves_routed (leaves_engine O x o n s.2) _) fun _ e => e) fun y e => by simp only [unplanted, e]; rfl
  refine ⟨fun _ => spends_free (calls_start real guard) (leaves_true _) fun y _ =>
      (card_le_univ _).trans (Fintype.card_fin T).le, fun x s m o => ?_,
    fun a s _ => Law.calls_mono (calls_pVia (calls_close (light_plant O s.1) w a s.2)).2 (Nat.zero_le _)⟩
  cases x with
  | plant tk a =>
    simp only [toPlant]; split
    · rename_i t s' e e'
      have := plant_less O e' s.1
      exact ⟨Nat.one_le_of_lt this, fun _ => Nat.le_sub_one_of_lt this⟩
    · rename_i h
      show unplanted (s.1, (s.2.plant O tk a).2) ≤ unplanted s
      rw [plant_same O fun t s' e e' => h t s' e e']; exact le_rfl
  | deal _ => exact rest _ s o nofun
  | peek _ _ _ => exact rest _ s o nofun
  | _ => exact (o rfl).elim
end Rime.Mldsa87.Ideal
