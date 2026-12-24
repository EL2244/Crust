import Rime.Mldsa87.Proof.EndPlantMid
import Rime.Mldsa87.Proof.EndPlantRoute
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {own : Z → Prop}

theorem turns_bind {P : β → Set Z → Prop} {Q : α → Set Z → Prop} {S : Set Z} {p p' : Prog Z V α}
    {k k' : α → Prog Z V β} (h : Turns ν own Q S p p') (hk : ∀ a S', Q a S' → Turns ν own P S' (k a) (k' a)) :
    Turns ν own P S (p >>= k) (p' >>= k') := by
  induction h with
  | ret hq => exact hk _ _ hq
  | draw _ ih => exact Turns.draw ih
  | ask ho _ ih => exact Turns.ask ho ih
  | cell ho hs _ ih => exact Turns.cell ho hs ih
theorem turns_refl {Q : α → Set Z → Prop} {S : Set Z} {p : Prog Z V α} (hw : Within (fun z => ¬ own z) p)
    (hl : Leaves (fun a => Q a S) p) : Turns ν own Q S p p := by
  induction p with
  | ret a => exact Turns.ret hl
  | draw q k ih => exact Turns.draw fun b => ih b (hw b) (hl b)
  | ask z k ih => exact Turns.ask hw.1 fun v => ih v (hw.2 v) (hl v)
theorem turns_mono {P Q : α → Set Z → Prop} {S : Set Z} {p p' : Prog Z V α} (h : Turns ν own Q S p p')
    (hq : ∀ a S', Q a S' → P a S') : Turns ν own P S p p' := by
  induction h with
  | ret h => exact Turns.ret (hq _ _ h)
  | draw _ ih => exact Turns.draw fun b => ih b
  | ask ho _ ih => exact Turns.ask ho fun v => ih v
  | cell ho hs _ ih => exact Turns.cell ho hs fun v => ih v
theorem turns_common {P : β → Set Z → Prop} {S : Set Z} {p : Prog Z V α} {k k' : α → Prog Z V β}
    (hw : Within (fun z => ¬ own z) p) (hk : ∀ a, Turns ν own P S (k a) (k' a)) : Turns ν own P S (p >>= k) (p >>= k') := by
  induction p with
  | ret a => exact hk a
  | draw q f ih => exact Turns.draw fun b => ih b (hw b)
  | ask z f ih => exact Turns.ask hw.1 fun v => ih v (hw.2 v)
theorem turns_map {P : β → Set Z → Prop} {S : Set Z} {p p' : Prog Z V α} (f : α → β)
    (h : Turns ν own (fun a => P (f a)) S p p') : Turns ν own P S (f <$> p) (f <$> p') :=
  turns_bind h fun _ _ e => Turns.ret e
theorem within_pick' {S : Z → Prop} {H : Bytes → Prog Z V Out} (h : ∀ y, Within S (H y)) (filt : ℕ) (x : Bytes) :
    Within S (Stamped.pick H filt x) :=
  within_bind (within_map _ (h x)) fun _ => within_bind (h _) fun _ => within_pure _
theorem within_accepted {S : Z → Prop} {H : Bytes → Prog Z V Out} (h : ∀ y, Within S (H y)) (k : PK) (mu : Dig) (y : Bytes) :
    Within S (accepted H k mu y) := by
  unfold accepted
  cases Strong.sigDecode y with
  | none => exact within_pure _
  | some s => rw [Option.elim_some]; exact within_bind (h _) fun _ => within_bind (h _) fun _ => within_pure _

variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
def priv : Deep ρ T → Prop | .fail _ => True | .zed .. => True | _ => False
theorem within_deep {z : Deep ρ T} (h : ¬ priv z) : Within (fun z => ¬ priv z) (deep z : Y ρ T Cn _) := within_call h
theorem within_dRead (ω : Whole) (s : Slots ρ T) (y : Bytes) : Within (fun z => ¬ priv z) (dRead (Cn := Cn) ω s y) := by
  unfold dRead
  split_ifs
  · exact trivial
  · cases named (fun h => ω.1 h) s (toDig y) with
    | none => exact within_deep nofun
    | some a =>
      dsimp only [Option.elim]; split_ifs
      · refine within_bind (within_deep nofun) fun sd => within_bind (within_deep nofun) fun co => ?_
        cases spot a.2 co (pointsOf a.2 (toDig y) (fun k => (sd k).2) fun k => (sd k).1) y
        exacts [within_deep nofun, within_deep nofun]
      · exact within_deep nofun
  · exact within_deep nofun
theorem within_dHit (ω : Whole) (s : Slots ρ T) (y : Bytes) : Within (fun z => ¬ priv z) (dHit (Cn := Cn) ω s y) := by
  unfold dHit
  split_ifs
  · cases named (fun h => ω.1 h) s (toDig y) with
    | none => exact trivial
    | some a =>
      dsimp only [Option.elim]; split_ifs
      · exact within_bind (within_deep nofun) fun sd => within_bind (within_deep nofun) fun co => trivial
      · exact trivial
  · exact trivial
theorem within_close (c : Bool) (ω : Whole) (w : Win) (o : Dig × Bytes) (st : State ρ T) :
    Within (fun z => ¬ priv z) (close (midSrc O c ω) w o st) := by
  unfold close
  cases st.dealt with
  | none => exact trivial
  | some t =>
    rw [Option.elim_some]
    refine within_bind (within_accepted (within_dRead ω st.slots) _ _ _) fun r => ?_
    cases r with
    | none => exact within_pure _
    | some x =>
      cases w
      · exact within_pure _
      · exact within_map _ (within_dHit ω st.slots x)

def Done (st : State ρ T) : Deep ρ T → Prop
  | .fail a => st.used a.2.2.1 a.2.1.a.lead ≠ none
  | .zed a .. => ∀ j ∈ a.2.1.a.H, st.used a.2.2.1 j = some (some a.2.2.2)
  | _ => True
def free (st : State ρ T) : Set (Deep ρ T) := {z | st.lost = false ∧ ¬ Done st z}
theorem free_mono {st st' : State ρ T} (l : st'.lost = false → st.lost = false)
    (u : ∀ tk j, st.used tk j ≠ none → st'.used tk j = st.used tk j) : free st' ⊆ free st := by
  rintro z ⟨a, b⟩
  refine ⟨l a, fun c => b ?_⟩
  cases z with
  | fail x => exact fun e => c ((u _ _ c).symm.trans e)
  | zed x k v ch => exact fun j hj => (u _ _ (by rw [c j hj]; nofun)).trans (c j hj)
  | _ => trivial
theorem mark_old {st : State ρ T} {tk : Fin T} {i : Fin ρ.n} (h : st.used tk i = none) (r : Option Dig) (tk' : Fin T)
    (j : Fin ρ.n) (e : st.used tk' j ≠ none) : st.mark tk i r tk' j = st.used tk' j := by
  unfold State.mark
  by_cases a : tk' = tk
  · subst a; rw [update_self, update_of_ne fun b : j = i => e (b.symm ▸ h)]
  · rw [update_of_ne a]
theorem mark_new (st : State ρ T) (tk : Fin T) (i : Fin ρ.n) (r : Option Dig) : st.mark tk i r tk i = some r := by
  unfold State.mark; rw [update_self, update_self]

theorem turns_halt (ω : Whole) (d : Data ρ) (tk : Fin T) (mu : Dig) (l : Prop) (S : Set (Deep ρ T))
    (hS : l → Deep.fail (ω, d, tk, mu) ∈ S) :
    Turns (Deep.law O) priv (fun _ S' => ∀ z ∈ S, (l → z ≠ .fail (ω, d, tk, mu)) → z ∈ S') S
      ((midSrc O false ω).halt d tk mu l) ((midSrc O true ω).halt d tk mu l) := by
  simp only [midSrc]
  refine turns_common (within_deep nofun) fun co => turns_common (within_each fun _ => within_deep nofun) fun o =>
    turns_common (fun _ => trivial) fun f' => ?_
  rw [if_neg fun e => Bool.false_ne_true e.1]
  by_cases hl : l
  · rw [if_pos (by simpa using hl)]
    exact Turns.cell (ν := Deep.law O) (own := priv) (z := Deep.fail (ω, d, tk, mu)) trivial (hS hl) fun v => Turns.ret fun z hz e => ⟨hz, e hl⟩
  · rw [if_neg (by simpa using hl)]
    exact Turns.draw fun v => Turns.ret fun z hz _ => hz
theorem turns_values (a : Place ρ T) (u : Mixes ρ) (p : Fin ρ.K → Option Pick) : ∀ (n : ℕ) (e : Fin n → Fin ρ.K), Injective e →
    ∀ S : Set (Deep ρ T), (∀ i c, (p (e i)).isSome → Deep.zed a (e i) (u (e i)) c ∈ S) →
    Turns (Deep.law O) priv (fun _ S' => ∀ z ∈ S, (∀ k v c, (p k).isSome → z ≠ .zed a k v c) → z ∈ S') S
      (each n fun i => (p (e i)).elim (pure none) fun y => (fun Z => some (value a.2.1 y.c Z)) <$>
        (sample (a.2.1.law O (e i) (u (e i)) y.c) : Y ρ T Cn Pair))
      (each n fun i => (p (e i)).elim (pure none) fun y => (fun Z => some (value a.2.1 y.c Z)) <$>
        (deep (.zed a (e i) (u (e i)) y.c) : Y ρ T Cn Pair))
  | 0, _, _, _, _ => Turns.ret fun _ hz _ => hz
  | n + 1, e, he, S, hS => by
    have rest (S' : Set (Deep ρ T)) (h : ∀ i c, (p (e (Fin.succ i))).isSome → Deep.zed a (e i.succ) (u (e i.succ)) c ∈ S') :=
      turns_values a u p n (fun i => e i.succ) (he.comp (Fin.succ_injective _)) S' h
    refine turns_bind (Q := fun _ S' => S' = S ∨ ∃ c, (p (e 0)).isSome ∧ S' = S \ {Deep.zed a (e 0) (u (e 0)) c}) ?_ fun x S' h => ?_
    · have h0 := hS 0
      beta_reduce
      generalize p (e 0) = o at h0 ⊢
      cases o with
      | none => exact Turns.ret (Or.inl rfl)
      | some y =>
        exact Turns.cell (ν := Deep.law O) (own := priv) (z := Deep.zed a (e 0) (u (e 0)) y.c) trivial (h0 _ rfl)
          fun v => Turns.ret (Or.inr ⟨y.c, rfl, rfl⟩)
    · refine turns_bind (rest S' fun i c hi => ?_) fun v S'' h' => Turns.ret fun z hz no => h' z ?_ no
      · rcases h with rfl | ⟨c', -, rfl⟩
        · exact hS _ c hi
        · exact ⟨hS _ c hi, fun k => Fin.succ_ne_zero i (he (Deep.zed.inj k).2.1)⟩
      · rcases h with rfl | ⟨c', hp, rfl⟩
        · exact hz
        · exact ⟨hz, no _ _ _ hp⟩
theorem turns_sums (ω : Whole) (d : Data ρ) (tk : Fin T) (mu : Dig) (p : Fin ρ.K → Option Pick) (S : Set (Deep ρ T))
    (hS : ∀ k v c, Deep.zed (ω, d, tk, mu) k v c ∈ S) :
    Turns (Deep.law O) priv (fun _ S' => ∀ z ∈ S, (∀ k v c, (p k).isSome → z ≠ .zed (ω, d, tk, mu) k v c) → z ∈ S') S
      ((midSrc O false ω).sums d tk mu p) ((midSrc O true ω).sums d tk mu p) := by
  simp only [midSrc, Bool.false_eq_true, if_false, if_true]
  exact turns_common (within_deep nofun) fun sd =>
    turns_values O (ω, d, tk, mu) (fun k => (sd k).1) p ρ.K id injective_id S fun _ _ _ => hS _ _ _
end Rime.Mldsa87.Ideal
