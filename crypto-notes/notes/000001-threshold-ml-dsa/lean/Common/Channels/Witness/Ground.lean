import Common.Channels.Witness.Relay
import Common.Tools.Law
/-! # A run on keyed streams is a run on the functions that the tables hold at the end -/
noncomputable section
namespace Common.Channels.Witness
open Classical Finset Function Suite
variable {Id β : Type} [LinearOrder Id] {ρ : Rounds Id} {Γ : Suite ρ}

abbrev Tables (Γ : Suite ρ) := Γ.Net × (Γ.Handle → Option Γ.K)
/-- The entries of `z` stay in `z'`. -/
def Within (z z' : Tables Γ) : Prop :=
  (∀ x y, z.1.G x = some y → z'.1.G x = some y) ∧ ∀ h k, z.2 h = some k → z'.2 h = some k
theorem Within.refl (z : Tables Γ) : Within z z := ⟨fun _ _ => id, fun _ _ => id⟩
theorem Within.trans {a b c : Tables Γ} (h : Within a b) (k : Within b c) : Within a c :=
  ⟨fun x y e => k.1 x y (h.1 x y e), fun x y e => k.2 x y (h.2 x y e)⟩
/-- The streams and the hash that the tables hold. -/
def streams (z : Tables Γ) (x : Γ.Input) : Γ.Stream := Γ.F ((z.2 (Γ.handle x.2.1 x.2.2.1 x)).getD default) (Γ.hashed x)
def hashes (z : Tables Γ) (c : ρ.Cx) (j : Id) (r : Γ.Rnd) : Γ.Fp × Γ.W := (z.1.G (c, j, r)).getD (default, 0)
/-- Party `i` reads each stream under its key with the other party that the input names. -/
def Fits (i : Id) : Γ.Prim → Prop
  | .stream j x => Γ.handle i j x = Γ.handle x.2.1 x.2.2.1 x | .G .. => True | .key .. => False
def Addressed (i : Id) : Γ.Code β → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Addressed i (k b)
  | .ask y k => Fits i y ∧ ∀ r, Addressed i (k r)
theorem Addressed.bind {γ : Type} {i : Id} {p : Γ.Code β} {f : β → Γ.Code γ} (hp : Addressed i p) (hf : ∀ b, Addressed i (f b)) :
    Addressed i (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact fun b => ih b (hp b)
  | ask y k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Addressed.map {γ : Type} {i : Id} {p : Γ.Code β} (f : β → γ) (hp : Addressed i p) : Addressed i (f <$> p) :=
  hp.bind fun _ => trivial
theorem Addressed.mapM {γ : Type} {i : Id} {f : β → Γ.Code γ} (hf : ∀ b, Addressed i (f b)) : ∀ l : List β, Addressed i (l.mapM f)
  | [] => trivial
  | b :: l => by rw [List.mapM_cons]; exact (hf b).bind fun _ => (Addressed.mapM hf l).bind fun _ => trivial
theorem addressed_to (i : Id) (l v T) : Addressed i (tagsTo (Γ := Γ) i l v T) := .mapM (fun _ => by exact ⟨rfl, fun _ => trivial⟩) _
theorem addressed_from (i : Id) (l v t) : Addressed i (tagged (Γ := Γ) i l v t) :=
  (Addressed.mapM (fun j => by exact ⟨by simp only [Fits, handle, min_comm j, max_comm j], fun _ => trivial⟩) _).map _
theorem addressed_hear (i : Id) (l : Γ.Local) (e) : Addressed i (hear i l e) := by
  cases e <;> simp only [hear]
  · trivial
  · split
    · split_ifs; exacts [trivial, (addressed_from ..).bind fun _ => trivial]
    · trivial
  · split
    · split_ifs
      exacts [trivial, (addressed_from ..).bind fun _ => (Addressed.mapM (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => trivial]
    · trivial
  · split_ifs; exacts [trivial, (addressed_from ..).map _]
theorem addressed_emit (i : Id) (n e) (l : Γ.Local) (x) : Addressed i (emit i n e l x) := by
  have z {M : Type} [AddCommGroup M] (read : Γ.Stream → M) (l v T) : Addressed i (zeroShare i read l v T) :=
    (Addressed.mapM (fun j => by exact ⟨by simp [Fits, handle], fun _ => trivial⟩) _).map _
  cases x <;> simp only [emit]
  · split_ifs; exacts [(z ..).map _, trivial]
  · split_ifs; exacts [(z ..).bind fun _ _ => ⟨trivial, fun _ => (addressed_to ..).bind fun _ => trivial⟩, trivial]
  · split; exacts [(addressed_to ..).map _, trivial]
  · split_ifs; exacts [(addressed_to ..).map _, trivial]
  · trivial
/-- The results of a program with draws alone. -/
abbrev results {α : Type} (p : Prog Empty (fun _ => Unit) α) : Set (α × Unit) := (lawWith Env.closed.answer p ()).support
theorem mem_lookup {X Y : Type} [Fintype Y] [Nonempty Y] {T : X → Option Y} {x r} (h : r ∈ results (lookup T x)) :
    r.1.2 x = some r.1.1 ∧ ∀ x' y, T x' = some y → r.1.2 x' = some y := by
  rw [lookup] at h
  split at h
  · obtain rfl := mem_lawWith_pure.1 h; exact ⟨‹_›, fun _ _ => id⟩
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 h
    refine ⟨by simp, fun x' y e => ?_⟩
    have : x' ≠ x := fun c => by simp_all
    simp [this, e]
theorem ground {i : Id} {p : Γ.Code β} (hp : Addressed i p) {z r} (h : r ∈ results (p.serve (serve Γ.keyed (fun _ => False) i) z)) :
    Within z r.1.2 ∧ ∀ z', Within r.1.2 z' → r.1.1 ∈ (fixed (answers (streams z') (hashes z')) p).support := by
  induction p generalizing z with
  | ret a => obtain rfl := mem_lawWith_pure.1 h; exact ⟨.refl _, fun _ _ => by simp [fixed]⟩
  | draw d k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (ih b (hp b) h).imp id fun m z' w => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, m z' w⟩
  | ask y k ih =>
    obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
    obtain ⟨w, m⟩ := ih _ (hp.2 _) h
    suffices Within z x.1.2 ∧ ∀ z', Within x.1.2 z' → x.1.1 = answers (streams z') (hashes z') y from
      ⟨this.1.trans w, fun z' w' => by rw [fixed, ← this.2 z' (w.trans w')]; exact m z' w'⟩
    cases y with
    | stream j x' =>
      simp only [serve, if_false, keyed, Functor.map_map] at hx
      obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hx
      have := mem_lookup hu
      exact ⟨⟨fun _ _ => id, this.2⟩, fun z' w' => by simp only [answers, streams, ← show Γ.handle i j x' = _ from hp.1, w'.2 _ _ this.1, Option.getD_some]⟩
    | G c j r' =>
      obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hx
      have := mem_lookup hu
      exact ⟨⟨this.2, fun _ _ => id⟩, fun z' w' => by simp only [answers, hashes, w'.1 _ _ this.1, Option.getD_some]⟩
    | key => exact hp.1.elim
end Common.Channels.Witness
