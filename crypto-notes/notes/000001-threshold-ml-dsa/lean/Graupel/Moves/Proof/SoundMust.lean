import Common.Hops.Proof.On
import Common.Tools.Prog
/-! # Runs under a host that is given as a relation, and games that cannot be won -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Function Common
variable {I I' Q Q' Z α β γ σ τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {n : ℕ}

/-- A host as a relation: the call, the state before it, the answer and the state after it. -/
abbrev Host {Q : Type} (R : Q → Type) (σ : Type) := (x : Q) → σ → R x → σ → Prop
/-- Each run of the program from the state s, with any draws and with answers that H allows, ends in P. -/
def Must (H : Host R σ) : Prog Q R α → (α → σ → Prop) → σ → Prop
  | .ret a, P, s => P a s
  | .draw _ k, P, s => ∀ b, Must H (k b) P s
  | .ask x k, P, s => ∀ y s', H x s y s' → Must H (k y) P s'
namespace Must
variable {H : Host R σ} {P P' : α → σ → Prop} {s : σ}
theorem mono {p : Prog Q R α} (h : Must H p P s) (w : ∀ a s', P a s' → P' a s') : Must H p P' s := by
  induction p generalizing s with
  | ret a => exact w _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y s' r => ih y (h y s' r)
theorem and {p : Prog Q R α} (h : Must H p P s) (h' : Must H p P' s) : Must H p (fun a s' => P a s' ∧ P' a s') s := by
  induction p generalizing s with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun y s' r => ih y (h y s' r) (h' y s' r)
@[simp] theorem pure_iff (a : α) : Must H (pure a) P s ↔ P a s := Iff.rfl
@[simp] theorem bind_iff (p : Prog Q R β) (f : β → Prog Q R α) :
    Must H (p >>= f) P s ↔ Must H p (fun b s' => Must H (f b) P s') s := by
  induction p generalizing s with
  | ret a => exact Iff.rfl
  | draw q k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact forall₃_congr fun y s' _ => ih y
@[simp] theorem map_iff (p : Prog Q R β) (f : β → α) : Must H (f <$> p) P s ↔ Must H p (fun b s' => P (f b) s') s :=
  bind_iff p fun b => pure (f b)
@[simp] theorem call_iff (x : Q) {P : R x → σ → Prop} : Must H (call x) P s ↔ ∀ y s', H x s y s' → P y s' := Iff.rfl
@[simp] theorem sample_iff (p : PMF α) : Must H (sample p) P s ↔ ∀ b, P b s := Iff.rfl
theorem bind {p : Prog Q R β} {f : β → Prog Q R α} {M : β → σ → Prop} (h : Must H p M s)
    (k : ∀ b s', M b s' → Must H (f b) P s') : Must H (p >>= f) P s := (bind_iff p f).2 (h.mono k)
theorem map {p : Prog Q R β} {f : β → α} {M : β → σ → Prop} (h : Must H p M s) (k : ∀ b s', M b s' → P (f b) s') :
    Must H (f <$> p) P s := (map_iff p f).2 (h.mono k)
theorem ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : c → Must H p P s) (h' : ¬ c → Must H p' P s) :
    Must H (if c then p else p') P s := by split <;> [exact h ‹_›; exact h' ‹_›]
/-- A loop: J k holds before round k, and each later state keeps what a round gave. -/
theorem each {f : Fin n → Prog Q R β} (J : ℕ → σ → Prop) (G : Fin n → β → σ → Prop) (h : J 0 s)
    (round : ∀ (k : Fin n) s, J k s → Must H (f k) (fun b s' => J (k + 1) s' ∧ G k b s' ∧ ∀ j b', j < k → G j b' s → G j b' s') s) :
    Must H (each n f) (fun v s' => J n s' ∧ ∀ k, G k (v k) s') s := by
  suffices ∀ (n : ℕ) (f : Fin n → Prog Q R β) (J : ℕ → σ → Prop) (G : Fin n → β → σ → Prop) (K : σ → Prop) s, J 0 s → K s →
      (∀ (k : Fin n) s, J k s → Must H (f k) (fun b s' => J (k + 1) s' ∧ G k b s' ∧ (∀ j b', j < k → G j b' s → G j b' s') ∧
        (K s → K s')) s) → Must H (Common.each n f) (fun v s' => J n s' ∧ (∀ k, G k (v k) s') ∧ K s') s from
    (this n f J G (fun _ => True) s h trivial fun k s j => (round k s j).mono fun _ _ y => ⟨y.1, y.2.1, y.2.2, id⟩).mono
      fun _ _ y => ⟨y.1, y.2.1⟩
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ j k _ => ⟨j, fun k => k.elim0, k⟩
  | succ n ih =>
    intro f J G K s j k r
    refine (r 0 s j).bind fun a s' y => ?_
    refine (ih (fun i => f i.succ) (fun i => J (i + 1)) (fun i => G i.succ) (fun t => G 0 a t ∧ K t) s' y.1 ⟨y.2.1, y.2.2.2 k⟩
      fun i t ji => (r i.succ t ji).mono fun b t' z => ⟨z.1, z.2.1, fun j b' l => z.2.2.1 _ _ (Fin.succ_lt_succ_iff.2 l),
        fun u => ⟨z.2.2.1 _ _ (Fin.succ_pos _) u.1, z.2.2.2 u.2⟩⟩).bind fun v t z => ⟨z.1, fun i => ?_, z.2.2.2⟩
    exact Fin.cases z.2.2.1 z.2.1 i
/-- A loop whose rounds keep J. -/
theorem each' {f : Fin n → Prog Q R β} {J : σ → Prop} (h : J s) (round : ∀ k s, J s → Must H (f k) (fun _ s' => J s') s) :
    Must H (Common.each n f) (fun _ s' => J s') s :=
  (each (fun _ => J) (fun _ _ _ => True) h fun k s j => (round k s j).mono fun _ _ y => ⟨y, trivial, fun _ _ _ _ => trivial⟩).mono
    fun _ _ y => y.1
/-- A program whose calls all keep J. -/
theorem keeps {J : σ → Prop} (w : ∀ x s y s', J s → H x s y s' → J s') (p : Prog Q R α) (h : J s) : Must H p (fun _ s' => J s') s := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b h
  | ask x k ih => exact fun y s' r => ih y (w _ _ _ _ h r)
theorem via {H' : Host R' σ} {g : (x : Q) → Prog Q' R' (R x)} (w : ∀ x s, Must H' (g x) (H x s) s) {p : Prog Q R α}
    (h : Must H p P s) : Must H' (p.via g) P s := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact (w x s).bind fun y s' r => ih y (h y s' r)
/-- A program under a host with a state of its own, where H acts on states that M ties to both states. -/
theorem serve {H : Host R ρ} {H' : Host R' σ} {g : (x : Q) → τ → Prog Q' R' (R x × τ)} (M : τ → σ → ρ → Prop)
    (w : ∀ x t s u, M t s u → Must H' (g x t) (fun y s' => ∃ u', M y.2 s' u' ∧ H x u y.1 u') s) {p : Prog Q R α} {P : α → ρ → Prop}
    {t : τ} {u : ρ} (m : M t s u) (h : Must H p P u) : Must H' (p.serve g t) (fun y s' => ∃ u', M y.2 s' u' ∧ P y.1 u') s := by
  induction p generalizing s t u with
  | ret a => exact ⟨u, m, h⟩
  | draw q k ih => exact fun b => ih b m (h b)
  | ask x k ih => exact (w x t s u m).bind fun y s' ⟨u', m', r⟩ => ih y.1 m' (h y.1 _ r)
/-- Any program under a host that keeps J. -/
theorem served {H' : Host R' σ} {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {J : τ → σ → Prop}
    (w : ∀ x t s, J t s → Must H' (g x t) (fun y s' => J y.2 s') s) (p : Prog Q R α) {t : τ} (h : J t s) :
    Must H' (p.serve g t) (fun y s' => J y.2 s') s := by
  induction p generalizing s t with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b h
  | ask x k ih => exact (w x t s h).bind fun y s' r => ih y.1 r
end Must

/-- The host that answers the first family as H, and the second by any value. -/
def atop (V : Z → Type) (H : Host R σ) : Host (Two R V) σ | .inl x, s, y, s' => H x s y s' | .inr _, s, _, s' => s' = s
theorem Must.aside {H : Host R σ} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {P : α → σ → Prop} {s : σ}
    (h : Must (atop V H) p P s) : Must H (aside ν p) P s := by
  refine (Must.map_iff ..).2 ?_
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p generalizing s T with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) T
  | ask x k ih =>
    refine (Must.bind_iff (Common.keeps ν x T) _).2 ?_
    rcases x with x | z
    · exact fun y s' r => ih y (h y s' r) T
    · simp only [Common.keeps]; split
      · exact ih _ (h _ _ rfl) T
      · exact fun b => ih _ (h _ _ rfl) _

/-- The program can return a when T answers its calls. -/
def Ends (T : (z : Z) → V z) : Prog Z V α → α → Prop
  | .ret a, b => b = a
  | .draw _ k, b => ∃ y, Ends T (k y) b
  | .ask z k, b => Ends T (k (T z)) b
variable {T : (z : Z) → V z}
@[simp] theorem ends_pure (a b : α) : Ends T (pure a) b ↔ b = a := Iff.rfl
@[simp] theorem ends_call (z : Z) (b : V z) : Ends T (call z) b ↔ b = T z := Iff.rfl
@[simp] theorem ends_bind (p : Prog Z V β) (f : β → Prog Z V α) (a : α) : Ends T (p >>= f) a ↔ ∃ b, Ends T p b ∧ Ends T (f b) a := by
  induction p with
  | ret b => exact ⟨fun h => ⟨b, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  | draw q k ih =>
    exact ⟨fun ⟨y, h⟩ => let ⟨b, u, v⟩ := (ih y).1 h; ⟨b, ⟨y, u⟩, v⟩, fun ⟨b, ⟨y, u⟩, v⟩ => ⟨y, (ih y).2 ⟨b, u, v⟩⟩⟩
  | ask z k ih => exact ih _
@[simp] theorem ends_map (p : Prog Z V β) (f : β → α) (a : α) : Ends T (f <$> p) a ↔ ∃ b, Ends T p b ∧ a = f b :=
  ends_bind p (fun b => pure (f b)) a
/-- The relation of a host that reads the table T. -/
def does (T : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) : Host R σ := fun x s y s' => Ends T (h x s) (y, s')
theorem Must.ends {h : (x : Q) → σ → Prog Z V (R x × σ)} {p : Prog Q R α} {P : α → σ → Prop} {s : σ} (m : Must (does T h) p P s)
    {r : α × σ} (e : Ends T (p.serve h s) r) : P r.1 r.2 := by
  induction p generalizing s with
  | ret a => cases e; exact m
  | draw q k ih => exact e.elim fun b e => ih b (m b) e
  | ask x k ih => obtain ⟨y, u, v⟩ := (ends_bind (h x s) _ r).1 e; exact ih _ (m y.1 y.2 u) v
/-- A result under tables that are drawn as they are read is a result under some whole table. -/
theorem ends_of_lazy [∀ z, Nonempty (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (t : (z : Z) → Option (V z)) {a : α}
    (h : a ∈ (lazy ν p t).support) : ∃ T : (z : Z) → V z, (∀ z, ∀ y ∈ t z, T z = y) ∧ Ends T p a := by
  induction p generalizing t with
  | ret b => exact ⟨fun z => (t z).getD (Classical.arbitrary _), fun z y e => by simp [Option.mem_def.1 e], show a = b by simpa [lazy] using h⟩
  | draw q k ih =>
    obtain ⟨b, _, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (ih b t h).imp fun T e => ⟨e.1, b, e.2⟩
  | ask z k ih =>
    simp only [lazy] at h; split at h
    · rename_i y e; obtain ⟨T, u, v⟩ := ih y t h; exact ⟨T, u, by show Ends T (k (T z)) a; rwa [u z y e]⟩
    · rename_i e
      obtain ⟨y, _, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨T, u, v⟩ := ih y _ h
      refine ⟨T, fun z' y' e' => u z' y' ?_, by show Ends T (k (T z)) a; rwa [u z y (by simp)]⟩
      rw [update_of_ne]; exact e'
      rintro rfl; simp [e] at e'
/-- A game on tables is not won if, for each table, a layer above it keeps an invariant that bars the verdict. -/
theorem chance_zero [∀ z, Nonempty (V z)] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I' × τ)) (h : (x : Q') → τ → Prog Z V (R' x × τ))
    (l : β → τ → Prog Z V Bool) (Y : Layer I R α I' R' β) (J : ((z : Z) → V z) → Y.σ → τ → Prop)
    (first : ∀ T y, Ends T f y → Must (atop Y.V (does T h)) (Y.first y.1) (fun r t => J T r.2 t) y.2)
    (host : ∀ T x s t, J T s t → Must (atop Y.V (does T h)) (Y.host x s) (fun r t' => J T r.2 t') t)
    (last : ∀ T a s t, J T s t → Must (atop Y.V (does T h)) (Y.last a s) (fun b t' => ¬ Ends T (l b t') true) t)
    (A : I → Prog Q R α) : (Game.on ν f h l).chance (Y.run A) = 0 := by
  rw [Hop.chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (by_contra fun e => ?_)
  obtain ⟨T, -, e⟩ := ends_of_lazy ν _ _ ((PMF.mem_support_iff ..).2 e)
  simp only [Hop.play, ends_bind] at e
  obtain ⟨y, u, r, v, w⟩ := e
  exact Must.ends (P := fun b t => ¬ Ends T (l b t) true) (Must.aside Y.ν ((first T y u).bind fun r t j =>
    (Must.served (J := J T) (host T) (A r.1) j).bind fun r t j => last T _ _ _ j)) v w
end Graupel.Reshare.Moves.Sound
