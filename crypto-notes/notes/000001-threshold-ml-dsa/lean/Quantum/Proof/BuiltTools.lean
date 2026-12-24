import Quantum.Proof.BuiltRuns
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Tools for Built: steps before and after, hosts below, reductions of reductions, and cuts -/
noncomputable section
namespace Quantum
open Classical Function Common
variable {I J Q G G' Z T T₀ T₂ α β γ σ τ : Type} {C : Type*} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {V : Z → Type}
variable {K : Keeps R RG} {o : Q → Bool} {a c : G → Bool} {a' c' : G' → Bool} {k k₂ n n₂ j m : ℕ} {P P' : C → Prop}
  {view : C → I → Prog Q R α} {F F' : C → Prog G RG β} {fits₂ : T₂ → Prop}

theorem own_iff (w : Wrap K I α β) {c : G ⊕ K.Z → Bool} {p : Prog Q R α} {s n} : w.Own o c p s n ↔
    Owns o c (fun s => K.fits (w.data s)) w.host p s n fun r s l => K.fits (w.data s) ∧ Law.Calls c (w.last r s) l := by
  induction p generalizing s n with
  | ret y => exact Iff.rfl
  | draw q f ih => exact forall₂_congr fun b _ => ih b
  | ask x f ih =>
    rw [Wrap.Own, Owns]; split_ifs
    · exact and_congr_right fun _ => forall_congr' fun r => ih r
    · exact ⟨fun u => u.imp fun r _ => (ih r.1).1, fun u => u.imp fun r _ => (ih r.1).2⟩
theorem built_iff : Built K o a k n P view F ↔ ∃ X, Runs K.fits K.ans o (Sum.elim a fun _ => true) k (Sum.elim a fun _ => true)
    (fun y m => P y ∧ m = n) view X ∧ ∀ y, Same (F y) (aside K.ν (X y)) :=
  ⟨fun ⟨w, ok, e⟩ => ⟨_, ⟨w.σ, w.first, w.host, w.last, w.data, ok, fun y => ⟨.refl _, fun _ ⟨hp, hm⟩ =>
      hm ▸ Law.Spends.imp ((e y).2 hp) fun _ _ => (own_iff w).1⟩⟩, fun y => (e y).1⟩,
    fun ⟨_, ⟨σ, f, h, l, d, ok, v⟩, e⟩ => ⟨⟨σ, f, h, l, d⟩, ok, fun y => ⟨(e y).trans ((v y).1.aside _), fun hp =>
      ((v y).2 n ⟨hp, rfl⟩).imp fun _ _ => (own_iff ⟨σ, f, h, l, d⟩).2⟩⟩⟩
/-- The same own oracles, with other data and another routine, toward another problem. -/
abbrev Keeps.renew (K : Keeps R RG) (fits₂ : T₂ → Prop) (ans₂ : T₂ → (x : Q) → Prog (G' ⊕ K.Z) (Two RG' K.V) (R x)) :
    Keeps R RG' := ⟨K.Z, K.V, K.ν, T₂, fits₂, ans₂⟩
/-- A routine that reads the data and the reduction's own oracles alone. -/
abbrev Keeps.own (ν : (z : Z) → PMF (V z)) (fits : T → Prop) (r : T → (x : Q) → Prog Z V (R x)) : Keeps R RG :=
  ⟨Z, V, ν, T, fits, fun t x => side (r t x)⟩
/-- No oracle of the reduction's own. -/
abbrev Keeps.bare (fits : T → Prop) (ans : T → (x : Q) → Prog G RG (R x)) : Keeps R RG :=
  ⟨Empty, fun _ => Unit, fun _ => .pure (), T, fits, fun t x => up (ans t x)⟩
theorem plain_of_side {b : Z → Bool} {p : Prog Z V α} (u : Law.Plain (Sum.elim a b) (side p : Prog (G ⊕ Z) (Two RG V) α) k) :
    Law.Plain b p k := by
  induction p generalizing k with
  | ret y => trivial
  | draw q f ih => exact u.elim
  | ask x f ih => exact ⟨u.1, u.2.1, fun r => ih r (u.2.2 r)⟩
theorem through_up (f : Prog G RG β) : through (fun x => (up (call x) : Prog (G ⊕ Z) (Two RG V) (RG x))) f = up f := rfl
theorem serve_lift (f : Prog G RG β) :
    f.serve (fun x (u : Unit) => (·, u) <$> (up (call x) : Prog (G ⊕ Z) (Two RG V) (RG x))) () = (·, ()) <$> up f :=
  stays_unit f ()

theorem pays_lift {b : Z → Bool} : Pays c (Sum.elim c b) 1
    (fun x (s : Unit) => (·, s) <$> (up (call x) : Prog (G ⊕ Z) (Two RG V) (RG x))) fun _ _ => True :=
  pays_of_cost (fun _ => True) fun _ _ _ => ⟨And.intro (by simp) fun _ => trivial, yields_all _ fun _ => trivial⟩
/-- A host that stops pays as before, and nothing after the end. -/
theorem pays_stopping {g : (x : G) → τ → Prog G' RG' ((RG x × τ) ⊕ γ)} {Low : τ → ℕ → Prop} (d : (x : G) → RG x)
    (u : ∀ x t m, Low t m → Law.Spends c' (g x t) (j * (c x).toNat + m) fun r m' => r.elim (fun r => ∃ l ≤ m', Low r.2 l) fun _ => True) :
    Pays c c' j (stopping d g) fun t m => t.elim (Low · m) fun _ => True
  | x, .inl t, m, h => Law.spends_map.2 ((u x t m h).imp fun r _ w => by
      cases r with
      | inl r => exact w
      | inr b => exact ⟨0, Nat.zero_le _, trivial⟩)
  | _, .inr _, _, _ => ⟨0, Nat.zero_le _, trivial⟩

namespace Runs
variable {fits : T → Prop} {N : C → ℕ → Prop}
theorem aside {X : C → Prog (G ⊕ K.Z) (Two RG K.V) β}
    (u : Runs K.fits K.ans o (Sum.elim a fun _ => true) k (Sum.elim a fun _ => true) N view X) (e : ∀ y, P y → ∃ m ≤ n, N y m) :
    Built K o a k n P view fun y => aside K.ν (X y) :=
  built_iff.2 ⟨X, u.weaken fun y _ h => h.2 ▸ e y h.1, fun _ => .refl _⟩
/-- A narrower mark counts fewer calls. -/
theorem narrow {ans : T → (x : Q) → Prog G RG (R x)} {c₂ : G → Bool} (u : Runs fits ans o a k c N view F)
    (e : ∀ x, c₂ x → c x) : Runs fits ans o a k c₂ N view F := by
  have pay : Pays c c₂ 1 (fun x (s : Unit) => (·, s) <$> (call x : Prog G RG (RG x))) fun _ _ => True :=
    pays_of_cost (fun _ => True) fun x _ _ => ⟨And.intro (by have := e x; revert this; cases c₂ x <;> cases c x <;> simp)
      fun _ => trivial, yields_all _ fun _ => trivial⟩
  have self {δ : Type} (f : Prog G RG δ) : through call f = f := by
    induction f with
    | ret b => rfl
    | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
  refine ((u.below pay () (fun r => .ret r.1) (fun t _ => t) (fun y _ x _ pl => ⟨?_, pl⟩) (fun _ _ _ h _ => h)
    fun _ _ _ _ => trivial).same fun y => .of_eq (self (F y)).symm).weaken fun _ n h => ⟨n, le_rfl, n, 0, h, trivial, by omega⟩
  exact (stays_unit _ ()).trans (congrArg _ (self _))
/-- The run, read beside a second family of oracles. -/
theorem up {ans : T → (x : Q) → Prog G RG (R x)} {b b' : Z → Bool} (u : Runs fits ans o a k c N view F) :
    Runs fits (fun t x => (up (ans t x) : Prog (G ⊕ Z) (Two RG V) _)) o (Sum.elim a b) k (Sum.elim c b') N view fun y => up (F y) :=
  (u.below pays_lift () (fun r => .ret r.1) (fun t _ => t) (fun _ _ _ _ pl => ⟨serve_lift _, plain_up pl⟩) (fun _ _ _ h _ => h)
    fun _ _ _ _ => trivial).weaken fun _ n h => ⟨n, le_rfl, n, 0, h, trivial, by omega⟩
theorem built {ans : T → (x : Q) → Prog G RG (R x)} (ν : (z : Z) → PMF (V z)) (u : Runs fits ans o a k a N view F)
    (e : ∀ y, P y → ∃ m ≤ n, N y m) : Built ⟨Z, V, ν, T, fits, fun t x => Quantum.up (ans t x)⟩ o a k n P view F :=
  built_iff.2 ⟨_, u.up.weaken fun y _ h => h.2 ▸ e y h.1, fun y => .of_eq (aside_up ν (F y)).symm⟩
theorem bare {ans : T → (x : Q) → Prog G RG (R x)} (u : Runs fits ans o a k a N view F) (e : ∀ y, P y → ∃ m ≤ n, N y m) :
    Built (.bare fits ans) o a k n P view F := u.built _ e
/-- A cut below: the host g may end the run. d gives the answers after the end, and ψ reads the stopped state too. -/
theorem handle {ans : T → (x : Q) → Prog G RG (R x)} {ans₂ : T₂ → (x : Q) → Prog G' RG' (R x)} (u : Runs fits ans o a k c N view F)
    (d : (x : G) → RG x) {g : (x : G) → τ → Prog G' RG' ((RG x × τ) ⊕ γ)} {Low : τ ⊕ γ → ℕ → Prop}
    (pay : Pays c c' j (stopping d g) Low) (fin : β → τ → Prog G' RG' γ) (t : τ) (ψ : T → τ ⊕ γ → T₂)
    (e : ∀ y t x, o x → Law.Plain a (ans y x) k →
      (ans y x).serve (stopping d g) t = (·, t) <$> ans₂ (ψ y t) x ∧ Law.Plain a' (ans₂ (ψ y t) x) k₂)
    (i : ∀ y t m, fits y → Low t m → fits₂ (ψ y t)) (hf : ∀ b t m, Low (.inl t) m → Law.Calls c' (fin b t) m) :
    Runs fits₂ ans₂ o a' k₂ c' (fun y M => ∃ n m, N y n ∧ Low (.inl t) m ∧ j * n + m ≤ M) view fun y => handle g fin (F y) t :=
  (u.below pay (.inl t) (fun r => stopped fin r.1 r.2) ψ e i fun b t m h => by
    cases t with
    | inl t => exact hf b t m h
    | inr y => trivial).same fun y => same_handle d g fin (F y) t
end Runs

namespace Built
theorem same (u : Built K o a k n P view F) (e : ∀ y, Same (F' y) (F y)) : Built K o a k n P view F' :=
  let ⟨w, ok, v⟩ := u; ⟨w, ok, fun y => ⟨(e y).trans (v y).1, (v y).2⟩⟩
theorem review {C' : Type*} {view' : C' → I → Prog Q R α} (u : Built K o a k n P view F) (f : C' → C)
    (e : ∀ y i, Alike (view (f y) i) (view' y i)) : Built K o a k n (fun y => P (f y)) view' fun y => F (f y) :=
  let ⟨_, r, v⟩ := built_iff.1 u; built_iff.2 ⟨_, r.review f e, fun _ => v _⟩
theorem congr {ans₂ : T₂ → (x : Q) → Prog (G ⊕ K.Z) (Two RG K.V) (R x)} (u : Built K o a k n P view F) (φ : K.T → T₂)
    (e : ∀ t x, o x → ans₂ (φ t) x = K.ans t x) (i : ∀ t, K.fits t → fits₂ (φ t)) :
    Built (K.renew fits₂ ans₂) o a k n P view F :=
  let ⟨_, r, v⟩ := built_iff.1 u; built_iff.2 ⟨_, r.congr φ e i le_rfl, v⟩
theorem mono (u : Built K o a k n P view F) (hk : k ≤ k₂) (hn : n ≤ n₂) (hP : ∀ y, P' y → P y) : Built K o a k₂ n₂ P' view F :=
  let ⟨_, r, v⟩ := built_iff.1 u
  built_iff.2 ⟨_, (r.congr id (fun _ _ _ => rfl) (fun _ h => h) hk).weaken fun y _ h => ⟨n, h.2 ▸ hn, hP y h.1, rfl⟩, v⟩
theorem first {F : C → J → Prog G RG β} (p : Prog G RG J) (hp : Law.Calls a p m) (u : ∀ j, Built K o a k n P view (F · j)) :
    Built K o a k (m + n) P view fun y => p.bind (F y) := by
  choose X r v using fun j => built_iff.1 (u j)
  refine built_iff.2 ⟨fun y => (up p).bind fun j => X j y, (Runs.first (F := fun y j => X j y) _ fun j =>
    (r j).weaken (P' := fun y l => P y ∧ n ≤ l) fun _ _ h => ⟨n, h.2, h.1, rfl⟩).weaken fun y l h => ⟨l, le_rfl,
      Law.spends_of_calls (calls_up hp) (by omega) fun _ _ e => ⟨h.1, by omega⟩⟩, fun y => ?_⟩
  rw [aside_up_bind]; exact .bind (.refl _) fun j => v j y
theorem draw {F : C → J → Prog G RG β} (p : PMF J) (u : ∀ j, Built K o a k n P view (F · j)) :
    Built K o a k n P view fun y => .draw p (F y) :=
  (first (m := 0) (sample p) (fun _ _ => trivial) u).mono le_rfl (Nat.zero_add n).le fun _ h => h
theorem last (u : Built K o a k n P view F) (g : β → Prog G RG γ) (hg : ∀ b, Law.Calls a (g b) m) :
    Built K o a k (n + m) P view fun y => (F y).bind g := by
  obtain ⟨X, r, v⟩ := built_iff.1 u
  refine built_iff.2 ⟨_, (r.last (fun b => up (g b)) fun b => calls_up (hg b)).weaken
    fun y l h => ⟨l, le_rfl, n, ⟨h.1, rfl⟩, h.2⟩, fun y => ?_⟩
  rw [aside_bind_up]; exact (v y).bind fun _ => .refl _
theorem map (u : Built K o a k n P view F) (g : β → γ) : Built K o a k n P view fun y => g <$> F y :=
  u.last (m := 0) (fun b => .ret (g b)) fun _ => trivial
variable {ans₂ : T₂ → (x : Q) → Prog (G' ⊕ K.Z) (Two RG' K.V) (R x)} {g : (x : G) → τ → Prog G' RG' (RG x × τ)}
  {Low : τ → ℕ → Prop}
theorem same_below {X : Prog (G ⊕ Z) (Two RG V) β} {Y : Prog G RG β} {ν} (v : Same Y (aside ν X)) (t : τ)
    (fin : β × τ → Prog G' RG' γ) : Same ((Y.serve g t).bind fin) (aside ν ((X.serve (beside g) t).bind fun r => up (fin r))) := by
  rw [aside_bind_up, ← aside_serve]; exact (v.serve g t).bind fun _ => .refl _
/-- A host below, and a last step. The reduction's own oracles pass the host. -/
theorem below (u : Built K o a k n P view F) (pay : Pays a a' j g Low) (hj : 1 ≤ j) (t : τ) (ht : Low t m)
    (fin : β × τ → Prog G' RG' γ) (ψ : K.T → τ → T₂)
    (e : ∀ y t x, o x → Law.Plain (Sum.elim a fun _ => true) (K.ans y x) k →
      (K.ans y x).serve (beside g) t = (·, t) <$> ans₂ (ψ y t) x ∧ Law.Plain (Sum.elim a' fun _ => true) (ans₂ (ψ y t) x) k₂)
    (i : ∀ y t m, K.fits y → Low t m → fits₂ (ψ y t)) (hf : ∀ b t m, Low t m → Law.Calls a' (fin (b, t)) m) :
    Built (K.renew fits₂ ans₂) o a' k₂ (j * n + m) P view fun y => ((F y).serve g t).bind fin :=
  let ⟨_, r, v⟩ := built_iff.1 u
  built_iff.2 ⟨_, (r.below (pay.beside hj) t (fun r => up (fin r)) ψ e i fun b t m h => calls_up (hf b t m h)).weaken
    fun _ l h => ⟨l, le_rfl, n, m, ⟨h.1, rfl⟩, ht, h.2.ge⟩, fun y => same_below (v y) t fin⟩
theorem yields_up {p : Prog G RG β} {E : β → Prop} (u : Yields p E) : Yields (up p : Prog (G ⊕ Z) (Two RG V) β) E := by
  induction p with
  | ret y => exact u
  | draw q f ih => exact fun b hb => ih b (u b hb)
  | ask x f ih => exact yields_ask.2 fun r => ih r (yields_ask.1 u r)
theorem below_inv (u : Built K o a k n P view F) (pay : Pays a a' j g Low) (hj : 1 ≤ j) (t : τ) (ht : Low t m)
    (fin : β × τ → Prog G' RG' γ) (ψ : K.T → τ → T₂) (Inv : τ → Prop) (hI : Inv t) (keep : ∀ x t, Inv t → Yields (g x t) (Inv ·.2))
    (t₀ : T₂) (h₀ : ∀ x, o x → Law.Plain (Sum.elim a' fun _ => true) (ans₂ t₀ x) k₂)
    (e : ∀ y t x, Inv t → o x → Law.Plain (Sum.elim a fun _ => true) (K.ans y x) k →
      (K.ans y x).serve (beside g) t = (·, t) <$> ans₂ (ψ y t) x ∧ Law.Plain (Sum.elim a' fun _ => true) (ans₂ (ψ y t) x) k₂)
    (i : ∀ y t m, K.fits y → Low t m → fits₂ (ψ y t)) (hf : ∀ b t m, Low t m → Law.Calls a' (fin (b, t)) m) :
    Built (K.renew fits₂ ans₂) o a' k₂ (j * n + m) P view fun y => ((F y).serve g t).bind fin :=
  let ⟨_, r, v⟩ := built_iff.1 u
  built_iff.2 ⟨_, (r.below_inv (pay.beside hj) t (fun r => up (fin r)) ψ Inv hI
      (fun | .inl x, t, h => yields_up (keep x t h) | .inr _, _, h => yields_ask.2 fun _ => h) t₀ h₀ e i
      fun b t m h => calls_up (hf b t m h)).weaken fun _ l h => ⟨l, le_rfl, n, m, ⟨h.1, rfl⟩, ht, h.2.ge⟩,
    fun y => same_below (v y) t fin⟩
variable {ν : (z : Z) → PMF (V z)} {fits : T → Prop} {r : T → (x : Q) → Prog Z V (R x)}
/-- If calls read the reduction's own oracles and data alone, a host below keeps what the reduction keeps. -/
theorem below_own (u : Built (.own ν fits r) o a k n P view F) (pay : Pays a a' j g Low) (hj : 1 ≤ j) (t : τ) (ht : Low t m)
    (fin : β × τ → Prog G' RG' γ) (hf : ∀ b t m, Low t m → Law.Calls a' (fin (b, t)) m) :
    Built (.own ν fits r) o a' k (j * n + m) P view fun y => ((F y).serve g t).bind fin :=
  u.below (K := .own ν fits r) pay hj t ht fin (fun y _ => y) (fun _ _ _ _ pl => ⟨serve_side .., plain_side (plain_of_side pl)⟩)
    (fun _ _ _ h _ => h) hf
theorem calls_false (p : Prog G RG β) (n : ℕ) : Law.Calls (fun _ => false) p n := Law.calls_mono (calls_none p) (Nat.zero_le n)
/-- The same where the problem below has no oracle: any host serves, and the count stays. -/
theorem serve_own (u : Built (.own ν fits r) o a k n P view F) (g : (x : G) → τ → Prog G' RG' (RG x × τ)) (t : τ)
    (fin : β × τ → Prog G' RG' γ) : Built (.own ν fits r) o (fun _ => false) k n P view fun y => ((F y).serve g t).bind fin :=
  (u.below_own (m := 0) (pays_of_cost (j := 1) (fun _ => True) fun _ _ _ => ⟨calls_false .., yields_all _ fun _ => trivial⟩) le_rfl t
    trivial fin fun _ _ _ _ => calls_false ..).mono le_rfl (by omega) fun _ h => h
theorem serve_own' (u : Built (.own ν fits r) o a k n P view F) (g : (x : G) → τ → Prog G' RG' (RG x × τ)) (t : τ) :
    Built (.own ν fits r) o (fun _ => false) k n P view fun y => (F y).serve g t :=
  (u.serve_own g t .ret).same fun _ => .of_eq (bind_ret _).symm
theorem handle_own (u : Built (.own ν fits r) o a k n P view F) (d : (x : G) → RG x)
    (g : (x : G) → τ → Prog G' RG' ((RG x × τ) ⊕ γ)) (fin : β → τ → Prog G' RG' γ) (t : τ) :
    Built (.own ν fits r) o (fun _ => false) k n P view fun y => handle g fin (F y) t :=
  (u.serve_own (stopping d g) (.inl t) fun r => stopped fin r.1 r.2).same fun y => same_handle d g fin (F y) t
/-- A reduction that is built on all programs, applied to programs that run the adversary once. -/
theorem comp [Nonempty β] {K₀ : Keeps RG RG'} {F : C → J → Prog G RG β} {F₀ : (J → Prog G RG β) → Prog G' RG' γ}
    {ans : T → (x : Q) → Prog G RG (R x)} {ans₂ : T₂ → (x : Q) → Prog (G' ⊕ K₀.Z) (Two RG' K₀.V) (R x)} {k₀ n₀ : ℕ}
    {N : C → ℕ → Prop} (u : ∀ j, Runs fits ans o a k a N view (F · j)) (hN : ∀ y, P y → N y n)
    (w : Built K₀ a a' k₀ n₀ (fun _ => True) id F₀) (ψ : T → K₀.T → T₂)
    (e : ∀ y t x, o x → ans₂ (ψ y t) x = through (K₀.ans t) (ans y x)) (i : ∀ y t, fits y → K₀.fits t → fits₂ (ψ y t))
    (hk : k * k₀ ≤ k₂) : Built ⟨K₀.Z, K₀.V, K₀.ν, T₂, fits₂, ans₂⟩ o a' k₂ (k₀ * n + n₀) P view fun y => F₀ (F y) :=
  let ⟨_, r, v⟩ := built_iff.1 w
  built_iff.2 ⟨_, (Runs.comp u (r.weaken fun _ l h => ⟨l, le_rfl, trivial, h⟩) ψ e i hk).weaken
    fun y l h => ⟨l, le_rfl, n, hN y h.1, h.2⟩, fun _ => v _⟩
end Built

/-- The host that ends the run with b in place of a call that c marks, once n such calls are made. -/
def halter (c : G → Bool) (b : β) (x : G) : ℕ → Prog G RG ((RG x × ℕ) ⊕ β)
  | 0 => if c x then .ret (.inr b) else .ask x fun r => .ret (.inl (r, 0))
  | n + 1 => .ask x fun r => .ret (.inl (r, if c x then n else n + 1))
/-- The program p, cut at n calls that c marks. -/
def halt (c : G → Bool) (b : β) (p : Prog G RG β) (n : ℕ) : Prog G RG β := handle (halter c b) (fun y _ => .ret y) p n
theorem halt_ret (c : G → Bool) (b y : β) (n) : halt (RG := RG) c b (.ret y) n = .ret y := rfl
theorem halt_draw (c : G → Bool) (b : β) (p : PMF γ) (f : γ → Prog G RG β) (n) :
    halt c b (.draw p f) n = .draw p fun y => halt c b (f y) n := rfl
theorem halt_pass {c : G → Bool} (b : β) {x : G} (hx : c x = false) (f : RG x → Prog G RG β) (n) :
    halt c b (.ask x f) n = .ask x fun r => halt c b (f r) n := by
  cases n <;> simp only [halt, handle, halter, hx, Bool.false_eq_true, if_false] <;> rfl
theorem halt_zero {c : G → Bool} (b : β) {x : G} (hx : c x = true) (f : RG x → Prog G RG β) : halt c b (.ask x f) 0 = .ret b := by
  simp only [halt, handle, halter, hx, if_true]; rfl
theorem halt_succ {c : G → Bool} (b : β) {x : G} (hx : c x = true) (f : RG x → Prog G RG β) (n) :
    halt c b (.ask x f) (n + 1) = .ask x fun r => halt c b (f r) n := by
  simp only [halt, handle, halter, hx, if_true]; rfl
theorem pays_halter (d : (x : G) → RG x) (m : G → Bool) (b : β) : Pays c c 1 (stopping d (halter m b)) fun _ _ => True := by
  have := pays_stopping (c := c) (c' := c) (j := 1) (g := halter m b) (Low := fun _ _ => True) d fun x t l _ => by
    cases t with
    | zero =>
      rw [halter]; split_ifs
      · trivial
      · exact ⟨by omega, fun _ => ⟨0, Nat.zero_le _, trivial⟩⟩
    | succ t => exact ⟨by omega, fun _ => ⟨0, Nat.zero_le _, trivial⟩⟩
  exact fun x t l _ => (this x t l (by cases t <;> trivial)).imp fun _ _ _ => ⟨0, Nat.zero_le _, trivial⟩
/-- A cut keeps what a reduction keeps, if calls read its own oracles and data alone. -/
theorem Built.halt_own {ν : (z : Z) → PMF (V z)} {fits : T → Prop} {r : T → (x : Q) → Prog Z V (R x)}
    (u : Built (.own ν fits r) o a k n P view F) (d : (x : G) → RG x) (c : G → Bool) (b : β) (l : ℕ) :
    Built (.own ν fits r) o a k n P view fun y => halt c b (F y) l :=
  ((u.below_own (m := 0) (pays_halter d c b) le_rfl (.inl l) trivial (fun r => stopped (fun y _ => .ret y) r.1 r.2)
    fun _ t _ _ => by cases t <;> trivial).mono le_rfl (by omega) fun _ h => h).same fun y => same_handle d _ _ (F y) l
end Quantum
