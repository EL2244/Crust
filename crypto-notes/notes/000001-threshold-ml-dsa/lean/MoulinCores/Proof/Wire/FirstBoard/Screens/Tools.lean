import MoulinCores.Proof.Wire.FirstBoard.Guess
import MoulinCores.Proof.Wire.Locks.Tools
import MoulinCores.Proof.Wire.Pads.Message

/-! # Programs that read some cells only, and programs that read again what they read before -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Screen
open Common Function Classical MoulinCores.Wire.Locks
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : Z → Prop}

/-- Cells that stand keep their values. -/
def Grows (T U : Tab V) : Prop := ∀ z v, T z = some v → U z = some v
theorem Grows.trans {T U W : Tab V} (a : Grows T U) (b : Grows U W) : Grows T W := fun z v e => b z v (a z v e)
theorem grows_update {T : Tab V} {z : Z} {v : V z} (h : ∀ w, T z = some w → v = w) : Grows T (update T z (some v)) := fun y w e => by
  by_cases c : y = z
  · subst c; rw [update_self, h w e]
  · rwa [update_of_ne c]
theorem grows_run (q : Prog Z V α) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) q T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun _ _ a _ hr => (mem_ro ν hr).1 ▸ a.trans (grows_update (mem_ro ν hr).2)) q fun _ _ e => e
theorem off_run {q : Prog Z V α} (hq : Reads P q) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) q T).support, ∀ z, ¬ P z → r.2 z = T z := by
  induction q generalizing T with
  | ret a => intro r hr z _; rw [mem_lawWith_pure.1 hr]
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hq b) T r hr
  | ask y k ih =>
    intro r hr z hz
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [ih b.1 (hq.2 _) b.2 r hr z hz, (mem_ro ν hb).1, update_of_ne (by rintro rfl; exact hz hq.1)]
theorem reads_mono {P' : Z → Prop} {q : Prog Z V α} (hq : Reads P q) (h : ∀ z, P z → P' z) : Reads P' q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hq b)
  | ask y k ih => exact ⟨h _ hq.1, fun v => ih v (hq.2 v)⟩
theorem reads_call {z : Z} (h : P z) : Reads P (call (R := V) z) := ⟨h, fun _ => trivial⟩
theorem reads_sample (μ : PMF α) : Reads P (sample μ : Prog Z V α) := fun _ => trivial
theorem reads_pure (a : α) : Reads P (pure a : Prog Z V α) := trivial
theorem reads_ite {c : Prop} {_ : Decidable c} {q q' : Prog Z V α} (a : Reads P q) (b : Reads P q') : Reads P (if c then q else q') := by
  split_ifs; exacts [a, b]
theorem via_eq {q : Prog Z V α} (hq : Reads P q) {k : (z : Z) → Prog Z V (V z)} (h : ∀ z, P z → k z = call z) : q.via k = q := by
  induction q with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hq b))
  | ask y f ih =>
    have : (Prog.ask y f).via k = k y >>= fun r => (f r).via k := by
      rw [show Prog.ask y f = call y >>= f from rfl, via_bind, via_call]
    rw [this, h y hq.1]
    exact congrArg (Prog.ask y) (funext fun v => ih v (hq.2 v))

/-- A run under a host that is related on the calls of the program. -/
theorem run_on {τ τ' : Type} {h : (z : Z) → τ → PMF (V z × τ)} {h' : (z : Z) → τ' → PMF (V z × τ')} {Rel : τ → τ' → Prop}
    (H : ∀ z s t, P z → Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h z s) (h' z t)) {q : Prog Z V α} (hq : Reads P q)
    {s : τ} {t : τ'} (hs : Rel s t) : Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h q s) (lawWith h' q t) := by
  induction q generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b (hq b) hs
  | ask x k ih =>
    exact coupled_seq (H x s t hq.1 hs) fun r r' e => by have := ih r.1 (hq.2 _) e.2; rwa [e.1] at this ⊢
/-- What a run on cells in `P` does to two tables that agree on `P`. -/
structure Moved (P : Z → Prop) (T U U' : Tab V) : Prop where
  agree : ∀ z, P z → U z = U' z
  off : ∀ z, ¬ P z → U z = T z
  grows : Grows T U
theorem lift {q : Prog Z V α} (hq : Reads P q) {T T' : Tab V} (h : ∀ z, P z → T z = T' z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Moved P T r.2 r'.2) 1 0 (lawWith (ro ν) q T) (lawWith (ro ν) q T') := by
  refine run_on (Rel := Moved P T) (fun z U U' hz k => ?_) hq ⟨h, fun _ _ => rfl, fun _ _ e => e⟩
  rw [Pads.ro_eq, Pads.ro_eq, ← k.agree z hz]
  refine coupled_maps _ fun v hv => ⟨rfl, fun y hy => ?_, fun y hy => ?_, k.grows.trans (grows_update fun w e => ?_)⟩
  · by_cases e : y = z
    · subst e; simp
    · dsimp only; rw [update_of_ne e, update_of_ne e, k.agree y hy]
  · dsimp only; rw [update_of_ne (by rintro rfl; exact hy hz), k.off y hy]
  · rw [e] at hv; simpa using hv
/-- The same, with what the left run has returned. -/
theorem lift' {q : Prog Z V α} (hq : Reads P q) {T T' : Tab V} (h : ∀ z, P z → T z = T' z) {E : α × Tab V → Prop}
    (hE : ∀ r ∈ (lawWith (ro ν) q T).support, E r) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Moved P T r.2 r'.2) ∧ E r) 1 0 (lawWith (ro ν) q T) (lawWith (ro ν) q T') := fun F F' h1 hF => by
  rw [mean_congr _ (g' := fun a => if E a then F a else 0) fun a ha => (if_pos (hE a ha)).symm]
  refine lift hq h _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with e
  exacts [h1 a, zero_le, hF a b ⟨r, e⟩, zero_le]

/-- The program draws nothing itself. -/
def Asks : Prog Z V α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ v, Asks (k v)
theorem Asks.bind {q : Prog Z V α} {f : α → Prog Z V β} (hq : Asks q) (hf : ∀ a, Asks (f a)) : Asks (q >>= f) := by
  induction q with
  | ret a => exact hf a
  | draw l k ih => exact hq.elim
  | ask z k ih => exact fun v => ih v (hq v)
theorem Asks.map {q : Prog Z V α} (f : α → β) (hq : Asks q) : Asks (f <$> q) := hq.bind fun _ => trivial
/-- On each larger table the program returns `a` and reads nothing new. -/
def Gives (ν : (z : Z) → PMF (V z)) (q : Prog Z V α) (a : α) (T : Tab V) : Prop := ∀ U, Grows T U → lawWith (ro ν) q U = .pure (a, U)
theorem Gives.grow {q : Prog Z V α} {a : α} {T U : Tab V} (h : Gives ν q a T) (g : Grows T U) : Gives ν q a U :=
  fun W g' => h W (g.trans g')
theorem gives_run {q : Prog Z V α} (hq : Asks q) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) q T).support, Gives ν q r.1 r.2 := by
  induction q generalizing T with
  | ret a => intro r hr U _; rw [mem_lawWith_pure.1 hr]; rfl
  | draw l k ih => exact hq.elim
  | ask z k ih =>
    intro r hr U g
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have e : U z = some b.1 := g _ _ (grows_run _ _ r hr z b.1 (by rw [(mem_ro ν hb).1, update_self]))
    show (ro ν z U).bind _ = _
    rw [ro_some ν e, PMF.pure_bind]
    exact ih b.1 (hq _) b.2 r hr U g

end MoulinCores.Wire.First.Mid.Screen
