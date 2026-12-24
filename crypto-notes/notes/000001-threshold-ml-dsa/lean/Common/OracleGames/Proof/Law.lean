import Common.OracleGames.Statement.Probe
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # A library on lazy: the last table, binds, fills, extra calls and programs with no draw -/
noncomputable section
namespace Common
open Classical Function
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- lazy, with the last table. -/
def lazyT : Prog Z V α → Tab V → PMF (α × Tab V)
  | .ret a, T => .pure (a, T)
  | .draw p k, T => p.bind fun b => lazyT (k b) T
  | .ask z k, T => match T z with
    | some v => lazyT (k v) T
    | none => (ν z).bind fun v => lazyT (k v) (update T z (some v))
/-- T' holds every value of T. -/
def Ext (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
/-- g holds every value of T. -/
def Agrees (T : Tab V) (g : (z : Z) → V z) : Prop := ∀ z v, T z = some v → g z = v

include ν in
theorem exists_agrees (T : Tab V) : ∃ g : (z : Z) → V z, Agrees T g :=
  ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v h => by simp [h]⟩
variable {ν}
theorem Ext.refl (T : Tab V) : Ext T T := fun _ _ h => h
theorem Ext.trans {T T' T'' : Tab V} (h : Ext T T') (h' : Ext T' T'') : Ext T T'' := fun z v e => h' z v (h z v e)
theorem Ext.agrees {T T' : Tab V} {g : (z : Z) → V z} (h : Ext T T') (h' : Agrees T' g) : Agrees T g :=
  fun z v e => h' z v (h z v e)
theorem ext_update {T : Tab V} {z : Z} (h : T z = none) (v : V z) : Ext T (update T z (some v)) := fun z' v' e => by
  by_cases hz : z' = z
  · subst hz; simp [h] at e
  · rw [update_of_ne hz, e]
theorem lazy_ret (a : α) (T : Tab V) : lazy ν (.ret a) T = .pure a := rfl
theorem lazy_pure (a : α) (T : Tab V) : lazy ν (pure a) T = .pure a := rfl
theorem lazy_draw {γ : Type} (p : PMF γ) (k : γ → Prog Z V α) (T : Tab V) :
    lazy ν (.draw p k) T = p.bind fun b => lazy ν (k b) T := rfl
theorem lazy_ask_some {z : Z} {v : V z} (k : V z → Prog Z V α) {T : Tab V} (h : T z = some v) :
    lazy ν (.ask z k) T = lazy ν (k v) T := by rw [lazy, h]
theorem lazy_ask_none {z : Z} (k : V z → Prog Z V α) {T : Tab V} (h : T z = none) :
    lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by rw [lazy, h]
theorem lazyT_ret (a : α) (T : Tab V) : lazyT ν (.ret a) T = .pure (a, T) := rfl
theorem lazyT_pure (a : α) (T : Tab V) : lazyT ν (pure a) T = .pure (a, T) := rfl
theorem lazyT_draw {γ : Type} (p : PMF γ) (k : γ → Prog Z V α) (T : Tab V) :
    lazyT ν (.draw p k) T = p.bind fun b => lazyT ν (k b) T := rfl
theorem lazyT_ask_some {z : Z} {v : V z} (k : V z → Prog Z V α) {T : Tab V} (h : T z = some v) :
    lazyT ν (.ask z k) T = lazyT ν (k v) T := by rw [lazyT, h]
theorem lazyT_ask_none {z : Z} (k : V z → Prog Z V α) {T : Tab V} (h : T z = none) :
    lazyT ν (.ask z k) T = (ν z).bind fun v => lazyT ν (k v) (update T z (some v)) := by rw [lazyT, h]
theorem lazy_eq_map (p : Prog Z V α) (T : Tab V) : lazy ν p T = (lazyT ν p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => simp [lazy_ret, lazyT_ret, PMF.pure_map]
  | draw p k ih => simp only [lazy_draw, lazyT_draw, PMF.map_bind, ih]
  | ask z k ih =>
    cases h : T z with
    | some v => rw [lazy_ask_some k h, lazyT_ask_some k h, ih]
    | none => simp only [lazy_ask_none k h, lazyT_ask_none k h, PMF.map_bind, ih]
theorem lazyT_bind (p : Prog Z V α) (f : α → Prog Z V β) (T : Tab V) :
    lazyT ν (p >>= f) T = (lazyT ν p T).bind fun r => lazyT ν (f r.1) r.2 := by
  show lazyT ν (p.bind f) T = _
  induction p generalizing T with
  | ret a => simp [Prog.bind, lazyT_ret]
  | draw p k ih => simp only [Prog.bind, lazyT_draw, PMF.bind_bind, ih]
  | ask z k ih =>
    cases h : T z with
    | some v => rw [Prog.bind, lazyT_ask_some _ h, lazyT_ask_some k h, ih]
    | none => simp only [Prog.bind, lazyT_ask_none _ h, PMF.bind_bind, ih]
theorem lazy_bind (p : Prog Z V α) (f : α → Prog Z V β) (T : Tab V) :
    lazy ν (p >>= f) T = (lazyT ν p T).bind fun r => lazy ν (f r.1) r.2 := by
  simp only [lazy_eq_map, lazyT_bind, PMF.map_bind]
theorem map_eq_bind (f : α → β) (p : Prog Z V α) : f <$> p = p >>= fun a => pure (f a) := rfl
theorem lazyT_map (f : α → β) (p : Prog Z V α) (T : Tab V) :
    lazyT ν (f <$> p) T = (lazyT ν p T).map fun r => (f r.1, r.2) := by
  rw [map_eq_bind, lazyT_bind]; rfl
theorem lazy_map (f : α → β) (p : Prog Z V α) (T : Tab V) : lazy ν (f <$> p) T = (lazy ν p T).map f := by
  rw [lazy_eq_map, lazyT_map, lazy_eq_map, PMF.map_comp, PMF.map_comp]; rfl
/-- A value drawn by ν z and put at an undrawn z keeps the law. -/
theorem fill (p : Prog Z V α) {T : Tab V} {z : Z} (h : T z = none) :
    (ν z).bind (fun v => lazy ν p (update T z (some v))) = lazy ν p T := by
  induction p generalizing T with
  | ret a => simp [lazy_ret]
  | draw p k ih => simp only [lazy_draw]; rw [PMF.bind_comm]; simp only [ih _ h]
  | ask z' k ih =>
    by_cases hz : z' = z
    · subst hz
      rw [lazy_ask_none k h]
      exact congrArg _ (funext fun v => lazy_ask_some k (update_self ..))
    · cases h' : T z' with
      | some v' =>
        rw [lazy_ask_some k h', ← ih v' h]
        exact congrArg _ (funext fun v => lazy_ask_some k (by rw [update_of_ne hz, h']))
      | none =>
        have e (v : V z) : lazy ν (.ask z' k) (update T z (some v)) =
            (ν z').bind fun v' => lazy ν (k v') (update (update T z' (some v')) z (some v)) := by
          rw [lazy_ask_none k (by rw [update_of_ne hz, h'])]
          exact congrArg _ (funext fun v' => by rw [update_comm (Ne.symm hz)])
        simp only [e]
        rw [PMF.bind_comm, lazy_ask_none k h']
        exact congrArg _ (funext fun v' => ih v' (by rw [update_of_ne (Ne.symm hz), h]))
/-- A program whose result is dropped keeps the law. -/
theorem extra (t : Prog Z V β) (p : Prog Z V α) (T : Tab V) : lazy ν (t >>= fun _ => p) T = lazy ν p T := by
  show lazy ν (t.bind fun _ => p) T = _
  induction t generalizing T with
  | ret a => rfl
  | draw q k ih => simp only [Prog.bind, lazy_draw, ih, PMF.bind_const]
  | ask z k ih =>
    cases h : T z with
    | some v => rw [Prog.bind, lazy_ask_some _ h, ih]
    | none => simp only [Prog.bind, lazy_ask_none _ h, ih, fill p h]
/-- extra, on the paths of t. -/
theorem extraT (t : Prog Z V β) (p : Prog Z V α) (T : Tab V) :
    ((lazyT ν t T).bind fun r => lazy ν p r.2) = lazy ν p T := by rw [← extra t p T, lazy_bind]
theorem grows (p : Prog Z V α) (T : Tab V) : ∀ r ∈ (lazyT ν p T).support, Ext T r.2 := by
  induction p generalizing T with
  | ret a => intro r hr; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; exact Ext.refl T
  | draw q k ih =>
    intro r hr; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b T r hb
  | ask z k ih =>
    intro r hr
    cases h : T z with
    | some v => rw [lazyT_ask_some k h] at hr; exact ih v T r hr
    | none =>
      rw [lazyT_ask_none k h, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr; exact (ext_update h v).trans (ih v _ r hv)
/-- A path through a call of z goes on from a table that holds the answer. -/
theorem path_ask {z : Z} {k : V z → Prog Z V α} {T : Tab V} {r : α × Tab V} (hr : r ∈ (lazyT ν (.ask z k) T).support) :
    ∃ v T₁, T₁ z = some v ∧ Ext T T₁ ∧ r ∈ (lazyT ν (k v) T₁).support := by
  cases h : T z with
  | some v => exact ⟨v, T, h, Ext.refl T, by rwa [lazyT_ask_some k h] at hr⟩
  | none =>
    rw [lazyT_ask_none k h, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hv⟩ := hr; exact ⟨v, _, update_self .., ext_update h v, hv⟩
/-- A program with no draw that returned a with the last table T' returns a at once on each extension of T'. -/
theorem again {t : Prog Z V α} (ht : NoDraw t) {T : Tab V} {r : α × Tab V} (hr : r ∈ (lazyT ν t T).support)
    {T' : Tab V} (hT : Ext r.2 T') : lazyT ν t T' = .pure (r.1, T') := by
  induction t generalizing T with
  | ret a => rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; rfl
  | draw q k ih => exact ht.elim
  | ask z k ih =>
    obtain ⟨v, T₁, h₁, -, hv⟩ := path_ask hr
    rw [lazyT_ask_some k (hT z v (grows _ _ r hv z v h₁))]
    exact ih v (ht v) hv
theorem fixed_of_path {t : Prog Z V α} (ht : NoDraw t) {T : Tab V} {r : α × Tab V} (hr : r ∈ (lazyT ν t T).support)
    {g : (z : Z) → V z} (hg : Agrees r.2 g) : fixed g t = .pure r.1 := by
  induction t generalizing T with
  | ret a => rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; rfl
  | draw q k ih => exact ht.elim
  | ask z k ih =>
    obtain ⟨v, T₁, h₁, -, hv⟩ := path_ask hr
    rw [fixed, hg z v (grows _ _ r hv z v h₁)]
    exact ih v (ht v) hv
theorem leaves_of_path {P : α → Prop} {t : Prog Z V α} (ht : Leaves P t) {T : Tab V} :
    ∀ r ∈ (lazyT ν t T).support, P r.1 := by
  induction t generalizing T with
  | ret a => intro r hr; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; exact ht
  | draw q k ih =>
    intro r hr; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b (ht b) r hb
  | ask z k ih => intro r hr; obtain ⟨v, T₁, -, -, hv⟩ := path_ask hr; exact ih v (ht v) r hv
/-- Two binds agree if their continuations agree on the support. -/
theorem bind_congr_on {p : PMF α} {f f' : α → PMF β} (h : ∀ a ∈ p.support, f a = f' a) : p.bind f = p.bind f' := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
/-- Two programs with no draw that agree on each g that extends T may be swapped before a continuation. -/
theorem swap {t t' : Prog Z V α} (ht : NoDraw t) (ht' : NoDraw t') {T : Tab V}
    (h : ∀ g, Agrees T g → fixed g t = fixed g t') (K : α → Prog Z V β) :
    lazy ν (t >>= K) T = lazy ν (t' >>= K) T := by
  rw [← extraT t' (t >>= K) T, lazy_bind t']
  refine bind_congr_on fun r' hr' => ?_
  rw [lazy_bind, ← extraT t (K r'.1) r'.2]
  refine bind_congr_on fun r hr => ?_
  obtain ⟨g, hg⟩ := exists_agrees ν r.2
  have g' : Agrees r'.2 g := (grows _ _ r hr).agrees hg
  have e := h g ((grows _ _ r' hr').agrees g')
  rw [fixed_of_path ht hr hg, fixed_of_path ht' hr' g'] at e
  have : r.1 = r'.1 := by
    have := congrArg PMF.support e
    simpa using this
  rw [this]
end Common
