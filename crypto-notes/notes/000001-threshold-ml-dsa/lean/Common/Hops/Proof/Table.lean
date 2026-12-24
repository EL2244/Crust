import Common.Hops.Statement.Layers
import Common.OracleGames.Proof.ReprogramWhole
import Common.OracleGames.Proof.Relabel
/-! # Tables read through maps, in pairs, in halves and whole -/
noncomputable section
namespace Common.Hop.Moment
open Classical Function
variable {Z F β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

theorem unif_redraw {U : F → Type} [Fintype ((f : F) → U f)] [Nonempty ((f : F) → U f)] (f : F) [Fintype (U f)] [Nonempty (U f)]
    (K : ((f : F) → U f) → PMF β) :
    ((unif ((f : F) → U f)).bind fun g => (unif (U f)).bind fun v => K (update g f v)) = (unif ((f : F) → U f)).bind K := by
  let e : U f × ((f : F) → U f) ≃ U f × ((f : F) → U f) :=
    Function.Involutive.toPerm (fun u => (u.2 f, update u.2 f u.1)) fun u => by simp
  rw [PMF.bind_comm, ← Reprogram.unif_prod fun u : U f × ((f : F) → U f) => K (update u.2 f u.1)]
  refine (Reprogram.unif_equiv e fun u => K u.2).trans ?_
  rw [Reprogram.unif_prod]; exact PMF.bind_const _ ((unif ((f : F) → U f)).bind K)
theorem upd_ne {A : Z → Type} {i : DecidableEq Z} {T : (z : Z) → A z} {z y : Z} {v : A z} (h : y ≠ z) :
    @update Z A i T z v y = T y := @update_of_ne _ _ i _ _ h _ _
theorem upd_self {A : Z → Type} {i : DecidableEq Z} {T : (z : Z) → A z} {z : Z} {v : A z} : @update Z A i T z v z = v :=
  @update_self _ _ i _ _ _
/-- T with the values of g at the points of the listed names. -/
def put (e : F → Z) (T : Tab V) (g : (f : F) → V (e f)) : List F → Tab V
  | [] => T
  | f :: l => update (put e T g l) (e f) (some (g f))
variable {e : F → Z} {T : Tab V}
theorem put_off {g : (f : F) → V (e f)} {l : List F} {z : Z} (h : ∀ f ∈ l, e f ≠ z) : put e T g l z = T z := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [put, update_of_ne (h f (by simp)).symm, ih fun f hf => h f (by simp [hf])]
theorem put_on (he : Injective e) {g : (f : F) → V (e f)} {l : List F} {f : F} (h : f ∈ l) : put e T g l (e f) = some (g f) := by
  induction l with
  | nil => simp at h
  | cons f' l ih =>
    by_cases c : f = f'
    · subst c; rw [put, update_self]
    · rw [put, update_of_ne (he.ne c), ih (by simpa [c] using h)]
theorem put_update {g : (f : F) → V (e f)} {l : List F} {f : F} (h : f ∉ l) (v : V (e f)) :
    put e T (update g f v) l = put e T g l := by
  induction l with
  | nil => rfl
  | cons f' l ih => rw [put, put, ih fun c => h (by simp [c]), update_of_ne (by rintro rfl; simp at h)]
/-- A finite class of undrawn points with uniform distributions may be drawn at once. -/
theorem fill_all [Fintype F] [Fintype ((f : F) → V (e f))] [Nonempty ((f : F) → V (e f))] [∀ f, Fintype (V (e f))]
    [∀ f, Nonempty (V (e f))] (he : Injective e) (hν : ∀ f, ν (e f) = unif (V (e f))) (h0 : ∀ f, T (e f) = none)
    (T' : ((f : F) → V (e f)) → Tab V) (yes : ∀ g f, T' g (e f) = some (g f)) (no : ∀ g z, (∀ f, e f ≠ z) → T' g z = T z)
    (p : Prog Z V β) : ((unif ((f : F) → V (e f))).bind fun g => lazy ν p (T' g)) = lazy ν p T := by
  have all (l : List F) (hl : l.Nodup) : ((unif ((f : F) → V (e f))).bind fun g => lazy ν p (put e T g l)) = lazy ν p T := by
    induction l with
    | nil => exact PMF.bind_const _ (lazy ν p T)
    | cons f l ih =>
      obtain ⟨hf, hl⟩ := List.nodup_cons.1 hl
      rw [← unif_redraw f, ← ih hl]
      refine congrArg _ (funext fun g => ?_)
      simp only [put, put_update hf, update_self]
      rw [← hν f]
      exact fill p ((put_off fun f' hf' c => hf (by rw [← he c]; exact hf')).trans (h0 f))
  rw [← all Finset.univ.toList (Finset.nodup_toList _)]
  refine congrArg _ (funext fun g => congrArg _ (funext fun z => ?_))
  by_cases c : ∃ f, e f = z
  · obtain ⟨f, rfl⟩ := c; rw [yes, put_on he (by simp)]
  · rw [no g z fun f h => c ⟨f, h⟩, put_off fun f _ h => c ⟨f, h⟩]

theorem via_renamed {Z' : Type} {V' : Z' → Type} (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (p : Prog Z V β) :
    (p.via fun z => m z <$> call (e z)) = renamed e m p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (e z)) (funext fun v => ih (m z v))

variable {O X : Type} {VO : O → Type} {νO : (z : O) → PMF (VO z)}
section Curry
variable {W : X → Type} {U : (x : X) → W x → Type}
/-- A table of functions, read on pairs. -/
def spread (T : Tab (Two VO fun x => (w : W x) → U x w)) : Tab (Two VO fun c : (x : X) × W x => U c.1 c.2)
  | .inl z => T (.inl z)
  | .inr c => (T (.inr c.1)).map fun f : (w : W c.1) → U c.1 w => f c.2
theorem spread_at {T : Tab (Two VO fun x => (w : W x) → U x w)} {x : X} {o : Option ((w : W x) → U x w)} (h : T (.inr x) = o)
    (w : W x) : spread T (.inr ⟨x, w⟩) = o.map (· w) := by subst h; rfl
theorem lazy_curried [∀ x, Fintype (W x)] [∀ x w, Fintype (U x w)] [∀ x w, Nonempty (U x w)]
    (p : Prog (O ⊕ (x : X) × W x) (Two VO fun c => U c.1 c.2) β) (T : Tab (Two VO fun x => (w : W x) → U x w)) :
    lazy (laws νO fun _ => unif _) (p.via curried) T = lazy (laws νO fun _ => unif _) p (spread T) := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with z | ⟨x, w⟩
    · change lazy _ (.ask (.inl z) fun v => (k v).via curried) T = _
      cases h : T (.inl z) with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some k (T := spread T) h, ih]
      | none =>
        rw [lazy_ask_none _ h, lazy_ask_none k (T := spread T) h]
        refine congrArg _ (funext fun v => (ih v _).trans (congrArg _ (funext fun y => ?_)))
        rcases y with y | y
        · by_cases c : y = z
          · subst c; simp only [spread, upd_self]
          · rw [upd_ne (by simpa using c), spread, spread, upd_ne (by simpa using c)]
        · rw [upd_ne (by simp), spread, spread, upd_ne (by simp)]
    · change lazy _ (.ask (.inr x) fun f => (k (f w)).via curried) T = _
      cases h : T (.inr x) with
      | some f => rw [lazy_ask_some _ h, ih, lazy_ask_some k (T := spread T) (spread_at h w)]
      | none =>
        rw [lazy_ask_none _ h]
        refine Eq.trans ?_ (fill_all (e := fun w : W x => (.inr ⟨x, w⟩ : O ⊕ (x : X) × W x)) (T := spread T)
          (fun a b c => by simpa using c) (fun _ => rfl) (spread_at h)
          (fun f => spread (@update _ _ (fun a b => propDecidable (a = b)) T (.inr x) (some f)))
          (fun f w => spread_at upd_self w) (fun f y c => ?_) _)
        · exact congrArg _ (funext fun f => (ih _ _).trans (lazy_ask_some k
            (T := spread _) (spread_at (o := some f) upd_self w)).symm)
        · rcases y with y | ⟨y, w'⟩
          · rw [spread, spread, upd_ne (by simp)]
          · rw [spread, spread, upd_ne fun c' => ?_]
            obtain rfl : y = x := by simpa using c'
            exact c w' rfl
end Curry
section Halves
variable {Y Y' : X → Type} {μ : (x : X) → PMF (Y x)} {μ' : (x : X) → PMF (Y' x)}
/-- A table of pairs, read as two tables. -/
def halves (T : Tab (Two VO fun x => Y x × Y' x)) : Tab (Two VO (Two Y Y'))
  | .inl z => T (.inl z)
  | .inr (.inl x) => (T (.inr x)).map fun y : Y x × Y' x => y.1
  | .inr (.inr x) => (T (.inr x)).map fun y : Y x × Y' x => y.2
theorem lazy_halved (p : Prog (O ⊕ X) (Two VO fun x => Y x × Y' x) β) (T : Tab (Two VO fun x => Y x × Y' x)) :
    lazy (laws νO (laws μ μ')) (p.via halved) (halves T) =
      lazy (laws νO fun x => (μ x).bind fun y => (μ' x).map (y, ·)) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with z | x
    · cases h : T (.inl z) with
      | some v =>
        exact (lazy_ask_some (V := Two VO (Two Y Y')) (z := .inl z) (T := halves T) _ h).trans ((ih v T).trans (lazy_ask_some k h).symm)
      | none =>
        refine (lazy_ask_none (V := Two VO (Two Y Y')) (z := .inl z) (T := halves T) _ h).trans (Eq.trans ?_ (lazy_ask_none k h).symm)
        refine congrArg _ (funext fun v => Eq.trans (congrArg _ (funext fun y => ?_)) (ih v _))
        rcases y with y | y | y
        · by_cases c : y = z
          · subst c; simp only [halves, upd_self]
          · rw [upd_ne (by simpa using c), halves, halves, upd_ne (by simpa using c)]
        all_goals rw [upd_ne (by simp), halves, halves, upd_ne (by simp)]
    · have l : halves T (.inr (.inl x)) = (T (.inr x)).map fun y : Y x × Y' x => y.1 := rfl
      have r : halves T (.inr (.inr x)) = (T (.inr x)).map fun y : Y x × Y' x => y.2 := rfl
      cases h : T (.inr x) with
      | some v =>
        rw [h] at l r
        exact (lazy_ask_some (V := Two VO (Two Y Y')) (z := .inr (.inl x)) _ l).trans
          ((lazy_ask_some (V := Two VO (Two Y Y')) (z := .inr (.inr x)) _ r).trans ((ih v T).trans (lazy_ask_some k h).symm))
      | none =>
        rw [h] at l r
        refine (lazy_ask_none (V := Two VO (Two Y Y')) (z := .inr (.inl x)) _ l).trans (Eq.trans ?_ (lazy_ask_none k h).symm)
        refine Eq.trans ?_ (PMF.bind_bind (μ x) _ _).symm
        refine congrArg _ (funext fun y => (lazy_ask_none (V := Two VO (Two Y Y')) (z := .inr (.inr x)) _
          ((upd_ne (by simp)).trans r)).trans (Eq.trans ?_ (PMF.bind_map (μ' x) _ _).symm))
        refine congrArg _ (funext fun y' => Eq.trans (congrArg _ (funext fun c => ?_)) (ih (y, y') _))
        rcases c with c | c | c
        · rw [upd_ne (by simp), upd_ne (by simp), halves, halves, upd_ne (by simp)]
        all_goals by_cases d : c = x
        · subst d; rw [upd_ne (by simp), upd_self, halves, upd_self]; rfl
        · rw [upd_ne (by simp), upd_ne (by simpa using d), halves, halves, upd_ne (by simpa using d)]
        · subst d; rw [upd_self, halves, upd_self]; rfl
        · rw [upd_ne (by simpa using d), upd_ne (by simp), halves, halves, upd_ne (by simpa using d)]
end Halves
theorem tables : Tables := by
  refine ⟨fun Z Z' β V V' ν ν' e m p he hm => ?_, fun O X β VO νO W U _ _ _ p => ?_, fun O X β VO νO Y Y' μ μ' p => ?_,
    fun Z F Y β _ _ _ e p he => ?_⟩
  · rw [via_renamed]; exact lazy_renamed he hm p _ _ fun _ => rfl
  · rw [lazy_curried]; congr 1; funext y; rcases y with y | y <;> rfl
  · rw [← lazy_halved]; congr 1; funext y; rcases y with y | y | y <;> rfl
  · refine (fill_all (V := fun _ => Y) he (fun _ => rfl) (fun _ => rfl) _ (fun g f => ?_) (fun g z c => ?_) p).symm
    · have : ∃ f', e f' = e f := ⟨f, rfl⟩
      rw [dif_pos this, he this.choose_spec]
    · exact dif_neg fun ⟨f, h⟩ => c f h
end Common.Hop.Moment
