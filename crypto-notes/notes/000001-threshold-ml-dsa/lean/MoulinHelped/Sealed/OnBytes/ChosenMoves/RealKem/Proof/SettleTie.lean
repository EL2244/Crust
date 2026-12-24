import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.SettleGame
import MoulinHelped.Sealed.OnBytes.Proof.Eight
import MoulinHelped.Sealed.OnBytes.Proof.SettleTie
import Common.Ladder.Proof.Merge
/-! # Cells that the game reads once, against its own draws -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open MoulinHelped.Sealed.OnBytes.Settle (Shows shows_party modeX tabling moved Draws owned rest Exit reply_cases Settled settled avg_turn Lanes mixed)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β α' β' : Type}

abbrev Pt (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
abbrev cl (c : Cell G) : Pt G := .inl (.inl c)
abbrev ex (c : Extra G) : Pt G := .inl (.inr c)
theorem cl_inj {c c' : Cell G} (h : cl c = cl c') : c = c' := Sum.inl.inj (Sum.inl.inj h)
abbrev Tb (G : Setup) := Tab (Below G)
abbrev run' (p : Low G Bool) (T : Tb G) : ℝ≥0∞ := lazy (RealKem.belowLaw G) p T true
/-- The table of the left side, with the distributions of the values that are not drawn yet. -/
structure Lt (G : Setup) where (ν : (z : Pt G) → PMF (Below G z)) (T : Tb G)
instance : CoeFun (Lt G) fun _ => Tb G := ⟨(·.T)⟩
abbrev runL (p : Low G Bool) (T : Lt G) : ℝ≥0∞ := lazy T.ν p T.T true
abbrev Lt.put (T : Lt G) (z) (v : Below G z) : Lt G := ⟨T.ν, Linking.Guess.put T.T z v⟩
theorem lazy_law {Z : Type} {V : Z → Type} {ν ν' : (z : Z) → PMF (V z)} (p : Prog Z V α) :
    ∀ T : Tab V, (∀ z, T z = none → ν z = ν' z) → lazy ν p T = lazy ν' p T := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun T h => congrArg q.bind (funext fun b => ih b T h)
  | ask z k ih =>
    intro T h
    rcases c : T z with _ | y
    · rw [lazy_ask_none k c, lazy_ask_none k c, h z c]
      refine congrArg _ (funext fun y => ih y _ fun x e => h x ?_)
      by_cases u : x = z
      · subst u; exact c
      · rwa [update_of_ne u] at e
    · rw [lazy_ask_some k c, lazy_ask_some k c]; exact ih y T h
/-- Two programs in step, from tables that meet P to results and tables that meet Q. -/
def Sim (P : Lt G → Tb G → Prop) (p : Low G α) (p' : Low G β) (Q : α → β → Lt G → Tb G → Prop) : Prop :=
  ∀ T T' (W : α → Low G Bool) (W' : β → Low G Bool), P T T' → (∀ a b T T', Q a b T T' → runL (W a) T ≤ run' (W' b) T') →
    runL (p >>= W) T ≤ run' (p' >>= W') T'
variable {P P' : Lt G → Tb G → Prop} {Q Q' : α → β → Lt G → Tb G → Prop}
theorem Sim.ret {a : α} {b : β} (h : ∀ T T', P T T' → Q a b T T') : Sim P (pure a) (pure b) Q := fun T T' _ _ u v => v a b T T' (h _ _ u)
theorem Sim.bind {p : Low G α} {p' : Low G β} {f : α → Low G α'} {f' : β → Low G β'} {R : α' → β' → Lt G → Tb G → Prop} (h : Sim P p p' Q)
    (h' : ∀ a b, Sim (Q a b) (f a) (f' b) R) : Sim P (p >>= f) (p' >>= f') R := fun T T' W W' u v => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact h T T' _ _ u fun a b T T' q => h' a b T T' W W' q v
theorem Sim.mono {p : Low G α} {p' : Low G β} (h : Sim P p p' Q) (u : ∀ T T', P' T T' → P T T') (v : ∀ a b T T', Q a b T T' → Q' a b T T') :
    Sim P' p p' Q' := fun T T' W W' x y => h T T' W W' (u _ _ x) fun a b T T' q => y a b T T' (v _ _ _ _ q)
theorem Sim.map {p : Low G α} {p' : Low G β} {R : α' → β' → Lt G → Tb G → Prop} (f : α → α') (f' : β → β')
    (h : Sim P p p' fun a b => R (f a) (f' b)) : Sim P (f <$> p) (f' <$> p') R := h.bind fun _ _ => .ret fun _ _ u => u
theorem Sim.of {p : Low G α} {p' : Low G β} (h : ∀ T T', P T T' → Sim (fun S S' => S = T ∧ S' = T') p p' Q) : Sim P p p' Q :=
  fun T T' W W' u v => h T T' u T T' W W' ⟨rfl, rfl⟩ v
/-- The program asks at points that meet ok alone. -/
def Asks (ok : Pt G → Prop) : Low G α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Asks ok (k b) | .ask z k => ok z ∧ ∀ y, Asks ok (k y)
theorem Asks.bind {ok} {p : Low G α} {f : α → Low G β} (h : Asks ok p) (h' : ∀ a, Asks ok (f a)) : Asks ok (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem asks_down {ok} (h : ∀ z, ok (.inr z)) (p : X α) : Asks ok (down p : Low G α) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨h x, ih⟩
theorem ends_down {E : α → Prop} {p : X α} (h : OnBytes.Settle.Ends E p) : OnBytes.Settle.Ends E (down p : Low G α) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem asked_known {T : Tb G} {z} {k : Below G z → Low G Bool} {y} (c : T z = some y) : run' (.ask z k) T = run' (k y) T :=
  congrArg (· true) (lazy_ask_some _ c)
theorem asked_left {T : Lt G} {z} {k : Below G z → Low G Bool} {y} (c : T z = some y) : runL (.ask z k) T = runL (k y) T :=
  congrArg (· true) (lazy_ask_some _ c)
theorem avg_then {A B : Type} (p : PMF A) (f : A → PMF B) (F : B → ℝ≥0∞) : avg (p >>= f) F = avg p fun a => avg (f a) F := avg_bind ..
theorem Sim.same {ok} (keep : ∀ z T T' v, ok z → P T T' → T z = T' z ∧ T.ν z = RealKem.belowLaw G z ∧ P (T.put z v) (put T' z v)) {E : α → Prop} {p : Low G α}
    (h : Asks ok p) (e : OnBytes.Settle.Ends E p) : Sim P p p fun a b T T' => a = b ∧ E a ∧ P T T' := by
  induction p with
  | ret a => exact .ret fun _ _ u => ⟨rfl, e, u⟩
  | draw q k ih =>
    intro T T' W W' u v
    exact (lazy_drawn _ _ _).trans_le ((avg_le_avg fun b _ => ih b (h b) (e b) T T' W W' u v).trans (lazy_drawn _ _ _).ge)
  | ask z k ih =>
    intro T T' W W' u v
    rcases c : T z with _ | y
    · have c' := (keep z T T' (RealKem.belowLaw G z).support_nonempty.some h.1 u).1.symm.trans c
      refine (lazy_new _ c).trans_le (le_trans ?_ (lazy_new _ c').ge)
      rw [(keep z T T' (RealKem.belowLaw G z).support_nonempty.some h.1 u).2.1]
      exact avg_le_avg fun y _ => ih y (h.2 y) (e y) _ _ W W' (keep z T T' y h.1 u).2.2 v
    · have c' := (keep z T T' y h.1 u).1.symm.trans c
      exact (asked_left (k := fun y => k y >>= W) c).trans_le ((ih y (h.2 y) (e y) _ _ W W' u v).trans (asked_known (k := fun y => k y >>= W') c').ge)
/-- At the table T the program gives a and draws nothing. -/
def Gives (T : Lt G) (p : Low G α) (a : α) : Prop := ∀ W : α → Low G Bool, runL (p >>= W) T = runL (W a) T
theorem gives_look {T : Lt G} {c : Cell G} {v} (h : T (cl c) = some v) : Gives T (look c) v := fun W => asked_left (z := cl c) (k := W) h
theorem gives_peek {T : Lt G} {c : Extra G} {v} (h : T (ex c) = some v) : Gives T (peek c) v := fun W => asked_left (z := ex c) (k := W) h
theorem gives_each {T : Lt G} {n : ℕ} {f : Fin n → Low G α} {v : Fin n → α} (h : ∀ i, Gives T (f i) (v i)) : Gives T (each n f) v := by
  induction n with
  | zero => exact fun W => congrArg (fun x => runL (W x) T) (Subsingleton.elim ..)
  | succ n ih =>
    intro W
    simp only [each, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rw [h 0, ih fun i => h i.succ]
    exact congrArg (fun x => runL (W x) T) (Fin.cons_self_tail v)
theorem Sim.gives {p : Low G α} {a : α} {b : β} (h : ∀ T T', P T T' → Gives T p a ∧ Q a b T T') : Sim P p (pure b) Q :=
  fun T T' W _ u v => ((h T T' u).1 W).trans_le (v a b T T' (h T T' u).2)
theorem up_each {n : ℕ} (f : Fin n → Cells G α) : up (each n f) = each n fun i => up (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, up, Common.via_bind] at ih ⊢; exact congrArg _ (funext fun _ => by rw [ih]; rfl)
theorem up_map (f : α → β) (p : Cells G α) : up (f <$> p) = f <$> up p := by
  rw [← bind_pure_comp, up, Common.via_bind, ← bind_pure_comp]; rfl
/-- Uniform streams among those that give the dither d. -/
abbrev fibre (i : Party G) (d : Pair) : PMF Eight := given (unif Eight) (ditherAt i · = d)
/-- A read of which the dither alone is used draws the dither, and leaves the streams for later. -/
theorem fresh_one (x : Sown G) (salt c) (T : Lt G) (K : Pair → Low G Bool) (no : T (cl (.dither x salt c)) = none)
    (law : T.ν (cl (.dither x salt c)) = unif Eight) : runL ((ditherAt x.i <$> look (.dither x salt c)) >>= K) T =
      avg (dither (G.roundingRow (G.committee x.i))) fun d => runL (K d) ⟨update T.ν (cl (.dither x salt c)) (fibre x.i d), T.T⟩ := by
  refine (lazy_new (ν := T.ν) (z := cl (Cell.dither x salt c)) (fun s => K (ditherAt x.i s)) no).trans ?_
  rw [law, ← ditherAt_law]
  refine (congrArg (avg · _) (Ladder.map_bind_given (unif Eight) (ditherAt x.i)).symm).trans ((avg_bind ..).trans ?_)
  have one (d) (m : d ∈ ((unif Eight).map (ditherAt x.i)).support) :
      avg (fibre x.i d) (fun s => lazy T.ν (K (ditherAt x.i s)) (put T.T (cl (.dither x salt c)) s) true) =
        runL (K d) ⟨update T.ν (cl (.dither x salt c)) (fibre x.i d), T.T⟩ := by
    have e (s) (ms : s ∈ (fibre x.i d).support) : lazy T.ν (K (ditherAt x.i s)) (put T.T (cl (.dither x salt c)) s) true =
        lazy (update T.ν (cl (.dither x salt c)) (fibre x.i d)) (K d) (put T.T (cl (.dither x salt c)) s) true := by
      rw [Ladder.given_spec _ _ m ms]
      refine congrArg (· true) (lazy_law (ν := T.ν) (ν' := update T.ν (cl (.dither x salt c)) (fibre x.i d)) _ _ fun z u => ?_)
      rw [update_of_ne fun k => by subst k; rw [put_self] at u; cases u]
    refine Eq.trans ?_ (fill_true (ν := update T.ν (cl (.dither x salt c)) (fibre x.i d)) (K d) no)
    rw [update_self]
    exact le_antisymm (avg_le_avg fun s ms => (e s ms).le) (avg_le_avg fun s ms => (e s ms).ge)
  exact le_antisymm (avg_le_avg fun d m => (one d m).le) (avg_le_avg fun d m => (one d m).ge)
theorem fresh_dithers (x : Sown G) (salt : Dig) (n : ℕ) : ∀ (g : Fin n → Fin 64) (T : Lt G) (W : (Fin n → Pair) → Low G Bool) (F : (Fin n → Pair) → ℝ≥0∞),
    Injective g → (∀ i, T (cl (.dither x salt (g i))) = none ∧ T.ν (cl (.dither x salt (g i))) = unif Eight) →
    (∀ v ν, (∀ i, ν (cl (.dither x salt (g i))) = fibre x.i (v i)) → (∀ z, (∀ i, z ≠ cl (.dither x salt (g i))) → ν z = T.ν z) → runL (W v) ⟨ν, T.T⟩ ≤ F v) →
    runL (each n (fun i => ditherAt x.i <$> look (.dither x salt (g i))) >>= W) T ≤ avg (each n fun _ => dither (G.roundingRow (G.committee x.i))) F := by
  induction n with
  | zero => exact fun g T W F _ _ h => (h _ T.ν nofun fun _ _ => rfl).trans (Eq.ge (avg_pure ..))
  | succ n ih =>
    intro g T W F inj no h
    simp only [each, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine (fresh_one x salt (g 0) T _ (no 0).1 (no 0).2).trans_le (le_of_le_of_eq (avg_le_avg fun a _ => ?_) (avg_then ..).symm)
    have ne (i : Fin n) : (cl (Cell.dither x salt (g i.succ)) : Pt G) ≠ cl (.dither x salt (g 0)) := fun e =>
      Fin.succ_ne_zero i (inj (Cell.dither.inj (cl_inj e)).2.2)
    refine (ih (fun i => g i.succ) ⟨update T.ν (cl (.dither x salt (g 0))) (fibre x.i a), T.T⟩ (fun v => W (Fin.cons a v)) (fun v => F (Fin.cons a v)) (fun _ _ e => Fin.succ_injective _ (inj e))
      (fun i => ⟨(no _).1, (update_of_ne (ne i) ..).trans (no _).2⟩) fun v ν e₁ e₂ => h _ ν (fun i => ?_) fun z u => ?_).trans (le_of_eq ?_)
    · refine Fin.cases ?_ e₁ i
      exact (e₂ _ fun i => (ne i).symm).trans (update_self ..)
    · exact (e₂ z fun i => u _).trans (update_of_ne (u 0) ..)
    · exact ((avg_then ..).trans (congrArg _ (funext fun v => avg_pure ..))).symm
theorem fill_pairs {Y : Type} [Fintype Y] [Nonempty Y] [Fintype (Party G → Party G → Y)] (c : Party G → Party G → Cell G) (m : ∀ a b, Y → (c a b).Ans)
    (law : ∀ a b, (unif Y).map (m a b) = (c a b).law) (inj : ∀ a b a' b', c a b = c a' b' → (a, b) = (a', b')) (ν : (z : Pt G) → PMF (Below G z))
    (lw : ∀ a b, ν (cl (c a b)) = (c a b).law) (T : Tb G) (no : ∀ a b, T (cl (c a b)) = none) :
    ∃ f : (Party G → Party G → Y) → Tb G, (∀ x a b, f x (cl (c a b)) = some (m a b (x a b))) ∧ (∀ x z, (∀ a b, z ≠ cl (c a b)) → f x z = T z) ∧
      ∀ p, runL p ⟨ν, T⟩ = avg (unif (Party G → Party G → Y)) fun x => runL p ⟨ν, f x⟩ := by
  let e (p : Party G × Party G) : Pt G := cl (c p.1 p.2)
  have inj' : Injective e := fun ⟨_, _⟩ ⟨_, _⟩ u => inj _ _ _ _ (cl_inj u)
  refine ⟨fun x => puts e (fun p (x : Party G → Party G → Y) => m p.1 p.2 (x p.1 p.2)) T x Finset.univ.toList,
    fun x a b => puts_at inj' (Finset.mem_toList.2 (Finset.mem_univ (a, b))), fun x z u => puts_off fun p _ c => u _ _ c.symm, fun p => ?_⟩
  refine (fill_all (ν := ν) (X := Party G → Party G → Y) (Y := Y) (e := e) (l := Finset.univ.toList) inj' (fun p τ => τ p.1 p.2)
    (fun p τ y => update τ p.1 (update (τ p.1) p.2 y)) (fun p y => m p.1 p.2 y) (fun _ _ => rfl) (fun p => (law p.1 p.2).trans (lw p.1 p.2).symm)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun p p' τ y n => ?_) _ (Finset.nodup_toList _) fun p _ => no ..).symm
  by_cases c : p'.1 = p.1
  · rw [c, update_self, update_of_ne fun u => n (Prod.ext c u)]
  · rw [update_of_ne c]
theorem fresh_table (rid : Dig) (T : Lt G) (T' : Tb G) (W W' : Table G → Low G Bool) (no : ∀ a b, T (cl (.streams rid a b)) = none)
    (no₁ : ∀ a b, T (cl (.lane rid (a, b))) = none) (no₂ : ∀ a b, T' (cl (.spare rid a b)) = none)
    (lw : ∀ z, (∀ x salt c, z ≠ cl (.dither x salt c)) → T.ν z = RealKem.belowLaw G z)
    (h : ∀ τ (σ : Lanes G) (T₁ T₁' : Tb G), (∀ a b, T₁ (cl (.streams rid a b)) = some (mixed a b (τ a b) (σ a b))) →
      (∀ z, (∀ a b, z ≠ cl (.streams rid a b)) → (∀ a b, z ≠ cl (.lane rid (a, b))) → T₁ z = T z) →
      (∀ a b, T₁' (cl (.spare rid a b)) = some (σ a b)) → (∀ z, (∀ a b, z ≠ cl (.spare rid a b)) → T₁' z = T' z) → runL (W τ) ⟨T.ν, T₁⟩ ≤ run' (W' τ) T₁') :
    runL (each G.n (fun a => each G.n fun b => look (.streams rid a b) >>= fun y =>
      if a < b then update y .online <$> look (.lane rid (a, b)) else pure y) >>= W) T ≤ avg (unif (Table G)) fun τ => run' (W' τ) T' := by
  obtain ⟨f, f₁, f₂, f₃⟩ := fill_pairs (Y := PairStreams) (fun a b => .streams rid a b) (fun _ _ y => y) (fun _ _ => PMF.map_id _)
    (fun _ _ _ _ e => by cases e; rfl) T.ν (fun _ _ => lw _ nofun) T.T no
  obtain ⟨g', g₁', g₂', g₃'⟩ := fill_pairs (Y := Lane) (fun a b => .spare rid a b) (fun _ _ y => y) (fun _ _ => PMF.map_id _)
    (fun _ _ _ _ e => by cases e; rfl) (RealKem.belowLaw G) (fun _ _ => rfl) T' no₂
  have step (s : Table G) := fill_pairs (Y := Lane) (fun a b => .lane rid (a, b)) (fun _ _ y => y) (fun _ _ => PMF.map_id _)
    (fun _ _ _ _ e => by cases e; rfl) T.ν (fun _ _ => lw _ nofun) (f s) fun a b => (f₂ s _ (by intros; intro k; cases k)).trans (no₁ a b)
  choose g g₁ g₂ g₃ using step
  let e (x : Table G × Lanes G) : Table G × Lanes G :=
    (fun a b => mixed a b (x.1 a b) (x.2 a b), fun a b => if a < b then x.1 a b .online else x.2 a b)
  have inv : Involutive e := fun x => Prod.ext (funext fun a => funext fun b => by by_cases c : a < b <;> simp [e, mixed, c])
    (funext fun a => funext fun b => by by_cases c : a < b <;> simp [e, mixed, c])
  refine (f₃ _).trans_le ?_
  rw [show (fun τ => run' (W' τ) T') = fun τ => avg (unif (Lanes G)) fun σ => run' (W' τ) (g' σ) from funext fun τ => g₃' _, avg_turn e inv]
  refine avg_le_avg fun s _ => ?_
  rw [g₃ s]
  refine avg_le_avg fun y _ => ?_
  have st (a b) : g s y (cl (.streams rid a b)) = some (s a b) := (g₂ s y _ (by intros; intro k; cases k)).trans (f₁ s a b)
  refine (gives_each (T := ⟨T.ν, g s y⟩) (v := (e (s, y)).1) (fun a => gives_each (v := (e (s, y)).1 a) fun b W => ?_) W).trans_le
    (h _ _ _ _ (fun a b => (st a b).trans (congrArg some ?_)) (fun z u v => (g₂ s y z v).trans (f₂ s z u)) (g₁' _) (g₂' _))
  · rw [LawfulMonad.bind_assoc, gives_look (T := ⟨T.ν, g s y⟩) (st a b)]
    by_cases c : a < b
    · rw [if_pos c, bind_map_left, gives_look (T := ⟨T.ν, g s y⟩) (g₁ s y a b)]; simp only [e, mixed, if_pos c]
    · rw [if_neg c]; simp only [e, mixed, if_neg c]; rfl
  · exact (congrFun (congrFun (congrArg Prod.fst (inv (s, y))) a) b).symm

theorem fresh_flow (rid : Dig) (T : Lt G) (W : Table G → Low G Bool) (F : Table G → ℝ≥0∞) (no : ∀ a b, T (ex (.flow rid a b)) = none)
    (law : ∀ a b, T.ν (ex (.flow rid a b)) = RealKem.belowLaw G (ex (.flow rid a b)))
    (h : ∀ τ (T₁ : Tb G), (∀ a b, T₁ (ex (.flow rid a b)) = some (τ a b)) → (∀ z, (∀ a b, z ≠ ex (.flow rid a b)) → T₁ z = T z) →
      runL (W τ) ⟨T.ν, T₁⟩ ≤ F τ) :
    runL (each G.n (fun a => each G.n fun b => peek (.flow rid a b)) >>= W) T ≤ avg (unif (Table G)) F := by
  let e (p : Party G × Party G) : Pt G := ex (.flow rid p.1 p.2)
  have inj : Injective e := fun ⟨_, _⟩ ⟨_, _⟩ u => by cases u; rfl
  refine (fill_all (ν := T.ν) (X := Table G) (Y := PairStreams) (e := e) (m := fun p τ => τ p.1 p.2) (l := Finset.univ.toList) inj (fun p τ => τ p.1 p.2)
    (fun p τ y => update τ p.1 (update (τ p.1) p.2 y)) (fun _ y => y) (fun _ _ => rfl) (fun p => (PMF.map_id _).trans (law p.1 p.2).symm)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun p p' τ y n => ?_) _ (Finset.nodup_toList _) fun p _ => no ..).ge.trans (avg_le_avg fun τ _ => ?_)
  · by_cases c : p'.1 = p.1
    · rw [c, update_self, update_of_ne fun u => n (Prod.ext c u)]
    · rw [update_of_ne c]
  have at' (a b) := puts_at (m := fun p (τ : Table G) => τ p.1 p.2) (T := T.T) (x := τ) inj (Finset.mem_toList.2 (Finset.mem_univ (a, b)))
  exact (gives_each (T := ⟨T.ν, _⟩) (v := τ) (fun a => gives_each (v := τ a) fun b => gives_peek (c := .flow rid a b) (at' a b)) W).trans_le
    (h τ _ at' fun z u => puts_off fun p _ c => u _ _ c.symm)

/-! ## The relation on tables -/
/-- The tables and dithers that the game took from cells, and the parties and sessions whose dithers may have been read apart from it. -/
structure Ghost (G : Setup) where
  (tab : Dig → Option (Table G)) (eat : Sown G × Dig → Option (Fin 64 → Pair)) (opened : Set (Party G × Dig))
  (flow : Set Dig) (used : Used G) (real : Dig → Task G)
def Ghost.Eaten (γ : Ghost G) : Pt G → Prop
  | .inl (.inl (.streams rid ..)) => (γ.tab rid).isSome | .inl (.inl (.dither x salt _)) => (γ.eat (x, salt)).isSome
  | .inl (.inl (.lane ..)) | .inl (.inl (.spare ..)) | .inl (.inr (.flow ..)) | .inl (.inr (.wide ..)) => True | _ => False
structure Tie (γ : Ghost G) (u : Shelf G) (T : Lt G) (T' : Tb G) : Prop where
  same : ∀ z, ¬ γ.Eaten z → T z = T' z
  bare : ∀ rid a b, γ.tab rid = none → T (cl (.streams rid a b)) = none ∧ T (cl (.lane rid (a, b))) = none ∧ T' (cl (.spare rid a b)) = none
  tab : ∀ rid a b τ, rid ∉ γ.flow → γ.tab rid = some τ → ∃ σ, T' (cl (.spare rid a b)) = some σ ∧ T (cl (.streams rid a b)) = some (mixed a b (τ a b) σ)
  flowed : ∀ rid ∈ γ.flow, (γ.tab rid).isSome
  flow : ∀ rid a b, γ.tab rid = none → T (ex (.flow rid a b)) = none
  wide : ∀ i s v, (i, s, v) ∉ γ.used → T (ex (.wide i s v)) = none
  law : ∀ z, (∀ x salt c, z = cl (.dither x salt c) → γ.eat (x, salt) = none) → T.ν z = RealKem.belowLaw G z
  eat : ∀ x salt v c, γ.eat (x, salt) = some v → T (cl (.dither x salt c)) = u.dithers.lookup (x, salt, c) ∧
    (u.dithers.lookup (x, salt, c) = none → T.ν (cl (.dither x salt c)) = fibre x.i (v c))
  unread : ∀ x salt c, γ.eat (x, salt) = none → (x.i, x.rid) ∉ γ.opened → u.Free x → T (cl (.dither x salt c)) = none
  setS : ∀ rid a b y, u.streams.lookup (rid, a, b) = some y → Shut (pairOf a b) → T (cl (.streams rid a b)) = some y
  setD : ∀ x salt c y, u.dithers.lookup (x, salt, c) = some y → ¬ u.Free x ∨ (γ.eat (x, salt)).isSome
  keys : ∀ z ∈ u.keys, Shut z.2.1 ∧ ∀ a b, pairOf a b = z.2.1 → (u.streams.lookup (z.1, a, b)).isSome
  rel : ∀ i rid c, (i, rid, c) ∈ u.released → (i, rid) ∈ γ.opened ∧
    ∀ x salt, (γ.eat (x, salt)).isSome → x.i = i → x.rid = rid → (u.dithers.lookup (x, salt, c)).isSome
  uniq : ∀ z ∈ u.sown, u.Free z.1
  reg : ∀ x salt, (γ.eat (x, salt)).isSome → u.Free x ∧ (u.sown.lookup x).isSome
/-- A point that both sides may read alike. -/
def Safe (γ : Ghost G) (u : Shelf G) : Pt G → Prop
  | .inl (.inl (.streams ..)) | .inl (.inl (.lane ..)) | .inl (.inl (.spare ..)) | .inl (.inr (.flow ..)) | .inl (.inr (.wide ..)) => False
  | .inl (.inl (.dither x salt _)) => γ.eat (x, salt) = none ∧ ((x.i, x.rid) ∈ γ.opened ∨ ¬ u.Free x)
  | _ => True
variable {γ : Ghost G} {u : Shelf G} {T : Lt G} {T' : Tb G}
theorem Tie.keep (z T T' v) (s : Safe γ u z) (h : Tie γ u T T') : T z = T' z ∧ T.ν z = RealKem.belowLaw G z ∧ Tie γ u (T.put z v) (put T' z v) := by
  have n : ¬ γ.Eaten z := by
    rcases z with (c | c) | z
    · cases c <;> first | exact id | exact s.elim | exact fun e => by simp [Ghost.Eaten, s.1] at e
    · cases c <;> first | exact id | exact s.elim
    · exact id
  refine ⟨h.same z n, h.law z fun _ _ _ e => by subst e; exact s.1, { h with
    same := fun y e => ?_, bare := fun rid a b e => ?_, tab := fun rid a b τ f e => ?_, flow := fun rid a b f => ?_, wide := fun i s v f => ?_
    eat := fun x salt w c e => ?_, unread := fun x salt c e o f => ?_, setS := fun rid a b y e k => ?_ }⟩
  · show put T.T z v y = _
    by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y e
  · exact ⟨(put_ne _ _ fun c => by subst c; exact s).trans (h.bare _ a b e).1, (put_ne _ _ fun c => by subst c; exact s).trans (h.bare _ a b e).2.1,
      (put_ne _ _ fun c => by subst c; exact s).trans (h.bare _ a b e).2.2⟩
  · obtain ⟨σ, e₁, e₂⟩ := h.tab _ a b _ f e
    exact ⟨σ, (put_ne _ _ fun c => by subst c; exact s).trans e₁, (put_ne _ _ fun c => by subst c; exact s).trans e₂⟩
  · exact (put_ne _ _ fun c => by subst c; exact s).trans (h.flow _ _ _ f)
  · exact (put_ne _ _ fun c => by subst c; assumption).trans (h.wide _ _ _ f)
  · exact ⟨(put_ne _ _ fun c => by subst c; exact n (by simp [Ghost.Eaten, e])).trans (h.eat _ _ _ _ e).1, (h.eat _ _ _ _ e).2⟩
  · exact (put_ne _ _ fun c => by subst c; exact s.2.elim o fun k => k f).trans (h.unread _ _ _ e o f)
  · exact (put_ne _ _ fun c => by subst c; exact s).trans (h.setS _ _ _ _ e k)
theorem Sim.safe {E : α → Prop} {p : Low G α} (h : Asks (Safe γ u) p) (e : OnBytes.Settle.Ends E p) :
    Sim (Tie γ u) p p fun a b T T' => a = b ∧ E a ∧ Tie γ u T T' := .same Tie.keep h e
theorem Sim.down {E : α → Prop} {p : X α} (e : OnBytes.Settle.Ends E p) : Sim (Tie γ u) (down p) (down p) fun a b T T' => a = b ∧ E a ∧ Tie γ u T T' :=
  .safe (asks_down (fun _ => trivial) p) (ends_down e)
theorem mem_of_lookup {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; cases eq_of_beq e; exact .head _
    · exact .tail _ (ih h)
theorem Tie.free (h : Tie γ u T T') {x} (r : (u.sown.lookup x).isSome) : u.Free x :=
  let ⟨_, e⟩ := Option.isSome_iff_exists.1 r; h.uniq _ (mem_of_lookup e)
/-- The shelf of the left side holds no values. -/
def bare (u : Shelf G) : Shelf G := { u with streams := [], dithers := [] }
/-- A dither of a bound seed whose session is open, where the game's draw was set if it came from this cell. -/
theorem sim_dither {x salt c} (r : (u.sown.lookup x).isSome) (o : (x.i, x.rid) ∈ γ.opened)
    (s : (γ.eat (x, salt)).isSome → (u.dithers.lookup (x, salt, c)).isSome) :
    Sim (Tie γ u) (up ((bare u).dither x salt c)) (up (u.dither x salt c)) fun a b T T' => a = b ∧ Tie γ u T T' := by
  unfold Shelf.dither
  rcases e : u.dithers.lookup (x, salt, c) with _ | y
  · have : γ.eat (x, salt) = none := Option.not_isSome_iff_eq_none.1 fun k => by simpa [e] using s k
    exact (Sim.safe (p := look (.dither x salt c)) ⟨⟨this, .inl o⟩, fun _ => trivial⟩ (OnBytes.Settle.Ends.any _)).mono (fun _ _ h => h) fun _ _ _ _ h => ⟨h.1, h.2.2⟩
  · refine Sim.gives (a := y) fun T T' h => ⟨gives_look ?_, rfl, h⟩
    obtain n | n := h.setD _ _ _ _ e
    · exact (n (h.free r)).elim
    · obtain ⟨v, e₁⟩ := Option.isSome_iff_exists.1 n; exact (h.eat _ _ _ _ e₁).1.trans e
theorem sim_look {c : Cell G} (s : Safe γ u (cl c)) : Sim (Tie γ u) (look c) (look c) fun a b T T' => a = b ∧ Tie γ u T T' :=
  (Sim.safe (p := look c) ⟨s, fun _ => trivial⟩ (OnBytes.Settle.Ends.any _)).mono (fun _ _ h => h) fun _ _ _ _ h => ⟨h.1, h.2.2⟩
theorem sim_peek {c : Extra G} (s : Safe γ u (ex c)) : Sim (Tie γ u) (peek c) (peek c) fun a b T T' => a = b ∧ Tie γ u T T' :=
  (Sim.safe (p := peek c) ⟨s, fun _ => trivial⟩ (OnBytes.Settle.Ends.any _)).mono (fun _ _ h => h) fun _ _ _ _ h => ⟨h.1, h.2.2⟩
theorem sim_ask (x : Spot G) : Sim (Tie γ u) (up ((bare u).ask x)) (up (u.ask x)) fun a b T T' => a = b ∧ Tie γ u T T' := by
  refine Sim.of fun T₀ T₀' h₀ => Sim.mono (P := Tie γ u) (Q := fun a b T T' => a = b ∧ Tie γ u T T') ?_ (fun _ _ e => e.1 ▸ e.2 ▸ h₀) fun _ _ _ _ h => h
  cases x with
  | streams rk n =>
    simp only [Shelf.ask, bare]
    generalize e : List.find? _ u.keys = o
    rcases o with _ | z
    · exact sim_look (c := .base _) trivial
    have k := h₀.keys z (List.mem_of_find?_eq_some e)
    have q := List.find?_some e
    have q : z.2.1 = pairOf z.2.1.1 z.2.1.2 := (of_decide_eq_true q).2.1
    simp only [Option.elim, List.lookup]
    have p : z.2.1 = pairOf (if n = nums none ∅ z.2.1.1 z.2.1.2 then z.2.1 else z.2.1.swap).1 (if n = nums none ∅ z.2.1.1 z.2.1.2 then z.2.1 else z.2.1.swap).2 := by
      split_ifs
      · exact q
      · exact q.trans (Prod.ext (min_comm ..) (max_comm ..))
    generalize (if n = nums none ∅ z.2.1.1 z.2.1.2 then z.2.1 else z.2.1.swap) = w at p ⊢
    obtain ⟨a, b⟩ := w
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (k.2 a b p.symm)
    simp only [hy]
    refine Sim.gives (p := look (.streams z.1 a b)) (a := y) (b := y) fun T T' h => ⟨gives_look ?_, rfl, h⟩
    exact h.setS _ _ _ _ hy (p ▸ k.1)
  | bindKey rk rid p =>
    simp only [Shelf.ask, bare]
    generalize List.find? _ u.keys = o
    rcases o with _ | z
    exacts [sim_look (c := .base _) trivial, sim_look (c := .bindKey ..) trivial]
  | bindSeed y n i c =>
    simp only [Shelf.ask]
    rw [show (bare u).seed y i c = u.seed y i c from rfl]
    rcases u.seed y i c with _ | z
    exacts [sim_look (c := .base _) trivial, sim_look (c := .bindSeed ..) trivial]
  | dither y rid salt i c =>
    simp only [Shelf.ask]
    rw [show (bare u).seed y i c = u.seed y i c from rfl]
    rcases e : u.seed y i c with _ | x
    · exact sim_look (c := .base _) trivial
    obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
    have m := List.mem_of_find?_eq_some e'
    obtain ⟨-, -, rl⟩ : G.point z.1.i = i ∧ z.2 c = y ∧ (z.1.i, z.1.rid, c) ∈ u.released := by simpa using List.find?_some e'
    simp only [Option.elim]
    split_ifs with k
    · refine sim_dither ?_ (h₀.rel _ _ _ rl).1 fun s => (h₀.rel _ _ _ rl).2 _ _ s rfl rfl
      exact List.lookup_isSome_iff.2 ⟨z, m, by simp⟩
    · have f : ¬ u.Free { z.1 with rid := rid } := fun f => k (congrArg Sown.rid (f z m rfl)).symm
      exact sim_look (c := .dither ..) ⟨Option.not_isSome_iff_eq_none.1 fun s => f (h₀.reg _ _ s).1, .inr f⟩
  | _ => exact sim_look (c := .base _) trivial
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle.Wider
