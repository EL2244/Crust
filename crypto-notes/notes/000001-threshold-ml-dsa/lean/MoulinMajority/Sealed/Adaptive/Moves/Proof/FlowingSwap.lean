import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingBase
/-! # Late pads take their places in the tables, and changed streams are the true table plus a difference -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
variable {m : ℕ} {b b' : Book G} {T T' : Tab (Below G)}

/-! ## The late pads -/
theorem avg_cross {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (get : A → B) (set : A → B → A)
    (h₁ : ∀ x y, get (set x y) = y) (h₂ : ∀ x y, set (set x y) (get x) = x) (Φ : A × B → ℝ≥0∞) :
    avg (unif A) (fun x => avg (unif B) fun y => Φ (set x y, get x)) = avg (unif A) fun x => avg (unif B) fun y => Φ (x, y) := by
  let e : A × B ≃ A × B := Function.Involutive.toPerm (fun p => (set p.1 p.2, get p.1)) fun p => by simp [h₁, h₂]
  have u (Ψ : A × B → ℝ≥0∞) : avg (unif A) (fun x => avg (unif B) fun y => Ψ (x, y)) = ∑' p : A × B, (Fintype.card A : ℝ≥0∞)⁻¹ * ((Fintype.card B : ℝ≥0∞)⁻¹ * Ψ p) := by
    simp only [avg, unif, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
  rw [u, ← e.tsum_eq]
  exact u fun p => Φ (e p)
/-- A stream of a key run with the labels of its late pad. -/
structure Slot (G : Setup) where (h : Option (Handle G)) (rid : Dig) (x y : Party G) (n : Labels G) (sure : Bool)
def Slot.main : Slot G → At G | ⟨_, rid, x, y, _, true⟩ => .inl (.inr (.flow rid x y)) | ⟨h, rid, x, y, _, false⟩ => .inl (.inr (.off h rid x y))
abbrev Slot.pad (σ : Slot G) : At G := padAt σ.h σ.rid σ.x σ.y σ.n
def Book.Live (b : Book G) (σ : Slot G) : Prop := ∃ R, b.role σ.rid = some R ∧ marks σ.h R σ.x σ.y = σ.n ∧ runName σ.h σ.rid (pairOf σ.x σ.y) R ∈ b.used ∧
  (σ.sure ↔ b.sure (σ.rid, pairOf σ.x σ.y) = some σ.h)
theorem Book.Live.move {σ} (h : b.Live σ) (u : Turns b b') : b'.Live σ :=
  let ⟨R, r, e, c, s⟩ := h; ⟨R, u.role _ _ r, e, u.used c, s.trans ⟨u.sure _ _, fun w => (u.sure' _ _ w).resolve_right (· _ c)⟩⟩
theorem Book.Live.alive {σ} (h : b.Live σ) (d : b.Dead σ.h σ.rid σ.x σ.y σ.n) : False := let ⟨R, _, e, c, _⟩ := h; (d R e).1 c
theorem Book.Live.eq {σ σ'} (h : b.Live σ) (h' : b.Live σ') (e : σ.main = σ'.main ∨ σ.pad = σ'.pad) : σ = σ' := by
  obtain ⟨_, _, _, _, _, s⟩ := σ; obtain ⟨_, _, _, _, _, s'⟩ := σ'
  obtain ⟨R, r, n, -, u⟩ := h; obtain ⟨R', r', n', -, u'⟩ := h'
  rcases e with e | e
  · cases s <;> cases s' <;> cases e
    · cases r.symm.trans r'; cases n.symm.trans n'; rfl
    · cases (u.1 rfl).symm.trans (u'.1 rfl); cases r.symm.trans r'; cases n.symm.trans n'; rfl
  · cases e; obtain rfl : s = s' := Bool.eq_iff_iff.2 (u.trans u'.symm); rfl
theorem main_pad (σ : Slot G) {h rid x y n} : σ.main ≠ padAt h rid x y n := by obtain ⟨_, _, _, _, _, _ | _⟩ := σ <;> nofun
/-- In the slots L that were read, the second table holds the streams with their late pads. -/
structure Swapped (b : Book G) (L : Slot G → Prop) (T T' : Tab (Below G)) : Prop where
  live : ∀ σ, L σ → b.Live σ
  both : ∀ σ, L σ → ∃ f p, HEq (T σ.main) (some f) ∧ T σ.pad = some p ∧ HEq (T' σ.main) (some (crossed f p).1) ∧ T' σ.pad = some (crossed f p).2
  same : ∀ z, (∀ σ, L σ → z ≠ σ.main ∧ z ≠ σ.pad) → T z = T' z
  fresh : ∀ σ : Slot G, (∀ σ', L σ' → σ.main ≠ σ'.main) → T σ.main = none
  pad : ∀ σ : Slot G, (∀ σ', L σ' → σ.pad ≠ σ'.pad) → T σ.pad = none ∨ b.Dead σ.h σ.rid σ.x σ.y σ.n
variable {L : Slot G → Prop}
theorem Swapped.read (h : Swapped b L T T') (z : At G) (n : ∀ σ : Slot G, z ≠ σ.main) (d : ∀ σ : Slot G, z = σ.pad → b.Dead σ.h σ.rid σ.x σ.y σ.n)
    {k k' : Below G z → Low G Bool} (next : ∀ v T T', Swapped b L T T' → lazy (belowLaw G) (k v) T true = lazy (belowLaw G) (k' v) T' true) :
    lazy (belowLaw G) (.ask z k) T true = lazy (belowLaw G) (.ask z k') T' true := by
  have off (σ) (c : L σ) : z ≠ σ.main ∧ z ≠ σ.pad := ⟨n σ, fun e => (h.live σ c).alive (d σ e)⟩
  refine MoulinMajority.Sealed.Many.both_eq (fun v => v) (PMF.map_id _) (Option.map_id'.trans (h.same z off)) fun v => next v _ _
    ⟨h.live, fun σ c => ?_, fun y u => ?_, fun σ u => (put_ne _ _ (n σ).symm).trans (h.fresh σ u), fun σ u => ?_⟩
  · rw [put_ne _ _ (off σ c).1.symm, put_ne _ _ (off σ c).2.symm, put_ne _ _ (off σ c).1.symm, put_ne _ _ (off σ c).2.symm]; exact h.both σ c
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y u
  · by_cases c : σ.pad = z
    exacts [.inr (d σ c.symm), by rw [put_ne _ _ c]; exact h.pad σ u]
theorem Swapped.enter (h : Swapped b L T T') {σ} (u : b.Live σ) (c : ¬ L σ) : (T σ.main = none ∧ T σ.pad = none) ∧ (T' σ.main = none ∧ T' σ.pad = none) ∧
    ∀ f p v v', HEq v f → HEq v' (crossed f p).1 →
      Swapped b (fun σ' => L σ' ∨ σ' = σ) (put (put T σ.main v) σ.pad p) (put (put T' σ.main v') σ.pad (crossed f p).2) := by
  have ne (σ') (w : L σ') : σ.main ≠ σ'.main ∧ σ.pad ≠ σ'.pad := ⟨fun e => c (u.eq (h.live σ' w) (.inl e) ▸ w), fun e => c (u.eq (h.live σ' w) (.inr e) ▸ w)⟩
  have e₁ := h.fresh σ fun σ' w => (ne σ' w).1
  have e₂ := (h.pad σ fun σ' w => (ne σ' w).2).resolve_right u.alive
  refine ⟨⟨e₁, e₂⟩, ⟨(h.same _ fun σ' w => ⟨(ne σ' w).1, main_pad σ⟩).symm.trans e₁, (h.same _ fun σ' w => ⟨(main_pad σ').symm, (ne σ' w).2⟩).symm.trans e₂⟩,
    fun f p v v' a a' => ⟨fun σ' w => w.elim (h.live σ') (· ▸ u), fun σ' w => ?_, fun y w => ?_, fun σ' w => ?_, fun σ' w => ?_⟩⟩
  · rcases w with w | rfl
    · simp only [put_ne _ _ (main_pad σ'), put_ne _ _ (ne σ' w).1.symm, put_ne _ _ (ne σ' w).2.symm, put_ne _ _ (main_pad σ).symm]; exact h.both σ' w
    · refine ⟨f, p, ?_, put_self .., ?_, put_self ..⟩ <;> rw [put_ne _ _ (main_pad σ'), put_self]
      exacts [Many.heq_some (type_eq_of_heq a) a, Many.heq_some (type_eq_of_heq a') a']
  · rw [put_ne _ _ (w σ (.inr rfl)).2, put_ne _ _ (w σ (.inr rfl)).1, put_ne _ _ (w σ (.inr rfl)).2, put_ne _ _ (w σ (.inr rfl)).1]; exact h.same y fun σ' c => w σ' (.inl c)
  · rw [put_ne _ _ (main_pad σ'), put_ne _ _ (w σ (.inr rfl))]; exact h.fresh σ' fun σ₁ c => w σ₁ (.inl c)
  · rw [put_ne _ _ (w σ (.inr rfl)), put_ne _ _ (main_pad σ).symm]; exact h.pad σ' fun σ₁ c => w σ₁ (.inl c)
theorem side_main {z : At G} (h : Side z) (σ : Slot G) : z ≠ σ.main := by obtain ⟨_, _, _, _, _, _ | _⟩ := σ <;> rintro rfl <;> exact h
theorem swapped_eq {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) : ∀ L T T', Swapped b L T T' →
    lazy (belowLaw G) (p.via (after true false false)) T true = lazy (belowLaw G) (p.via (after false false false)) T' true := by
  induction h with
  | ret => intros; rfl
  | draw _ ih =>
    exact fun L T T' i => (lazy_drawn ..).trans ((le_antisymm (avg_le_avg fun c u => (ih c u L T T' i).le) (avg_le_avg fun c u => (ih c u L T T' i).ge)).trans (lazy_drawn ..).symm)
  | move u _ ih => exact fun L T T' i => ih L T T' { i with live := fun σ c => (i.live σ c).move u, pad := fun σ c => (i.pad σ c).imp_right fun d R e => u.free _ (d R e) }
  | @ask b a K u _ h =>
    intro L T T' i
    have far (z : At G) (n : ∀ rid x y, z ≠ .inl (.inr (.flow rid x y))) (n' : ∀ h rid x y, z ≠ .inl (.inr (.off h rid x y))) (σ : Slot G) : z ≠ σ.main := by
      obtain ⟨_, _, _, _, _, _ | _⟩ := σ; exacts [n' _ _ _ _, n _ _ _]
    show lazy _ (after true false false a >>= _) T true = lazy _ (after false false false a >>= _) T' true
    cases a with
    | cell z => exact i.read z (side_main u.1) (fun _ e => (u.2 (e ▸ trivial)).elim) fun v T T' i => h v L T T' i
    | ask y x => exact i.read (baseAt y x) (far _ (by cases x <;> nofun) (by cases x <;> nofun)) (by cases x <;> nofun) fun v T T' i => h _ L T T' i
    | seeds k => exact i.read (seedsAt k) (far _ nofun nofun) nofun fun v T T' i => h v L T T' i
    | pad h' rid x y n => exact i.read (padAt ..) (far _ nofun nofun) (fun _ e => by cases e; exact u) fun v T T' i => h v L T T' i
    | source k => exact i.read (sourceAt k) (far _ nofun nofun) nofun fun v T T' i => h v L T T' { i with }
    | wide k => exact i.read (sourceAt k) (far _ nofun nofun) nofun fun y T T' i => i.read (widerAt y) (far _ nofun nofun) nofun fun v T T' i => h v L T T' i
    | wider y => exact i.read (widerAt y) (far _ nofun nofun) nofun fun v T T' i => h v L T T' i
    | run h' rid p n first =>
      cases first
      exacts [i.read (.inl (.inr (.run h' rid p n))) (far _ nofun nofun) nofun fun v T T' i => h v L T T' i,
        i.read (.inl (.inl (.key rid p))) (far _ nofun nofun) nofun fun v T T' i => h v L T T' i]
    | «show» k =>
      cases k with
      | inl k => exact i.read (.inl (.inr (.run k.1 k.2.1 k.2.2.1 k.2.2.2))) (far _ nofun nofun) nofun fun v T T' i => h v L T T' { i with }
      | inr k => exact i.read (seedsAt k) (far _ nofun nofun) nofun fun v T T' i => h _ L T T' { i with }
    | flow h' rid x y R sure =>
      let σ : Slot G := ⟨h', rid, x, y, marks h' R x y, sure⟩
      have live : b.Live σ := ⟨R, u.2.2, rfl, u.1.1, u.2.1⟩
      by_cases c : L σ
      · obtain ⟨f, p, e₁, e₂, e₃, e₄⟩ := i.both σ c
        have two (T : Tab (Below G)) (v w) (k : Below G σ.main → Pad → Low G Bool) (e : T σ.main = some v) (e' : T σ.pad = some w) :
            lazy (belowLaw G) (.ask σ.main fun v => .ask σ.pad (k v)) T true = lazy (belowLaw G) (k v w) T true := by rw [lazy_ask_some _ e, lazy_ask_some _ e']
        cases sure
        all_goals
          exact (two T f p (fun f p => (K (crossed f p)).via _) (eq_of_heq e₁) e₂).trans
            ((h _ L T T' i).trans (two T' _ _ (fun f p => (K (f, p)).via _) (eq_of_heq e₃) e₄).symm)
      obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, j⟩ := i.enter live c
      cases sure
      all_goals
        refine (lazy_new _ e₁).trans (Eq.trans ?_ (lazy_new _ e₃).symm)
        refine (congrArg (avg (unif PairStreams)) (funext fun f => lazy_new _ ((put_ne _ _ (main_pad σ).symm).trans e₂))).trans
          (Eq.trans ?_ (congrArg (avg (unif PairStreams)) (funext fun f => lazy_new _ ((put_ne _ _ (main_pad σ).symm).trans e₄))).symm)
        refine Eq.trans ?_ (avg_cross (A := PairStreams) (B := Pad) (· .online) (fun f p => update f .online p) (fun _ _ => update_self ..) (fun _ _ => by simp)
          fun w => lazy (belowLaw G) ((K w).via (after false false false)) (put (put T' σ.main w.1) σ.pad w.2) true)
        exact congrArg (avg (unif PairStreams)) (funext fun f => congrArg (avg (unif Pad)) (funext fun p => h _ _ _ _ (j f p _ _ .rfl .rfl)))
theorem swapped_start : Swapped b (fun _ => False) (fun _ => none) fun _ => none := ⟨nofun, nofun, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .inl rfl⟩

/-! ## The difference -/
def Shifted (T T' : Tab (Below G)) : Prop := (∀ z, (∀ h rid a b, z ≠ .inl (.inr (.off h rid a b))) → T z = T' z) ∧
  ∀ h rid a b, T (.inl (.inr (.off h rid a b))) = none ∧ T' (.inl (.inr (.off h rid a b))) = none ∨
    ∃ f u : PairStreams, T' (.inl (.inr (.flow rid a b))) = some f ∧ T' (.inl (.inr (.off h rid a b))) = some u ∧ T (.inl (.inr (.off h rid a b))) = some (f + u)
theorem Shifted.read (h : Shifted T T') (z : At G) (n : ∀ h rid a b, z ≠ .inl (.inr (.off h rid a b)))
    {k k' : Below G z → Low G Bool} (next : ∀ v T T', Shifted T T' → T' z = some v → lazy (belowLaw G) (k v) T true ≤ lazy (belowLaw G) (k' v) T' true) :
    lazy (belowLaw G) (.ask z k) T true ≤ lazy (belowLaw G) (.ask z k') T' true := by
  have e := h.1 z n
  rcases u : T' z with _ | v
  swap; · rw [lazy_ask_some k (e.trans u), lazy_ask_some k' u]; exact next v T T' h u
  rw [lazy_new k (e.trans u), lazy_new k' u]
  refine avg_le_avg fun v _ => next v _ _ ⟨fun y m => ?_, fun h' rid a b => ?_⟩ (put_self ..)
  · by_cases c : y = z
    · subst c; rw [put_self, put_self]
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h.1 y m
  · rw [put_ne _ _ (n _ _ _ _).symm, put_ne _ _ (n _ _ _ _).symm]
    exact (h.2 h' rid a b).imp_right fun ⟨f, w, e₁, e₂⟩ => ⟨f, w, (put_ne _ _ fun c => by subst c; rw [u] at e₁; cases e₁).trans e₁, e₂⟩
theorem idle_read (z : At G) (p : Low G Bool) (T : Tab (Below G)) : lazy (belowLaw G) p T true = lazy (belowLaw G) (.ask z fun _ => p) T true := by
  rcases u : T z with _ | v
  exacts [by rw [lazy_new _ u, fill_true p u], by rw [lazy_ask_some _ u]]
theorem summed_le {p : Reads G Bool} (h : Lawful m (fun _ _ => True) b p) : ∀ T T', Shifted T T' →
    lazy (belowLaw G) (p.via (after false false false)) T true ≤ lazy (belowLaw G) (p.via (after false true false)) T' true := by
  induction h with
  | ret => exact fun _ _ _ => le_rfl
  | draw _ ih => exact fun T T' i => (lazy_drawn ..).trans_le ((avg_le_avg fun c u => ih c u T T' i).trans_eq (lazy_drawn ..).symm)
  | move _ _ ih => exact ih
  | @ask b a K u _ h =>
    intro T T' i
    show lazy _ (after false false false a >>= _) T true ≤ lazy _ (after false true false a >>= _) T' true
    cases a with
    | cell z => exact i.read z (fun _ _ _ _ e => by subst e; exact u.1) fun v T T' i _ => h v T T' i
    | ask y x => exact i.read (baseAt y x) (by cases x <;> nofun) fun v T T' i _ => h _ T T' i
    | seeds k => exact i.read (seedsAt k) nofun fun v T T' i _ => h v T T' i
    | pad => exact i.read (padAt ..) nofun fun v T T' i _ => h v T T' i
    | source k => exact i.read (sourceAt k) nofun fun v T T' i _ => h v T T' i
    | wide k => exact i.read (sourceAt k) nofun fun y T T' i _ => i.read (widerAt y) nofun fun v T T' i _ => h v T T' i
    | wider y => exact i.read (widerAt y) nofun fun v T T' i _ => h v T T' i
    | run h' rid p n first =>
      cases first
      exacts [i.read (.inl (.inr (.run h' rid p n))) nofun fun v T T' i _ => h v T T' i, i.read (.inl (.inl (.key rid p))) nofun fun v T T' i _ => h v T T' i]
    | «show» k =>
      cases k with
      | inl k => exact i.read (.inl (.inr (.run k.1 k.2.1 k.2.2.1 k.2.2.2))) nofun fun v T T' i _ => h v T T' i
      | inr k => exact i.read (seedsAt k) nofun fun v T T' i _ => h _ T T' i
    | flow h' rid x y R sure =>
      let z' := padAt h' rid x y (marks h' R x y)
      have pad (f : PairStreams) (T T') (i : Shifted T T') : lazy (belowLaw G) (.ask z' fun w => (K (f, w)).via (after false false false)) T true ≤
          lazy (belowLaw G) (.ask z' fun w => (K (f, w)).via (after false true false)) T' true := i.read (padAt ..) nofun fun w T T' i _ => h (f, w) T T' i
      cases sure
      swap; · exact i.read (.inl (.inr (.flow rid x y))) nofun fun v T T' i _ => pad v T T' i
      rw [idle_read (.inl (.inr (.flow rid x y)))]
      refine i.read (.inl (.inr (.flow rid x y))) nofun fun f T T' i e => ?_
      let z : At G := .inl (.inr (.off h' rid x y))
      show lazy _ (.ask z fun u : PairStreams => .ask z' fun w => (K (u, w)).via (after false false false)) T true ≤
        lazy _ (.ask z fun u : PairStreams => .ask z' fun w => (K (f + u, w)).via (after false true false)) T' true
      rcases i.2 h' rid x y with ⟨u, u'⟩ | ⟨f', w, e₁, e₂, e₃⟩
      swap; · cases e.symm.trans e₁; rw [lazy_ask_some _ e₃, lazy_ask_some _ e₂]; exact pad _ _ _ i
      rw [lazy_new _ u, lazy_new _ u']
      refine le_of_eq_of_le (congrArg (avg · _) (shift_law (A := PairStreams) f).symm) ((avg_map ..).trans_le (avg_le_avg fun o _ => ?_))
      refine pad (f + o) _ _ ⟨fun c m => by rw [put_ne _ _ (m _ _ _ _), put_ne _ _ (m _ _ _ _)]; exact i.1 c m, fun h₂ rid₂ a b => ?_⟩
      by_cases c : (.inl (.inr (.off h₂ rid₂ a b)) : At G) = .inl (.inr (.off h' rid x y))
      · cases c; exact .inr ⟨f, o, by rw [put_ne _ _ (by nofun)]; exact e, put_self .., put_self ..⟩
      · rw [put_ne _ _ c, put_ne _ _ c, put_ne _ _ (by nofun)]; exact i.2 ..
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
