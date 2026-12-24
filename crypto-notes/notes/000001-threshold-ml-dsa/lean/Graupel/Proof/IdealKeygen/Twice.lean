import Graupel.Proof.IdealKeygen.Drawn
import Graupel.Proof.WholeWideMoreTool
open Common.Hop
/-! # Layers that take a choice and then a change -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common
open Common (Game Layer Nothing)
open Graupel.Proof
open Graupel.Proof.Up (Fix beside Part)
open Graupel.Proof.Hops.Tool
open Graupel.Tamper hiding widen erase host_live host_refused serve_widen val_live
open scoped ENNReal
variable {I Q α I' Q' α' I₀ I'' Q'' α'' D D' D₀ Z τ τ' ρ ρ' κ κ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
section
variable (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (o : Q → Bool) (o' : Q' → Bool) (no : (x : Q) → R x)
  (no' : (x : Q') → R' x) (lost : α') (lost' : α'')
section
variable {c} (pr : L.Profile o o' c) (down : D → D') (move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) L.σ)
  (move' : D' → L'.σ → Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) (Bool × L'.σ))
abbrev joined := late (L.comp L') o no lost' fun d s => right (move' (down d) s.2) >>= fun u =>
  (fun r => (u.1, r.1, r.2)) <$> (move d s.1).serve (L'.inner L.V) u.2
abbrev apart (s : Option Bool × L.σ × L'.σ) : (Option Bool × L.σ) × Option Bool × L'.σ := ((s.1.map fun _ => true, s.2.1), s.1, s.2.2)
include pr in
theorem passing_host (x s) : ((passing L o no lost down move).comp (late L' o' no' lost' move')).host x (apart L L' s) =
    (fun r => (r.1, apart L L' r.2)) <$> (joined L L' o no lost' down move move').host x s := by
  obtain ⟨b, s, t⟩ := s
  rcases x with x | d
  · by_cases h : b.isSome ∨ o x
    · have only : b.isSome ∨ Only o' (L.host x s) := h.imp_right fun hx =>
        let ⟨f, e, w⟩ := pr x s hx; e ▸ (only_weigh (w 0)).map _
      have e := Tamper.host_live (wider L D') o no lost (fun d s => call (Sum.inl (Sum.inr (down d))) >>= fun _ =>
        (true, ·) <$> (move d s).via Tamper.widen) x (b.map fun _ => true, s) (by simpa using h)
      refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans ((congrArg _ ((Common.serve_map ..).trans
        (congrArg _ (Tamper.serve_widen L' o' no' lost' move' _ b only t)))).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
      refine ((mm ..).trans (mm ..)).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
    · have e := Tamper.host_refused (wider L D') o no lost (fun d s => call (Sum.inl (Sum.inr (down d))) >>= fun _ =>
        (true, ·) <$> (move d s).via Tamper.widen) x (b.map fun _ => true, s) (by simpa using h)
      refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans (Eq.symm ?_)
      exact congrArg (_ <$> ·) (if_neg h)
  · cases b
    swap; · rfl
    refine Eq.trans ?_ ((mm ..).trans (mb ..)).symm
    refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans ?_)
    refine (congrArg (_ <$> ·) ((congrArg (· >>= _) (right_map ..)).trans (bm ..))).trans ((mb ..).trans ?_)
    refine bind_congr fun u => (congrArg _ ((Common.serve_map ..).trans (congrArg _
      (Tamper.serve_widen L' o' no' lost' move' _ (some u.1) (.inl rfl) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
theorem passing_last (a s) : ((passing L o no lost down move).comp (late L' o' no' lost' move')).last a (apart L L' s) =
    (joined L L' o no lost' down move move').last a s := by
  obtain ⟨b, s, t⟩ := s
  cases b
  · rfl
  refine (congrArg (· >>= _) ((Common.serve_map ..).trans (congrArg _
    (Tamper.serve_widen L' o' no' lost' move' _ (some _) (.inl rfl) _)))).trans ?_
  refine Eq.trans ?_ (mb ..).symm
  exact (congrArg (· >>= _) (mm ..)).trans ((bm ..).trans (bind_congr fun r => right_map ..))
variable (ends : α' → L'.σ → α'') (quiet : ∀ a t, L'.last a t = pure (ends a t)) (keeps : ∀ t, ends lost t = lost')
  (step : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ))
abbrev boxed := late (L.comp L') o no lost' fun d s => (fun r => (r.1.1, r.1.2, r.2)) <$> (step d s.1).serve (L'.inner L.V) s.2
theorem late_host (x) (s : Option Bool × L.σ × L'.σ) : ((late L o no lost step).comp L').host x ((s.1, s.2.1), s.2.2) =
    (fun r => (r.1, (r.2.1, r.2.2.1), r.2.2.2)) <$> (boxed L L' o no lost' step).host x s := by
  obtain ⟨b, s, t⟩ := s
  rcases x with x | d
  · by_cases h : b.isSome ∨ o x
    · refine (congrArg (fun u => _ <$> Prog.serve _ u _) (Tamper.host_live L o no lost step x (b, s) h)).trans
        ((congrArg _ (Common.serve_map ..)).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
      refine (mm ..).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
    · refine (congrArg (fun u => _ <$> Prog.serve _ u _) (Tamper.host_refused L o no lost step x (b, s) h)).trans (Eq.symm ?_)
      exact congrArg (_ <$> ·) (if_neg h)
  · cases b
    swap; · rfl
    refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_))
    exact (mm ..).trans (mm ..)
include quiet keeps in
theorem late_last (a) (s : Option Bool × L.σ × L'.σ) : ((late L o no lost step).comp L').last a ((s.1, s.2.1), s.2.2) =
    (boxed L L' o no lost' step).last a s := by
  obtain ⟨b, s, t⟩ := s
  rcases b with _ | b
  · exact congrArg right ((quiet ..).trans (congrArg _ (keeps t)))
  refine (congrArg (· >>= _) (Common.serve_map ..)).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
  refine bind_congr fun r => ?_
  simp only [quiet]
  cases b
  exacts [congrArg Prog.ret (keeps _), rfl]
end
end
/-- Two layers that take the choice agree under a map of states. -/
theorem drawn_abs {σ σ' : Type} {ν : (z : Z) → PMF (V z)} {f f' h h' l l'} (φ : σ' → σ) {o no}
    (host : ∀ x s, h x (φ s) = (fun r => (r.1, φ r.2)) <$> h' x s) (last : ∀ a s, l a (φ s) = l' a s)
    {first : I₀ → Prog (Q' ⊕ Z) (Two R' V) (I × τ × σ)} {first' : I₀ → Prog (Q' ⊕ Z) (Two R' V) (I × τ × σ')}
    (start : ∀ i, first i = (fun y => (y.1, y.2.1, φ y.2.2)) <$> first' i)
    {move : D₀ → τ → σ → Prog (Q' ⊕ Z) (Two R' V) (ρ × σ)} {move' : D₀ → τ → σ' → Prog (Q' ⊕ Z) (Two R' V) (ρ × σ')}
    (moved : ∀ d t s, move d t (φ s) = (fun r => (r.1, φ r.2)) <$> move' d t s) (A) :
    (drawn (⟨σ, Z, V, ν, f, h, l⟩ : Layer I R α I' R' α') o no first move).run A =
      (drawn (⟨σ', Z, V, ν, f', h', l'⟩ : Layer I R α I'' R' α') o no first' move').run A := by
  refine funext fun i => congrArg (aside _) (play_abs (fun s : Option τ × σ' => (s.1, φ s.2)) ?_ (fun x s => ?_) (fun a s => last a s.2) A)
  · refine (congrArg _ (start i)).trans ((mm ..).trans (Eq.symm ?_)); exact mm ..
  · obtain ⟨b, s⟩ := s
    rcases x with x | d
    · simp only [drawn]; split_ifs
      swap; · rfl
      refine (congrArg _ (host x s)).trans ((mm ..).trans (Eq.symm ?_)); exact mm ..
    · cases b
      · rfl
      refine (congrArg _ (moved ..)).trans ((mm ..).trans (Eq.symm ?_)); exact mm ..
/-- The shape of all games above the table: a choice that draws, then a change with no call. -/
abbrev twice (L : Layer I R α I' R' α') (o : Q → Bool) (no : (x : Q ⊕ D) → Named R D x) (lost : α') (mv : D → L.σ → Bool × L.σ)
    (first : I₀ → Prog (Q' ⊕ L.Z) (Two R' L.V) (I × τ × L.σ)) (μ : D₀ → τ → L.σ → PMF κ) (put : κ → L.σ → ρ × L.σ) :=
  drawn (late L o (fun x => no (.inl x)) lost fun d s => pure (mv d s)) (onBelow o) no
    (fun i => (fun y => (y.1, y.2.1, none, y.2.2)) <$> first i) fun c t s => (fun k => ((put k s.2).1, s.1, (put k s.2).2)) <$> sample (μ c t s.2)
theorem chance_boxed (L : Layer I R α I' R' Bool) (Γ : Game I' R' Bool) (ends : Bool → Γ.σ → Bool)
    (quiet : ∀ a t, Γ.last a t = pure (ends a t)) (keeps : ∀ t, ends false t = false) {o no} (mv : D → L.σ → Bool × L.σ) (first : I' → _)
    (μ : D₀ → τ → L.σ → PMF κ) (put : κ → L.σ → ρ × L.σ) (B) : Γ.chance ((twice L o no false mv first μ put).run B) =
      Game.chance (twice (L.comp Γ) o no false (fun d s => ((mv d s.1).1, (mv d s.1).2, s.2))
        (fun i => right (Γ.first i) >>= fun y => (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (first y.1).serve (Γ.inner L.V) y.2)
        (fun c t s => μ c t s.1) fun k s => ((put k s.1).1, (put k s.1).2, s.2)) B := by
  refine congrArg odds (congrFun ((run_drawn _ Γ _ _ _ _ B).trans (drawn_abs (fun s : Option Bool × L.σ × Γ.σ => ((s.1, s.2.1), s.2.2))
    (late_host L Γ o _ false false _) (late_last L Γ o _ false false ends quiet keeps _) (fun i => ?_) (fun d t s => ?_) B)) ())
  · refine Eq.trans (bind_congr fun y => ?_) (((mm ..).trans (mb ..)).symm)
    refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_)); exact (mm ..).trans rfl
  · rfl
theorem chance_relayed [Nonempty ρ'] (L : Layer I R α I' R' α') (Γ : Game I' R' α') {o o' no no' c} (pr : L.Profile o o' c)
    (only : ∀ i, Only o' (L.first i)) (ends : ∀ a s, Only o' (L.last a s)) (lost : α') (down : D → D') (mv : D → L.σ → L.σ)
    (mv' : D' → Γ.σ → Bool × Γ.σ) (shown : I → I) (up : ρ' → ρ) (store : ρ' → L.σ → L.σ) (first : Unit → _)
    (μ : D₀ → τ → Γ.σ → PMF κ) (put : κ → Γ.σ → ρ' × Γ.σ) (A) :
    Game.chance (twice Γ o' no' false mv' first μ put) ((relayed (passing L o (fun x => no (.inl x)) lost down fun d s => pure (mv d s))
      (onBelow o) no shown up fun r s => (s.1, store r s.2)).run A) =
    Game.chance (twice (L.comp Γ) o no false (fun d s => ((mv' (down d) s.2).1, mv d s.1, (mv' (down d) s.2).2))
      (fun i => right (first i) >>= fun y => (fun r => (shown r.1.1, y.2.1, r.1.2, r.2)) <$> (L.first y.1).serve (Γ.inner L.V) y.2.2)
      (fun c t s => μ c t s.2) fun k s => (up (put k s.2).1, store (put k s.2).1 s.1, (put k s.2).2)) A := by
  have wide {β : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) β} (h : Only o' p) : Only (onBelow o') (p.via (Tamper.widen (D' := D'))) := by
    induction p with
    | ret a => trivial
    | draw q f ih => exact fun b => ih b (h b)
    | ask y f ih => rcases y with x | z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r => ih r (h r)]
  refine congrArg odds (congrFun ((run_relayed _ _ (onBelow o) (onBelow o') no no' (profile_passing pr) (fun i => (wide (only i)).map _)
    (fun a s => ?_) _ _ _ _ _ A).trans (drawn_abs (apart L Γ) (passing_host L Γ o o' _ _ lost false pr down _ _)
      (passing_last L Γ o o' _ _ lost false down _ _) (fun i => ?_) (fun d t s => ?_) A)) ())
  · obtain ⟨_ | b, s⟩ := s
    exacts [trivial, (wide (ends a s)).map _]
  · refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) ((mm ..).trans (mb ..)).symm))
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ (Tamper.serve_widen Γ o' _ false _ _ none (.inr (only _)) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
  · rfl
/-- The two compositions, for first steps that are maps of the plain ones. -/
theorem chance_boxed' (L : Layer I R α I' R' Bool) (Γ : Game I' R' Bool) (ends : Bool → Γ.σ → Bool)
    (quiet : ∀ a t, Γ.last a t = pure (ends a t)) (keeps : ∀ t, ends false t = false) {o no} (mv : D → L.σ → Bool × L.σ) (shown : I → I)
    (μ : D₀ → Unit → L.σ → PMF κ) (put : κ → L.σ → ρ × L.σ) (B) :
    Γ.chance ((twice L o no false mv (fun i => (fun y => (shown y.1, (), y.2)) <$> L.first i) μ put).run B) =
      Game.chance (twice (L.comp Γ) o no false (fun d s => ((mv d s.1).1, (mv d s.1).2, s.2))
        (fun i => (fun y => (shown y.1, (), y.2)) <$> (L.comp Γ).first i)
        (fun c t s => μ c t s.1) fun k s => ((put k s.1).1, (put k s.1).2, s.2)) B := by
  refine (chance_boxed L Γ ends quiet keeps mv _ μ put B).trans (congrArg (fun f => Game.chance (twice (L.comp Γ) o no false _ f _ _) B)
    (funext fun i => Eq.trans (bind_congr fun y => ?_) (mb ..).symm))
  refine (congrArg _ (Common.serve_map ..)).trans ((mm ..).trans (Eq.symm ?_)); exact (mm ..).trans rfl
theorem chance_relayed' [Nonempty ρ'] (L : Layer I R α I' R' α') (Γ : Game I' R' α') {o o' no no' c} (pr : L.Profile o o' c)
    (only : ∀ i, Only o' (L.first i)) (ends : ∀ a s, Only o' (L.last a s)) (lost : α') (down : D → D') (mv : D → L.σ → L.σ)
    (mv' : D' → Γ.σ → Bool × Γ.σ) (shown : I → I) (up : ρ' → ρ) (store : ρ' → L.σ → L.σ) (φ : I' × Γ.σ → I' × Unit × Γ.σ)
    (μ : D₀ → Unit → Γ.σ → PMF κ) (put : κ → Γ.σ → ρ' × Γ.σ) (φ' : I × L.σ × Γ.σ → I × Unit × L.σ × Γ.σ)
    (step : ∀ y, (fun r => (shown r.1.1, (), r.1.2, r.2)) <$> (L.first (φ y).1).serve (Γ.inner L.V) (φ y).2.2 =
      (fun r => φ' (r.1.1, r.1.2, r.2)) <$> (L.first y.1).serve (Γ.inner L.V) y.2) (A) :
    Game.chance (twice Γ o' no' false mv' (fun i => φ <$> Γ.first i) μ put) ((relayed (passing L o (fun x => no (.inl x)) lost down
      fun d s => pure (mv d s)) (onBelow o) no shown up fun r s => (s.1, store r s.2)).run A) =
    Game.chance (twice (L.comp Γ) o no false (fun d s => ((mv' (down d) s.2).1, mv d s.1, (mv' (down d) s.2).2))
      (fun i => φ' <$> (L.comp Γ).first i) (fun c t s => μ c t s.2) fun k s => (up (put k s.2).1, store (put k s.2).1 s.1, (put k s.2).2)) A := by
  refine (chance_relayed L Γ pr only ends lost down mv mv' shown up store _ μ put A).trans
    (congrArg (fun f => Game.chance (twice (L.comp Γ) o no false _ f _ _) A) (funext fun i => ?_))
  refine (congrArg (· >>= _) (right_map ..)).trans ((bm ..).trans (Eq.trans (bind_congr fun y => ?_) (mb ..).symm))
  exact (step y).trans (Eq.symm ((mm ..).trans rfl))
/-- A layer whose calls are served by srv, in one piece. -/
theorem play_served {Q₂ υ : Type} {R₂ : Q₂ → Type} {ν : (z : Z) → PMF (V z)} (L : Layer I R α Unit R' Bool)
    (srv : (y : Q' ⊕ L.Z) → υ → Prog (Q₂ ⊕ Z) (Two R₂ V) (Two R' L.V y × υ)) (u₀ : υ) {o no} (mv : D → L.σ → Bool × L.σ) (shown : I → I)
    (μ : D₀ → Unit → L.σ → PMF κ) (put : κ → L.σ → ρ × L.σ) (B) :
    let K : Layer I R α Unit R₂ Bool := ⟨L.σ × υ, Z, V, ν, fun _ => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first ()).serve srv u₀,
      fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve srv s.2, fun a s => Prod.fst <$> (L.last a s.1).serve srv s.2⟩
    let M := twice L o no false mv (fun i => (fun y => (shown y.1, (), y.2)) <$> L.first i) μ put
    let M' := twice K o no false (fun d s => ((mv d s.1).1, (mv d s.1).2, s.2)) (fun i => (fun y => (shown y.1, (), y.2)) <$> K.first i)
      (fun c t s => μ c t s.1) fun k s => ((put k s.1).1, (put k s.1).2, s.2)
    play (M'.first ()) M'.host M'.last B = (play (M.first ()) M.host M.last B).serve srv u₀ >>= fun r => pure r.1 := by
  intro K M M'
  refine Eq.symm ((Whole.Routed.play_nest _ _ _ _ _ (fun r => pure r.1) B).symm.trans (play_abs
    (fun s : Option Unit × Option Bool × L.σ × υ => ((s.1, s.2.1, s.2.2.1), s.2.2.2)) ?_ (fun x s => ?_) (fun a s => ?_) B))
  · refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ ((Common.serve_map ..).trans (congrArg _ (Common.serve_map ..)))))).trans ?_
    refine ((mm ..).trans ((mm ..).trans (mm ..))).trans (Eq.symm ((mm ..).trans ((mm ..).trans ((mm ..).trans ?_)))); exact (mm ..).trans rfl
  · obtain ⟨t, b, s, u⟩ := s
    rcases x with (x | d) | c
    · by_cases h' : t.isNone ∨ o x
      swap
      · refine (congrArg (fun p => _ <$> Prog.serve srv p u) (if_neg h')).trans (Eq.symm ?_)
        exact congrArg (fun p => _ <$> p) (if_neg h')
      refine (congrArg (fun p => _ <$> Prog.serve srv p u) (if_pos h')).trans (Eq.symm ((congrArg (fun p => _ <$> p) (if_pos h')).trans ?_))
      by_cases h : b.isSome ∨ o x
      · refine (congrArg (fun p => _ <$> _ <$> p) (if_pos h)).trans (Eq.symm ((congrArg (fun p => _ <$> Prog.serve srv (_ <$> p) u) (if_pos h)).trans ?_))
        refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ (Common.serve_map ..)))).trans ?_
        refine ((mm ..).trans (mm ..)).trans (Eq.symm ((mm ..).trans ((mm ..).trans ?_))); exact (mm ..).trans rfl
      · refine (congrArg (fun p => _ <$> _ <$> p) (if_neg h)).trans (Eq.symm ?_)
        exact congrArg (fun p => _ <$> Prog.serve srv (_ <$> p) u) (if_neg h)
    · cases t <;> cases b <;> rfl
    · cases t <;> rfl
  · obtain ⟨t, _ | b, s, u⟩ := s
    · rfl
    refine (congrArg (· >>= _) (Common.serve_map ..)).trans ((bm ..).trans (Eq.symm ?_))
    exact mm ..

/-! ## At a fixed table -/
variable {o : Q → Bool} {no : (x : Q ⊕ D) → Named R D x}
/-- The value of a program from a state before the choice. -/
def ahead (M : Fix I R α) (o : Q → Bool) (no : (x : Q ⊕ D) → Named R D x) (mv : D → M.σ → Bool × M.σ) (μ : D₀ → τ → M.σ → PMF κ)
    (put : κ → M.σ → ρ × M.σ) (p : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α) (t : τ) (s : M.σ) : ℝ≥0∞ :=
  before (M.late o (fun x => no (.inl x)) fun d s => .pure (mv d s)) (onBelow o) no
    (fun c t s => (μ c t s.2).map fun k => ((put k s.2).1, s.1, (put k s.2).2)) p t (none, s)
theorem worth_twice {Γ : Game I R α} {g} {M : Fix I R α} (e : Γ.fix g = M) {mv : D → Γ.σ → Bool × Γ.σ} {first : Unit → _}
    {μ : D₀ → τ → Γ.σ → PMF κ} {put : κ → Γ.σ → ρ × Γ.σ} (mv' : D → M.σ → Bool × M.σ) (start : PMF (I × τ × M.σ))
    (μ' : D₀ → τ → M.σ → PMF κ) (put' : κ → M.σ → ρ × M.σ) (h : HEq mv mv') (h₀ : HEq (fixed g (raise (first ()))) start) (h₁ : HEq μ μ')
    (h₂ : HEq put put') (A) : (Game.fix (twice Γ o no false mv first μ put) g).worth A =
      avg start fun y => ahead M o no mv' μ' put' (A y.1) y.2.1 y.2.2 := by
  subst e; cases h; cases h₀; cases h₁; cases h₂
  have late' := fix_late Γ o (fun x => no (.inl x)) (fun d s => pure (mv d s)) g
  refine (congrArg (Proof.Up.Fix.worth · A) (fix_drawn ..)).trans ((worth_drawn ..).trans ?_)
  refine (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun y => ?_)))
  have same {M M' : Fix I (Named R D) α} (e : M = M') {m m' s s'} (a : HEq m m') (b : HEq s s') :
      before (D := D₀) (ρ := ρ) M (onBelow o) no m (A y.1) y.2.1 s = before M' (onBelow o) no m' (A y.1) y.2.1 s' := by
    subst e; cases a; cases b; rfl
  exact same late' (heq_of_eq (funext fun c => funext fun t => funext fun s => rfl)) .rfl
/-- The first step of a composition, at a fixed table. -/
theorem avg_first {Z₀ β γ δ : Type} {V₀ : Z₀ → Type} (Γ : Game I' R' α') (g : (z : Z₀ ⊕ Γ.Z) → Two V₀ Γ.V z) {M : Fix I' R' α'}
    (e : Γ.fix (fun z => g (.inr z)) = M) (p : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β) (q : β → Prog (Q' ⊕ Z₀) (Two R' V₀) γ) (s : β → Γ.σ)
    (f : β → γ × Γ.σ → δ) (s' : β → M.σ) (f' : β → γ × M.σ → δ) (hs : HEq s s') (hf : HEq f f') (F) :
    avg (fixed g (raise (right p >>= fun y => f y <$> (q y).serve (Γ.inner V₀) (s y)))) F =
      avg (fixed (fun z => g (.inr z)) (raise p)) fun y => val (beside (fun z => g (.inl z)) M.host) (fun a t => F (f' y (a, t))) (q y) (s' y) := by
  subst e; cases hs; cases hf
  have e : (fun y t => fixed g (raise (Γ.inner V₀ y t))) = beside (fun z => g (.inl z)) (Γ.fix fun z => g (.inr z)).host := by
    funext y t; rcases y with x | z; exacts [Proof.Up.fixed_right .., rfl]
  refine (congrArg (avg · F) ((congrArg _ (raise_bind ..)).trans (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans
    (congrArg₂ avg (Proof.Up.fixed_right ..) (funext fun y => ?_)))
  refine (congrArg (avg · F) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans ((Hyb.avg_map ..).trans ?_)
  rw [raise_serve, Proof.Up.fixed_serve, e]; rfl
/-- The same, for a first step that is a map of the first step below. -/
theorem worth_mapped {Γ : Game I R α} {g} {M : Fix I R α} (e : Γ.fix g = M) {mv : D → Γ.σ → Bool × Γ.σ} {first : Unit → _}
    {μ : D₀ → τ → Γ.σ → PMF κ} {put : κ → Γ.σ → ρ × Γ.σ} {φ : I × Γ.σ → I × τ × Γ.σ} (start : first () = φ <$> Γ.first ())
    (mv' : D → M.σ → Bool × M.σ) (φ' : I × M.σ → I × τ × M.σ) (μ' : D₀ → τ → M.σ → PMF κ) (put' : κ → M.σ → ρ × M.σ) (h : HEq mv mv')
    (h₀ : HEq φ φ') (h₁ : HEq μ μ') (h₂ : HEq put put') (A) : (Game.fix (twice Γ o no false mv first μ put) g).worth A =
      avg M.first fun y => ahead M o no mv' μ' put' (A (φ' y).1) (φ' y).2.1 (φ' y).2.2 := by
  subst e; cases h; cases h₀; cases h₁; cases h₂
  refine (worth_twice rfl mv ((Γ.fix g).first.map φ) μ put .rfl (heq_of_eq ?_) .rfl .rfl A).trans (Hyb.avg_map ..)
  exact (congrArg (fun p => fixed g (raise p)) start).trans ((congrArg _ (raise_map ..)).trans (fixed_map ..))
variable {M : Fix I R α} {M' : Fix I' R α} {mv : D → M.σ → Bool × M.σ} {mv' : D → M'.σ → Bool × M'.σ} {μ : D₀ → τ → M.σ → PMF κ}
  {μ' : D₀ → τ' → M'.σ → PMF κ} {put : κ → M.σ → ρ × M.σ} {put' : κ → M'.σ → ρ × M'.σ} {s : M.σ} {s' : M'.σ} {t : τ} {t' : τ'}
/-- Both games draw from one law and give one reply. Then a bound from the choice on bounds the whole run. -/
theorem ahead_at (P : Prog ((Q ⊕ D) ⊕ D₀) (Drawn (Named R D) D₀ ρ) α → Prop)
    (draw : ∀ β q f, P (.draw (β := β) q f) → ∀ b ∈ q.support, P (f b)) (ask : ∀ y f, P (.ask y f) → ∀ r, P (f r))
    (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ F' (r, s')) → avg (M.host x s) F ≤ avg (M'.host x s') F')
    (law : ∀ c, μ c t s = μ' c t' s') (rest : ∀ c, ∀ k ∈ (μ c t s).support, (put k s).1 = (put' k s').1 ∧ ∀ q, P q →
      since M o (fun x => no (.inl x)) mv (erase q) (put k s).2 ≤ since M' o (fun x => no (.inl x)) mv' (erase q) (put' k s').2)
    (p) (hp : P p) : ahead M o no mv μ put p t s ≤ ahead M' o no mv' μ' put' p t' s' := by
  rw [← one_mul (ahead M' o no mv' μ' put' p t' s'), ← add_zero (1 * _)]
  refine before_le (onBelow o) no P draw ask (fun _ => rfl) (fun x F F' hx u => ?_) (fun c q h => ?_) p hp
  · rcases x with x | d
    swap; · cases hx
    rw [one_mul, add_zero]
    refine (congrArg (avg · _) (if_pos (.inr hx))).trans_le (le_of_le_of_eq ?_ (congrArg (avg · _) (if_pos (.inr hx)).symm))
    rw [Hyb.avg_map, Hyb.avg_map]
    exact ora x _ _ hx fun r => by simpa using u r
  · rw [one_mul, add_zero, Hyb.avg_map, Hyb.avg_map, ← law]
    exact avg_le_avg fun k m => (rest c k m).1 ▸ (rest c k m).2 _ (h _)
theorem ahead_all (ora : ∀ x F F', o x → (∀ r, F (r, s) ≤ F' (r, s')) → avg (M.host x s) F ≤ avg (M'.host x s') F')
    (law : ∀ c, μ c t s = μ' c t' s') (rest : ∀ c, ∀ k ∈ (μ c t s).support, (put k s).1 = (put' k s').1 ∧ ∀ q,
      since M o (fun x => no (.inl x)) mv q (put k s).2 ≤ since M' o (fun x => no (.inl x)) mv' q (put' k s').2) (p) :
    ahead M o no mv μ put p t s ≤ ahead M' o no mv' μ' put' p t' s' :=
  ahead_at (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ora law (fun c k m => ⟨(rest c k m).1, fun _ _ => (rest c k m).2 _⟩) p trivial
theorem ahead_le_one (h : ∀ a s, M.fin a s ≤ 1) (p) : ahead M o no mv μ put p t s ≤ 1 :=
  before_le_one _ _ (fun a s => by dsimp only; split_ifs; exacts [h .., zero_le]) _
/-- A comparison at each fixed table, in the terms of any forms M and M' of the two games below. -/
theorem twice_compare [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)} 
    {Δ : Game I R α} {Δ' : Game I R α} {mv μ put mv' μ' put'} {first : Unit → _} {first' : Unit → _} (A) (p : Prog Z V Bool)
    (a : ((z : Z) → V z) → ℝ≥0∞) (b : ((z : Z) → V z) → ℝ≥0∞) (Q₁ : Part Δ ν) (Q₂ : Part Δ' ν)
    (e : ∀ g, (Game.fix (twice (D₀ := D₀) (τ := τ) (κ := κ) (ρ := ρ) Δ o no false mv first μ put) (Q₁.pull g)).worth A = a g)
    (e' : ∀ g, (Game.fix (twice (τ := τ') (κ := κ') Δ' o no false mv' first' μ' put') (Q₂.pull g)).worth A = b g)
    (le : ∀ g, a g ≤ b g + fixed g p true) : Game.chance (twice Δ o no false mv first μ put) A ≤
      Game.chance (twice Δ' o no false mv' first' μ' put') A + (lazy ν p (fun _ => none) true).toReal :=
  Proof.Up.compare (Γ := twice Δ o no false mv first μ put) (Γ' := twice Δ' o no false mv' first' μ' put') ⟨Q₁.e, Q₁.m, Q₁.inj, Q₁.law⟩
    ⟨Q₂.e, Q₂.m, Q₂.inj, Q₂.law⟩ A A p fun g => (e g).trans_le ((le g).trans_eq (congrArg (· + _) (e' g).symm))
theorem twice_le [∀ z, Countable (V z)] {ν : (z : Z) → PMF (V z)}
    {Δ : Game I R α} {Δ' : Game I R α} {mv μ put mv' μ' put'} {first : Unit → _} {first' : Unit → _} (A)
    (a : ((z : Z) → V z) → ℝ≥0∞) (b : ((z : Z) → V z) → ℝ≥0∞) (Q₁ : Part Δ ν) (Q₂ : Part Δ' ν)
    (e : ∀ g, (Game.fix (twice (D₀ := D₀) (τ := τ) (κ := κ) (ρ := ρ) Δ o no false mv first μ put) (Q₁.pull g)).worth A = a g)
    (e' : ∀ g, (Game.fix (twice (τ := τ') (κ := κ') Δ' o no false mv' first' μ' put') (Q₂.pull g)).worth A = b g)
    (le : ∀ g, a g ≤ b g) : Game.chance (twice Δ o no false mv first μ put) A ≤ Game.chance (twice Δ' o no false mv' first' μ' put') A := by
  simpa [lazy_pure] using twice_compare A (pure false) a b Q₁ Q₂ e e' fun g => (le g).trans le_self_add
def partTwice {Γ : Game I R α} {ν : (z : Z) → PMF (V z)} (P : Part Γ ν) (o) (no : (x : Q ⊕ D) → Named R D x) (mv) (first : Unit → _)
    (μ : D₀ → τ → Γ.σ → PMF κ) (put : κ → Γ.σ → ρ × Γ.σ) : Part (twice Γ o no false mv first μ put) ν := ⟨P.e, P.m, P.inj, P.law⟩
end Graupel.IdealKeygen
