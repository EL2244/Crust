import Adaptive.Records.Statement.SeedsDirect
import Adaptive.Records.Proof.Seeds
import Quantum.Lift.Proof.AloneTools
/-! # Seeds and coins read from one random oracle -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function Tables Net Link Link.Seeds
open Quantum hiding mean mean_map mean_bind mean_const serve_map
open scoped ENNReal
variable {G₀ W I α K S T β γ : Type} {R₀ : G₀ → Type} {V : W → Type} {N : Net (G₀ ⊕ W) (Two R₀ V) I α} [Fintype T] [Nonempty T]
  {L : Link N K S T} {D : L.Seeds} (E₀ : Env G₀ R₀) (ν : (w : W) → PMF (V w))

def hostW (L : Link N K S T) : (x : L.Side) → L.Γ.Book L.n × Tab V × E₀.σ → PMF (Side.Reply L x × L.Γ.Book L.n × Tab V × E₀.σ) :=
  plainSide L (hosted E₀ (keeps ν) fun _ => none)
def evW (q : Under L β) (Y : Hashes L) (b : L.Γ.Book L.n) (U : Tab V) (e : E₀.σ)
    (F : β → Hashes L → L.Γ.Book L.n → Tab V → E₀.σ → ℝ≥0∞) : ℝ≥0∞ :=
  ev (hostW E₀ ν L) (fun _ => unif L.Y) q Y (b, U, e) fun a Y u => F a Y u.1 u.2.1 u.2.2
variable {E₀ ν} {Y : Hashes L} {b : L.Γ.Book L.n} {U U' : Tab V} {e : E₀.σ}
theorem evW_pure (a : β) (F) : evW E₀ ν (pure a) Y b U e F = F a Y b U e := by simp only [evW, ev_pure]
theorem evW_bind (q : Under L β) (f : β → Under L γ) (F) :
    evW E₀ ν (q >>= f) Y b U e F = evW E₀ ν q Y b U e fun a Y b U e => evW E₀ ν (f a) Y b U e F := by simp only [evW, ev_bind]
theorem evW_map (q : Under L β) (f : β → γ) (F) : evW E₀ ν (f <$> q) Y b U e F = evW E₀ ν q Y b U e fun a => F (f a) := by
  simp only [evW, ev_map]
theorem evW_sample (p : PMF β) (F) : evW E₀ ν (sample p) Y b U e F = mean p fun a => F a Y b U e := by simp only [evW, ev_sample]
theorem evW_draw (p : PMF β) (k : β → Under L γ) (F) : evW E₀ ν (.draw p k) Y b U e F = mean p fun a => evW E₀ ν (k a) Y b U e F := by
  simp only [evW, ev_draw]
theorem evW_up (x : L.Side) (F) : evW E₀ ν (call (Sum.inl x)) Y b U e F =
    mean (hostW E₀ ν L x (b, U, e)) fun r => F r.1 Y r.2.1 r.2.2.1 r.2.2.2 :=
  ev_up (g := hostW E₀ ν L) x fun a Y u => F a Y u.1 u.2.1 u.2.2
abbrev ask (L : Link N K S T) (w : W) : Under L (V w) := call (Sum.inl (Sum.inl (Sum.inr w)))
theorem evW_side (y : G₀ ⊕ W) (F) : evW (L := L) E₀ ν (call (Sum.inl (Sum.inl y))) Y b U e F =
    mean (lawWith E₀.answer (keeps ν y U) e) fun r => F r.1.1 Y b r.1.2 r.2 :=
  (evW_up (Sum.inl y) F).trans ((mean_map ..).trans (mean_map ..))
theorem evW_some {w v} (h : U w = some v) (F) : evW E₀ ν (ask L w) Y b U e F = F v Y b U e :=
  (evW_side (.inr w) F).trans (by simp only [keeps, h, mean_lawWith_pure])
theorem evW_none {w} (h : U w = none) (F) : evW E₀ ν (ask L w) Y b U e F = mean (ν w) fun v => F v Y b (update U w (some v)) e :=
  (evW_side (.inr w) F).trans (by simp only [keeps, h, mean_lawWith_map, mean_lawWith_sample])
theorem serve_law {Γ : Scheme} {n : ℕ} (logs : Prop) (x : Γ.Call n) (b : Γ.Book n) : ∃ p : PMF (x.Reply × Γ.Book n),
    ∀ {X τ : Type} {RX : X → Type} (g : (x : X) → τ → PMF (RX x × τ)) t F,
      mean (lawWith g (Scheme.serve logs x b) t) F = mean p fun r => F (r, t) := by
  rcases x with _ | ⟨j, m⟩ | _ | _
  case sign => exact ⟨(Γ.sign (b.key j).2 m).map fun y => (y, { b with signed := (j, m) :: b.signed }), fun g t F => by
    simp only [Scheme.serve, Scheme.serveBy, mean_lawWith_map, mean_lawWith_sample, mean_map]⟩
  all_goals exact ⟨.pure _, fun g t F => (mean_lawWith_pure ..).trans (mean_pure _ fun r => F (r, t)).symm⟩
def reads : L.Side ⊕ (Fin 1 → K) × L.box.X → Bool | .inl (.inl (.inr _)) => true | _ => false
/-- Code that does not read the oracle leaves its table as it is. -/
theorem frame {q : Under L β} (hq : Law.Calls reads q 0) {F F'} (H : ∀ a Y b e, F a Y b U e = F' a Y b U' e) :
    evW E₀ ν q Y b U e F = evW E₀ ν q Y b U' e F' := by
  induction q generalizing Y b e with
  | ret a => exact (evW_pure ..).trans ((H ..).trans (evW_pure ..).symm)
  | draw l k ih => rw [evW_draw, evW_draw]; exact mean_congr _ fun v m => ih v (hq v m)
  | ask x k ih =>
    have step (U F) : evW E₀ ν (.ask x k) Y b U e F = evW E₀ ν (call x) Y b U e fun a Y b U e => evW E₀ ν (k a) Y b U e F :=
      evW_bind (call x) k F
    rw [step, step]
    rcases x with ((y | w) | x) | z
    · refine (evW_side (.inl y) _).trans (.trans ?_ (evW_side (.inl y) _).symm)
      simp only [keeps, mean_lawWith_map]
      exact mean_congr _ fun r _ => ih r.1 (hq.2 _)
    · exact absurd hq.1 (by simp [reads])
    · obtain ⟨l, hl⟩ := serve_law False x b
      have sg (U F) : evW E₀ ν (call (Sum.inl (Sum.inr x))) Y b U e F = mean l fun r => F r.1 Y r.2 U e :=
        (evW_up (Sum.inr x) F).trans ((mean_map ..).trans (hl _ _ _))
      rw [sg, sg]
      exact mean_congr _ fun r _ => ih r.1 (hq.2 _)
    · change evW E₀ ν (cell z) Y b U e _ = evW E₀ ν (cell z) Y b U' e _
      rcases n : Y z with _ | v
      · rw [evW, evW, ev_none n, ev_none n]; exact mean_congr _ fun v _ => ih v (hq.2 _)
      · rw [evW, evW, ev_some n, ev_some n]; exact ih v (hq.2 _)
theorem quiet_bare {p : Prog (G₀ ⊕ W) (Two R₀ V) β} (h : p.Calls Sum.isRight 0) : (bare (L := L) p).Calls reads 0 := by
  refine (Prog.Calls.via (k := 1) (fun y => ?_) h).mono le_rfl
  rcases y with y | w <;> exact .call _
theorem quiet_code (ha : ∀ a s, (N.act a s).Calls Sum.isRight 0) (ht : ∀ p q m s, (N.take p q m s).Calls Sum.isRight 0) (pub) (x : L.Call)
    (s m) (hx : ∀ y, x = .pub (.ask y) → (N.oracle y s.1).Calls Sum.isRight 0) : (Seeds.boxed (code pub x s) m).Calls reads 0 := by
  let o : L.box.Call L.Side → Bool := fun | .other (.inl (.inr _)) => true | _ => false
  have m0 {β} {p : Prog (G₀ ⊕ W) (Two R₀ V) β} (h : p.Calls Sum.isRight 0) : (machine (L := L) p).Calls o 0 := by
    refine (Prog.Calls.via (k := 1) (fun y => ?_) h).mono le_rfl
    rcases y with y | w <;> exact .call _
  have k0 {β} (p : Setting L β) : (keys p).Calls o 0 := by
    refine Prog.Calls.via (k := 0) (m := 0) (fun y => ?_) (Prog.Calls.none p 0)
    rcases y with _ | _ | _ <;> exact .call_zero rfl _
  have rd (p ct z) : (Link.read (L := L) p ct z).Calls o 0 := .map (.call_zero rfl _)
  refine (Prog.Calls.serve (o := o) (k := 1) (m := 0) (h := pointed L) (fun c m => ?_) ?_ m).mono le_rfl
  · rcases c with _ | _ | _ | _ | ((y | w) | y) <;> simp only [pointed, Box.host]
    · split_ifs; exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
    · generalize Box.pickOne _ = w
      rcases w with _ | _ <;> trivial
    · trivial
    · trivial
    all_goals exact .map (.call _)
  · rcases x with (y | a | ⟨p, q, m⟩ | _) | ⟨_, ct, z⟩ | x | ⟨x, u, i, k⟩ | ⟨x, u, p, k, t, y⟩
    · exact .map (m0 (.map (hx y rfl)))
    · exact .map (m0 (ha ..))
    · exact .map (m0 (.ite (.map (ht ..)) (.pure _ _)))
    · exact .map (m0 (.pure _ _))
    · exact .map (rd ..)
    · exact .map (k0 _)
    · refine .ite (.bind (a := 0) (b := 0) (k0 _) fun w => ?_) (.pure _ _)
      split
      exacts [.map (.bind (rd ..) fun _ => .bind (rd ..) fun _ => .pure _ 0), .pure _ _]
    · refine .ite (.bind (a := 0) (b := 0) (k0 _) fun w => ?_) (.pure _ _)
      rcases w with _ | w
      · exact .pure _ _
      · refine .bind (a := 0) (b := 0) (.bind (rd ..) fun _ => .bind (rd ..) fun _ => .pure _ 0) fun b => ?_
        rcases b with _ | b
        exacts [.pure _ _, .map (m0 (ht ..))]
/-- Reads at new and unequal points give uniform values. -/
theorem fill [Fintype β] [Nonempty β] (pt : L.E → W) (inj : Injective pt) (dec : ∀ x, V (pt x) → β) (law : ∀ x, (ν _).map (dec x) = unif β)
    (new : ∀ x, U (pt x) = none) {F} {C : (L.E → β) → ℝ≥0∞} (H : ∀ v U', (∀ x, (U' (pt x)).map (dec x) = some (v x)) →
      (∀ w, (∀ x, w ≠ pt x) → U' w = U w) → F v Y b U' e = C v) :
    evW E₀ ν (Seeds.all fun x => dec x <$> ask L (pt x)) Y b U e F = mean (unif (L.E → β)) C := by
  have go (k : ℕ) (f : Fin k → L.E) (hf : Injective f) (U : Tab V) (new : ∀ i, U (pt (f i)) = none) (F) (C : (Fin k → β) → ℝ≥0∞)
      (H : ∀ v U', (∀ i, (U' (pt (f i))).map (dec _) = some (v i)) → (∀ w, (∀ i, w ≠ pt (f i)) → U' w = U w) → F v Y b U' e = C v) :
      evW E₀ ν (each k fun i => dec _ <$> ask L (pt (f i))) Y b U e F = mean (unif (Fin k → β)) C := by
    induction k generalizing U with
    | zero => exact (evW_pure ..).trans ((H _ U (fun i => i.elim0) fun _ _ => rfl).trans
        ((mean_congr _ fun v _ => congrArg C (Subsingleton.elim _ _)).trans (mean_const ..)).symm)
    | succ k ih =>
      rw [← mean_unif_congr (Fin.consEquiv fun _ => β), mean_unif_prod, ← law (f 0), mean_map, each_succ, evW_bind, evW_map, evW_none (new 0)]
      refine mean_congr _ fun r _ => ?_
      have ne (i : Fin k) : pt (f i.succ) ≠ pt (f 0) := fun h => Fin.succ_ne_zero i (hf (inj h))
      simp only [evW_bind, evW_pure]
      refine ih (fun i => f i.succ) (fun i j h => Fin.succ_injective _ (hf h)) _ (fun i => (put_ne (ne i) ..).trans (new _)) _ _
        fun v U' h1 h2 => H _ U' (fun i => ?_) fun w hw => (h2 w fun i => hw _).trans (put_ne (hw 0) ..)
      refine Fin.cases ?_ (fun i => h1 i) i
      rw [h2 _ fun i => (ne i).symm, put_self]; rfl
  rw [Seeds.all, evW_map, ← mean_unif_congr (Equiv.arrowCongr (Fintype.equivFin L.E).symm (Equiv.refl β))]
  refine go _ _ (Equiv.injective _) U (fun _ => new _) _ _ fun v U' h1 h2 => H _ U' (fun x => ?_) fun w hw => h2 w fun _ => hw _
  have := h1 (Fintype.equivFin L.E x)
  rwa [Equiv.symm_apply_apply] at this

variable {pt : Option D.Λ → L.Label → W} {val : ∀ n x, V (pt n x) → x.Val}
/-- The one table and the table of the two parts. -/
structure Parts (pt : Option D.Λ → L.Label → W) (val : ∀ n x, V (pt n x) → x.Val) (seed : Fin L.n → D.Λ) (m : L.box.State)
    (U U' : Tab V) : Prop where
  off : ∀ n x, n ≠ seed x.owner → U (pt (some n) x) = U' (pt (some n) x)
  key : ∀ e, (U (pt (some (seed (L.lo e))) (.key e))).map (val _ _) = some (m.coins.1 e)
  coin : ∀ e, (U (pt (some (seed (L.hi e))) (.coin e (m.pub.1 e)))).map (val _ _) = some (m.coins.2 e)
  own : ∀ e ek, ek ≠ m.pub.1 e → (U (pt (some (seed (L.hi e))) (.coin e ek))).map (val _ _) = (U' (pt none (.coin e ek))).map (val _ _)
theorem direct_run (inj : Injective2 pt) (lc : ∀ n e ek, (ν _).map (val n (.coin e ek)) = unif L.Cn)
    (hq : ∀ n x s, D.value n x <$> N.oracle (D.query n x) s = val n x <$> call (Sum.inr (pt n x)))
    (ha : ∀ a s, (N.act a s).Calls Sum.isRight 0) (ht : ∀ p q m s, (N.take p q m s).Calls Sum.isRight 0)
    (ho : ∀ y s, (∀ n x, y ≠ D.query n x) → (N.oracle y s).Calls Sum.isRight 0) (p : Prog D.Call (Seeds.Call.Reply D) β)
    (hp : Law.Calls (fun | .old (.pub (.ask y)) => decide (∃ n x, y = D.query n x) | _ => false) p 0) {F}
    (hF : ∀ a Y b U U' e, F a Y b U e = F a Y b U' e) (seed X w m s) (h : Parts pt val seed m U U') :
    evW E₀ ν (p.serve directHost (seed, X, w, seeing m s)) Y b U e F = evW E₀ ν (p.serve (host True) (seed, X, w, seeing m s)) Y b U' e F := by
  have rd (n x σ) : D.value n x <$> bare (L := L) (N.oracle (D.query n x) σ) = val n x <$> ask L (pt n x) := by
    rw [bare, ← via_map, hq, via_map, via_call]
  have held {n x v U Y b e} (k : (U (pt n x)).map (val n x) = some v) (F) :
      evW E₀ ν (val n x <$> ask L (pt n x)) Y b U e F = F v Y b U e := by
    obtain ⟨r, a, rfl⟩ := Option.map_eq_some_iff.1 k
    rw [evW_map, evW_some a]
  have foreign {x ek U U' Y b e} (ne : ek ≠ m.pub.1 x) (h : Parts pt val seed m U U') {F F'}
      (H : ∀ v U U', Parts pt val seed m U U' → F v Y b U e = F' v Y b U' e) :
      evW E₀ ν (val _ (.coin x ek) <$> ask L (pt (some (seed (L.hi x))) (.coin x ek))) Y b U e F =
        evW E₀ ν (val _ (.coin x ek) <$> ask L (pt none (.coin x ek))) Y b U' e F' := by
    have c := h.own x ek ne
    rcases n' : U' (pt none (.coin x ek)) with _ | v' <;> rw [n'] at c
    · rw [evW_map, evW_map, evW_none (Option.map_eq_none_iff.1 c), evW_none n']
      have two (A : V (pt (some (seed (L.hi x))) (.coin x ek)) → ℝ≥0∞) (B : V (pt none (.coin x ek)) → ℝ≥0∞)
          (hAB : ∀ r r', val _ _ r = val _ _ r' → A r = B r') : mean (ν _) A = mean (ν _) B := by
        have sur (n) (v : L.Cn) : ∃ r, val n (.coin x ek) r = v := by
          have : v ∈ ((ν _).map (val n (.coin x ek))).support := by rw [lc]; exact PMF.mem_support_uniformOfFintype v
          obtain ⟨r, -, a⟩ := (PMF.mem_support_map_iff ..).1 this; exact ⟨r, a⟩
        choose g hg using sur none
        choose g' hg' using sur (some (seed (L.hi x)))
        calc mean (ν _) A = mean ((ν _).map (val _ (.coin x ek))) fun v => B (g v) := by
              rw [mean_map]; exact mean_congr _ fun r _ => hAB r _ (hg _).symm
          _ = mean ((ν _).map (val none (.coin x ek))) fun v => B (g v) := by rw [lc, lc]
          _ = mean (ν _) B := by
              rw [mean_map]; exact mean_congr _ fun r _ => (hAB (g' (val _ _ r)) _ ((hg' _).trans (hg _).symm)).symm.trans (hAB _ r (hg' _))
      refine two _ _ fun r r' a => (congrArg (F · Y b _ e) a).trans (H _ _ _ ⟨fun n y q => ?_, fun y => ?_, fun y => ?_, fun y k q => ?_⟩)
      · rw [put_ne (fun z => q (by obtain ⟨z₁, rfl⟩ := inj z; exact Option.some.inj z₁)), put_ne (fun z => by cases (inj z).1), h.off n y q]
      · rw [put_ne (fun z => by cases (inj z).2), h.key]
      · rw [put_ne (fun z => by cases (inj z).2; exact ne rfl), h.coin]
      · by_cases z : Label.coin y k = .coin x ek
        · cases z; rw [put_self, put_self]; exact congrArg some a
        · rw [put_ne (fun z' => z (inj z').2), put_ne (fun z' => z (inj z').2), h.own y k q]
    · rw [held c, held (congrArg _ n')]; exact H _ _ _ h
  induction p generalizing X w s Y b U U' e with
  | ret a => exact (evW_pure ..).trans ((hF ..).trans (evW_pure ..).symm)
  | draw l k ih => exact (evW_draw ..).trans ((mean_congr _ fun v a => ih v (hp v a) X w s h).trans (evW_draw ..).symm)
  | ask x k ih =>
    simp only [Prog.serve, ← Prog.bind_eq, evW_bind]
    have nx (y) := Law.calls_mono (hp.2 y) (Nat.sub_le ..)
    rcases x with x | ⟨n, x⟩ | ⟨x, ek⟩ | j <;> simp only [directHost, host, evW_map]
    · have keep : Leaves (fun y => ∃ s', y.2 = seeing m s') (Seeds.boxed (code m.pub x w) (seeing m s)) :=
        leaves_serve (Inv := fun m' => ∃ s', m' = seeing m s') (h := pointed L) (by
          rintro (_ | _ | _ | _ | _) _ ⟨s', rfl⟩ <;> simp only [pointed, Box.host]
          · split_ifs; exacts [fun _ => ⟨_, rfl⟩, ⟨_, rfl⟩]
          · generalize Box.pickOne _ = o
            rcases o with _ | _ <;> exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · exact fun _ => ⟨_, rfl⟩) _ ⟨s, rfl⟩
      let pin {δ} (U : Tab V) (C : (Link.Call.Reply x × N.St × N.Tally S) × L.box.State → Under L δ) (F) :=
        evW E₀ ν (Seeds.boxed (code m.pub x w) (seeing m s)) Y b U e fun y Y b U e => evW E₀ ν (C (y.1, seeing m y.2.seen)) Y b U e F
      have same {δ} (U : Tab V) (C : _ → Under L δ) (F) : evW E₀ ν (Seeds.boxed (code m.pub x w) (seeing m s)) Y b U e
          (fun y Y b U e => evW E₀ ν (C y) Y b U e F) = pin U C F := mean_congr _ fun y a => by
        obtain ⟨s', q⟩ := lawWith_leaves keep _ y a
        obtain ⟨⟨y₁, y₂⟩, y₃⟩ := y
        cases q; rfl
      refine (same U (fun y => (k y.1.1).serve directHost (seed, X, y.1.2, y.2)) F).trans (.trans ?_
        (same U' (fun y => (k y.1.1).serve (host True) (seed, X, y.1.2, y.2)) F).symm)
      refine frame (quiet_code ha ht _ x w _ ?_).law fun y Y b e => ih _ (nx _) X _ _ h
      rintro y rfl
      exact ho y _ (by simpa using hp.1)
    · rw [boxed_derived, evW_map, Seeds.readAt, show apart (L := L) _ = bare _ from rfl, rd]
      have off (ne : n ≠ seed x.owner) : evW E₀ ν (val _ x <$> ask L (pt (some n) x)) Y b U e
            (fun a Y b U e => evW E₀ ν ((k a).serve directHost (seed, X, w, seeing m s)) Y b U e F) =
          evW E₀ ν (val _ x <$> ask L (pt (some n) x)) Y b U' e
            fun a Y b U e => evW E₀ ν ((k a).serve (host True) (seed, X, w, seeing m s)) Y b U e F := by
        have c := h.off n x ne
        rw [evW_map, evW_map]
        rcases n' : U' (pt (some n) x) with _ | v <;> rw [n'] at c
        · rw [evW_none c, evW_none n']
          have far {y} : pt (some (seed (Label.owner y))) y ≠ pt (some n) x := fun z => ne (by
            obtain ⟨z₁, rfl⟩ := inj z; exact (Option.some.inj z₁).symm)
          refine mean_congr _ fun v _ => ih _ (nx _) X w s ⟨fun n' y q => ?_, fun y => ?_, fun y => ?_, fun y k q => ?_⟩
          · by_cases z : pt (some n') y = pt (some n) x
            · obtain ⟨z₁, rfl⟩ := inj z
              cases z₁; rw [put_self, put_self]
            · rw [put_ne z, put_ne z, h.off n' y q]
          · exact (congrArg _ (put_ne (far (y := .key y)) ..)).trans (h.key y)
          · exact (congrArg _ (put_ne (far (y := .coin y _)) ..)).trans (h.coin y)
          · exact (congrArg _ (put_ne (far (y := .coin y k)) ..)).trans ((h.own y k q).trans (congrArg _ (put_ne (fun z => by cases (inj z).1) ..).symm))
        · rw [evW_some c, evW_some n']; exact ih _ (nx _) X w s h
      by_cases hit : n = seed x.owner
      · subst hit
        rcases x with x | ⟨x, ek⟩ <;> simp only [derived, true_or, and_self, if_true]
        · rw [evW_pure]; exact (held (h.key x) _).trans (ih _ (nx _) X w s h)
        · split
          · next q => subst q; rw [evW_pure]; exact (held (h.coin x) _).trans (ih _ (nx _) X w s h)
          · next q => rw [rd]; exact foreign q h fun v _ _ h => ih v (nx _) X w s h
      · rcases x with x | ⟨x, ek⟩ <;> simp only [derived, hit, false_and, if_false] <;> rw [rd] <;> exact off hit
    · rw [boxed_other, evW_map, other]
      split
      · rw [evW_pure, evW_pure]; exact ih _ (nx _) X w s h
      · next q =>
        rw [evW_map, Seeds.readAt, show apart (L := L) _ = bare _ from rfl, rd, ← Functor.map_map (D.value none (.coin x ek)) some, rd, evW_map (f := some)]
        exact foreign q h fun v _ _ h => ih _ (nx _) X w s h
    · simp only [evW_pure]
      split <;> exact ih _ (nx _) _ w s h
theorem directly : Direct := by
  intro G₀ W I α K S T R₀ V N _ _ L D E₀ ν pt val r A inj lk lc hq hs ha ht hw ho hA
  have rd (n x σ) : Seeds.readAt (D := D) σ n x = val _ x <$> ask L (pt (some n) x) := by
    rw [Seeds.readAt, Seeds.apart, ← via_map, hq, via_map, via_call]
  let last (w : α × D.State) : Under L Prop := (·.1 ∧ w.2.2.2.1.2.2 ≤ r) <$> Seeds.boxed (machine (N.win w.1 w.2.2.2.1.1)) w.2.2.2.2
  let fin (w : α × D.State) (Y : Hashes L) (b : L.Γ.Book L.n) (U : Tab V) (e : E₀.σ) := evW E₀ ν (last w) Y b U e fun a _ _ _ _ => ind a
  have hfin (w Y b U U' e) : fin w Y b U e = fin w Y b U' e :=
    frame (by simp only [last, boxed_machine]; exact (Prog.Calls.map (.map (quiet_bare (hw ..)))).law) fun _ _ _ _ => rfl
  refine congrArg ENNReal.toReal ((pr_aside _ _).trans (.trans (mean_congr _ fun u hu => ?_) (late_left _).symm))
  obtain ⟨b, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨t, ht', rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht'
  refine .trans ?_ (ev_opening _ _).symm
  change evW E₀ ν ((bare N.start >>= fun y => askKeys L >>= fun vk => sample (unif (Fin L.n → D.Λ)) >>= fun seed =>
      (Seeds.all fun e => Seeds.readAt y.2 (seed (L.lo e)) (.key e)) >>= fun sd =>
      (Seeds.all fun e => Seeds.readAt y.2 (seed (L.hi e)) (.coin e (L.gen (sd e)).1)) >>= fun cn =>
      pure ((y.1, (dealing (sd, cn)).pub, vk), seed, ∅, (y.2, fun _ => [], 0), dealing (sd, cn))) >>= fun y =>
      (A.shadow y.1).serve directHost y.2 >>= last) (fun _ => none) b (fun _ => none) e (fun a _ _ _ _ => ind a) =
    mean (unif L.box.Coins) fun z => evW E₀ ν (bare N.start) (fun _ => none) b (fun _ => none) e fun y Y b U e =>
      evW E₀ ν (askKeys L) Y b U e fun vk Y b U e => mean (unif (Fin L.n → D.Λ)) fun seed => evW E₀ ν
        ((A.shadow (y.1, (dealing z).pub, vk)).serve (host True) (seed, ∅, (y.2, fun _ => [], 0), dealing z) >>= last) Y b U e
        fun a _ _ _ _ => ind a
  have out {δ ι} (p : PMF ι) (q : Under L δ) (Y b U e) (F : ι → δ → Hashes L → L.Γ.Book L.n → Tab V → E₀.σ → ℝ≥0∞) :
      mean p (fun z => evW E₀ ν q Y b U e (F z)) = evW E₀ ν q Y b U e fun a Y b U e => mean p fun z => F z a Y b U e := mean_comm ..
  simp only [evW_bind, evW_sample, evW_pure, out, rd]
  refine frame (quiet_bare hs).law fun y Y b e => frame (q := askKeys L) ⟨le_rfl, fun _ => trivial⟩ fun vk Y b e => ?_
  rw [mean_comm]
  refine (evW_sample ..).trans (mean_congr _ fun seed _ => ?_)
  rw [mean_unif_prod]
  refine fill (fun x => pt (some (seed (L.lo x))) (.key x)) (fun _ _ z => by cases (inj z).2; rfl) _ (fun _ => lk ..) (fun _ => rfl)
    fun sd U h1 h2 => fill (fun x => pt (some (seed (L.hi x))) (.coin x (L.gen (sd x)).1)) (fun _ _ z => by cases (inj z).2; rfl) _
      (fun _ => lc ..) (fun x => h2 _ fun _ z => by cases (inj z).2) fun cn U' h3 h4 => ?_
  refine direct_run (m := dealing (sd, cn)) inj lc hq ha ht ho _ (hA _) hfin seed ∅ _ ∅ ⟨fun n x q => ?_, fun x => ?_, h3, fun x ek q => ?_⟩
  · exact (h4 _ fun y z => q (by obtain ⟨z₁, rfl⟩ := inj z; exact Option.some.inj z₁)).trans
      (h2 _ fun y z => q (by obtain ⟨z₁, rfl⟩ := inj z; exact Option.some.inj z₁))
  · exact (congrArg _ (h4 _ fun _ z => by cases (inj z).2)).trans (h1 x)
  · exact congrArg _ ((h4 _ fun _ z => by cases (inj z).2; exact q rfl).trans (h2 _ fun _ z => by cases (inj z).2))
theorem posed : Posed := by
  refine ⟨fun X W Y V κ ν o => ?_, fun G I α K S T RG N _ _ L D => ⟨fun a ho h m => ?_, fun A q d m hA => ⟨hA.1, fun i seed _ => ?_⟩⟩⟩
  · obtain ⟨M⟩ := Lifting.tabled_random (R := Two Y V) _ o
    exact ⟨{ Ω := M.Ω, μ := M.μ, part := M.part, still := M.still
             mean := fun α p φ => by rw [(Lifting.law_under _ _ _ p).trans (Cells.law_aside κ ν p), M.mean] }⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · have b {β} {p : Prog G RG β} {k} (u : Law.Plain a p k) :
          Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) (bare (L := L) p) k := by
        induction p generalizing k with
        | ret b => trivial
        | draw l k ih => exact u.elim
        | ask x f ih => exact ⟨u.1, u.2.1, fun y => ih y (u.2.2 y)⟩
      rintro (x | ⟨n, x⟩ | _ | _) s hx <;> try cases hx
      · exact host_points ho True (.old x) s hx
      · exact ⟨Seeds.readAt s.2.2.1.1 n x, (plain_map _).2 (b (ho _ _)), rfl⟩
    exacts [host_points ho True, host_points ho False]
  · refine (caps_counted (w := 1) (fin := fun a _ => .ret a) (ok' := (Law.Plain Link.queried · 1)) (fun x s => ?_)
      (fun _ _ => trivial) (hA.2 i) (fun _ s u => plain_served (wrapper_points seed) u s) _).mono (fun _ => id) le_rfl le_rfl (one_mul _).le
    refine (calls_wrapper (D := D) (o := (· matches .pub (.ask _))) (c := (· matches .old (.pub (.ask _)) | .derive .. | .foreign ..)) rfl (fun _ => ⟨rfl, rfl⟩) ?_
      (fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) seed x s).mono (one_mul _).ge
    rintro ((_ | _ | _ | _) | _ | _ | _ | _) <;> exact id
end Adaptive.Records
