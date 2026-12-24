import Common.Hops.Proof.On
import MoulinMajority.Proof.ByteEncode
import MoulinMajority.Proof.RealYSplitBox
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove.BoxEq
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (raise val)
open scoped ENNReal
variable {G : Setup}

abbrev gL (k : Kit G) : Game (Party G → Bytes) (SecretCall.Reply (G := G)) Bool := (safeEnd k).comp (kemGame k)
abbrev gR (k : Kit G) : Game (Party G → Bytes) (SecretCall.Reply (G := G)) Bool := (bot k).comp (Redraw.game Stream false 1 (1 / 2 ^ 512))
def eR : Fun ⊕ Empty → Bytes ⊕ Fun
  | .inl (.hash y) => .inl y
  | .inl (.g w y) => .inr (.g w y)
  | .inl (.prf a w y) => .inr (.prf a w y)
  | .inr e => e.elim
theorem eR_inj : Injective eR := by
  intro a b h
  rcases a with ((y | ⟨w, y⟩ | ⟨c, w, y⟩)) | a
  all_goals rcases b with ((y' | ⟨w', y'⟩ | ⟨c', w', y'⟩)) | b
  all_goals first | exact a.elim | exact b.elim | simp_all [eR]
def mR : (z : Fun ⊕ Empty) → Two (fun _ : Bytes => Dig) (fun _ : Fun => Stream) (eR z) → Two Fun.Ans Nothing z
  | .inl (.hash _), v => v
  | .inl (.g _ _), v => v
  | .inl (.prf _ _ _), v => v
  | .inr e, _ => e.elim
variable (k : Kit G)
theorem law_ren (z : Fun ⊕ Empty) : ((gR k).ν (eR z)).map (mR z) = (gL k).ν z := by
  rcases z with ((y | ⟨w, y⟩ | ⟨a, w, y⟩)) | e
  all_goals first | exact e.elim | exact PMF.map_id _
abbrev box0 : (Redraw.game (X := Fun) (S := Bytes) Stream false 1 (1 / 2 ^ 512)).σ := (0, fun _ => none)
def pairR (s : (gL k).σ) : (gR k).σ := (s, box0)
variable (g : (z : (gR k).Z) → (gR k).V z)
def gL' : (z : (gL k).Z) → (gL k).V z := fun z => mR z (g (eR z))
abbrev boxG := Redraw.game (X := Fun) (S := Bytes) Stream false 1 (1 / 2 ^ 512)
theorem serve_eq {β γ δ : Type} (p : Sf G β) (rs : KemState G) (F : β × KemState G → γ) (F' : γ × boxG.σ → δ) :
    fixed g (raise (F' <$> ((F <$> p.serve (botLow k) rs).serve ((boxG).inner (fun _ : Bytes => Dig)) box0))) =
      (fixed (gL' k g) (raise (F <$> p.serve ((kemGame k).inner Fun.Ans) rs))).map fun r => F' (r, box0) := by
  induction p generalizing rs with
  | ret a => exact (PMF.pure_map (fun r => F' (r, box0)) (F (a, rs))).symm
  | draw q f ih => exact (congrArg q.bind (funext fun b => ih b rs)).trans (PMF.map_bind _ _ _).symm
  | ask y f ih =>
    rcases y with r | c
    · rcases r with h | ⟨h, ct⟩
      · by_cases hc : rs.2.length < k.m ∧ k.host h = h
        · simp only [Prog.serve, botLow, Layer.inner, kemGame, Game.on, KemCall.answer, if_pos hc]
          exact (congrArg _ (funext fun m => ih _ _)).trans (PMF.map_bind _ _ _).symm
        · simp only [Prog.serve, botLow, Layer.inner, kemGame, Game.on, KemCall.answer, if_neg hc]
          exact ih _ rs
      · exact ih _ rs
    · rcases c with y | ⟨w, y⟩ | ⟨a, w, y⟩
      · exact ih (g (.inl y)) rs
      · exact ih (g (.inr (.g w y))) rs
      · exact ih (g (.inr (.prf a w y))) rs
theorem first_eq : fixed g (raise ((gR k).first ())) =
    (fixed (gL' k g) (raise ((gL k).first ()))).map fun y => ((y.1, pairR k y.2) : (Party G → Bytes) × (gR k).σ) := by
  exact serve_eq k g (KemState.first k) (fun _ => default, []) (fun r => (r.1.1, ({ pk := r.1.1 } : Safe G), r.1.2))
    (fun r => (r.1.1, r.1.2, r.2))
theorem host_eq (x : SecretCall G) (s : (gL k).σ) :
    fixed g (raise ((gR k).host x (pairR k s))) =
      (fixed (gL' k g) (raise ((gL k).host x s))).map fun r => ((r.1, pairR k r.2) : x.Reply × (gR k).σ) := by
  exact serve_eq k g (s.1.answer k true x) s.2 (fun r => (r.1.1, r.1.2, r.2)) (fun r => (r.1.1, r.1.2, r.2))
theorem ptOf_input {K K' w w' : Bytes} (hw : w.length = 64) (hw' : w'.length = 64) (e : ptOf K w = ptOf K' w') : w = w' := by
  simp only [ptOf, Fun.prf.injEq] at e
  have e2 := e.2.2
  rw [Byte.encode_cons, Byte.encode_cons, Byte.encode_cons, Byte.encode_cons, hw, hw'] at e2
  simpa using e2
theorem uniq_input {K K' : Bytes} {x : Fun} {u u0 : Fin 64 → Fin 256}
    (h : x ∈ [ptOf K (List.ofFn u), ptOf K' (List.ofFn u)]) (h0 : x ∈ [ptOf K (List.ofFn u0), ptOf K' (List.ofFn u0)]) :
    u = u0 := by
  have l : ∀ v : Fin 64 → Fin 256, (List.ofFn v).length = 64 := fun v => by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h0
  refine List.ofFn_injective ?_
  rcases h with rfl | rfl <;> rcases h0 with e | e <;> exact ptOf_input (l u) (l u0) e
theorem set_ok (K K' : Bytes) (x : Fun) : ((setLaw K K').map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) := by
  rw [setLaw, PMF.map_comp, PMF.map_apply]
  by_cases hx : ∃ u0 : Fin 64 → Fin 256, x ∈ [ptOf K (List.ofFn u0), ptOf K' (List.ofFn u0)]
  · obtain ⟨u0, h0⟩ := hx
    refine le_trans (ENNReal.tsum_le_tsum (g := fun u => if u = u0 then (unif (Fin 64 → Fin 256)) u else 0) fun u => ?_) ?_
    · by_cases hu : u = u0
      · subst hu
        split_ifs with a b
        · exact le_rfl
        · exact absurd rfl b
        · exact zero_le
        · exact le_rfl
      · have : ¬ (x ∈ [ptOf K (List.ofFn u), ptOf K' (List.ofFn u)]) := fun h => hu (uniq_input h h0)
        simp only [Function.comp_apply, hu, if_false]
        rw [if_neg (by simpa using this)]
    · rw [tsum_ite_eq]
      simp only [unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
      have e1 : ((256 ^ 64 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 512 := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      have e2 : ENNReal.ofReal (1 / 2 ^ 512) = ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [e1, e2]
  · have h : ∀ u : Fin 64 → Fin 256, ¬ (x ∈ [ptOf K (List.ofFn u), ptOf K' (List.ofFn u)]) := fun u h => hx ⟨u, h⟩
    exact (le_of_eq (ENNReal.tsum_eq_zero.2 fun u => if_neg (by simpa using h u))).trans zero_le
theorem end_le (st : Safe G) (rs : KemState G) :
    fixed (gL' k g) (raise ((endReal st).serve ((kemGame k).inner Fun.Ans) rs >>= fun r => right ((kemGame k).last r.1 r.2))) true ≤
      fixed g (raise ((botEnd st).serve (boxG.inner (fun _ : Bytes => Dig)) box0 >>= fun r => right (boxG.last r.1 r.2))) true := by
  unfold endReal botEnd
  rcases keysOf st with _ | ⟨K, K'⟩
  · show (PMF.pure false) true ≤ _
    simp
  · have hc : (box0 : boxG.σ).1 < 1 ∧ ∀ x, ((setLaw K K').map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512) :=
      ⟨by decide, set_ok K K'⟩
    have e : boxG.host (Redraw.Call.set (setLaw K K')) box0 = lower (.draw (setLaw K K') fun z =>
        .draw (unif (Fin z.1.length → Stream)) fun y => .ret (some z, box0.1 + 1, box0.2)) := congrArg lower (if_pos hc)
    simp only [Layer.inner, Prog.serve]
    rw [e]
    show _ ≤ ((setLaw K K').bind fun z => (unif (Fin z.1.length → Stream)).bind fun _ =>
        PMF.pure (Agree K K' (g (.inr (ptOf K z.2))) (g (.inr (ptOf K' z.2))) && @decide True (Classical.propDecidable True))) true
    show ((unif (Fin 64 → Fin 256)).bind fun u => PMF.pure (Agree K K' (g (.inr (ptOf K (List.ofFn u))))
        (g (.inr (ptOf K' (List.ofFn u)))))) true ≤ _
    rw [setLaw, PMF.bind_map]
    refine le_of_eq (congrArg (fun p : PMF Bool => p true) (congrArg (PMF.bind _) (funext fun u => ?_)))
    simp only [Function.comp_apply, PMF.bind_const, decide_true, Bool.and_true]
theorem last_le (a : Bool) (s : (gL k).σ) :
    fixed (gL' k g) (raise ((gL k).last a s)) true ≤ fixed g (raise ((gR k).last a (pairR k s))) true := by
  cases a
  · show (PMF.pure false : PMF Bool) true ≤ _
    simp
  · exact end_le k g s.1 s.2
theorem fixed_le (C : Linking.Caller G) : fixed (gL' k g) ((gL k).play C) true ≤ fixed g ((gR k).play C) true := by
  have eL := (fixes _ _ _ _ _ _ _ (gL k).ν (raise ((gL k).first ())) (fun x s => raise ((gL k).host x s))
    (fun a s => raise ((gL k).last a s)) C).1 (gL' k g)
  have eR' := (fixes _ _ _ _ _ _ _ (gR k).ν (raise ((gR k).first ())) (fun x s => raise ((gR k).host x s))
    (fun a s => raise ((gR k).last a s)) C).1 g
  have sim := fun p => (simulates _ _ _ _ _ (fun x s => fixed (gL' k g) (raise ((gL k).host x s)))
    (fun x t => fixed g (raise ((gR k).host x t))) (fun a s => fixed (gL' k g) (raise ((gL k).last a s)) true)
    (fun a t => fixed g (raise ((gR k).last a t)) true) p).1
  have V : ∀ (p : Prog (SecretCall G) SecretCall.Reply Bool) (s : (gL k).σ), Hop.val (fun x s => fixed (gL' k g) (raise ((gL k).host x s)))
      (fun a s => fixed (gL' k g) (raise ((gL k).last a s)) true) p s ≤ Hop.val (fun x t => fixed g (raise ((gR k).host x t)))
      (fun a t => fixed g (raise ((gR k).last a t)) true) p (pairR k s) := fun p s =>
    sim p (fun s t => t = pairR k s) (fun a s t e => e ▸ last_le k g a s) (fun x s t F F' e hF => by
      subst e
      rw [host_eq k g x s, avg_map]
      exact avg_le_avg fun r _ => hF r.1 r.2 _ rfl) s _ rfl
  show fixed (gL' k g) (play _ _ _ C) true ≤ fixed g (play _ _ _ C) true
  rw [eL, eR', first_eq k g, avg_map]
  exact avg_le_avg fun y _ => V _ _
theorem fixed_via' {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (g₀ : (x : Q) → R x)
    (g₁ : (x : Q') → R' x) (h : ∀ x, fixed g₁ (r x) = .pure (g₀ x)) (p : Prog Q R β) : fixed g₁ (p.via r) = fixed g₀ p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact (fixed_bind (g := g₁) (r z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
end MoulinMajority.ByteMove.BoxEq
namespace MoulinMajority.ByteMove
open Classical Function Shared.Games Common MoulinMajority MoulinMajority.ByteMove.BoxEq
open Common (Layer Game Nothing)
open Common.Hop (raise val)
open scoped ENNReal
theorem boxEq : BoxEq := by
  intro G k C
  rw [← chance_comp (bot k) _ C]
  show (gL k).chance C ≤ (gR k).chance C
  rw [plays.2 _ _ _ _ (gL k) C, plays.2 _ _ _ _ (gR k) C]
  have ht := tools.tables.1 _ _ _ _ _ (gL k).ν (gR k).ν eR mR ((gL k).play C) eR_inj (law_ren k)
  rw [← ht]
  have : ∀ z : (gR k).Z, Countable ((gR k).V z) := fun z => by
    rcases z with z | z
    · exact (inferInstance : Countable Dig)
    · exact (inferInstance : Countable Stream)
  have z0 : (lazy (gR k).ν (pure false : Prog (gR k).Z (gR k).V Bool) fun _ => none) true = 0 := by
    show (PMF.pure false) true = 0
    simp
  have h := (fixes _ _ _ _ _ _ _ (gR k).ν (raise ((gR k).first ())) (fun x s => raise ((gR k).host x s))
    (fun a s => raise ((gR k).last a s)) C).2.2 (((gL k).play C).via fun z => mR z <$> call (eR z)) ((gR k).play C)
    (pure false) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top (fun g => ?_)
  · refine h.trans_eq ?_
    simp [z0]
  · have e := fixed_via' (R := (gL k).V) (R' := (gR k).V) (fun z => mR z <$> call (eR z)) (gL' k g) g (fun _ => rfl)
      ((gL k).play C)
    refine le_trans (le_of_eq (congrArg (· true) e)) ?_
    have z1 : fixed g (pure false : Prog (gR k).Z (gR k).V Bool) true = 0 := by
      show (PMF.pure false) true = 0
      simp
    simpa [z1] using fixed_le k g C
end MoulinMajority.ByteMove
