import Ml87.Nilas.Statement.FewU
-- A copy of `Nilas.Proof.UFew` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The premise on repeated keys, moved into the win -/
noncomputable section
namespace Nilas.U.Dropped
open Common ShortLived Nilas Classical
section General
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem assoc (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.bind]; congr 1; funext b; exact ih b
  | ask x k ih => simp only [Prog.bind]; congr 1; funext b; exact ih b
theorem via_bind (v : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p.bind f).via v = (p.via v).bind fun a => (f a).via v := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp only [Prog.bind, Prog.via]; congr 1; funext b; exact ih b
  | ask x k ih => simp only [Prog.bind, Prog.via, assoc]; congr 1; funext b; exact ih b
theorem serve_map (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (d : α → β) (p : Prog Q R α) (s : σ) :
    (p.bind fun a => .ret (d a)).serve h s = (p.serve h s).bind fun r => .ret (d r.1, r.2) := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [Prog.bind, Prog.serve]; congr 1; funext b; exact ih b s
  | ask x k ih => simp only [Prog.bind, Prog.serve, assoc]; congr 1; funext b; exact ih _ _
theorem lazy_mono (ν : (z : Q) → PMF (R z)) (p : Prog Q R α) (f g : α → Prog Q R Prop)
    (h : ∀ a T, lazy ν (f a) T True ≤ lazy ν (g a) T True) (T) : lazy ν (p.bind f) T True ≤ lazy ν (p.bind g) T True := by
  induction p generalizing T with
  | ret a => exact h a T
  | draw p k ih => simp only [Prog.bind, lazy, PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b T
  | ask x k ih =>
    simp only [Prog.bind, lazy]
    cases T x with
    | some v => exact ih v T
    | none => simp only [PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b _
theorem calls_map (o : Q → Bool) (d : α → β) (p : Prog Q R α) (m) (h : p.Calls o m) : (p.bind fun a => .ret (d a)).Calls o m := by
  induction p generalizing m with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b m (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem leaves_map' (X : α → Prop) (Y : β → Prop) (d : α → β) (e : ∀ a, X a → Y (d a)) (p : Prog Q R α) (h : Leaves X p) :
    Leaves Y (p.bind fun a => .ret (d a)) := by
  induction p with
  | ret a => exact e a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_all (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
def tmap {S : Quantum.Regs} (d : α → β) : Quantum.Tree S Q R α → Quantum.Tree S Q R β
  | .ret a => .ret (d a)
  | .draw p k => .draw p fun b => tmap d (k b)
  | .ask x k => .ask x fun r => tmap d (k r)
  | .act m op k => .act m op fun o => tmap d (k o)
  | .layer l f k => .layer l f (tmap d k)
theorem tmap_shadow {S : Quantum.Regs} (d : α → β) (t : Quantum.Tree S Q R α) (ψ) :
    (tmap d t).shadow ψ = (t.shadow ψ).bind fun a => .ret (d a) := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => simp only [tmap, Quantum.Tree.shadow, Prog.bind]; congr 1; funext b; exact ih b ψ
  | ask x k ih => simp only [tmap, Quantum.Tree.shadow, Prog.bind]; congr 1; funext b; exact ih b ψ
  | act m op k ih => simp only [tmap, Quantum.Tree.shadow, Prog.bind]; congr 1; funext b; exact ih b _
  | layer l f k ih =>
    simp only [tmap, Quantum.Tree.shadow]
    show Prog.bind _ _ = Prog.bind (Prog.bind _ _) _
    rw [assoc]; congr 1; funext v; exact ih _
theorem tmap_caps {S : Quantum.Regs} (d : α → β) (o ok) (t : Quantum.Tree S Q R α) (q e h) (c : t.Caps o ok q e h) :
    (tmap d t).Caps o ok q e h := by
  induction t generalizing q e h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b _ _ _ (c b hb)
  | ask x k ih => exact ⟨c.1, fun r => ih r _ _ _ (c.2 r)⟩
  | act m op k ih => exact ⟨c.1, fun r => ih r _ _ _ (c.2 r)⟩
  | layer l f k ih => exact ⟨c.1, c.2.1, c.2.2.1, ih _ _ _ c.2.2.2⟩
end General
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (R : ℕ)
def drop (o : Output I) : Output I := if Few R o then o else { o with L := { o.L with n := 0 } }
theorem few_eq (𝒜 : Adversary P I) : few R 𝒜 = fun i => (𝒜 i).bind fun o => .ret (drop I R o) := rfl
theorem ranked (𝒜 : Adversary P I) : U.Ranked R (few R 𝒜) := fun i =>
  leaves_map' (fun _ => True) _ (drop I R) (fun o _ ok k => by
    unfold drop at ok ⊢
    split_ifs at ok ⊢ with c
    · exact c k
    · have := ok.1; have := ok.2.1; simp only at *; omega) _ (leaves_all _)
theorem counted (𝒜 : Adversary P I) {q qS U w} (h : Counted P I 𝒜 q qS U w) : Counted P I (few R 𝒜) q qS U w := fun i =>
  ⟨calls_map _ (drop I R) _ _ (h i).1, calls_map _ (drop I R) _ _ (h i).2.1, calls_map _ (drop I R) _ _ (h i).2.2.1,
    leaves_map' _ _ (drop I R) (fun o e => by unfold drop; split_ifs <;> exact e) _ (h i).2.2.2⟩
theorem moves (𝒜 : Adversary P I) {qS U w} (h : Moves P I 𝒜 qS U w) : Moves P I (few R 𝒜) qS U w := fun i =>
  ⟨calls_map _ (drop I R) _ _ (h i).1, calls_map _ (drop I R) _ _ (h i).2.1,
    leaves_map' _ _ (drop I R) (fun o e => by unfold drop; split_ifs <;> exact e) _ (h i).2.2⟩
theorem le_few (n) (𝒜 : Adversary P I) : chanceFew P I R n 𝒜 ≤ chance P I n (few R 𝒜) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine lazy_mono _ _ _ _ (fun a T => lazy_mono _ _ _ _ (fun ks T => ?_) T) _
  show lazy _ (Prog.bind _ _) T True ≤ lazy _ (Prog.bind _ _) T True
  simp only [few_eq, serve_map, via_bind, assoc]
  refine lazy_mono _ _ _ _ (fun r T => ?_) T
  by_cases c : Few R r.1
  · simp only [Prog.via, Prog.bind, drop, if_pos c]; exact le_rfl
  · simp only [if_neg c]
    show (PMF.pure False) True ≤ _
    simp [PMF.pure_apply]
def fewQ (A : Quantum.Attacker ((Rho × Mat) × List I.PK) (Move P I) Move.Reply (Output I)) :
    Quantum.Attacker ((Rho × Mat) × List I.PK) (Move P I) Move.Reply (Output I) := ⟨A.S, A.start, fun i => tmap (drop I R) (A.tree i)⟩
theorem fewQ_shadow (A) : (fewQ P I R A).shadow = few R A.shadow := funext fun _ => tmap_shadow _ _ _
theorem fewQ_caps (A) (q d h) (c : A.Caps Move.isOracle 1 q d h) : (fewQ P I R A).Caps Move.isOracle 1 q d h :=
  ⟨c.1, fun i => tmap_caps _ _ _ _ _ _ _ (c.2 i)⟩

theorem boundFew_of (hB : U.Bound) : BoundFew := fun P I _ W σ0 eS μ n R q qS V w qI 𝒜 f s b c =>
  (le_few P I R n 𝒜).trans (hB P I W σ0 eS μ n R q qS V w qI _ f s b (counted P I R 𝒜 c) (ranked P I R 𝒜))
theorem atRowsFew_of (hB : U.AtRows) : AtRowsFew := fun w hw T L n R q qS V m 𝒜 c h1 h2 =>
  (le_few _ _ R n 𝒜).trans (hB w hw T L n R q qS V m _ (counted _ _ R 𝒜 c) (ranked _ _ R 𝒜) h1 h2)
theorem atRowsFewQuantum_of (hB : U.AtRowsQuantum) : AtRowsFewQuantum :=
  fun w hw T L n R q d h qS V m C N A c mv h1 h2 h3 h4 h5 =>
      (le_few _ _ R n A.shadow).trans (fewQ_shadow _ _ R A ▸ hB w hw T L n R q d h qS V m C N (fewQ _ _ R A)
        (fewQ_caps _ _ R A q d h c) (fewQ_shadow _ _ R A ▸ moves _ _ R _ mv) (fewQ_shadow _ _ R A ▸ ranked _ _ R _) h1 h2 h3 h4 h5)
end Nilas.U.Dropped
