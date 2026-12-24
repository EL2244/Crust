import Sylvanite.Spec.Math.Cost.LayerRun
import Sylvanite.Proof.Math.Cost.LayerRule
/-! What the steps of a layer do under a fixed hash function, and what they cost. -/
open ENNReal Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Model _root_.Sylvanite.Comp Privacy Impl
variable {G G' α β : Type} {RG : G → Type} {RG' : G' → Type} {H : Bytes → Block}

/-- The same behaviour against every oracle. -/
def Eqv (c c' : Comp G RG α) : Prop :=
  ∀ τ (h : ∀ g, τ → PMF (RG g × τ)) t, c.run h t = c'.run h t

namespace Eqv
variable {c c' c'' : Comp G RG α}
theorem refl (c : Comp G RG α) : Eqv c c := fun _ _ _ => rfl
theorem symm (e : Eqv c c') : Eqv c' c := fun τ h t => (e τ h t).symm
theorem trans (e : Eqv c c') (e' : Eqv c' c'') : Eqv c c'' := fun τ h t => (e τ h t).trans (e' τ h t)
theorem bind {k k' : α → Comp G RG β} (e : Eqv c c') (hk : ∀ a, Eqv (k a) (k' a)) :
    Eqv (c >>= k) (c' >>= k') := fun τ h t => by
  rw [run_bind, run_bind, e]; exact congrArg _ (funext fun o => hk _ τ h _)
theorem map (e : Eqv c c') (f : α → β) : Eqv (f <$> c) (f <$> c') := e.bind fun _ => refl _
theorem coin_iff {p : PMF α} : Eqv c (coin p) ↔
    ∀ τ (h : ∀ g, τ → PMF (RG g × τ)) t, c.run h t = p.map (·, t) := by simp [Eqv]
theorem coin_pure (a : α) : Eqv (coin (PMF.pure a) : Comp G RG α) (Pure.pure a) :=
  fun _ _ _ => PMF.pure_bind ..
end Eqv

theorem Sim.congr {good : ∀ g, RG g → Prop} {Ψ : α → β → Prop} {ε} {c d : Comp G RG α}
    {c' d' : Comp G RG β} (e : Eqv c d) (e' : Eqv c' d') (s : Sim good Ψ ε d d') : Sim good Ψ ε c c' :=
  fun τ h I hI t ht => by rw [e, e']; exact s τ h I hI t ht

theorem Sim.coin {good : ∀ g, RG g → Prop} {Ψ : α → β → Prop} {ε} {p : PMF α} {p' : PMF β}
    (l : Lift Ψ ε p p') : Sim good Ψ ε (coin p) (coin p') :=
  Sim.quiet (Eqv.coin_iff.1 (.refl _)) (Eqv.coin_iff.1 (.refl _)) l

/-- Under `H`, an honest program is a coin with its law. -/
theorem fix_hon (c : Comp Bytes (fun _ => Block) α) :
    Eqv (fix H (alone (hon c) : timed.Adv G RG α)) (coin (c.eval H)) :=
  Eqv.coin_iff.2 fun _ h t => (run_fix_alone h _ t).trans (by rw [eval_hon])

theorem embed_fix (B : Machine Bytes (fun _ => Block) α) :
    Eqv (fix H (embed B : timed.Adv G RG _)) (coin (B.prog.eval H)) := by
  refine Eqv.coin_iff.2 fun τ h t => ?_
  induction B with
  | pure a => exact (PMF.pure_map (·, t) a).symm
  | query q k ih =>
    rcases q with (n | _) | b
    · exact ih _
    · exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm
    · exact ih _
  | sample p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm

variable (P : Program) (D : Below G' RG')

theorem run_fix {f : Code α} (hf : f.Fine Env.fuel) :
    Eqv (fix H ((layerEnv P D).run false f)) (Pure.pure (f H).val) :=
  (Eqv.coin_iff.2 fun _ h t => (run_fix_alone h _ t).trans
    (congrArg _ (tree_eval hf.seq hf.total (hf.few H)))).trans (Eqv.coin_pure _)

/-- `n` uniform words. -/
noncomputable def wordLaw : ℕ → PMF (List Word)
  | 0 => PMF.pure []
  | n + 1 => (PMF.uniformOfFintype Word).bind fun w => (wordLaw n).map (w :: ·)

theorem words_fix (n) : Eqv (fix H ((layerEnv P D).words n)) (coin (wordLaw n)) := by
  refine Eqv.coin_iff.2 fun τ h t => ?_
  induction n with
  | zero => exact (PMF.pure_map (·, t) []).symm
  | succ n ih =>
    refine Eq.trans (congrArg (PMF.bind _) (funext fun w => ?_)) (PMF.map_bind ..).symm
    refine (congrArg (Comp.run h · t) (fix_map ((layerEnv P D).words n) _)).trans ?_
    simp only [run_map, ih, PMF.map_comp, Function.comp_def]

theorem length_wordLaw (n) : ∀ l ∈ (wordLaw n).support, l.length = n := by
  induction n with
  | zero => simp [wordLaw]
  | succ n ih =>
    simp only [wordLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    rintro _ ⟨w, -, l, hl, rfl⟩; simp [ih l hl]

theorem clip_eq {m : List Bytes} (h : m.length ≤ 2 ^ 10) (h' : ∀ b ∈ m, b.length ≤ 2 ^ 24) : clip m = m := by
  rw [clip, List.take_of_length_le h]
  exact (List.map_congr_left fun b hb => List.take_of_length_le (h' b hb)).trans (List.map_id _)

theorem clip_short (m : List Bytes) : (clip m).length ≤ 2 ^ 10 ∧ ∀ b ∈ clip m, b.length ≤ 2 ^ 24 := by
  simp only [clip, List.length_map, List.length_take, List.mem_map]
  exact ⟨min_le_left .., by rintro _ ⟨b, -, rfl⟩; simp⟩

/-- What follows a step, without ticks. -/
noncomputable def next (H : Bytes → Block) (n : ℕ) :
    Option (P.σ × act.Act) → Comp G' RG' (Option (P.σ × List Bytes))
  | some (s, .Draw k b) => coin (wordLaw k.val) >>= fun ws =>
      fix H ((layerEnv P D).go P n s b (0#u8, []) ws)
  | some (s, .Ask a) => (D.dec (ofMsg a)).elim (Pure.pure none) fun g => Comp.ask g >>= fun r =>
      fix H ((layerEnv P D).go P n s false (0#u8, clip (D.enc g r)) [])
  | some (s, .Echo a) => fix H ((layerEnv P D).go P n s false (0#u8, ofMsg a) [])
  | some (s, .Return a) => Pure.pure (some (s, ofMsg a))
  | _ => Pure.pure none

/-- One step, for any law `p` of its result. -/
theorem go_of {n s r op m ws m' w} (hm : toMsg m = some m') (hw : toVec (ws.map (⟨·⟩)) = some w)
    {p : PMF (Option (P.σ × act.Act))}
    (hp : Eqv (fix H ((layerEnv P D).run r (code (P.step · s op m' w) (P.stepTr · s op m' w)))) (coin p)) :
    Eqv (fix H ((layerEnv P D).go P (n + 1) s r (op, m) ws)) (coin p >>= next P D H n) := by
  rw [Env.go, fix_bind]
  refine Eqv.trans (c' := fix H _) (fun _ _ _ => rfl) ?_
  dsimp only
  rw [hm]
  erw [hw]
  simp only [Env.andThen, fix_bind]
  refine hp.bind ?_
  rintro (_ | ⟨s, a⟩)
  · exact .refl _
  cases a with
  | Draw k b => simp only [Option.elim, fix_bind]; exact (words_fix P D _).bind fun _ => .refl _
  | Ask a =>
    simp only [Option.elim, fix_bind, next, layerEnv]
    cases D.dec (ofMsg a) <;> exact fun _ _ _ => rfl
  | _ => exact fun _ _ _ => rfl

/-- One step that is not routed. -/
theorem go_step {n s op m ws m' w} (hm : toMsg m = some m') (hw : toVec (ws.map (⟨·⟩)) = some w)
    (hf : (code (P.step · s op m' w) (P.stepTr · s op m' w)).Fine Env.fuel) {o}
    (ho : P.step H s op m' w = .ok o) :
    Eqv (fix H ((layerEnv P D).go P (n + 1) s false (op, m) ws)) (next P D H n (some o)) := by
  have e : (code (P.step · s op m' w) (P.stepTr · s op m' w) H).val = some o := by
    simp [code, Run.of, ho, Option.ofResult]
  exact (go_of P D hm hw ((e ▸ run_fix P D hf).trans (Eqv.coin_pure _).symm)).trans
    fun _ _ _ => PMF.pure_bind ..

/-- `H` on the strings that `pub` accepts and `F` on the others. -/
def blend (pub : Bytes → Bool) (H F : Bytes → Block) (b : Bytes) : Block := if pub b then H b else F b

/-! ### Costs, for a weight `w` of ticks, hash queries and calls -/
variable {w : (timed.E ⊕ Bytes) ⊕ G' → ℕ} {u : ℕ} {v : Bytes → ℕ}

theorem run_bound (hu : ∀ n : ℕ, w (.inl (.inl n)) ≤ u * n) (hv : ∀ b, w (.inl (.inr b)) ≤ v b)
    {f : Code α} (hf : f.Fine Env.fuel) {W Q}
    (hW : ∀ H, u * (f H).steps + ((f H).asked.map v).sum ≤ W) (hQ : ∀ H, Q (f H).val) :
    ((layerEnv P D).run false f).Bound w W Q :=
  (tree_bound hf.seq hf.total hf.few hW hQ).subst (by
    rintro (n | b); exacts [(Comp.Cost.ask _).mono (hu n), (Comp.Cost.ask _).mono (hv b)])

theorem words_bound (hu : ∀ n : ℕ, w (.inl (.inl n)) ≤ u * n) (n) :
    ((layerEnv P D).words n).Bound w (u * n) fun l => l.length = n := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    refine Bound.bind (n := u) (m := u * n) (P := fun _ => True) ?_
      (fun _ _ => ih.map _ fun l hl => by simp [hl]) (by rw [Nat.mul_succ]; omega)
    exact ⟨(hu 1).trans (by simp), fun _ _ => trivial⟩

end Sylvanite.Cost
