import Ml87.Glaze.Centred.Proof.Seeds.Start
import Ml87.Glaze.Centred.Proof.Runs.SeededReach
-- A copy of `Glaze.Centred.Proof.Runs.SeededOps` at the constants of ML-DSA-87.
/-! # A path of a run with fresh draws is a path under its secret -/
noncomputable section
namespace Glaze.Game.Generated.Secret.Path
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Serves
open Finset hiding image
open Gyre.Links (closed Nil dist)
open scoped ENNReal
variable {Γ : Setting} {π : Coined} {α β : Type} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {W n : ℕ} {a : Party Γ.ρ → B32} {b : Party Γ.ρ → Dig} {U U' : Set (Slot Γ)}

variable (π W a b) in
abbrev Close (U : Set (Slot Γ)) := Reach (laws₀ (π := π) (Γ := Γ)) nameOf W (Inv a b U)
theorem read (z : Hash₀ π Γ) {k : Hashes₀ π Γ z → Hid Γ → _} {k'} (free : nameOf z = none) (h : ∀ v, Close π W a b U n (k v) (k' v)) :
    Close π W a b U n (fun ω => call z >>= (k · ω)) (call z >>= k') := by
  refine .read z free (fun w v i same => i.change subset_rfl subset_rfl (fun y u e => ?_) fun t m => put_ne ?_) h
  · by_cases q : y = z
    · subst q; rw [put_self, same u e]
    · rwa [put_ne q]
  · rintro rfl; cases free.symm.trans (name_at ..)
theorem draw (l : PMF β) {k : β → Hid Γ → _} {k'} (h : ∀ v ∈ l.support, Close π W a b U n (k v) (k' v)) :
    Close π W a b U n (fun ω => sample l >>= (k · ω)) (sample l >>= k') :=
  .look l (fun ω _ => ω) (fun w _ => w.2.2) (fun _ _ => val_sample ..) (fun _ _ _ _ q => (q rfl).elim) (fun _ _ i => i) h
/-- The same code on both sides, with no call under a name. -/
theorem both {p : Prog (Hash₀ π Γ) (Hashes₀ π Γ) α} (hp : p.Calls (fun z => (nameOf z).isSome) 0) {k : α → Hid Γ → _} {k'}
    (h : ∀ v, Close π W a b U n (k v) (k' v)) : Close π W a b U n (fun ω => p >>= (k · ω)) (p >>= k') := by
  induction p with
  | ret v => exact h v
  | draw l f ih => exact Path.draw l fun v _ => ih v (hp v)
  | ask z f ih => exact read z (by simpa using hp.1) fun v => ih v ((hp.2 v).mono (Nat.sub_le ..))
/-- A read of a new slot acts as a draw. -/
theorem take (h : Party Γ.ρ × ℕ) (κ : Kind Γ.ρ) (m : (h, κ) ∈ U) (sub : U' ⊆ U) (out : (h, κ) ∉ U') (l : PMF β) {d : Hid Γ → _} {k : β → Hid Γ → _} {k'}
    (pt : Dig → Tab (Hashes₀ π Γ) → β → Tab (Hashes₀ π Γ)) (only : ∀ y T v z, pt y T v z ≠ T z → z = κ.at y)
    (run : ∀ w, Inv a b U w → w.2.2 (κ.at (w.1.2 h)) = none → val laws₀ (d w.1) w.2.2 = mean l fun v => val laws₀ (k v w.1) (pt (w.1.2 h) w.2.2 v))
    (next : ∀ v, Close π W a b U' n (k v) (k' v)) : Close π W a b U n d (sample l >>= k') :=
  .look l (fun ω _ => ω) (fun w => pt (w.1.2 h) w.2.2) (fun w i => run w i (i.new _ m).2)
    (fun w v z i q => ⟨_, only _ _ _ _ q ▸ name_at .., (i.new _ m).1⟩)
    (fun _ _ i => i.write sub Subset.rfl (i.new _ m).2 (only _ _ _) (i.far sub m out)) fun v _ => next v
variable (test) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (run : ℕ)
theorem op_reach (x : Op₅ π.toPrimitives Γ) (u : Low π D) (m : ∀ κ : Kind Γ.ρ, κ.mark x → ((i, run), κ) ∈ U) (sub : U' ⊆ U)
    (out : ∀ κ : Kind Γ.ρ, κ.mark x → ((i, run), κ) ∉ U') {k : _ → Hid Γ → _} {k'} (next : ∀ r, Close π W a b U' n (k r) (k' r)) :
    Close π W a b U (n + (Kind.key.mark x).toNat) (fun ω => realOp test bad i run ω x u >>= (k · ω)) (freshOp test bad i run a b x u >>= k') := by
  have other (e : marks (fun _ => true) x = false) (same : ∀ ω, realOp test bad i run ω x u = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((operate₅ i test run x u.1).via fun
        | .inl (.inl z) => call (R := Two (Hashes₀ π Γ) Ask₅.Ans) (.inl (.inl z)) | .inl (.inr z) => call (R := Two (Hashes₀ π Γ) Ask₅.Ans) (.inr z)
        | .inr (.sign _) => pure none | .inr (.verify ..) => pure False | .inr (.encaps _ _ ek) => pure (π.encapsAt ek 0)
        | .inr (.decaps _) => pure 0).serve ((scheme₀ π D test).link bad i) u.2) :
      Close π W a b U (n + (Kind.key.mark x).toNat) (fun ω => realOp test bad i run ω x u >>= (k · ω)) (freshOp test bad i run a b x u >>= k') := by
    have eq (ω) : realOp test bad i run ω x u = freshOp test bad i run a b x u := by
      rw [same, serve_via, freshOp]
      refine congrArg _ (serve_eq (I := fun _ => True) (fun y z hy _ => ⟨?_, leaves_all _ fun _ => trivial⟩)
        ((operate_calls (κ := fun _ => true) i test run x u.1).mono (by simp [e])) trivial).1
      rcases y with (y | y) | y
      exacts [serve_call .., serve_call .., Bool.noConfusion hy]
    simp only [eq]
    refine (both (.map (serve₀ (fun y z => ?_) _ _)) next).mono (fun _ i => i.mono sub) le_self_add
    rcases y with (y | y) | y
    · exact (Prog.Calls.call_zero rfl _).map
    · cases y <;> first | trivial | exact (Prog.Calls.sample _ _).map
    · cases y <;> first | trivial | exact (closed₀ _).map
  have hash (z) : (call (.inl z) : Prog (Hash₀ π Γ) (Hashes₀ π Γ) _).Calls (fun z => (nameOf z).isSome) 0 := Prog.Calls.call_zero rfl _
  obtain ⟨s, z⟩ := u
  cases x with
  | crypt x =>
    cases x <;> simp only [realOp, freshOp, operate₀, operate₅, byKeys, drawn, serve_seq, serve_map, serve_call, serve_pure, Scheme.link, Serves.host, bind_assoc,
      bind_map_left, map_bind, pure_bind, map_pure, Functor.map_map]
    case sign =>
      exact .right (val_same (closed_map (π.sign_eq ..) _)) (take (i, run) .hedge (m _ rfl) sub (out _ rfl) _ (fun y T v => put T (.inr (.hedge y)) v) (fun _ _ _ => only_put)
        (k := fun v => k (π.signAt _ _ v, s, z)) (fun w i e => (val_old (i.keys _).2.1 _).trans (val_new e _)) fun _ => next _)
    case verify => exact (next _).mono (fun _ i => i.mono sub) le_rfl
    case encaps j l ek =>
      exact .right (val_same (closed_map (π.encaps_eq ..) _)) (take (i, run) (.capsule l) (m _ (by simp [Kind.mark])) sub (out _ (by simp [Kind.mark])) _ (fun y T v => put T (.inr (.capsule y l)) v)
        (fun _ _ _ => only_put) (k := fun v => k (π.encapsAt ek v, s, z)) (fun w i e => val_new e _) fun _ => next _)
    case decaps => exact ((next _).mono (fun _ i => i.mono sub) le_rfl).congr (fun w i => val_old (i.keys _).2.2 _) rfl
  | toss =>
    simp only [realOp, freshOp, operate₀, operate₅, drawn, hashed₀, ora₅, serve_seq, serve_map, serve_call, serve_sample, Scheme.link, Serves.host, bind_assoc,
      bind_map_left, map_bind, Functor.map_map]
    exact take (i, run) .coin (m _ rfl) sub (out _ rfl) _ (fun y T v => put T (.inr (.coin y)) v) (fun _ _ _ => only_put)
      (k := fun c ω => up (.inr (.coin i c)) >>= fun d => k (d, ({ coin := c }, s.2), z) ω) (fun w i e => (val_new e _).trans (by rfl)) fun _ => both (hash _) fun _ => next _
  | commit r =>
    let M : Prog (Hash₀ π Γ) (Hashes₀ π Γ) (Party Γ.ρ → Residue) :=
      forMembers (univ.erase i) 0 fun j => if Γ.ρ.α₀ = none then pure 0 else up (.inr (.mask r.salt {i, j} (r.roots j)))
    have e₀ : (forMembers (univ.erase i) 0 fun j => if Γ.ρ.α₀ = none then pure 0 else hashed₀ (.mask r.salt {i, j} (r.roots j))).serve
        ((scheme₀ π D test).link bad i) z = (·, z) <$> M := serve_each fun j => by split_ifs <;> first | rfl | exact serve_call ..
    have e₅ (h) : (forMembers (univ.erase i) 0 fun j => if Γ.ρ.α₀ = none then pure 0 else ora₅ (.inr (.mask r.salt {i, j} (r.roots j)))).serve
        (Serves.host (up (π := π)) h bad i) z = (·, z) <$> M := serve_each fun j => by split_ifs <;> first | rfl | exact serve_call ..
    have hM : M.Calls (fun z => (nameOf z).isSome) 0 := each₀ fun j => .ite (.ite (.pure _ _) (hash _)) (.pure _ _)
    let opn (ψ : Pair) (m : Party Γ.ρ → Residue) (v : B32) : Opened₅ := (if Γ.ρ.α₀ = none then 0 else modPair (ψ + ∑ U with Deals i U, s.1.key.piece U) +
      signed univ i m, ∑ U, lagrange U (point i) • image r.a.2 (s.1.key.piece U), v)
    let fin {γ : Type} (k : _ → Prog (Hash₀ π Γ) (Hashes₀ π Γ) γ) (op : Opened₅) :=
      up (.inr (.commit r.sid i op)) >>= fun d => k (d, (({ s.1 with op }, s.2) : Secrets Γ.ρ × Stored D), z)
    let tail (ψ : Pair) (ω : Hid Γ) := M >>= fun m => call (R := Hashes₀ π Γ) (.inr (.fresh (ω.2 (i, run)))) >>= fun v => fin (k · ω) (opn ψ m v)
    let tail' (ψ : Pair) := M >>= fun m => sample (Common.unif B32) >>= fun v => fin k' (opn ψ m v)
    let U₁ := U \ {((i, run), Kind.key)}
    have late (ψ) : Close π W a b U₁ n (tail ψ) (tail' ψ) := both hM fun c =>
      take (U := U₁) (U' := U') (i, run) .fresh ⟨m _ rfl, by simp⟩ (fun t q => ⟨sub q, fun e => out .key rfl (e ▸ q)⟩) (out _ rfl) _ (fun y T v => put T (.inr (.fresh y)) v)
        (fun _ _ _ => only_put) (k := fun v ω => fin (k · ω) (opn ψ c v)) (fun w i e => val_new e _) fun _ => both (hash _) fun _ => next _
    simp only [hashed₀, ora₅] at e₀ e₅
    have e' : freshOp test bad i run a b (.commit r) (s, z) >>= k' = sample (ownNoise Γ.ρ) >>= tail' := by
      simp only [freshOp, operate₅, ora₅, serve_seq, serve_map, serve_call, serve_sample, Serves.host, bind_assoc, bind_map_left, map_bind, e₅]; rfl
    rw [e']
    by_cases c : Γ.ρ.α₀ = none
    · refine ((late 0).mono (fun _ i => i.mono Set.diff_subset) le_self_add).congr (fun w _ => congrArg (val _ · _) ?_) (val_same ?_)
      · simp only [realOp, operate₀]; rw [if_pos c]
        simp only [drawn, hashed₀, serve_seq, serve_map, serve_call, Scheme.link, bind_assoc, bind_map_left, map_bind, pure_bind, e₀]; rfl
      · rw [ownNoise, c]; exact .sample_pure _ _
    have e (ω : Hid Γ) : realOp test bad i run ω (.commit r) (s, z) >>= (k · ω) = call (R := Hashes₀ π Γ) (.inr (.key (ω.2 (i, run)))) >>= fun y =>
        call (R := Hashes₀ π Γ) (.inr (.centre r.salt i y)) >>= (tail · ω) := by
      simp only [realOp, operate₀]; rw [if_neg c]
      simp only [drawn, hashed₀, serve_seq, serve_map, serve_call, Scheme.link, bind_assoc, bind_map_left, map_bind, e₀]; rfl
    simp only [e]
    refine Reach.born (I' := fun w => Inv a b U₁ (w.1.1, w.2) ∧ w.1.2 ∈ w.2.1 ∧ w.2.2 (.inr (.centre r.salt i w.1.2)) = none)
      (k := fun ω => call (R := Hashes₀ π Γ) (.inr (.centre r.salt i ω.2)) >>= (tail · ω.1)) (fun ω v => (ω, v))
      (fun w v => put w.2.2 (.inr (.key (w.1.2 (i, run)))) v) (fun w j => ⟨_, val_new (j.new _ (m .key rfl)).2 _, fun _ _ _ => rfl⟩)
      (fun w v y j q => ⟨_, only_put _ q ▸ rfl, (j.new _ (m .key rfl)).1⟩) (fun w v j _ new => ⟨j.write Set.diff_subset (subset_insert ..) (j.new _ (m .key rfl)).2 only_put
        (j.far Set.diff_subset (m .key rfl) (by simp)), mem_insert_self .., (put_ne (by simp)).trans (new (.inr (.centre r.salt i v)) rfl)⟩) ?_
    exact Reach.look _ (fun ω _ => ω.1) (fun w v => put w.2.2 (.inr (.centre r.salt i w.1.2)) v) (fun w j => val_new j.2.2 _)
      (fun w v y j q => ⟨_, only_put _ q ▸ rfl, j.2.1⟩) (fun w v j => j.1.write subset_rfl subset_rfl j.2.2 only_put fun t _ => by cases t.2 <;> nofun)
      fun v _ => late v
  | _ => exact other rfl fun _ => rfl
/-- Code that reads each slot at most once, and only if it is new. -/
theorem code_reach {p : Code₅ π.toPrimitives Γ α} {P : Kind Γ.ρ → α → ℕ → Prop} (hp : ∀ κ : Kind Γ.ρ, Owes κ.mark p (bit U ((i, run), κ)) (P κ)) {c : ℕ} (hc : p.Calls Kind.key.mark c) (u : Low π D)
    {k : _ → Hid Γ → _} {k'} (next : ∀ r U', (∀ κ, ∃ m ≤ bit U' ((i, run), κ), P κ r.1 m) → (∀ t ∈ U, t.1 ≠ (i, run) → t ∈ U') → Close π W a b U' n (k r) (k' r)) :
    Close π W a b U (n + c) (fun ω => p.serve (realOp test bad i run ω) u >>= (k · ω)) (p.serve (freshOp test bad i run a b) u >>= k') := by
  induction p using Prog.induction_do generalizing U u c with
  | hp v => exact (next (v, u) U hp fun _ m _ => m).mono (fun _ j => j) le_self_add
  | hs γ l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc]
    exact draw l fun v _ => ih v (fun κ => hp κ v) (hc v) u next
  | hc x f ih =>
    let U₁ : Set (Slot Γ) := {t ∈ U | ¬ (t.1 = (i, run) ∧ t.2.mark x)}
    have m (κ : Kind Γ.ρ) (e : κ.mark x) : ((i, run), κ) ∈ U := by_contra fun q => by simpa [bit, q, e] using (hp κ).1
    have less (κ : Kind Γ.ρ) : bit U₁ ((i, run), κ) + (κ.mark x).toNat = bit U ((i, run), κ) := by
      cases e : κ.mark x
      · simp [bit, U₁, e]
      · simp [bit, U₁, e, m κ e]
    simp only [serve_seq, serve_call, bind_assoc]
    rw [← Nat.sub_add_cancel hc.1, ← add_assoc]
    refine op_reach (U' := U₁) test bad i run x u m (fun _ q => q.1) (fun κ e q => q.2 ⟨rfl, e⟩) fun r => ih r.1 (fun κ => ?_) (hc.2 r.1) r.2
      fun r U' c d => next r U' c fun t q e => d t ⟨q, fun g => e g.1⟩ e
    exact ((hp κ).2 r.1).mono (Nat.sub_le_iff_le_add.2 (less κ).ge)
theorem seeds_reach (h : Party Γ.ρ × ℕ) {N : ℕ} {e : Fin N → PieceSet Γ.ρ} (inj : Injective e) (m : ∀ j, (h, .seed (e j)) ∈ U) {k : _ → Hid Γ → _} {k'}
    (next : ∀ v U', (∀ t ∈ U, (∀ V, t.2 ≠ .seed V) → t ∈ U') → Close π W a b U' n (k v) (k' v)) :
    Close π W a b U n (fun ω => each N (fun j => if Deals i (e j) then call (R := Hashes₀ π Γ) (.inr (.seed (ω.2 h) (e j))) else pure 0) >>= (k · ω))
      (each N (fun j => if Deals i (e j) then sample (Common.unif B32) else pure 0) >>= k') := by
  induction N generalizing U with
  | zero => exact next _ U fun _ q _ => q
  | succ N ih =>
    have ih (U₁) (m₁ : ∀ j : Fin N, (h, .seed (e j.succ)) ∈ U₁) (sub : ∀ t ∈ U, (∀ V, t.2 ≠ .seed V) → t ∈ U₁) (v : B32) :=
      ih (U := U₁) (inj.comp (Fin.succ_injective N)) m₁ (k := fun u => k (Fin.cons v u)) (k' := fun u => k' (Fin.cons v u))
        fun u U' c => next _ U' fun t q s => c t (sub t q s) s
    simp only [each_succ, bind_assoc, pure_bind]
    split
    · refine take (U' := U \ {(h, .seed (e 0))}) h (.seed (e 0)) (m 0) Set.diff_subset (by simp) _ (fun y T v => put T (.inr (.seed y (e 0))) v) (fun _ _ _ => only_put)
        (k := fun v ω => each N (fun j => if Deals i (e j.succ) then call (R := Hashes₀ π Γ) (.inr (.seed (ω.2 h) (e j.succ))) else pure 0) >>= fun u => k (Fin.cons v u) ω)
        (fun w _ q => (val_new q _).trans (by rfl)) (ih _ (fun j => ⟨m _, by simpa using fun q => Fin.succ_ne_zero j (inj q)⟩) fun t q s => ⟨q, fun g => s (e 0) (congrArg Prod.snd g)⟩)
    · simp only [pure_bind]; exact ih U (fun j => m _) (fun _ q _ => q) 0

end Glaze.Game.Generated.Secret.Path
