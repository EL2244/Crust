import Glaze.Game.Quantum.Proof.Sessions.TiedSeq
import Glaze.Game.Quantum.Proof.Sessions.TiedPools
import Glaze.Game.Proof.Sessions.CommitLoop
/-! # The operation Commit under the two hosts -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (Drawn coupled_bind coupled_same linkHost update_off update_on)

/-- Draws that end each pass of a loop may be made before it. -/
theorem each_early {Q α G σ : Type} {R : Q → Type} [Fintype G] [Nonempty G] (h : (x : Q) → σ → PMF (R x × σ)) {n : ℕ}
    (c : Fin n → Prog Q R α) (s : σ) : lawWith h (each n fun m => c m >>= fun a => (a, ·) <$> sample (Common.unif G)) s =
      (Common.unif (Fin n → G)).bind fun p => (lawWith h (each n c) s).map fun r => (fun m => (r.1 m, p m), r.2) := by
  refine ext_mean fun φ => ?_
  induction n generalizing s with
  | zero =>
    simp only [each, lawWith_pure, mean_bind, mean_map, mean_pure]
    exact ((mean_const ..).symm.trans (mean_congr _ fun _ _ => congrArg (fun v => φ (v, s)) (Subsingleton.elim _ _)))
  | succ n ih =>
    rw [mean_bind, ← mean_unif_congr (Fin.consEquiv fun _ : Fin (n + 1) => G), mean_unif_prod]
    simp only [each_succ, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure, mean_map, ih, mean_bind]
    rw [mean_comm]
    refine mean_congr _ fun p _ => (mean_comm ..).trans (mean_congr _ fun ps _ => mean_congr _ fun r _ => mean_congr _ fun y _ => ?_)
    congr 2; funext m; refine Fin.cases ?_ (fun m => ?_) m <;> simp [Fin.consEquiv]

variable (F : Ctx Γ) (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (b : ℕ)
/-- The nonce of one attempt. -/
def nonce (V : Vault Γ) (n : Fin Γ.ρ.K) : Calls Γ (Option Drawn) := do
  match ← ask (.twist id (number b n)), V.listed (id, number b n) with
  | some w, some p => some <$> sample (committed Γ.ρ F.k.1.2 (Γ.Δ.rest V.key S i) p (w i))
  | _, _ => pure none
/-- The padded cells of a nonce. -/
def padded (d : Option Drawn) (pad : Pad 10) : Pad 10 := d.elim 0 fun d => cells (image F.k.1.2 d.2) + pad
/-- The draws of a vault after Commit. -/
def redrawn (V : Vault Γ) (r : Block Γ (Option Drawn)) : B32 × ℕ → Option Drawn :=
  fun x => if h : ∃ n, x = (id, number b n) then r h.choose else V.drawn x
theorem runs_nonce (V n) : Runs (·.isRight) (fun _ => True) (nonce F i id S b V n) := Runs.call_bind rfl fun _ => by
  split
  · exact fun _ => trivial
  · trivial
theorem left_commit (u : LSt Γ) : leftOp F i (.commit id S b) u = (Common.unif (Sown Γ)).bind fun x =>
    (lawWith (askHost i) (each _ (nonce F i id S b (u.1.vault i))) u.1.pools).map fun r => ((x.2.1, fun n => padded F (r.1 n) (x.2.2 n)),
      ⟨update u.1.vault i { u.1.vault i with drawn := redrawn id b (u.1.vault i) r.1 }, r.2⟩, sealAt u.2 (id, b, i) x) := by
  have e (pads : Block Γ (Pad 10)) : (each Γ.ρ.K fun n => do
      match ← Game.ask (.twist id (number b n)), (u.1.vault i).listed (id, number b n) with
      | some w, some p => do
        let d ← sample (committed Γ.ρ F.k.1.2 (Γ.Δ.rest (u.1.vault i).key S i) p (w i)); pure (some d, cells (image F.k.1.2 d.2) + pads n)
      | _, _ => pure (none, 0) : Calls Γ _) = (fun v n => (v n, padded F (v n) (pads n))) <$> each _ (nonce F i id S b (u.1.vault i)) := by
    rw [← each_map _ fun n d => (d, padded F d (pads n))]
    refine congrArg _ (funext fun n => ?_)
    rw [nonce, _root_.map_bind]
    refine congrArg _ (funext fun w => ?_)
    cases w <;> cases (u.1.vault i).listed (id, number b n) <;> rfl
  simp only [leftOp, leftIn, under, parties, desk, lawWith_call_seq, deskLaw, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [comp_apply]
  erw [e]
  rw [serve_map, bind_map_left, lawWith_seq, law_asks (i := i) (fun x z => law_checked ..)
    ((Runs.each (P := fun _ _ => True) (runs_nonce F i id S b _)).mono (fun _ h => h) fun _ _ => trivial), PMF.bind_map, PMF.map_bind]
  simp only [comp_apply, lawWith_pure, PMF.pure_map]; rfl
/-- One attempt on the right. -/
def attempt (V : Vault Γ) (sd : B32) (n : Fin Γ.ρ.K) : Calls Γ (Option Drawn × Pad 10) := do
  (← nonce F i id S b V n).elim (pure (none, 0)) fun d => (fun p => (some d, cells (image F.k.1.2 d.2) + p)) <$> ora (.cellPad id i b sd n)
theorem right_commit (v : RSt Γ) : rightOp F i (.commit id S b) v = (Common.unif B32).bind fun sd =>
    (ro Ora.law (.padCommit id i b sd) v.2).bind fun c =>
      (lawWith (linkHost F.g i) (each _ (attempt F i id S b (v.1.1.vault i) sd)) (v.1.1.pools, c.2)).map fun r =>
        ((c.1, fun n => (r.1 n).2), (⟨update v.1.1.vault i { v.1.1.vault i with
            seed := update (v.1.1.vault i).seed (id, b) sd, drawn := redrawn id b (v.1.1.vault i) fun n => (r.1 n).1 }, r.2.1⟩,
          { v.1.2.halt (if Sess.Touched v.1.2.seen id i b sd then some .hit
            else if Sess.Meets v.1.2.seen v.1.2.cm v.1.2.view id i b c.1 then some .coll else none) with
            cm := update v.1.2.cm (id, b, i) (some c.1) }), r.2.2) := by
  have e (sd : B32) : (fun n => do
      match ← Game.ask (.twist id (number b n)), (v.1.1.vault i).listed (id, number b n) with
      | some w, some p => do
        let d ← sample (committed Γ.ρ F.k.1.2 (Γ.Δ.rest (v.1.1.vault i).key S i) p (w i))
        pure (some d, cells (image F.k.1.2 d.2) + (← ora (.cellPad id i b sd n)))
      | _, _ => pure (none, 0) : Fin Γ.ρ.K → Calls Γ _) = attempt F i id S b (v.1.1.vault i) sd := by
    funext n
    rw [attempt, nonce, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun w => ?_)
    cases w <;> cases (v.1.1.vault i).listed (id, number b n) <;> rfl
  simp only [rightOp, rightIn, under, watched, Sess.real, lawWith_map, Sess.lawWith_served, PMF.map_comp, operate, lawWith_sample_seq,
    PMF.map_bind]
  refine congrArg _ (funext fun sd => ?_)
  erw [e]
  rw [lawWith_seq, Sess.link_ora, Sess.tabled_ro, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun c => ?_)
  simp only [comp_apply, bind_pure_comp, lawWith_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  simp only [comp_apply, Sess.Watch.note, update_self]; rfl

variable {F i id S b} {V : Vault Γ} {sd : B32} {z₀ z₀' : Sess.Pools Γ} {T₀ : Sess.Table Γ}
/-- The two sides after the attempts that `D` holds. -/
def Midst (F : Ctx Γ) (i : Party Γ.ρ) (id : B32) (b : ℕ) (sd : B32) (z₀ z₀' : Sess.Pools Γ) (T₀ : Sess.Table Γ)
    (D : Fin Γ.ρ.K → Option ((Option Drawn × Pad 10) × Option Drawn × Pad 10)) (z : Sess.Pools Γ) (u : Sess.Pools Γ × Sess.Table Γ) : Prop :=
  Calm z₀ z₀' z u.1 ∧ (∀ y, (∀ n, D n ≠ none → y ≠ .cellPad id i b sd n) → u.2 y = T₀ y) ∧
    ∀ n x, D n = some x → x.2 = (x.1.1, padded F x.1.1 x.1.2) ∧ u.2 (.cellPad id i b sd n) = some x.1.2
theorem midst_step {q} (hq : z₀' id = some q) (ht : q.tag ≠ none) (hb : b < q.blocks) (listed : ∀ n < q.blocks * Γ.ρ.K, V.listed (id, n) ≠ none)
    (fresh : ∀ n, T₀ (.cellPad id i b sd n) = none) (m D z u) (hD : D m = none) (h : Midst F i id b sd z₀ z₀' T₀ D z u) :
    Coupled (fun r r' => Midst F i id b sd z₀ z₀' T₀ (update D m (some (r.1, r'.1))) r.2 r'.2) 1 0
      (lawWith (askHost i) (nonce F i id S b { V with seed := 0 } m >>= fun a => (a, ·) <$> sample (Common.unif (Pad 10))) z)
      (lawWith (linkHost F.g i) (attempt F i id S b V sd m) u) := by
  obtain ⟨z', T⟩ := u
  obtain ⟨hc, hT, hx⟩ := h
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (listed _ (Sess.number_lt hb m))
  obtain ⟨q', hq', k⟩ := hc.grow id q hq
  have other (n) (h : D n ≠ none) : n ≠ m := fun c => h (c ▸ hD)
  have k2 := (hT (.cellPad id i b sd m) fun n hn c => other n hn (by cases c; rfl)).trans (fresh m)
  rw [attempt, nonce, nonce, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, lawWith_seq, lawWith_seq, Sess.link_ask, law_check, PMF.map_comp, PMF.bind_map, ask,
    lawWith_call, askHost]
  refine coupled_bind (Sess.coupled_right (chk_calm hc.level (c := some i) (x := .twist id (number b m)) trivial)
    (chk_twist (some i) hq' ((k.tag ht).trans_ne ht) (k.blocks ▸ Sess.number_lt hb m))) ?_
  rintro ⟨ω, z₁⟩ ⟨_, z₁'⟩ ⟨⟨rfl, c⟩, ne⟩
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 ne
  simp only [comp_apply, he, bind_map_left, lawWith_sample_seq, Option.elim_some]
  refine coupled_same _ fun d _ => ?_
  rw [lawWith_map, lawWith_map, lawWith_sample]
  erw [Sess.link_ora]
  rw [Sess.tabled_ro, ro_none _ k2]
  simp only [PMF.map_comp]
  refine Coupled.map ((Coupled.refl (Common.unif (Pad 10))).mono ?_ le_rfl le_rfl)
  rintro p _ rfl
  refine ⟨hc.trans c, fun y hy => ?_, fun n x hn => ?_⟩
  · exact (update_off (hy m (by simp))).trans (hT y fun n hn => hy n (by rwa [update_of_ne (other n hn)]))
  · by_cases c : n = m
    · subst c; rw [update_self] at hn; cases hn; exact ⟨rfl, by dsimp only [comp_apply]; exact update_on⟩
    · rw [update_of_ne c] at hn
      exact ⟨(hx n x hn).1, (update_off fun e => c (by cases e; rfl)).trans (hx n x hn).2⟩
/-- All attempts of the block, with the pads of the left side drawn first. -/
theorem midst_all {q} (lv : Level z₀ z₀') (hq : z₀' id = some q) (ht : q.tag ≠ none) (hb : b < q.blocks)
    (listed : ∀ n < q.blocks * Γ.ρ.K, V.listed (id, n) ≠ none) (fresh : ∀ n, T₀ (.cellPad id i b sd n) = none) :
    Coupled (fun r r' => Midst F i id b sd z₀ z₀' T₀ (fun n => some (r.1 n, r'.1 n)) r.2 r'.2) 1 0
      ((Common.unif (Block Γ (Pad 10))).bind fun p => (lawWith (askHost i) (each _ (nonce F i id S b { V with seed := 0 })) z₀).map fun r =>
        (fun m => (r.1 m, p m), r.2)) (lawWith (linkHost F.g i) (each _ (attempt F i id S b V sd)) (z₀', T₀)) := by
  rw [← each_early]
  exact Sess.coupled_each _ _ _ (midst_step hq ht hb listed fresh) ⟨.refl lv, fun _ _ => rfl, nofun⟩

end Glaze.Game.Quantum.Sessions.Pairing
