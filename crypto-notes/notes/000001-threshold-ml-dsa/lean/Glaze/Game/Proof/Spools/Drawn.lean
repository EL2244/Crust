import Glaze.Game.Statement.Spools
import Glaze.Game.Proof.Streams.Fresh
/-! # Streams where Pool1 draws its values -/
noncomputable section
namespace Glaze.Game.Spools
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Streams
open Finset hiding image
open Fixed.Factor (Took Grows ideal_grows)
open Prog (Same)
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {α : Type}

/-! ## The hybrid -/
def values (B : ℕ) (x : (Fin (B * Γ.ρ.K) → Fixing) × (Fin B → B32) × (Fin (B * Γ.ρ.K) → B24) × (Fin 2 → B32)) : Supply N :=
  { fixing := along x.1, seeds := along x.2.1, salts := along x.2.2.1, secrets := along x.2.2.2 }
/-- A step after it has read its stream. -/
def rest (u : Supply N) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ (Streams.scheme N).In) (s : (Streams.scheme N).State) :
    Calls₅ N (((Streams.scheme N).Out × List (Note (types Γ))) × (Streams.scheme N).State) :=
  (fun r => (((r.1.1.1, r.2.2), []), (r.1.1.2, r.2.1), r.1.2)) <$>
    (Streams.step₂ u i run (x.map id (·.1)) s.1.1 s.2).serve (Streams.argue u i (x.elim (fun _ _ => none) (·.2))) (s.1.2, none)
variable (n : Numbers) (Qr : ℕ)
abbrev Allowed (c : Config (Streams.scheme N)) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ (Streams.scheme N).In) : Prop :=
  ¬ c.log.Corrupt i ∧ (Streams.model N n Qr).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
/-- The host of the game on streams, but for Pool1 with at least one block. -/
def drawing : (x : Move (Streams.scheme N)) → Config (Streams.scheme N) → Prog _ (Hashes₅ N) (x.Reply × Config (Streams.scheme N))
  | .step i run (.inr (.pool1 id S (B + 1), os)), c => if Allowed n Qr c i run (.inr (.pool1 id S (B + 1), os)) then
      sample (law N (.pool 0 id i (B + 1))) >>= fun v => stepped c i run (.inr (.pool1 id S (B + 1), os)) <$>
        (rest (values _ v) i run (.inr (.pool1 id S (B + 1), os)) (c.state i)).serve ((Streams.scheme N).link c.log.Corrupt i) c.shared
    else pure (none, c)
  | x, c => (Streams.model N n Qr).answer x c
def Starts : Move (Streams.scheme N) → Prop | .step _ _ (.inr (.pool1 _ _ (_ + 1), _)) => True | _ => False
theorem drawing_other {x} (h : ¬ Starts x) (c : Config (Streams.scheme N)) : drawing n Qr x c = (Streams.model N n Qr).answer x c := by
  unfold drawing
  split
  · exact (h trivial).elim
  · rfl
theorem Starts.form {x : Move (Streams.scheme N)} (h : Starts x) : ∃ i run id S B os, x = .step i run (.inr (.pool1 id S (B + 1), os)) := by
  unfold Starts at h
  split at h
  · exact ⟨_, _, _, _, _, _, rfl⟩
  · exact h.elim
/-- The game under this host. -/
def hybrid (C : Finset (Party Γ.ρ)) (win : Goal (Streams.scheme N) α) (A : Adversary (Streams.scheme N) α) : Prog _ (Hashes₅ N) Prop :=
  (Streams.scheme N).setup >>= fun d => (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (drawing n Qr)
    ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ >>= fun r => win r.1 r.2

/-! ## The parts of Pool1 -/
variable {g : Fix Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Opening} {run : ℕ} {id : B32} {S : Finset (Party Γ.ρ)} {B : ℕ}
theorem rest_body (u : Supply N) (x s z) : (rest u i run x s).serve (link₀ N g bad i) z =
    shaped <$> body₀ g bad i (x.elim (fun _ _ => none) (·.2)) u run (x.map _root_.id (·.1)) s.1.1 (s.2, (s.1.2, none), z) := by
  rw [rest, serve_map, serve_serve_pair, Streams.step₂, serve_serve_pair, Functor.map_map, Functor.map_map, body₀]
  refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext fun y => funext fun a => ?_)
  rcases y with y | ⟨sent, y, s⟩
  · simp only [serve_map, serve_call, Functor.map_map, outer₀, arg₀]
  · simp only [serve_map, outer₀, inner₀]
    rw [serve_serve_pair, serve_serve_pair]
    simp only [Functor.map_map]; rfl
/-- Pool1 uses its values only after it took coins that were not taken. -/
theorem pool_parts (s : State₂ Γ) (a : P.draws.Store × Low Γ) :
    (∀ u, body₀ g bad i os u run (.inr (.pool1 id S B)) s a = body₁ N g bad i os run (.inr (.pool1 id S B)) s a) ∨
    ∃ fin : Bool × (Vault Γ × P.draws.Store) × Rounds Γ × Low Γ → (Said₂ Γ × State₂ Γ) × P.draws.Store × Low Γ, (∀ r, (fin r).2.2 = r.2.2.2) ∧
      let κ := Γ.Δ.shape (Γ.Δ.rest s.1.2.2.key S i)
      let join := mid₁ N g bad i os s.1.2.2.pair (fun _ => none) (.inr (.join id S B)) (s.2, a.2)
      (body₁ N g bad i os run (.inr (.pool1 id S B)) s a = fin <$> (join >>= fun r => if r.1 then sample (each _ fun _ => P.draws.listed κ) >>=
        tail id B s.1.2.2 a.1 r.2 fun e => mid₁ N g bad i os s.1.2.2.pair (fun _ => none) (.inr (.enter id e)) r.2 else pure (false, (s.1.2.2, a.1), r.2))) ∧
      ∀ u, body₀ g bad i os u run (.inr (.pool1 id S B)) s a = fin <$> (join >>= fun r => if r.1 then
        tail id B s.1.2.2 a.1 r.2 (fun e => mid₀ g bad i os u s.1.2.2.pair (fun _ => none) (.inr (.enter id e)) r.2) fun n => Streams.entry P κ (u.fixing n)
        else pure (false, (s.1.2.2, a.1), r.2)) := by
  obtain ⟨e₁, e₀⟩ := body_inner (N := N) (g := g) (bad := bad) (os := os) (run := run) (x := .inr (.pool1 id S B)) (s := s) rfl a
  by_cases c : s.1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S
  swap
  · refine .inl fun u => ?_
    rw [e₁, e₀, inner_easy]
    simp only [control, if_neg c]
    trivial
  refine .inr ⟨fun r => ((if r.1 then .line ((r.2.2.1 id).elim 0 (·.own)) else .inner .refused, (s.1.1,
    if r.1 then { s.1.2.1 with pools := update s.1.2.1.pools id (some { set := S, blocks := B }) } else s.1.2.1, r.2.1.1), r.2.2.1),
    r.2.1.2, r.2.2.2), fun _ => rfl, ?_, fun u => ?_⟩
  · rw [← join_direct (k := s.1.1)]
    simp only [e₁, inner₁, control, if_pos c, op, serve_seq, serve_call, _root_.map_bind]
    refine bind_congr ?_
    rintro ⟨_ | _, r⟩ <;> simp only [Bool.false_eq_true, if_false, if_true, serve_pure, map_pure, reduceCtorEq] <;> rfl
  · rw [← join_fed (k := s.1.1)]
    simp only [e₀, inner₀, control, if_pos c, op, serve_seq, serve_call, _root_.map_bind, Functor.map_map]
    refine bind_congr ?_
    rintro ⟨_ | _, r⟩ <;> simp only [Bool.false_eq_true, if_false, if_true, serve_pure, map_pure, reduceCtorEq] <;> rfl

/-! ## From drawn values to direct draws -/
theorem hides_blocks : Hides (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ (.pool id i) (sample (Common.unif (Fin B → B32)) >>= fun v =>
    each B fun b => call (R := Ans N) (.block (along v b) (id, i, b))) (each B fun _ => sealing 0) := by
  let pt (v : Fin B → B32) (b : Fin B) : Ora₅ Γ := .block (along v b) (id, i, b)
  have inj (v) : Injective (pt v) := fun b b' e => Fin.ext (congrArg (·.2.2) (Ora₅.block.inj e).2)
  refine .seeded (P := fun v => Set.range (pt v)) (fun v => Reads.each (ν := law N) (inj v) fun b => Reads.call (ν := law N) (pt v b))
    (by rintro _ _ ⟨b, rfl⟩; rfl) fun z => ?_
  by_cases h : ∃ (s : B32) (b : Fin B), z = .block s (id, i, b)
  · obtain ⟨s, b, rfl⟩ := h
    refine (mean_mono _ fun v _ => ind_mono ?_).trans (Seeding.guess_at b s).le
    rintro ⟨b', e⟩
    obtain rfl : b' = b := Fin.ext (congrArg (·.2.2) (Ora₅.block.inj e).2)
    exact (dif_pos b'.2).symm.trans (Ora₅.block.inj e).1
  · exact (mean_le _ fun v _ => (ind_neg fun ⟨b, e⟩ => h ⟨_, b, e.symm⟩).le).trans zero_le
section
variable {Q A B C D E : Type} {R : Q → Type} (a : PMF A) (b : PMF B) (c : PMF C) (d : PMF D)
theorem four (f : A × B × C × D → Prog Q R E) : (sample (do pure (← a, ← b, ← c, ← d)) >>= f).Same
    (sample a >>= fun x => sample b >>= fun y => sample c >>= fun z => sample d >>= fun w => f (x, y, z, w)) :=
  (Same.sample_bind _ _ _).trans (.right _ fun _ => (Same.sample_bind _ _ _).trans (.right _ fun _ => (Same.sample_bind _ _ _).trans
    (.right _ fun _ => (Same.sample_bind _ _ _).trans (.right _ fun _ => .sample_pure _ _))))
end
def fixings (n : ℕ) : PMF (Fin n → Fixing) := each n fun _ => do pure (← each 257 fun _ => normalWord, ← Common.unif _)
theorem law_same {β : Type} (f : Ans N (.pool 0 id i B) → Open N β) : (sample (law N (.pool 0 id i B)) >>= f).Same
    (sample (fixings _) >>= fun x => sample (Common.unif _) >>= fun c => sample (Common.unif _) >>= fun d => sample (Common.unif _) >>= fun v =>
      f (x, v, c, d)) :=
  (four (fixings _) (Common.unif _) (Common.unif _) (Common.unif _) f).trans
    (.right _ fun _ => (Same.sample_swap _ _ _).trans (.right _ fun _ => Same.sample_swap _ _ _))
theorem pool_same {β : Type} (f : _ → Open N β) : (sample (poolLaw Γ B) >>= f).Same (sample (fixings _) >>= fun x => sample (Common.unif _) >>= fun c =>
    sample (Common.unif _) >>= fun d => sample (each B fun _ => sealing 0) >>= fun y => f (x, c, d, y)) :=
  four (fixings _) (Common.unif _) (Common.unif _) (each B fun _ => sealing 0) f
theorem values_drawn {v : Vault Γ} {t : P.draws.Store} {m : Rounds Γ × Low Γ} {p κ pair sent} (e : m.1 id = some p) (hB : m.2.1.1.1 id = B) (x c d) :
    Eqv (law N) (sample (Common.unif (Fin B → B32)) >>= fun w => tail id B v t m
      (fun e => mid₀ g bad i os (values B (x, w, c, d)) pair sent (.inr (.enter id e)) m) fun n => Streams.entry P κ (along x n))
    ((sample (Common.unif (Fin B → B32)) >>= fun w => each B fun b => call (R := Ans N) (.block (along w b) (id, i, b))) >>= fun y =>
      onValues N g bad i os id B v t m p κ (x, c, d, y)) := by
  rw [LawfulMonad.bind_assoc]
  refine .right _ fun w => ?_
  simp only [values, onValues, tail, enter_fed e, arg_commit hB]
  split
  · exact .of_eq (by simp only [LawfulMonad.bind_assoc])
  · exact (Eqv.drop _ _).symm
theorem sims_values {v : Vault Γ} {t : P.draws.Store} {m : Rounds Γ × Low Γ} {p κ pair sent} {U : Set (Key Γ)} (e : m.1 id = some p)
    (hB : m.2.1.1.1 id = B) (took : Taken m.2.2 id i) (new : .pool id i ∉ U) :
    Sims N U (sample (law N (.pool 0 id i B)) >>= fun w => tail id B v t m
      (fun e => mid₀ g bad i os (values B w) pair sent (.inr (.enter id e)) m) fun n => Streams.entry P κ (along w.1 n))
    (sample (each _ fun _ => P.draws.listed κ) >>= tail id B v t m fun e => mid₁ N g bad i os pair sent (.inr (.enter id e)) m)
    fun r U' => Taken r.2.2.2.2 id i ∧ U' = insert (.pool id i) U := by
  have any {β : Type} (l : PMF β) : Ends (fun _ => True) (sample l : Open N β) := fun _ _ => trivial
  refine Sim.ends ?_ (.step _ (tail_ends took))
  refine .eqv (.of_same (law_same _)) (.of_same ((values_direct e hB).symm.trans (pool_same _))) ?_
  refine .step (.sample _) (any _) fun x _ => .step (.sample _) (any _) fun c _ => .step (.sample _) (any _) fun d _ => ?_
  refine .eqv (values_drawn e hB x c d) (.refl _) ?_
  exact .use hides_blocks new (fun _ => calm_values _) fun _ => .all _ fun _ => rfl
theorem sims_drawn (s : State₂ Γ) (a : P.draws.Store × Low Γ) (U : Set (Key Γ)) (hU : ∀ κ ∈ U, κ.owner = i → Spent s a.2.2 κ) :
    Sims N U (sample (law N (.pool 0 id i B)) >>= fun v => body₀ g bad i os (values B v) run (.inr (.pool1 id S B)) s a)
      (body₁ N g bad i os run (.inr (.pool1 id S B)) s a) (After i U) := by
  rcases pool_parts (N := N) (g := g) (bad := bad) (i := i) (os := os) (run := run) (id := id) (S := S) (B := B) s a with e | ⟨fin, low, d₁, d₀⟩
  · simp only [e]
    exact .eqv (.drop _ _) (.refl _) (.calm (calm_body ..) (.all _ fun _ _ m => .inl m))
  simp only [d₀, d₁, ← _root_.map_bind]
  refine .map (.eqv (.of_same ((calm_mid ..).comm _ _)) (.refl _) (.step (calm_mid ..) (join_ends _) ?_))
  rintro ⟨_ | _, m⟩ h
  · exact .eqv (.drop _ _) (.refl _) (.pure fun _ => .inl)
  obtain ⟨new, took, hB, p, e⟩ := h rfl
  simp only [if_true]
  exact (sims_values e hB took fun q => new (hU _ q rfl)).mono fun r U' q => After.of (κ := .pool id i) rfl (by rw [low]; exact q)

end Glaze.Game.Spools
