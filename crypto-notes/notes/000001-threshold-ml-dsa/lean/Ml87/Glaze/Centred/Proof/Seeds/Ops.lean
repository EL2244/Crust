import Ml87.Glaze.Centred.Statement.Seeds
import Ml87.Glaze.Centred.Proof.Service.Step
import Ml87.Glaze.Centred.Proof.Seeds.Near
-- A copy of `Glaze.Centred.Proof.Seeds.Ops` at the constants of ML-DSA-87.
/-! # The operations of a run, under its secret and with fresh draws -/
noncomputable section
namespace Glaze.Game.Generated.Secret
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Serves
open Finset hiding image
open Gyre.Links (closed Nil dist)
open scoped ENNReal
variable {Γ : Setting} {π : Coined} {α β : Type} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {W n : ℕ}

/-- The hidden value that a point names. -/
def nameOf : Hash₀ π Γ → Option Dig
  | .inl _ => none
  | .inr (.identity s) | .inr (.kem s) | .inr (.run _ _ _ s) | .inr (.coin s) | .inr (.seed s _) | .inr (.capsule s _) | .inr (.fresh s) | .inr (.hedge s)
  | .inr (.key s) | .inr (.centre _ _ s) => some s
/-- The values that a run reads under its secret. -/
inductive Kind (ρ : Row) | coin | capsule (j : Party ρ) | key | fresh | hedge | seed (U : PieceSet ρ)
def Kind.at (y : Dig) : Kind Γ.ρ → Hash₀ π Γ
  | coin => .inr (.coin y) | capsule j => .inr (.capsule y j) | key => .inr (.key y) | fresh => .inr (.fresh y) | hedge => .inr (.hedge y)
  | seed U => .inr (.seed y U)
theorem name_at (y : Dig) (κ : Kind Γ.ρ) : nameOf (π := π) (κ.at y) = some y := by cases κ <;> rfl
theorem at_inj {y y' : Dig} {κ κ' : Kind Γ.ρ} (e : κ.at (π := π) y = κ'.at y') : y = y' ∧ κ = κ' := by
  cases κ <;> cases κ' <;> cases e <;> exact ⟨rfl, rfl⟩
/-- Seeds, and the secrets of the runs. -/
abbrev Hid (Γ : Setting) := (Party Γ.ρ → Dig) × (Party Γ.ρ × ℕ → Dig)
abbrev Slot (Γ : Setting) := (Party Γ.ρ × ℕ) × Kind Γ.ρ
variable (a : Party Γ.ρ → B32) (b : Party Γ.ρ → Dig)
/-- The seeds give the coins `a` and `b` of the keys. The slots of `U` are new, under hidden names that differ from run to run. -/
structure Inv (U : Set (Slot Γ)) (w : World (Hid Γ) (Hashes₀ π Γ)) : Prop where
  keys : ∀ l, w.1.1 l ≠ 0 ∧ w.2.2 (.inr (.identity (w.1.1 l))) = some (a l) ∧ w.2.2 (.inr (.kem (w.1.1 l))) = some (b l)
  new : ∀ t ∈ U, w.1.2 t.1 ∈ w.2.1 ∧ w.2.2 (t.2.at (w.1.2 t.1)) = none
  apart : ∀ t ∈ U, ∀ t' ∈ U, w.1.2 t.1 = w.1.2 t'.1 → t.1 = t'.1
variable (π W) in
abbrev Close (U : Set (Slot Γ)) := Near (laws₀ (π := π) (Γ := Γ)) nameOf W (Inv a b U)
variable {a b} {U U' : Set (Slot Γ)} {w : World (Hid Γ) (Hashes₀ π Γ)}
/-- A table that keeps its values and the new slots of `U'`. -/
theorem Inv.change (h : Inv a b U w) (sub : U' ⊆ U) {S T} (more : w.2.1 ⊆ S) (old : ∀ z v, w.2.2 z = some v → T z = some v)
    (far : ∀ t ∈ U', T (t.2.at (w.1.2 t.1)) = w.2.2 (t.2.at (w.1.2 t.1))) : Inv a b U' (w.1, S, T) :=
  ⟨fun l => ⟨(h.keys l).1, old _ _ (h.keys l).2.1, old _ _ (h.keys l).2.2⟩, fun t m => ⟨more (h.new t (sub m)).1, (far t m).trans (h.new t (sub m)).2⟩,
    fun t m t' m' => h.apart t (sub m) t' (sub m')⟩
theorem Inv.mono (h : Inv a b U w) (sub : U' ⊆ U) : Inv a b U' w := h.change sub Subset.rfl (fun _ _ e => e) fun _ _ => rfl
/-- A write at a new point `z` that is no slot of `U'`. -/
theorem Inv.write (h : Inv a b U w) (sub : U' ⊆ U) {S T z} (more : w.2.1 ⊆ S) (new : w.2.2 z = none) (only : ∀ y, T y ≠ w.2.2 y → y = z)
    (far : ∀ t ∈ U', t.2.at (w.1.2 t.1) ≠ z) : Inv a b U' (w.1, S, T) :=
  h.change sub more (fun y v e => .trans (by_contra fun q => by cases only y q; cases new.symm.trans e) e) fun t m => by_contra fun q => far t m (only _ q)
theorem Inv.far (h : Inv a b U w) (sub : U' ⊆ U) {t : Slot Γ} (m : t ∈ U) (out : t ∉ U') : ∀ s ∈ U', s.2.at (π := π) (w.1.2 s.1) ≠ t.2.at (w.1.2 t.1) :=
  fun s ms e => out (Prod.ext (h.apart s (sub ms) t m (at_inj e).1) (at_inj e).2 ▸ ms)

theorem read (z : Hash₀ π Γ) {k : Hashes₀ π Γ z → Hid Γ → _} {k'} (c : ℕ) (cost : nameOf z ≠ none → c = 1) (h : ∀ v, Close π W a b U n (k v) (k' v)) :
    Close π W a b U (n + c) (fun ω => call z >>= (k · ω)) (call z >>= k') := by
  refine .read z c cost (fun w v i out same => i.change subset_rfl subset_rfl (fun y u e => ?_) fun t m => put_ne ?_) h
  · by_cases q : y = z
    · subst q; rw [put_self, same u e]
    · rwa [put_ne q]
  · rintro rfl; exact out _ (name_at ..) (i.new t m).1
theorem draw (l : PMF β) {k : β → Hid Γ → _} {k'} (h : ∀ v ∈ l.support, Close π W a b U n (k v) (k' v)) :
    Close π W a b U n (fun ω => sample l >>= (k · ω)) (sample l >>= k') :=
  .look l (fun ω _ => ω) (fun w _ => w.2.2) (fun _ _ => val_sample ..) (fun _ _ _ _ q => (q rfl).elim) (fun _ _ i => i) h
/-- The same code on both sides, with no call under a name. -/
theorem both {p : Prog (Hash₀ π Γ) (Hashes₀ π Γ) α} (hp : p.Calls (fun z => (nameOf z).isSome) 0) {k : α → Hid Γ → _} {k'}
    (h : ∀ v, Close π W a b U n (k v) (k' v)) : Close π W a b U n (fun ω => p >>= (k · ω)) (p >>= k') := by
  induction p with
  | ret v => exact h v
  | draw l f ih => exact Secret.draw l fun v _ => ih v (hp v)
  | ask z f ih => exact read z 0 (fun q => (q (by simpa using hp.1)).elim) fun v => ih v ((hp.2 v).mono (Nat.sub_le ..))
/-- A read of a new slot acts as a draw. -/
theorem take (h : Party Γ.ρ × ℕ) (κ : Kind Γ.ρ) (m : (h, κ) ∈ U) (sub : U' ⊆ U) (out : (h, κ) ∉ U') (l : PMF β) {d : Hid Γ → _} {k : β → Hid Γ → _} {k'}
    (pt : Dig → Tab (Hashes₀ π Γ) → β → Tab (Hashes₀ π Γ)) (only : ∀ y T v z, pt y T v z ≠ T z → z = κ.at y)
    (run : ∀ w, Inv a b U w → w.2.2 (κ.at (w.1.2 h)) = none → val laws₀ (d w.1) w.2.2 = mean l fun v => val laws₀ (k v w.1) (pt (w.1.2 h) w.2.2 v))
    (next : ∀ v, Close π W a b U' n (k v) (k' v)) : Close π W a b U n d (sample l >>= k') :=
  .look l (fun ω _ => ω) (fun w => pt (w.1.2 h) w.2.2) (fun w i => run w i (i.new _ m).2)
    (fun w v z i q => ⟨_, only _ _ _ _ q ▸ name_at .., (i.new _ m).1⟩)
    (fun _ _ i => i.write sub Subset.rfl (i.new _ m).2 (only _ _ _) (i.far sub m out)) fun v _ => next v

variable (test) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) (run : ℕ)
abbrev up (z : Hash₅ Γ π.toPrimitives) : Prog (Hash₀ π Γ) (Hashes₀ π Γ) (Hashes₅ Γ π.toPrimitives z) := call (R := Hashes₀ π Γ) (.inl z)
abbrev Low (π : Coined) (D : Draws Γ.Δ Γ.R) := (Secrets Γ.ρ × Stored D) × Register Γ π.toPrimitives
/-- An operation under the seed and the secret of the run, and with fresh draws. -/
def realOp (ω : Hid Γ) (x : Op₅ π.toPrimitives Γ) (u : Low π D) : Prog (Hash₀ π Γ) (Hashes₀ π Γ) (x.Ans × Low π D) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (operate₀ test i (ω.1 i) (ω.2 (i, run)) run x u.1).serve ((scheme₀ π D test).link bad i) u.2
def freshOp (a : Party Γ.ρ → B32) (b : Party Γ.ρ → Dig) (x : Op₅ π.toPrimitives Γ) (u : Low π D) : Prog (Hash₀ π Γ) (Hashes₀ π Γ) (x.Ans × Low π D) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (operate₅ i test run x u.1).serve (Serves.host up (byKeys i ((π.idKey (a i)).2, (π.kemKey (b i)).2)) bad i) u.2
/-- The operations that read a slot of the kind. -/
def Kind.mark : Kind Γ.ρ → Op₅ π.toPrimitives Γ → Bool
  | coin, .toss | key, .commit _ | fresh, .commit _ | hedge, .crypt (.sign _) => true | capsule j, .crypt (.encaps _ l _) => l = j | _, _ => false
theorem closed_map {Q : Type} {R : Q → Type} {p : Prog Empty Nil α} {l : PMF β} {f : β → α} (e : Env.closed.law p = l.map f) {γ : Type} (k : α → Prog Q R γ) :
    (closed p >>= k).Same (sample l >>= fun v => k (f v)) :=
  ((closed_same p).left k).trans (by rw [show dist p = l.map f from (Env.law_fixed _ p).symm.trans e]; exact .sample_map l f k)
theorem serve_each {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ} {N : ℕ} {f : Fin N → Prog Q R α}
    {g : Fin N → Prog Q' R' α} (e : ∀ j, (f j).serve h s = (·, s) <$> g j) : (each N f).serve h s = (·, s) <$> each N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [each_succ, serve_seq, e, ih fun j => e j.succ, bind_map_left, serve_pure, map_bind, map_pure]
theorem op_near (x : Op₅ π.toPrimitives Γ) (u : Low π D) (m : ∀ κ : Kind Γ.ρ, κ.mark x → ((i, run), κ) ∈ U) (sub : U' ⊆ U)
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
    refine Near.born (I' := fun w => Inv a b U₁ (w.1.1, w.2) ∧ w.1.2 ∈ w.2.1 ∧ w.2.2 (.inr (.centre r.salt i w.1.2)) = none)
      (k := fun ω => call (R := Hashes₀ π Γ) (.inr (.centre r.salt i ω.2)) >>= (tail · ω.1)) (fun ω v => (ω, v))
      (fun w v => put w.2.2 (.inr (.key (w.1.2 (i, run)))) v) (fun w j => ⟨_, val_new (j.new _ (m .key rfl)).2 _, fun _ => val_le_one .., fun _ _ _ => rfl⟩)
      (fun w v y j q => ⟨_, only_put _ q ▸ rfl, (j.new _ (m .key rfl)).1⟩) (fun w v j _ new => ⟨j.write Set.diff_subset (subset_insert ..) (j.new _ (m .key rfl)).2 only_put
        (j.far Set.diff_subset (m .key rfl) (by simp)), mem_insert_self .., (put_ne (by simp)).trans (new (.inr (.centre r.salt i v)) rfl)⟩) ?_
    exact Near.look _ (fun ω _ => ω.1) (fun w v => put w.2.2 (.inr (.centre r.salt i w.1.2)) v) (fun w j => val_new j.2.2 _)
      (fun w v y j q => ⟨_, only_put _ q ▸ rfl, j.2.1⟩) (fun w v j => j.1.write subset_rfl subset_rfl j.2.2 only_put fun t _ => by cases t.2 <;> nofun)
      fun v _ => late v
  | _ => exact other rfl fun _ => rfl
/-- One if the slot is new. -/
def bit (U : Set (Slot Γ)) (t : Slot Γ) : ℕ := if t ∈ U then 1 else 0
/-- Code that reads each slot at most once, and only if it is new. -/
theorem code_near {p : Code₅ π.toPrimitives Γ α} {P : Kind Γ.ρ → α → ℕ → Prop} (hp : ∀ κ : Kind Γ.ρ, Owes κ.mark p (bit U ((i, run), κ)) (P κ)) (u : Low π D)
    {k : _ → Hid Γ → _} {k'} (next : ∀ r U', (∀ κ, ∃ m ≤ bit U' ((i, run), κ), P κ r.1 m) → (∀ t ∈ U, t.1 ≠ (i, run) → t ∈ U') → Close π W a b U' n (k r) (k' r)) :
    Close π W a b U (n + bit U ((i, run), .key)) (fun ω => p.serve (realOp test bad i run ω) u >>= (k · ω)) (p.serve (freshOp test bad i run a b) u >>= k') := by
  induction p using Prog.induction_do generalizing U u with
  | hp v => exact (next (v, u) U hp fun _ m _ => m).mono (fun _ j => j) le_self_add
  | hs γ l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc]
    exact draw l fun v _ => ih v (fun κ => hp κ v) u next
  | hc x f ih =>
    let U₁ : Set (Slot Γ) := {t ∈ U | ¬ (t.1 = (i, run) ∧ t.2.mark x)}
    have m (κ : Kind Γ.ρ) (e : κ.mark x) : ((i, run), κ) ∈ U := by_contra fun q => by simpa [bit, q, e] using (hp κ).1
    have less (κ : Kind Γ.ρ) : bit U₁ ((i, run), κ) + (κ.mark x).toNat = bit U ((i, run), κ) := by
      cases e : κ.mark x
      · simp [bit, U₁, e]
      · simp [bit, U₁, e, m κ e]
    simp only [serve_seq, serve_call, bind_assoc]
    rw [← less, ← add_assoc]
    refine op_near (U' := U₁) test bad i run x u m (fun _ q => q.1) (fun κ e q => q.2 ⟨rfl, e⟩) fun r => ih r.1 (fun κ => ?_) r.2
      fun r U' c d => next r U' c fun t q e => d t ⟨q, fun g => e g.1⟩ e
    exact ((hp κ).2 r.1).mono (Nat.sub_le_iff_le_add.2 (less κ).ge)

end Glaze.Game.Generated.Secret
