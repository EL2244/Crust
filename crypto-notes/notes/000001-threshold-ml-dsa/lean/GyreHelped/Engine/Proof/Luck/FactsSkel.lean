import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Proof.PlanMap
import GyreHelped.Engine.Proof.Check.Rules
import GyreHelped.Engine.Proof.Circuit.Natural
import GyreHelped.Engine.Proof.Key.Counts
/-! # One skeleton for the honest helpers of a batch

Read through the zero map, the plans of all helpers of one key generation are one plan on `PUnit` (`keySkel`), whatever they
hold. So the honest helpers that keep a key keep one `ρ` and one `t` (`helperKey_common`), and the plans of all honest members of
one signing batch are one plan too (`signSkel`). A plan reads a coin only right after an echo, or after an echo and one list,
and key generation passes only right after an echo (`Near`). -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ}

/-! ## Where coins stand -/

/-- The mark after a list: 2 if an echo came just before, and 0 otherwise. -/
def afterList : ℕ → ℕ | 1 => 2 | _ => 0
/-- What a view ends with: 1 after an echo, 2 after an echo and a list, and 0 otherwise. -/
def nearStep (m : ℕ) : Input κ → ℕ
  | .echoed => 1
  | .listed _ => afterList m
  | _ => 0
/-- The same for a whole view. -/
def nearOf (V : List (Input κ)) : ℕ := V.foldl nearStep 0

theorem nearOf_snoc (V : List (Input κ)) (e : Input κ) : nearOf (V ++ [e]) = nearStep (nearOf V) e := by simp [nearOf]
theorem nearOf_one {V : List (Input κ)} (h : nearOf V = 1) : ∃ W, V = W ++ [.echoed] := by
  induction V using List.reverseRecOn with
  | nil => simp [nearOf] at h
  | append_singleton V e _ =>
    rw [nearOf_snoc] at h
    cases e <;> simp only [nearStep] at h <;> first | exact ⟨V, rfl⟩ | (unfold afterList at h; split at h <;> omega) | omega
theorem nearOf_ne_zero {V : List (Input κ)} (h : nearOf V ≠ 0) :
    (∃ W, V = W ++ [.echoed]) ∨ ∃ W ps, V = W ++ [.echoed] ++ [.listed ps] := by
  induction V using List.reverseRecOn with
  | nil => simp [nearOf] at h
  | append_singleton V e _ =>
    rw [nearOf_snoc] at h
    cases e with
    | echoed => exact .inl ⟨V, rfl⟩
    | listed ps =>
      have h1 : nearOf V = 1 := by
        simp only [nearStep, afterList] at h
        split at h
        · assumption
        · exact absurd rfl h
      obtain ⟨W, rfl⟩ := nearOf_one h1
      exact .inr ⟨W, ps, rfl⟩
    | _ => exact absurd rfl h

section Near
variable {S α β : Type}
/-- The plan reads a coin only right after an echo, or after an echo and one list; `fin` holds where it passes. -/
def Near (fin : α → ℕ → Prop) : Plan κ S α → ℕ → Prop
  | .deal _ _ k, _ => Near fin k 0
  | .show _ k, _ => ∀ o, Near fin (k o) 0
  | .echo k, _ => Near fin k 1
  | .take k, _ => Near fin k 0
  | .list _ k, m => ∀ ps, Near fin (k ps) (afterList m)
  | .coin _ k, m => m ≠ 0 ∧ ∀ r, Near fin (k r) 0
  | .sealed _ k, _ => ∀ ps, Near fin (k ps) 0
  | .pass a, m => fin a m
  | .stop, _ => True

theorem Near.after {fin : α → ℕ → Prop} {c : Plan κ S α} {m : ℕ} (h : Near fin c m) (e : Input κ) :
    Near fin (c.after e) (nearStep m e) := by
  cases c <;> cases e <;> simp only [Plan.after, nearStep] <;> (try split_ifs) <;>
    first | trivial | exact h | exact h _ | exact h.2 _
theorem Near.run {fin : α → ℕ → Prop} {c : Plan κ S α} {m : ℕ} (h : Near fin c m) (W : List (Input κ)) :
    Near fin (c.run W) (W.foldl nearStep m) := by
  induction W generalizing c m with
  | nil => exact h
  | cons i W ih => exact ih (h.after i)
theorem Near.bind {fin : β → ℕ → Prop} {c : Plan κ S α} {k : α → Plan κ S β} {m : ℕ}
    (h : Near (fun a m => Near fin (k a) m) c m) : Near fin (c.bind k) m := by
  induction c generalizing m with
  | deal r c' k' ih => exact ih h
  | «show» v k' ih => exact fun o => ih o (h o)
  | echo k' ih => exact ih h
  | take k' ih => exact ih h
  | list v k' ih => exact fun o => ih o (h o)
  | coin t k' ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | sealed v k' ih => exact fun o => ih o (h o)
  | pass a => exact h
  | stop => trivial

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
theorem near_folds {fin : α → ℕ → Prop} (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α)
    (hl : ∀ i F G H, Near fin (last i F G H) 0) :
    ∀ fuel f i len u v z m, Near fin (foldsTo g pub τ' last fuel f i len u v z) m := by
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel ih =>
    intro f i len u v z m
    unfold foldsTo
    split_ifs
    · unfold fold coinPlan
      refine fun o ps => ⟨by decide, fun r => ?_⟩
      dsimp only
      split_ifs
      · trivial
      · exact ih _ _ _ _ _ _ _
    · unfold fold coinPlan
      refine fun o ps => ⟨by decide, fun r => ?_⟩
      dsimp only
      split_ifs
      · trivial
      · exact hl _ _ _ _
theorem near_check {fin : α → ℕ → Prop} (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α)
    (hk : Near fin k 1) (m : ℕ) : Near fin (check g pub n τ τ' log k) m := by
  simp only [check_to]
  unfold checkTo
  dsimp only
  split_ifs
  · trivial
  · unfold coinPlan
    refine fun _ => ⟨by decide, fun γ => near_folds g pub τ' _ (fun i F G H => ?_) _ _ _ _ _ _ _ _⟩
    unfold lastOpen
    refine ⟨by decide, fun δ ps => ?_⟩
    dsimp only
    split_ifs
    · exact hk
    · trivial
omit [AddCommGroup S] [Module Fq S] in
theorem near_plan {κ : ℕ} {fin : β → ℕ → Prop} (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β)
    (hk : ∀ a log m, Near fin (k a log) m) (c : Circ κ S α) : ∀ log m, Near fin (c.plan k log) m := by
  induction c with
  | ret a => exact hk a
  | ask v c ih => exact fun log m o => ih o _ _
theorem near_batch {fin : α → ℕ → Prop} (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) (hk : ∀ a, fin a 1) (m : ℕ) :
    Near fin (batch g pub n nC τ τ' c) m := by
  unfold batch
  split_ifs
  · trivial
  · exact near_plan _ (fun a log m => near_check g pub n τ τ' log (.pass a) (hk a) m) c [] 0
end Near

/-- A signing plan reads its coins where `Near` says. -/
theorem near_sign (E : Rho → Mat) (ω : Table p L) (x : Proc p p.κ) (V : List (Input p.κ)) :
    Near (fun _ _ => True) (x.signAt E ω V) (nearOf V) := by
  refine Near.run (c := x.signPlan E ω V) ?_ V
  unfold Proc.signPlan
  split
  · dsimp only
    generalize x.task.val * Circuit.size p.κ = n
    generalize x.task.val * Circuit.shows p.κ = nC
    exact near_batch (fin := fun _ _ => True) p.toGeometry _ n nC _ _ _ (fun _ => trivial) 0
  · exact True.intro
/-- So does a plan of key generation, which passes right after an echo. -/
theorem near_key (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) (V : List (Input 1)) :
    Near (fun _ m => m = 1) (x.keyAt E sl ω V) (nearOf V) := by
  refine Near.run (c := x.keyPlan E sl ω V) ?_ V
  unfold Proc.keyPlan
  split
  · unfold Key.plan
    refine Near.bind (near_batch (Key.geo p.M p.h) _ _ _ _ _ _ (fun o => ?_) 0)
    cases o with
    | none => trivial
    | some o =>
      unfold Key.rest Key.formPlan
      refine fun _ => ⟨by decide, fun δ ps => ?_⟩
      dsimp only
      split_ifs
      · intro pr
        dsimp only
        split_ifs
        · refine fun pt => Near.bind (near_batch (Key.geo p.M p.h) _ _ _ _ _ _ (fun _ => ?_) 0)
          exact rfl
        · trivial
      · trivial
  · trivial

/-! ## Skeletons -/

/-- The zero map of held values, which keeps only the shape of a plan. -/
abbrev nil : Fq →ₗ[Fq] PUnit.{1} := 0

/-- Key generation on `PUnit`. -/
def keySkel (p : Setup) {L : Layer.LockField} (E : Rho → Mat) (sl : Key.Slots L) :
    Plan 1 PUnit.{1} (Key.Held PUnit.{1} p.N L.ℓ sl.d) :=
  .deal 0 0 <| Key.plan sl p.N p.M p.h p.levels E 0 ⟨0, 0, 0, 0⟩ 0 0 0 0
theorem keyAt_skel (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) {x : Proc p 1} {j : Fin p.M} (hp : x.party = .inl j)
    (V : List (Input 1)) : (x.keyAt E sl ω V).map nil (Key.Held.map nil) = (keySkel p E sl).run V := by
  rw [Proc.keyAt, ← Plan.run_map]
  congr 1
  unfold Proc.keyPlan keySkel
  rw [hp]
  simp only [Plan.map]
  rw [Key.natural.2.2 Check.natural]
  rfl

/-- A signing batch on `PUnit`, with no result. -/
def signSkel (t : TaskNo p) (A : Mat) : Plan p.κ PUnit.{1} Unit := (signOn (p := p) 0 t A 0 0).map id fun _ => ()
theorem signAt_skel (E : Rho → Mat) (ω : Table p L) {x : Proc p p.κ} {j : Fin p.M} {ns : Fin p.M → Nonce p}
    (hp : x.party = .inl j) (hn : x.nonces = some ns) (V : List (Input p.κ)) :
    ((x.signAt E ω V).map id fun _ => ()).map nil id = (signSkel x.task (E x.pk.1)).run V := by
  have e : x.signPlan E ω V = signOn (pubAt j) x.task (E x.pk.1) (x.held ω (.inl (x.task, ns)) V 0).1
      (x.held ω (.inl (x.task, ns)) V 1).1 := by
    unfold Proc.signPlan
    rw [hp, hn]
    rfl
  have e2 := signOn_map Check.natural Circuit.natural (pubAt j) nil x.task (E x.pk.1) (x.held ω (.inl (x.task, ns)) V 0).1
    (x.held ω (.inl (x.task, ns)) V 1).1
  have hpub : nil ∘ₗ (pubAt j : (Fin p.κ → Fq) →ₗ[Fq] Fq) = 0 := Subsingleton.elim _ _
  have hτ : ∀ τ : ℕ → Fq, nil ∘ τ = 0 := fun _ => Subsingleton.elim _ _
  rw [hpub, hτ, hτ] at e2
  rw [Proc.signAt, ← Plan.run_map, ← Plan.run_map, e, Key.plan_map_map, signSkel, ← e2, Key.plan_map_map]
  rfl

/-! ## One key -/

theorem firstPass_some {α : Type} {f : List (Input κ) → Plan κ Fq α} {V : List (Input κ)} {o : α} (h : firstPass f V = some o) :
    ∃ W, W <+: V ∧ f W = .pass o := by
  obtain ⟨W, hW, e⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨W, (List.mem_inits _ _).1 hW, ?_⟩
  split at e
  · rename_i o' ho; rw [ho, Option.some.inj e]
  · cases e

theorem eq_of_pass {S α : Type} {c : Plan κ S α} {W W' Z : List (Input κ)} {a a' : α} (h : c.run (W ++ [.echoed]) = .pass a)
    (h' : c.run (W' ++ [.echoed]) = .pass a') (hW : W ++ [.echoed] <+: Z) (hW' : W' <+: Z) (hle : W <+: W') : a = a' := by
  obtain ⟨R, rfl⟩ := hle
  cases R with
  | nil => rw [List.append_nil, h] at h'; exact Plan.pass.inj h'
  | cons e R =>
    have he : e = .echoed := by
      have h1 : W ++ [e] <+: Z := (by simp : W ++ [e] <+: W ++ e :: R).trans hW'
      have := List.prefix_of_prefix_length_le h1 hW (by simp)
      simpa using List.IsPrefix.eq_of_length this (by simp)
    subst he
    rw [show W ++ Input.echoed :: R ++ [.echoed] = (W ++ [.echoed]) ++ (R ++ [.echoed]) by simp, Plan.run_append, h] at h'
    exact absurd (Plan.run_pass_eq h').1 (by simp)

/-- **One key.** Two honest helpers that keep a key of one run keep the same `ρ` and `t`. -/
theorem helperKey_common {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L} (hB : Basic E sl ω s)
    {j j' : Fin p.M} (hj : j ∉ p.Ch) (hj' : j' ∉ p.Ch) {r : Run p} {o o' : KeyOut p L sl}
    (h : helperKey E sl ω s j r = some o) (h' : helperKey E sl ω s j' r = some o') : o.rho = o'.rho ∧ o.t = o'.t := by
  have one : ∀ {j : Fin p.M} {o : KeyOut p L sl}, helperKey E sl ω s j r = some o → ∃ x W, s.keyProc (.inl j) r = some x ∧
      W ++ [.echoed] <+: x.view ∧ (keySkel p E sl).run (W ++ [.echoed]) = .pass (o.map nil) := fun {j o} h => by
    obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨V, hV, e⟩ := firstPass_some ho
    have hn := near_key E sl ω x V
    rw [e] at hn
    obtain ⟨W, rfl⟩ := nearOf_one hn
    exact ⟨x, W, hx, hV, by rw [← keyAt_skel E sl ω (keyProc_mem hx).2.1, e]; rfl⟩
  obtain ⟨x, W, hx, hW, e⟩ := one h
  obtain ⟨x', W', hx', hW', e'⟩ := one h'
  have into : ∀ {a b : Fin p.M} {y z : Proc p 1} {U : List (Input 1)}, b ∉ p.Ch → s.keyProc (.inl a) r = some y →
      s.keyProc (.inl b) r = some z → U ++ [.echoed] <+: y.view → U <+: z.view := fun hb hy hz hU => by
    obtain ⟨z', hz', h1, -⟩ := (hB.said _ _ (hB.keyEchoed _ _ _ _ hy hU _ hb)).2
    rw [Option.mem_def, hz] at hz'
    exact Option.some.inj hz' ▸ h1
  have h1 : W' <+: x.view := into hj hx' hx hW'
  have h2 : W <+: x'.view := into hj' hx hx' hW
  have key : o.map nil = o'.map nil := by
    rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hW) h1 with hle | hle
    · exact eq_of_pass e e' hW h1 hle
    · exact (eq_of_pass e' e hW' h2 hle).symm
  have k1 := congrArg Key.Held.rho key
  have k2 := congrArg Key.Held.t key
  exact ⟨k1, k2⟩

/-- All honest members of one signing batch hold one public key. -/
theorem member_pk {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L} (hB : Basic E sl ω s) {rid : Rid p}
    {a b : Fin p.M} {x y : Proc p p.κ} (hx : s.member rid a = some x) (hy : s.member rid b = some y) : y.pk = x.pk := by
  obtain ⟨hx0, hxa, -, hxr, -⟩ := member_iff.1 hx
  obtain ⟨hy0, hyb, -, hyr, -⟩ := member_iff.1 hy
  obtain ⟨j, h1, hj, -, -, -, o, ho, e⟩ := hB.batches _ x hx0
  obtain ⟨j', h1', hj', -, -, -, o', ho', e'⟩ := hB.batches _ y hy0
  rw [hxr] at ho
  rw [hyr] at ho'
  obtain ⟨e1, e2⟩ := helperKey_common hB hj hj' ho ho'
  rw [e, e', e1, e2]
end GyreHelped.Engine.Luck
