import GyreHelped.Engine.Proof.OneLabel
import GyreHelped.Engine.Proof.Check.Bounded
/-! # The facts with no algebra (`Reaches`)

Every reached state meets `Basic`, and luck stays. The proof goes move by move (`Core`, `Adds`). A step of a plan is one of a few
kinds (`Stepped`). A plan deals before it takes (`Shape`), so what a process holds at a view is fixed once it has made the takes of
that view, and its plan at the prefixes of its view stays as it was when the process grows. A coin is read only after an echo that
follows the last take, so every honest helper has made those takes by then, and the bad sets of the coin stay. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {Q : Type} {R : Q → Type}

/-! ## The kinds of step -/

/-- The kinds of step of helper `j`'s process `x` at the node `c` with the log `said`: the new process and the new log. -/
inductive Stepped {α : Type} (mk : Marks p κ) (j : Fin p.M) (c : Plan κ Fq α) (x : Proc p κ) (said : Log p) :
    Proc p κ → Log p → Prop
  | same : Stepped mk j c x said x said
  | halt : Stepped mk j c x said { x with halted := true } said
  | deal (r k : ℕ) (c' : Plan κ Fq α) (nm : Role p → ℕ → Fq) (hc : c = .deal r k c') (hh : x.halted = false) :
      Stepped mk j c x said { x with view := x.view ++ [.dealt], dealNamed := x.dealNamed ++ [nm], counts := x.counts ++ [⟨r, k⟩] }
        said
  | take (c' : Plan κ Fq α) (nm : Role p → ℕ → Fq) (got : Role p → List Fq) (hc : c = .take c') (hh : x.halted = false) :
      Stepped mk j c x said { x with view := x.view ++ [.taken], takeNamed := x.takeNamed ++ [nm], got := x.got ++ [got] } said
  | shown (v : List (Show Fq)) (k : List (Fin κ → Fq) → Plan κ Fq α) (o : List (Fin κ → Fq)) (hc : c = .show v k)
      (hh : x.halted = false) : Stepped mk j c x said { x with view := x.view ++ [.shown o] } said
  | say (c' : Plan κ Fq α) (hc : c = .echo c') (hh : x.halted = false) : Stepped mk j c x said x ((j, mk.echo x.view) :: said)
  | pass (c' : Plan κ Fq α) (hc : c = .echo c') (hh : x.halted = false)
      (hall : ∀ a, a ∉ p.Ch → (a, mk.echo x.view) ∈ said) : Stepped mk j c x said { x with view := x.view ++ [.echoed] } said
  | list (v : List (Fq × ℕ)) (k : List Fq[X] → Plan κ Fq α) (Ls : Fin p.M → List Fq) (hc : c = .list v k)
      (hh : x.halted = false) (ho : Opens j v Ls) :
      Stepped mk j c x said { x with view := x.view ++ [.listed (polysOf p.M v.length Ls)] } said
  | coin (t : Tag) (k : Ext Fq → Plan κ Fq α) (r : Ext Fq) (hc : c = .coin t k) (hh : x.halted = false) :
      Stepped mk j c x said { x with view := x.view ++ [.coin r] } said
  | seal (v : List (Fq × ℕ)) (k : List Fq[X] → Plan κ Fq α) (f : List (Input κ) → List Fq → Said p) (hc : c = .sealed v k)
      (hh : x.halted = false) (hf : mk.sealOf = some f) :
      Stepped mk j c x said x ((j, f x.view (mk.ownSend x.view (v.map (·.1)))) :: said)
  | sealed (v : List (Fq × ℕ)) (k : List Fq[X] → Plan κ Fq α) (f : List (Input κ) → List Fq → Said p) (Ls : Fin p.M → List Fq)
      (hc : c = .sealed v k) (hh : x.halted = false) (hf : mk.sealOf = some f)
      (ho : Opens j ((mk.ownSend x.view (v.map (·.1))).zip (v.map (·.2))) Ls)
      (hall : ∀ a, a ∉ p.Ch → a ≠ j → (a, f x.view (Ls a)) ∈ said) :
      Stepped mk j c x said { x with view := x.view ++ [.sealed (polysOf p.M v.length Ls)] } said

theorem stepPlan_stepped {α : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ)
    (said : Log p) :
    Leaves (fun y => Stepped mk j c x said y.2.1 y.2.2) (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said) := by
  unfold stepPlan
  split
  · exact Stepped.same
  rename_i hh
  have hf : x.halted = false := by simpa using hh
  split
  · exact Stepped.deal _ _ _ _ rfl hf
  · exact Stepped.take _ _ _ rfl hf
  · exact Stepped.same
  · dsimp only; split_ifs
    · exact Stepped.shown _ _ _ rfl hf
    · exact Stepped.halt
  · exact Stepped.say _ rfl hf
  · dsimp only; split_ifs with h
    · exact Stepped.pass _ rfl hf h
    · exact Stepped.same
  · exact Stepped.same
  · dsimp only; split_ifs with h
    · exact Stepped.list _ _ _ rfl hf h
    · exact Stepped.halt
  · exact leaves_map _ (leaves_all _ fun r => Stepped.coin _ _ r rfl hf)
  · dsimp only; split
    · rename_i f hs; exact Stepped.seal _ _ f rfl hf hs
    · exact Stepped.halt
  · dsimp only; split
    · rename_i f hs
      split_ifs with h
      · exact Stepped.sealed _ _ f _ rfl hf hs h.1 fun a ha _ => h.2 a ha
      · exact Stepped.halt
    · exact Stepped.halt
  · exact Stepped.same

/-! ## The shape of plans -/

/-- The number of dealings in a view. -/
def dealsIn (V : List (Input κ)) : ℕ := (V.filter fun i => i matches .dealt).length
/-- The number of sealed lists in a view. -/
def sealedIn (V : List (Input κ)) : ℕ := (V.filter fun i => i matches .sealed _).length
/-- What a view has passed: takes, dealings, whether an echo passed since the last take, and sealed lists. -/
structure Mark where (takes deals : ℕ) (echo : Bool) (sealed : ℕ)
/-- The mark after one more input. -/
def Mark.step (m : Mark) : Input κ → Mark
  | .dealt => { m with deals := m.deals + 1 }
  | .taken => { m with takes := m.takes + 1, echo := false }
  | .echoed => { m with echo := true }
  | .sealed _ => { m with sealed := m.sealed + 1 }
  | _ => m
/-- The mark of a view. -/
def markOf (V : List (Input κ)) : Mark := V.foldl Mark.step ⟨0, 0, false, 0⟩

section Shape
variable {S α β : Type}
/-- The plan takes only what it has dealt and at most `cap` times in all, and reads a coin only after an echo that follows its last take and after at least
`need z` takes, where `z` counts the sealed lists so far; `fin` holds where it passes. -/
def Shape (cap : ℕ) (need : ℕ → ℕ) (fin : α → Mark → Prop) : Plan κ S α → Mark → Prop
  | .deal _ _ k, m => Shape cap need fin k (m.step (κ := κ) .dealt)
  | .show _ k, m => ∀ o, Shape cap need fin (k o) m
  | .echo k, m => Shape cap need fin k (m.step (κ := κ) .echoed)
  | .take k, m => (m.takes < m.deals ∧ m.takes < cap) ∧ Shape cap need fin k (m.step (κ := κ) .taken)
  | .list _ k, m => ∀ ps, Shape cap need fin (k ps) m
  | .coin _ k, m => m.echo = true ∧ need m.sealed ≤ m.takes ∧ ∀ r, Shape cap need fin (k r) m
  | .sealed _ k, m => ∀ ps, Shape cap need fin (k ps) (m.step (κ := κ) (.sealed ps))
  | .pass a, m => fin a m
  | .stop, _ => True

variable {cap : ℕ} {need : ℕ → ℕ}
theorem Shape.after {fin : α → Mark → Prop} {c : Plan κ S α} {m : Mark} (h : Shape cap need fin c m) (i : Input κ) :
    Shape cap need fin (c.after i) (m.step i) := by
  cases c <;> cases i <;> simp only [Plan.after] <;> (try split_ifs) <;>
    first | trivial | exact h | exact h.2 | exact h _ | exact h.2.2 _
theorem Shape.run {fin : α → Mark → Prop} {c : Plan κ S α} {m : Mark} (h : Shape cap need fin c m) (W : List (Input κ)) :
    Shape cap need fin (c.run W) (W.foldl Mark.step m) := by
  induction W generalizing c m with
  | nil => exact h
  | cons i W ih => exact ih (h.after i)
theorem Shape.bind {fin : β → Mark → Prop} {c : Plan κ S α} {k : α → Plan κ S β} {m : Mark}
    (h : Shape cap need (fun a m => Shape cap need fin (k a) m) c m) : Shape cap need fin (c.bind k) m := by
  induction c generalizing m with
  | deal r c' k' ih => exact ih h
  | «show» v k' ih => exact fun o => ih o (h o)
  | echo k' ih => exact ih h
  | take k' ih => exact ⟨h.1, ih h.2⟩
  | list v k' ih => exact fun o => ih o (h o)
  | coin t k' ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
  | sealed v k' ih => exact fun o => ih o (h o)
  | pass a => exact h
  | stop => trivial
theorem run_stop (W : List (Input κ)) : (Plan.stop : Plan κ S α).run W = .stop := by
  induction W with
  | nil => rfl
  | cons i W ih => cases i <;> exact ih
/-- A plan that has not stopped has taken at most `cap` times. -/
theorem Shape.takes_le {fin : α → Mark → Prop} {c : Plan κ S α} {m : Mark} (h : Shape cap need fin c m) (hm : m.takes ≤ cap)
    (W : List (Input κ)) (hW : c.run W ≠ .stop) : (W.foldl Mark.step m).takes ≤ cap := by
  induction W generalizing c m with
  | nil => exact hm
  | cons i W ih =>
    refine ih (h.after i) ?_ hW
    cases i with
    | taken =>
      cases c with
      | take k => exact h.1.2
      | _ => exact absurd (run_stop W) hW
    | _ => exact hm
/-- A run of a bound plan that has not stopped either passed the first plan at a prefix, or has not stopped the first plan. -/
theorem bind_run (c : Plan κ S α) (k : α → Plan κ S β) (W : List (Input κ)) (hW : (c.bind k).run W ≠ .stop) :
    (∃ W₁ a, W₁ <+: W ∧ c.run W₁ = .pass a) ∨ c.run W ≠ .stop := by
  induction W generalizing c with
  | nil => cases c <;> first | exact absurd rfl hW | exact Or.inr (by simp [Plan.run])
  | cons i W ih =>
    by_cases hp : ∃ a, c = .pass a
    · obtain ⟨a, rfl⟩ := hp
      exact Or.inl ⟨[], a, List.nil_prefix, rfl⟩
    · have e : (c.bind k).after i = (c.after i).bind k := by
        cases c <;> cases i <;> simp only [Plan.bind, Plan.after] <;> first | rfl | (split_ifs <;> rfl) | exact absurd ⟨_, rfl⟩ hp
      rcases ih (c.after i) (by rw [← e]; exact hW) with ⟨W₁, a, h1, h2⟩ | h
      · exact Or.inl ⟨i :: W₁, a, List.cons_prefix_cons.2 ⟨rfl, h1⟩, h2⟩
      · exact Or.inr h

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
theorem shape_folds {fin : α → Mark → Prop} (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) {m : Mark}
    (he : m.echo = true) (hn : need m.sealed ≤ m.takes) (hl : ∀ i F G H, Shape cap need fin (last i F G H) m) :
    ∀ fuel f i len u v z, Shape cap need fin (foldsTo g pub τ' last fuel f i len u v z) m := by
  have em : m.step (κ := g.κ) .echoed = m := by cases m; simp_all [Mark.step]
  intro fuel
  induction fuel with
  | zero => intros; trivial
  | succ fuel ih =>
    intro f i len u v z
    unfold foldsTo
    split_ifs
    · unfold fold coinPlan
      intro o
      show Shape cap need fin _ (m.step (κ := g.κ) .echoed)
      rw [em]
      refine fun _ => ⟨he, hn, fun r => ?_⟩
      dsimp only
      split_ifs
      · trivial
      · exact ih _ _ _ _ _ _
    · unfold fold coinPlan
      intro o
      show Shape cap need fin _ (m.step (κ := g.κ) .echoed)
      rw [em]
      refine fun _ => ⟨he, hn, fun r => ?_⟩
      dsimp only
      split_ifs
      · trivial
      · exact hl _ _ _ _
theorem shape_check {fin : α → Mark → Prop} (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α)
    (t : ℕ) (e : Bool) (z : ℕ) (ht : t < cap) (hn : need z ≤ t + 1) (hk : Shape cap need fin k ⟨t + 1, t + 1, true, z⟩) :
    Shape cap need fin (check g pub n τ τ' log k) ⟨t, t, e, z⟩ := by
  simp only [check_to]
  unfold checkTo
  dsimp only
  split_ifs
  · trivial
  · refine ⟨⟨Nat.lt_succ_self t, ht⟩, ?_⟩
    unfold coinPlan
    refine fun _ => ⟨rfl, hn, fun γ => shape_folds g pub τ' _ rfl hn (fun i F G H => ?_) _ _ _ _ _ _ _⟩
    unfold lastOpen
    refine ⟨rfl, hn, fun δ ps => ?_⟩
    dsimp only
    split_ifs
    · exact hk
    · trivial
omit [AddCommGroup S] [Module Fq S] in
theorem shape_plan {κ : ℕ} {fin : β → Mark → Prop} (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) {m : Mark}
    (hk : ∀ a log, Shape cap need fin (k a log) m) (c : Circ κ S α) : ∀ log, Shape cap need fin (c.plan k log) m := by
  induction c with
  | ret a => exact hk a
  | ask v c ih => exact fun log o => ih o _
theorem shape_batch {fin : α → Mark → Prop} (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) (t : ℕ) (e : Bool) (z : ℕ)
    (ht : t + 1 < cap) (hn : need z ≤ t + 2) (hk : ∀ a, fin a ⟨t + 2, t + 2, true, z⟩) : Shape cap need fin (batch g pub n nC τ τ' c) ⟨t, t, e, z⟩ := by
  unfold batch
  split_ifs
  · trivial
  · exact ⟨⟨Nat.lt_succ_self t, Nat.lt_of_succ_lt ht⟩,
      shape_plan _ (fun a log => shape_check g pub n τ τ' log (.pass a) (t + 1) false z ht hn (hk a)) c []⟩
end Shape

theorem takesIn_snoc (V : List (Input κ)) (i : Input κ) : takesIn (V ++ [i]) = takesIn V + if i matches .taken then 1 else 0 := by
  cases i <;> simp [takesIn]
theorem dealsIn_snoc (V : List (Input κ)) (i : Input κ) : dealsIn (V ++ [i]) = dealsIn V + if i matches .dealt then 1 else 0 := by
  cases i <;> simp [dealsIn]
theorem sealedIn_snoc (V : List (Input κ)) (i : Input κ) :
    sealedIn (V ++ [i]) = sealedIn V + if i matches .sealed _ then 1 else 0 := by
  cases i <;> simp [sealedIn]
theorem takesIn_mono {V W : List (Input κ)} (h : V <+: W) : takesIn V ≤ takesIn W := by
  obtain ⟨U, rfl⟩ := h
  simp [takesIn]
/-- What the mark of a view counts. -/
theorem markOf_spec (V : List (Input κ)) : (markOf V).takes = takesIn V ∧ (markOf V).deals = dealsIn V ∧
    (markOf V).sealed = sealedIn V ∧ ((markOf V).echo = true → ∃ U, U ++ [.echoed] <+: V ∧ takesIn U = takesIn V) := by
  induction V using List.reverseRecOn with
  | nil => simp [markOf, takesIn, dealsIn, sealedIn]
  | append_singleton V i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e : markOf (V ++ [i]) = (markOf V).step i := by simp [markOf]
    have keep : (markOf V).echo = true → takesIn (V ++ [i]) = takesIn V →
        ∃ U, U ++ [.echoed] <+: V ++ [i] ∧ takesIn U = takesIn (V ++ [i]) := fun he ht =>
      let ⟨U, hU, hU'⟩ := h4 he; ⟨U, hU.trans (List.prefix_append _ _), hU'.trans ht.symm⟩
    rw [e, takesIn_snoc, dealsIn_snoc, sealedIn_snoc]
    rw [takesIn_snoc] at keep
    cases i with
    | echoed => exact ⟨h1, h2, h3, fun _ => ⟨V, List.prefix_rfl, by simp⟩⟩
    | taken => exact ⟨by simp [Mark.step, h1], h2, h3, by simp [Mark.step]⟩
    | dealt => exact ⟨h1, by simp [Mark.step, h2], h3, fun he => keep he (by simp)⟩
    | sealed ps => exact ⟨h1, h2, by simp [Mark.step, h3], fun he => keep he (by simp)⟩
    | shown o => exact ⟨h1, h2, h3, fun he => keep he (by simp)⟩
    | listed ps => exact ⟨h1, h2, h3, fun he => keep he (by simp)⟩
    | coin r => exact ⟨h1, h2, h3, fun he => keep he (by simp)⟩

/-- A signing plan has the shape with two takes before each coin. -/
theorem shape_sign (expandA : Rho → Mat) (ω : Table p L) (x : Proc p p.κ) (V : List (Input p.κ)) :
    Shape 2 (fun _ => 2) (fun _ _ => True) (x.signAt expandA ω V) (markOf V) := by
  refine Shape.run (c := x.signPlan expandA ω V) ?_ V
  unfold Proc.signPlan
  split
  · dsimp only
    generalize x.task.val * Circuit.size p.κ = n
    generalize x.task.val * Circuit.shows p.κ = nC
    exact shape_batch (need := fun _ => 2) (fin := fun _ _ => True) p.toGeometry _ n nC _ _ _ 0 false 0 (by omega) le_rfl
      fun _ => trivial
  · exact True.intro
/-- The takes that come before a coin of key generation: three, and five after `t`'s sealed list. -/
def keyNeed (z : ℕ) : ℕ := if 2 ≤ z then 5 else 3
/-- A plan of key generation has the shape with `keyNeed`. -/
theorem shape_key (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (x : Proc p 1) (V : List (Input 1)) :
    Shape 5 keyNeed (fun _ _ => True) (x.keyAt expandA sl ω V) (markOf V) := by
  refine Shape.run (c := x.keyPlan expandA sl ω V) ?_ V
  unfold Proc.keyPlan
  split
  · unfold Key.plan
    refine ⟨⟨Nat.zero_lt_one, by decide⟩,
      Shape.bind (shape_batch (Key.geo p.M p.h) _ _ _ _ _ _ 1 false 0 (by omega) (by simp [keyNeed]) fun o => ?_)⟩
    cases o with
    | none => trivial
    | some o =>
      unfold Key.rest Key.formPlan
      refine fun _ => ⟨rfl, by simp [keyNeed], fun δ ps => ?_⟩
      dsimp only
      split_ifs
      · intro pr
        dsimp only
        split_ifs
        · exact fun pt => Shape.bind (shape_batch (Key.geo p.M p.h) _ _ _ _ _ _ 3 true 2 (by omega) (by simp [keyNeed])
            fun _ => trivial)
        · trivial
      · trivial
  · trivial

/-! ## What a process holds stays -/

/-- A process has what was named and delivered at each of its takes, and a helper's what was named and counted at each of its
dealings, which come before its takes. -/
structure Counted (x : Proc p κ) : Prop where
  got : x.got.length = takesIn x.view
  takeNamed : x.takeNamed.length = takesIn x.view
  dealNamed : takesIn x.view ≤ x.dealNamed.length
  counts : takesIn x.view ≤ x.counts.length
  deals : x.party.isLeft → x.dealNamed.length = dealsIn x.view ∧ x.counts.length = dealsIn x.view

theorem getD_prefix {α : Type} {l l' : List α} (h : l <+: l') {k : ℕ} (hk : k < l.length) (d : α) : l'.getD k d = l.getD k d := by
  obtain ⟨u, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

section Stable
variable {x x' : Proc p κ} (ω : Table p L) (h : Proc.Grows x x') (hc : Counted x)
include h hc
theorem stream_stable (d : Dealing p) {k : ℕ} (hk : k < takesIn x.view) : x'.stream ω d k = x.stream ω d k := by
  funext a b
  unfold Proc.stream
  rw [h.same.1, h.same.2.1, getD_prefix h.takeNamed (hc.takeNamed ▸ hk), getD_prefix h.dealNamed (hk.trans_le hc.dealNamed)]
theorem held_stable (d : Dealing p) {V : List (Input κ)} (hV : takesIn V ≤ takesIn x.view) (k : ℕ) :
    x'.held ω d V k = x.held ω d V k := by
  unfold Proc.held
  rw [h.same.1]
  split
  · split_ifs with hk
    · have hk' := hk.trans_le hV
      unfold Proc.streams
      rw [stream_stable ω h hc d hk', getD_prefix h.got (hc.got ▸ hk'), getD_prefix h.counts (hk'.trans_le hc.counts)]
    · rfl
  · rfl
/-- What a process holds at its own view from a take that it has made stays. -/
theorem held_view_stable (d : Dealing p) {k : ℕ} (hk : k < takesIn x.view) : x'.held ω d x'.view k = x.held ω d x.view k := by
  rw [← held_stable ω h hc d le_rfl k]
  have := takesIn_mono h.view
  unfold Proc.held
  split
  · rw [if_pos hk, if_pos (hk.trans_le this)]
  · rfl
end Stable

section Keys
variable {x x' : Proc p 1} (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (h : Proc.Grows x x') (hc : Counted x)
include h hc
theorem forms_stable {V : List (Input 1)} (hV : takesIn V ≤ takesIn x.view) : x'.forms sl ω V = x.forms sl ω V := by
  unfold Proc.forms
  rw [h.same.1]
  split
  · by_cases hk : 0 < takesIn V
    · have hk' := hk.trans_le hV
      rw [if_pos hk, if_pos hk, stream_stable ω h hc _ hk', getD_prefix h.got (hc.got ▸ hk'), h.same.2.1]
    · rw [if_neg hk, if_neg hk]
  · rfl
theorem keyAt_stable {V : List (Input 1)} (hV : takesIn V ≤ takesIn x.view) : x'.keyAt expandA sl ω V = x.keyAt expandA sl ω V := by
  unfold Proc.keyAt Proc.keyPlan
  rw [h.same.1, forms_stable sl ω h hc hV]
  simp only [held_stable ω h hc _ hV]
theorem keyBatch1_stable (j : Fin p.M) {V : List (Input 1)} (hV : takesIn V ≤ takesIn x.view) :
    keyBatch1 ω x' j V = keyBatch1 ω x j V := by
  unfold keyBatch1
  simp only [held_stable ω h hc _ hV]
end Keys

/-- A process with new lists, view and stop. -/
abbrev Proc.upd (x : Proc p κ) (dn : List (Role p → ℕ → Fq)) (cn : List Deal.Count) (tn : List (Role p → ℕ → Fq))
    (gt : List (Role p → List Fq)) (vw : List (Input κ)) (hl : Bool) : Proc p κ :=
  { x with dealNamed := dn, counts := cn, takeNamed := tn, got := gt, view := vw, halted := hl }
theorem Proc.Grows.upd {x x' : Proc p κ} (h : Proc.Grows x x') (hn : x'.nonces = x.nonces) :
    ∃ dn cn tn gt vw hl, x' = x.upd dn cn tn gt vw hl := by
  obtain ⟨h1, h2, h3, h4⟩ := h.same
  cases x; cases x'
  dsimp only at h1 h2 h3 h4 hn
  subst h1 h2 h3 h4 hn
  exact ⟨_, _, _, _, _, _, rfl⟩
theorem signAt_stable (expandA : Rho → Mat) (ω : Table p L) {x : Proc p p.κ} {dn cn tn gt vw hl}
    (h : Proc.Grows x (x.upd dn cn tn gt vw hl)) (hc : Counted x) {V : List (Input p.κ)} (hV : takesIn V ≤ takesIn x.view) :
    (x.upd dn cn tn gt vw hl).signAt expandA ω V = x.signAt expandA ω V := by
  have e := held_stable ω h hc
  unfold Proc.signAt Proc.signPlan
  dsimp only
  split
  · simp only [e _ hV]
  · rfl

theorem findSome_congr {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.findSome?_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem firstPass_stable {α : Type} {f f' : List (Input κ) → Plan κ Fq α} {V V' : List (Input κ)} {o : α}
    (h : firstPass f V = some o) (hf : ∀ W, W <+: V → f' W = f W) (hV : V <+: V') : firstPass f' V' = some o := by
  obtain ⟨U, rfl⟩ := hV
  have e : firstPass f' V = firstPass f V := findSome_congr fun W hW => by rw [hf W ((List.mem_inits _ _).1 hW)]
  rw [← e] at h
  unfold firstPass at h ⊢
  rw [List.inits_append, List.findSome?_append, h]
  rfl

theorem lastOut_stable {α : Type} {f f' : List (Input κ) → Plan κ Fq α} {V V' : List (Input κ)} {o : α}
    (h : lastOut f V = some o) (hf : ∀ W, W <+: V → f' W = f W) (hV : V <+: V') : lastOut f' V' = some o := by
  obtain ⟨U, rfl⟩ := hV
  have e : lastOut f' V = lastOut f V := findSome_congr fun W hW => by rw [hf W ((List.mem_inits _ _).1 hW)]
  rw [← e] at h
  unfold lastOut at h ⊢
  rw [List.inits_append, List.findSome?_append, h]
  rfl

theorem find_grows {l l' : List (Proc p κ)} (hl : ∀ (n : ℕ) y, l[n]? = some y → ∃ y', l'[n]? = some y' ∧ Proc.Grows y y')
    (a : Role p) (r : Run p) {x : Proc p κ} (hx : l.find? (fun y => y.party = a ∧ y.run = r) = some x) :
    ∃ x', l'.find? (fun y => y.party = a ∧ y.run = r) = some x' ∧ Proc.Grows x x' := by
  obtain ⟨hp, i, hi, rfl, hj⟩ := List.find?_eq_some_iff_getElem.1 hx
  obtain ⟨x', hx', g⟩ := hl i l[i] (List.getElem?_eq_getElem hi)
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hx'
  refine ⟨_, List.find?_eq_some_iff_getElem.2 ⟨by simpa [g.same.1, g.same.2.1] using hp, i, hi', rfl, fun j hji => ?_⟩, g⟩
  obtain ⟨y', hy', g'⟩ := hl j l[j] (List.getElem?_eq_getElem (hji.trans hi))
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hy'
  have := hj j hji
  simpa [e, g'.same.1, g'.same.2.1] using this
theorem Extends.keyProc {s s' : State p L} (e : Extends s s') {a : Role p} {r : Run p} {x : Proc p 1} (hx : s.keyProc a r = some x) :
    ∃ x', s'.keyProc a r = some x' ∧ Proc.Grows x x' := find_grows e.keys a r hx
theorem member_iff {s : State p L} {rid : Rid p} {a : Fin p.M} {x : Proc p p.κ} : s.member rid a = some x ↔
    s.batches[(rid.nonces a).val]? = some x ∧ x.party = .inl a ∧ x.nonces = some rid.nonces ∧ x.run = rid.run ∧ x.task = rid.task := by
  simp [State.member, Option.filter_eq_some_iff]
theorem Extends.member {s s' : State p L} (e : Extends s s') {rid : Rid p} {a : Fin p.M} {x : Proc p p.κ}
    (hx : s.member rid a = some x) : ∃ x', s'.member rid a = some x' ∧ Proc.Grows x x' ∧ x'.nonces = x.nonces := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := member_iff.1 hx
  obtain ⟨x', hx', g⟩ := e.batches _ x h0
  exact ⟨x', member_iff.2 ⟨hx', g.same.1.trans h1, g.nonces _ h2, g.same.2.1.trans h3, g.same.2.2.1.trans h4⟩, g,
    (g.nonces _ h2).trans h2.symm⟩
theorem keyProc_mem {s : State p L} {a : Role p} {r : Run p} {x : Proc p 1} (hx : s.keyProc a r = some x) :
    x ∈ s.keys ∧ x.party = a ∧ x.run = r := ⟨List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩
theorem helperKey_stable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) {s s' : State p L} (e : Extends s s')
    (hc : ∀ x ∈ s.keys, Counted x) {j : Fin p.M} {r : Run p} {o : KeyOut p L sl} (h : helperKey expandA sl ω s j r = some o) :
    helperKey expandA sl ω s' j r = some o := by
  obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', hx', g⟩ := e.keyProc hx
  refine Option.bind_eq_some_iff.2 ⟨x', hx', firstPass_stable ho (fun W hW => ?_) g.view⟩
  exact keyAt_stable expandA sl ω g (hc x (keyProc_mem hx).1) (takesIn_mono hW)
theorem helperHeld_stable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) {s s' : State p L} (e : Extends s s')
    (hc : ∀ x ∈ s.keys, Counted x) {j : Fin p.M} {r : Run p} {o : KeyOut p L sl} (h : helperHeld expandA sl ω s j r = some o) :
    helperHeld expandA sl ω s' j r = some o := by
  obtain ⟨x, hx, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x', hx', g⟩ := e.keyProc hx
  refine Option.bind_eq_some_iff.2 ⟨x', hx', lastOut_stable ho (fun W hW => ?_) g.view⟩
  exact keyAt_stable expandA sl ω g (hc x (keyProc_mem hx).1) (takesIn_mono hW)

/-! ## The facts of one process -/

/-- What a helper's view `W` shows: each echo passed on every honest helper's entry `ec V`, and each list and sealed list was
accepted by `Opens` at its node (`at'`), a sealed list on each other honest helper's entry `se V`; and each coin was read at a
coin's node. -/
structure ViewOk {α : Type} (j : Fin p.M) (ec : List (Input κ) → Said p) (se : List (Input κ) → List Fq → Said p)
    (at' : List (Input κ) → Plan κ Fq α) (said : Log p) (W : List (Input κ)) : Prop where
  echoed : ∀ V, V ++ [.echoed] <+: W → ∀ b, b ∉ p.Ch → (b, ec V) ∈ said
  listed : ∀ V ps, V ++ [.listed ps] <+: W → ∃ v k Ls, at' V = .list v k ∧ Opens j v Ls ∧ ps = polysOf p.M v.length Ls
  sealed : ∀ V ps, V ++ [.sealed ps] <+: W → ∃ v k Ls, at' V = .sealed v k ∧ Opens j v Ls ∧ ps = polysOf p.M v.length Ls ∧
    ∀ b, b ∉ p.Ch → b ≠ j → (b, se V (Ls b)) ∈ said
  coined : ∀ V r, V ++ [.coin r] <+: W → ∃ t k, at' V = .coin t k

theorem prefix_snoc {α : Type} {V W : List α} {i i' : α} (h : V ++ [i] <+: W ++ [i']) : V ++ [i] <+: W ∨ V = W ∧ i = i' := by
  rcases List.prefix_concat_iff.1 h with e | e
  · exact Or.inr (by simpa using List.append_inj' e rfl)
  · exact Or.inl e
theorem zip_unzip_map {α β : Type} (v : List (α × β)) : (v.map (·.1)).zip (v.map (·.2)) = v := by
  induction v <;> simp_all

section View
variable {α : Type} {j : Fin p.M} {ec : List (Input κ) → Said p} {se : List (Input κ) → List Fq → Said p}
  {at' at'' : List (Input κ) → Plan κ Fq α} {said said' : Log p} {W : List (Input κ)}
theorem ViewOk.nil : ViewOk j ec se at' said [] :=
  ⟨fun V h => by simp at h, fun V ps h => by simp at h, fun V ps h => by simp at h, fun V r h => by simp at h⟩
theorem ViewOk.mono (h : ViewOk j ec se at' said W) (hs : said <:+ said') (ha : ∀ V i, V ++ [i] <+: W → at'' V = at' V) :
    ViewOk j ec se at'' said' W :=
  ⟨fun V hV b hb => hs.subset (h.echoed V hV b hb), fun V ps hV => by rw [ha V _ hV]; exact h.listed V ps hV,
    fun V ps hV => by
      rw [ha V _ hV]
      obtain ⟨v, k, Ls, h1, h2, h3, h4⟩ := h.sealed V ps hV
      exact ⟨v, k, Ls, h1, h2, h3, fun b hb hj => hs.subset (h4 b hb hj)⟩,
    fun V r hV => by rw [ha V _ hV]; exact h.coined V r hV⟩
theorem ViewOk.snoc (h : ViewOk j ec se at' said W) (i : Input κ)
    (h1 : i = .echoed → ∀ b, b ∉ p.Ch → (b, ec W) ∈ said)
    (h2 : ∀ ps, i = .listed ps → ∃ v k Ls, at' W = .list v k ∧ Opens j v Ls ∧ ps = polysOf p.M v.length Ls)
    (h3 : ∀ ps, i = .sealed ps → ∃ v k Ls, at' W = .sealed v k ∧ Opens j v Ls ∧ ps = polysOf p.M v.length Ls ∧
      ∀ b, b ∉ p.Ch → b ≠ j → (b, se W (Ls b)) ∈ said) (h4 : ∀ r, i = .coin r → ∃ t k, at' W = .coin t k) :
    ViewOk j ec se at' said (W ++ [i]) := by
  refine ⟨fun V hV => ?_, fun V ps hV => ?_, fun V ps hV => ?_, fun V r hV => ?_⟩ <;> rcases prefix_snoc hV with hV | ⟨rfl, e⟩
  exacts [h.echoed V hV, h1 e.symm, h.listed V ps hV, h2 ps e.symm, h.sealed V ps hV, h3 ps e.symm, h.coined V r hV,
    h4 r e.symm]

variable {mk : Marks p κ} {c : Plan κ Fq α} {x x' : Proc p κ}
theorem Stepped.viewOk (hst : Stepped mk j (at' x.view) x said x' said') (he : mk.echo = ec)
    (hse : ∀ f, mk.sealOf = some f → f = se) (ho : ∀ V v, mk.ownSend V v = v) (h : ViewOk j ec se at' said x.view) :
    ViewOk j ec se at' said' x'.view := by
  cases hst with
  | same => exact h
  | halt => exact h
  | deal => exact h.snoc _ (by simp) (by simp) (by simp) (by simp)
  | take => exact h.snoc _ (by simp) (by simp) (by simp) (by simp)
  | shown => exact h.snoc _ (by simp) (by simp) (by simp) (by simp)
  | say => exact h.mono (List.suffix_cons _ _) fun _ _ _ => rfl
  | pass c' hc hh hall => exact h.snoc _ (fun _ => he ▸ hall) (by simp) (by simp) (by simp)
  | list v k Ls hc hh hO =>
    exact h.snoc _ (by simp) (fun ps e => ⟨v, k, Ls, hc, hO, (Input.listed.inj e).symm⟩) (by simp) (by simp)
  | coin t k r hc => exact h.snoc _ (by simp) (by simp) (by simp) fun _ _ => ⟨t, k, hc⟩
  | «seal» => exact h.mono (List.suffix_cons _ _) fun _ _ _ => rfl
  | sealed v k f Ls hc hh hf hO hall =>
    rw [ho, zip_unzip_map] at hO
    exact h.snoc _ (by simp) (by simp) (fun ps e => ⟨v, k, Ls, hc, hO, (Input.sealed.inj e).symm, hse f hf ▸ hall⟩) (by simp)
theorem Stepped.grows (hst : Stepped mk j c x said x' said') : Proc.Grows x x' ∧ x'.nonces = x.nonces := by
  cases hst with
  | same => exact ⟨.refl _, rfl⟩
  | halt => exact ⟨grows_halt _, rfl⟩
  | deal _ _ _ _ _ hh => exact ⟨grows_dealt hh _ _, rfl⟩
  | take _ _ _ _ hh => exact ⟨grows_taken hh _ _, rfl⟩
  | shown _ _ _ _ hh => exact ⟨grows_next hh _, rfl⟩
  | say => exact ⟨.refl _, rfl⟩
  | pass _ _ hh => exact ⟨grows_next hh _, rfl⟩
  | list _ _ _ _ hh => exact ⟨grows_next hh _, rfl⟩
  | coin _ _ _ _ hh => exact ⟨grows_next hh _, rfl⟩
  | «seal» => exact ⟨.refl _, rfl⟩
  | sealed _ _ _ _ _ hh => exact ⟨grows_next hh _, rfl⟩
theorem Stepped.view (hst : Stepped mk j c x said x' said') : x'.view = x.view ∨ (∃ i, x'.view = x.view ++ [i]) ∧ ¬ c.Passed := by
  cases hst <;> first | exact Or.inl rfl | (subst_vars; exact Or.inr ⟨⟨_, rfl⟩, id⟩)
theorem Stepped.before (hst : Stepped mk j c x said x' said') {V : List (Input κ)} {i : Input κ} (h : V ++ [i] <+: x'.view) :
    V <+: x.view := by
  rcases hst.view with e | ⟨⟨i', e⟩, -⟩ <;> rw [e] at h
  · exact (List.prefix_append _ _).trans h
  · rcases prefix_snoc h with h | ⟨rfl, -⟩
    · exact (List.prefix_append _ _).trans h
    · exact List.prefix_rfl
theorem Stepped.log (hst : Stepped mk j c x said x' said') : said <:+ said' ∧ ∀ e ∈ said', e ∈ said ∨ x' = x ∧
    ((e = (j, mk.echo x.view) ∧ ∃ k, c = .echo k) ∨
      ∃ f v k, mk.sealOf = some f ∧ c = .sealed v k ∧ e = (j, f x.view (mk.ownSend x.view (v.map (·.1))))) := by
  cases hst with
  | say c' hc =>
    exact ⟨List.suffix_cons _ _, fun e he => (List.mem_cons.1 he).symm.imp id fun h => ⟨rfl, Or.inl ⟨h, c', hc⟩⟩⟩
  | «seal» v k f hc hh hf =>
    exact ⟨List.suffix_cons _ _, fun e he => (List.mem_cons.1 he).symm.imp id fun h => ⟨rfl, Or.inr ⟨f, v, k, hf, hc, h⟩⟩⟩
  | _ => exact ⟨List.suffix_rfl, fun e he => Or.inl he⟩
theorem Stepped.counted {cap : ℕ} {need : ℕ → ℕ} {fin : α → Mark → Prop} (hst : Stepped mk j c x said x' said') (h : Counted x)
    (hl : x.party.isLeft) (hsh : Shape cap need fin c (markOf x.view)) : Counted x' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h5, h6⟩ := h5 hl
  cases hst with
  | same => exact ⟨h1, h2, h3, h4, fun _ => ⟨h5, h6⟩⟩
  | halt => exact ⟨h1, h2, h3, h4, fun _ => ⟨h5, h6⟩⟩
  | say => exact ⟨h1, h2, h3, h4, fun _ => ⟨h5, h6⟩⟩
  | «seal» => exact ⟨h1, h2, h3, h4, fun _ => ⟨h5, h6⟩⟩
  | take c' nm got hc =>
    subst hc
    have := hsh.1.1
    rw [(markOf_spec _).1, (markOf_spec _).2.1] at this
    refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> simp [takesIn_snoc, dealsIn_snoc] <;> omega
  | _ => refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;> simp [takesIn_snoc, dealsIn_snoc] <;> omega
end View

/-! ## The invariant -/

section Core
variable (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- The facts of batch process number `n`. -/
structure BatchOk (s : State p L) (n : ℕ) (x : Proc p p.κ) : Prop where
  own : ∃ j, x.party = .inl j ∧ j ∉ p.Ch ∧ n < p.procs ∧ (∀ ns, x.nonces = some ns → (ns j).val = n) ∧
    (x.nonces = none → x.view = [] ∧ x.dealNamed = [] ∧ x.takeNamed = [] ∧ x.got = []) ∧
    ∃ o, helperKey E sl ω s j x.run = some o ∧ x.pk = (o.rho, o.t)
  counted : Counted x
  view : ∀ j ns, x.party = .inl j → x.nonces = some ns →
    ViewOk j (.echo ⟨x.run, x.task, ns⟩) (fun V _ => .echo ⟨x.run, x.task, ns⟩ V) (x.signAt E ω) s.said x.view
/-- The facts of a process of key generation. -/
structure KeyOk (s : State p L) (x : Proc p 1) : Prop where
  honest : ¬ x.party.Bad
  settingA : p.settingA = true → x.party.isLeft
  holder : x.party.isRight → x.view = [] ∧ x.got = [] ∧ x.dealNamed.length ≤ 1
  counted : Counted x
  view : ∀ j, x.party = .inl j → ViewOk j (.keyEcho x.run) (.sealed x.run) (x.keyAt E sl ω) s.said x.view
/-- One process of key generation for each party and run. -/
def Uniq (l : List (Proc p 1)) : Prop :=
  ∀ (n m : ℕ) (x y : Proc p 1), l[n]? = some x → l[m]? = some y → x.party = y.party → x.run = y.run → n = m
/-- The invariant of reached states, beside `LabelInv`. -/
structure Core (s : State p L) : Prop where
  batch : ∀ (n : ℕ) x, s.batches[n]? = some x → BatchOk E sl ω s n x
  key : ∀ x ∈ s.keys, KeyOk E sl ω s x
  uniq : Uniq s.keys
  said : ∀ a e, (a, e) ∈ s.said → a ∉ p.Ch ∧ e.Made E sl ω s a
  spent : ∀ n g, (n, g) ∈ s.spent → ∃ a lab, (a, .label lab) ∈ s.said ∧ (lab.rid.nonces a).val = n ∧ g ∈ lab.req.groups
  takes : ∀ i lab named, (i, lab, named) ∈ s.takes → i ∉ p.Cs ∧ i ∈ lab.req.signers ∧ (holderKey E sl ω s i lab.rid.run).isSome
  nonces : ∀ (k : ℕ) (i : Fin p.N) (b : Bool), s.nonces[k]? = some (i, b) → i ∉ p.Cs
  sent : ∀ a j, (s.msg1 a j).isSome → j ∉ p.Cs ∧ (s.took a j).isSome
  born : ∀ r ∈ s.born, ∃ a V v, (a, .sealed r V v) ∈ s.said
  bornNodup : s.born.Nodup
  accepted : ∀ i r rc, (i, r, rc) ∈ s.accepted → ∀ a, a ∉ p.Ch → (a, .toHolder r rc.view i) ∈ s.said
/-- What a move adds: each new or changed part of `s'` meets the invariant in `s'`, and a batch process that passed keeps its
view. -/
structure Adds (s s' : State p L) : Prop where
  ext : Extends s s'
  frozen : ∀ (n : ℕ) x x', s.batches[n]? = some x → s'.batches[n]? = some x' → (x.signAt E ω x.view).Passed → x'.view = x.view := by
    intro _ _ _ h h' _; rw [Option.some.inj (h'.symm.trans h)]
  batch : ∀ (n : ℕ) x, s'.batches[n]? = some x → s.batches[n]? = some x ∨ BatchOk E sl ω s' n x := by exact fun _ _ h => Or.inl h
  key : ∀ x ∈ s'.keys, x ∈ s.keys ∨ KeyOk E sl ω s' x := by exact fun _ h => Or.inl h
  uniq : Uniq s.keys → Uniq s'.keys := by exact id
  said : ∀ a e, (a, e) ∈ s'.said → (a, e) ∈ s.said ∨ a ∉ p.Ch ∧ e.Made E sl ω s' a := by exact fun _ _ h => Or.inl h
  spent : ∀ n g, (n, g) ∈ s'.spent → (n, g) ∈ s.spent ∨
    ∃ a lab, (a, .label lab) ∈ s'.said ∧ (lab.rid.nonces a).val = n ∧ g ∈ lab.req.groups := by exact fun _ _ h => Or.inl h
  takes : ∀ i lab named, (i, lab, named) ∈ s'.takes → (i, lab, named) ∈ s.takes ∨
    i ∉ p.Cs ∧ i ∈ lab.req.signers ∧ (holderKey E sl ω s' i lab.rid.run).isSome := by exact fun _ _ _ h => Or.inl h
  nonces : ∀ (k : ℕ) (i : Fin p.N) (b : Bool), s'.nonces[k]? = some (i, b) → s.nonces[k]? = some (i, b) ∨ i ∉ p.Cs := by
    exact fun _ _ _ h => Or.inl h
  sent : ∀ a j, (s'.msg1 a j).isSome → (s.msg1 a j).isSome ∨ j ∉ p.Cs ∧ (s'.took a j).isSome := by exact fun _ _ h => Or.inl h
  born : ∀ r ∈ s'.born, r ∈ s.born ∨ ∃ a V v, (a, .sealed r V v) ∈ s'.said := by exact fun _ h => Or.inl h
  bornNodup : s.born.Nodup → s'.born.Nodup := by exact id
  accepted : ∀ i r rc, (i, r, rc) ∈ s'.accepted → (i, r, rc) ∈ s.accepted ∨
    ∀ a, a ∉ p.Ch → (a, .toHolder r rc.view i) ∈ s'.said := by exact fun _ _ _ h => Or.inl h

variable {E sl ω} {s s' : State p L}
theorem Core.member (h : Core E sl ω s) {rid : Rid p} {a : Fin p.M} {x : Proc p p.κ} (hx : s.member rid a = some x) :
    BatchOk E sl ω s (rid.nonces a).val x := h.batch _ x (member_iff.1 hx).1
theorem Core.keyProc (h : Core E sl ω s) {a : Role p} {r : Run p} {x : Proc p 1} (hx : s.keyProc a r = some x) :
    KeyOk E sl ω s x := h.key x (keyProc_mem hx).1
theorem Core.made (h : Core E sl ω s) (e : Extends s s')
    (hf : ∀ (n : ℕ) x x', s.batches[n]? = some x → s'.batches[n]? = some x' → (x.signAt E ω x.view).Passed → x'.view = x.view)
    {a : Fin p.M} {y : Said p} (hy : y.Made E sl ω s a) : y.Made E sl ω s' a := by
  cases y with
  | echo rid V =>
    obtain ⟨x, hx, hV, k, hk⟩ := hy
    obtain ⟨x', hx', g, hn⟩ := e.member hx
    obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd hn
    exact ⟨_, hx', hV.trans g.view, k, (signAt_stable E ω g (h.member hx).counted (takesIn_mono hV)).trans hk⟩
  | keyEcho r V =>
    obtain ⟨x, hx, hV, k, hk⟩ := hy
    obtain ⟨x', hx', g⟩ := e.keyProc hx
    exact ⟨_, hx', hV.trans g.view, k, (keyAt_stable E sl ω g (h.keyProc hx).counted (takesIn_mono hV)).trans hk⟩
  | sealed r V v =>
    obtain ⟨x, hx, hV, w, k, hk, hv⟩ := hy
    obtain ⟨x', hx', g⟩ := e.keyProc hx
    exact ⟨_, hx', hV.trans g.view, w, k, (keyAt_stable E sl ω g (h.keyProc hx).counted (takesIn_mono hV)).trans hk, hv⟩
  | label lab =>
    obtain ⟨x, hx, outs, ho, h1, h2, h3, h4⟩ := hy
    obtain ⟨x', hx', g, hn⟩ := e.member hx
    have hv := hf _ x x' (member_iff.1 hx).1 (member_iff.1 hx').1 (by rw [ho]; trivial)
    obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd hn
    dsimp only at hv
    subst hv
    exact ⟨_, hx', outs, (signAt_stable E ω g (h.member hx).counted le_rfl).trans ho, h1, h2,
      fun g' hg => ⟨(h3 g' hg).1, e.spent.subset (h3 g' hg).2⟩, h4⟩
  | toHolder r V i =>
    obtain ⟨x, hx, hV, k, hk⟩ := hy
    obtain ⟨x', hx', g⟩ := e.keyProc hx
    exact ⟨_, hx', hV.trans g.view, k, (keyAt_stable E sl ω g (h.keyProc hx).counted (takesIn_mono hV)).trans hk⟩
theorem mem_J_honest {n : ℕ} {b : Fin p.M} (hb : b ∈ p.J n) : b ∉ p.Ch := by
  simp only [Setup.J, firstOut, Setup.C', Finset.mem_filter, Finset.mem_union, not_or] at hb
  exact hb.2.1.1
theorem find_prefix {α : Type} {P : α → Bool} {l l' : List α} (h : l <+: l') {y : α} (hy : l.find? P = some y) :
    l'.find? P = some y := by
  obtain ⟨u, rfl⟩ := h
  rw [List.find?_append, hy]; rfl
theorem Core.holderKey (h : Core E sl ω s) (e : Extends s s')
    (hf : ∀ (n : ℕ) x x', s.batches[n]? = some x → s'.batches[n]? = some x' → (x.signAt E ω x.view).Passed → x'.view = x.view)
    {i : Fin p.N} {r : Run p} (hk : (holderKey E sl ω s i r).isSome) : (holderKey E sl ω s' i r).isSome := by
  unfold Engine.holderKey at hk ⊢
  dsimp only at hk ⊢
  split_ifs at hk ⊢
  · rw [Option.isSome_map] at hk ⊢
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hk
    rw [helperKey_stable E sl ω e (fun x hx => (h.key x hx).counted) ho]; rfl
  · simp at hk
  · cases hy : s.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) with
    | none => rw [hy] at hk; simp at hk
    | some y =>
      rw [hy] at hk
      rw [find_prefix e.accepted hy]
      simp only [Option.bind_some, Option.isSome_map] at hk ⊢
      cases hb : (p.J 1).toList.head? with
      | none => rw [hb] at hk; simp at hk
      | some b =>
        have hb' := mem_J_honest (Finset.mem_toList.1 (List.mem_of_mem_head? hb))
        obtain ⟨rfl, rfl⟩ : y.1 = i ∧ y.2.1 = r := by simpa using List.find?_some hy
        obtain ⟨x, hx, -, o, ho⟩ := h.made e hf (h.said _ _ (h.accepted y.1 y.2.1 y.2.2 (List.mem_of_find?_eq_some hy) b hb')).2
        simp only [Option.bind_some]
        rw [Option.mem_def.1 hx]
        simp only [Option.bind_some, ho]
        rfl
theorem BatchOk.mono (h : Core E sl ω s) (e : Extends s s') {n : ℕ} {x : Proc p p.κ} (hx : BatchOk E sl ω s n x) :
    BatchOk E sl ω s' n x := by
  obtain ⟨⟨j, h1, h2, h3, h4, h5, o, h6, h7⟩, hc, hv⟩ := hx
  exact ⟨⟨j, h1, h2, h3, h4, h5, o, helperKey_stable E sl ω e (fun x hx => (h.key x hx).counted) h6, h7⟩, hc,
    fun j ns hj hn => (hv j ns hj hn).mono e.said fun _ _ _ => rfl⟩
theorem KeyOk.mono (e : Extends s s') {x : Proc p 1} (hx : KeyOk E sl ω s x) : KeyOk E sl ω s' x :=
  ⟨hx.honest, hx.settingA, hx.holder, hx.counted, fun j hj => (hx.view j hj).mono e.said fun _ _ _ => rfl⟩
theorem Core.adds (h : Core E sl ω s) (a : Adds E sl ω s s') : Core E sl ω s' := by
  have e := a.ext
  refine ⟨fun n x hx => (a.batch n x hx).elim (fun hx => (h.batch n x hx).mono h e) id,
    fun x hx => (a.key x hx).elim (fun hx => (h.key x hx).mono e) id, a.uniq h.uniq,
    fun b y hy => (a.said b y hy).elim (fun hy => ⟨(h.said b y hy).1, h.made e a.frozen (h.said b y hy).2⟩) id,
    fun n g hg => (a.spent n g hg).elim (fun hg => ?_) id,
    fun i lab nm ht => (a.takes i lab nm ht).elim (fun ht => ?_) id,
    fun k i b hk => (a.nonces k i b hk).elim (h.nonces k i b) id,
    fun b j hm => (a.sent b j hm).elim (fun hm => ?_) id,
    fun r hr => (a.born r hr).elim (fun hr => ?_) id, a.bornNodup h.bornNodup,
    fun i r rc hr => (a.accepted i r rc hr).elim (fun hr b hb => e.said.subset (h.accepted i r rc hr b hb)) id⟩
  · obtain ⟨b, lab, h1, h2⟩ := h.spent n g hg
    exact ⟨b, lab, e.said.subset h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := h.takes i lab nm ht
    exact ⟨h1, h2, h.holderKey e a.frozen h3⟩
  · obtain ⟨h1, h2⟩ := h.sent b j hm
    refine ⟨h1, ?_⟩
    unfold State.took at h2 ⊢
    rw [Option.isSome_map] at h2 ⊢
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h2
    rw [find_prefix e.takes hy]; rfl
  · obtain ⟨b, V, v, h1⟩ := h.born r hr
    exact ⟨b, V, v, e.said.subset h1⟩
theorem Core.empty : Core E sl ω State.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [State.empty, Uniq]
end Core

/-! ## Steps of processes -/

theorem leaves_and {Q : Type} {R : Q → Type} {α : Type} {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (h' : Leaves P' c) :
    Leaves (fun a => P a ∧ P' a) c := by
  induction c with
  | ret a => exact ⟨h, h'⟩
  | draw d f ih => exact fun b => ih b (h b) (h' b)
  | ask x f ih => exact fun v => ih v (h v) (h' v)
theorem find_of_uniq {l : List (Proc p 1)} (hu : Uniq l) {n : ℕ} {x : Proc p 1} (hx : l[n]? = some x) :
    l.find? (fun y => y.party = x.party ∧ y.run = x.run) = some x := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  refine List.find?_eq_some_iff_getElem.2 ⟨by simp, n, hn, rfl, fun m hm => ?_⟩
  have := hu m n _ _ (List.getElem?_eq_getElem (hm.trans hn)) hx
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and]
  exact fun h1 h2 => hm.ne (this h1 h2)
theorem uniq_set {l : List (Proc p 1)} {n : ℕ} {x x' : Proc p 1} (hx : l[n]? = some x) (g : Proc.Grows x x') (hu : Uniq l) :
    Uniq (l.set n x') := by
  have back : ∀ (m : ℕ) y, (l.set n x')[m]? = some y → ∃ z, l[m]? = some z ∧ y.party = z.party ∧ y.run = z.run := by
    intro m y hy
    by_cases e : n = m
    · subst e
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hy
      obtain rfl := Option.some.inj hy
      exact ⟨x, hx, g.same.1, g.same.2.1⟩
    · rw [List.getElem?_set_ne e] at hy
      exact ⟨y, hy, rfl, rfl⟩
  intro a b y z hy hz h1 h2
  obtain ⟨y', hy', a1, a2⟩ := back a y hy
  obtain ⟨z', hz', b1, b2⟩ := back b z hz
  exact hu a b y' z' hy' hz' (a1.symm.trans (h1.trans b1)) (a2.symm.trans (h2.trans b2))

section Steps
variable {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
theorem adds_batchStep (h : Core E sl ω s) {n : ℕ} {x x' : Proc p p.κ} {j : Fin p.M} {ns : Fin p.M → Nonce p}
    (hx : s.batches[n]? = some x) (hp : x.party = .inl j) (hn : x.nonces = some ns) {mk : Marks p p.κ}
    (he : mk.echo = .echo ⟨x.run, x.task, ns⟩) (hs : mk.sealOf = none) (ho : ∀ V v, mk.ownSend V v = v) {said' : Log p}
    (hst : Stepped mk j (x.signAt E ω x.view) x s.said x' said') :
    Adds E sl ω s { s with batches := s.batches.set n x', said := said' } := by
  have hlt := (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨g, hn'⟩ := hst.grows
  have e : Extends s { s with batches := s.batches.set n x', said := said' } :=
    { Extends.refl s with batches := grows_set hx g, said := hst.log.1 }
  obtain ⟨⟨j', h1, h2, h3, h4, h5, o, h6, h7⟩, hc, hv⟩ := h.batch n x hx
  obtain rfl : j' = j := Sum.inl.inj (h1.symm.trans hp)
  refine { ext := e, frozen := fun m y y' hy hy' hpass => ?_, batch := fun m y hy => ?_, said := fun b y hy => ?_ }
  · by_cases em : n = m
    · subst em
      dsimp only at hy'
      rw [List.getElem?_set_self hlt] at hy'
      obtain rfl := Option.some.inj hy'
      obtain rfl := Option.some.inj (hx.symm.trans hy)
      exact hst.view.resolve_right fun h => h.2 hpass
    · dsimp only at hy'
      rw [List.getElem?_set_ne em] at hy'
      rw [Option.some.inj (hy'.symm.trans hy)]
  · by_cases em : n = m
    · subst em
      dsimp only at hy
      rw [List.getElem?_set_self hlt] at hy
      obtain rfl := Option.some.inj hy
      have hc' := hst.counted hc (by rw [hp]; rfl) (shape_sign E ω x x.view)
      have hv' := hst.viewOk he (fun f hf => by rw [hs] at hf; cases hf) ho (hv j' ns hp hn)
      have hb := fun V i => hst.before (V := V) (i := i)
      obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd hn'
      refine Or.inr ⟨⟨j', h1, h2, h3, h4, fun h0 => by simp [hn] at h0, o,
        helperKey_stable E sl ω e (fun x hx => (h.key x hx).counted) h6, h7⟩, hc', fun j'' ns' hj hn'' => ?_⟩
      obtain rfl : j'' = j' := Sum.inl.inj (hj.symm.trans hp)
      obtain rfl : ns' = ns := Option.some.inj (hn''.symm.trans hn)
      exact hv'.mono List.suffix_rfl fun V i hV => signAt_stable E ω g hc (takesIn_mono (hb V i hV))
    · dsimp only at hy
      rw [List.getElem?_set_ne em] at hy
      exact Or.inl hy
  · rcases hst.log.2 _ hy with hy | ⟨rfl, ⟨e1, k, hk⟩ | ⟨f, _, _, hf, -⟩⟩
    · exact Or.inl hy
    · rw [he] at e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      refine Or.inr ⟨h2, x', member_iff.2 ⟨?_, hp, hn, rfl, rfl⟩, List.prefix_rfl, k, hk⟩
      dsimp only
      rw [h4 ns hn, List.getElem?_set_self hlt]
    · rw [hs] at hf; cases hf

theorem stepPlan_seal {α : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (v : List (Fq × ℕ)) (k : List Fq[X] → Plan κ Fq α) (m : PId)
    (x : Proc p κ) (said : Log p) (hh : x.halted = false) {f : List (Input κ) → List Fq → Said p} (hf : mk.sealOf = some f) :
    Leaves (fun y => ∃ V w, (j, f V w) ∈ y.2.2) (stepPlan (L := L) (Q := Q) (R := R) mk j cv sent (.sealed v k) (.send m) x said) := by
  unfold stepPlan
  simp only [hh, Bool.false_eq_true, if_false, hf]
  exact ⟨_, _, List.mem_cons_self⟩

theorem keyStep_adds (h : Core E sl ω s) {n : ℕ} {x : Proc p 1} {j : Fin p.M} (hx : s.keys[n]? = some x)
    (hp : x.party = .inl j) (mv : Move p L) {mk : Marks p 1} (he : mk.echo = .keyEcho x.run)
    (hs : mk.sealOf = some (.sealed x.run)) (ho : ∀ V v, mk.ownSend V v = v) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (f : List (List Fq) × Proc p 1 × Log p → List (List Fq))
    (s₀ : State p L) (hs₀ : ∃ b l, s₀ = { s with born := b, said := l ++ s.said } ∧
      (∀ e ∈ l, ∃ i o, e = (j, .toHolder x.run x.view i) ∧ x.keyAt E sl ω x.view = .echo (.pass o)) ∧
      (b = s.born ∨ b = s.born ++ [x.run] ∧ x.run ∉ s.born ∧ x.halted = false ∧
        ∃ m v k, mv = .send m ∧ x.keyAt E sl ω x.view = .sealed v k)) :
    Leaves (fun y => Adds E sl ω s y.2) ((fun y => (f y, { s₀ with keys := s₀.keys.set n y.2.1, said := y.2.2 })) <$>
      stepPlan (Q := Q) (R := R) mk j cv sent (x.keyAt E sl ω x.view) mv x s₀.said) := by
  obtain ⟨b, l, rfl, hl, hb⟩ := hs₀
  have hseal : Leaves (fun y => b = s.born ∨ b = s.born ++ [x.run] ∧ x.run ∉ s.born ∧ ∃ V w, (j, Said.sealed x.run V w) ∈ y.2.2)
      (stepPlan (Q := Q) (R := R) mk j cv sent (x.keyAt E sl ω x.view) mv x (l ++ s.said)) := by
    rcases hb with hb | ⟨hb, hr, hh, m, v, k, rfl, hk⟩
    · exact leaves_all _ fun _ => Or.inl hb
    · rw [hk]
      exact leaves_mono (stepPlan_seal mk j cv sent v k m x _ hh hs) fun y hy => Or.inr ⟨hb, hr, hy⟩
  refine leaves_map _ (leaves_mono (leaves_and (stepPlan_stepped mk j cv sent _ mv x _) hseal) ?_)
  rintro ⟨m', x', said'⟩ ⟨hst, hb⟩
  dsimp only at hst hb ⊢
  have hlt := (List.getElem?_eq_some_iff.1 hx).1
  have hko := h.key x (List.mem_of_getElem? hx)
  have hj : j ∉ p.Ch := by have := hko.honest; rw [hp] at this; exact this
  obtain ⟨g, -⟩ := hst.grows
  have hsuf : s.said <:+ said' := (List.suffix_append _ _).trans hst.log.1
  have e : Extends s { s with born := b, keys := s.keys.set n x', said := said' } :=
    { Extends.refl s with
      keys := grows_set hx g, said := hsuf,
      born := by rcases hb with rfl | ⟨rfl, -⟩; exacts [List.prefix_rfl, List.prefix_append _ _] }
  have hfind : State.keyProc { s with born := b, keys := s.keys.set n x', said := said' } (.inl j) x.run = some x' := by
    have := find_of_uniq (uniq_set hx g h.uniq) (List.getElem?_set_self hlt)
    rw [g.same.1, g.same.2.1, hp] at this
    exact this
  refine { ext := e, key := fun y hy => ?_, uniq := uniq_set hx g, said := fun a y hy => ?_, born := fun r hr => ?_,
           bornNodup := fun hn => ?_ }
  · rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact Or.inl hy
    · refine Or.inr ⟨g.same.1 ▸ hko.honest, g.same.1 ▸ hko.settingA, fun hr => (by rw [g.same.1, hp] at hr; cases hr),
        hst.counted hko.counted (by rw [hp]; rfl) (shape_key E sl ω x x.view), fun j' hj' => ?_⟩
      obtain rfl : j' = j := Sum.inl.inj (hj'.symm.trans (g.same.1.trans hp))
      rw [g.same.2.1]
      exact (hst.viewOk he (fun f hf => Option.some.inj (hf.symm.trans hs)) ho
        ((hko.view j' hp).mono (List.suffix_append _ _) fun _ _ _ => rfl)).mono List.suffix_rfl
        fun V i hV => keyAt_stable E sl ω g hko.counted (takesIn_mono (hst.before hV))
  · rcases hst.log.2 _ hy with hy | ⟨rfl, ⟨e1, k, hk⟩ | ⟨f, v, k, hf, hk, e1⟩⟩
    · rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨i, o, e1, ho'⟩ := hl _ hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
        exact Or.inr ⟨hj, x', hfind, g.view, o, (keyAt_stable E sl ω g hko.counted le_rfl).trans ho'⟩
      · exact Or.inl hy
    · rw [he] at e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      exact Or.inr ⟨hj, x', hfind, List.prefix_rfl, k, hk⟩
    · obtain rfl := Option.some.inj (hf.symm.trans hs)
      rw [ho] at e1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      exact Or.inr ⟨hj, x', hfind, List.prefix_rfl, v, k, hk, rfl⟩
  · rcases hb with rfl | ⟨rfl, -, V, w, hw⟩
    · exact Or.inl hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact Or.inl hr
      · obtain rfl := List.mem_singleton.1 hr
        exact Or.inr ⟨j, V, w, hw⟩
  · rcases hb with rfl | ⟨rfl, hr, -⟩
    · exact hn
    · exact List.nodup_append.2 ⟨hn, List.nodup_singleton _, fun a ha b hb => by
        obtain rfl := List.mem_singleton.1 hb; rintro rfl; exact hr ha⟩

theorem Adds.refl (s : State p L) : Adds E sl ω s s := { ext := Extends.refl s }

theorem procStep_adds (h : Core E sl ω s) (mv : Move p L) (n : PId) :
    Leaves (fun y => Adds E sl ω s y.2) (procStep (Q := Q) (R := R) E sl (fun _ _ _ _ v => v) ω mv n s) := by
  unfold procStep
  split
  · split
    · rename_i n x hx
      split
      · rename_i j ns hp hn
        exact leaves_map _ (leaves_mono (stepPlan_stepped _ _ _ _ _ _ _ _) fun y hy =>
          adds_batchStep h hx hp hn rfl rfl (fun _ _ => rfl) hy)
      · exact Adds.refl s
    · exact Adds.refl s
  · split
    · rename_i n x hx
      split
      · rename_i j hp
        refine keyStep_adds h hx hp mv rfl rfl (fun _ _ => rfl) _ _ _ _ ?_
        split
        · rename_i m v k hk
          split_ifs with hc
          · exact ⟨s.born, [], rfl, by simp, Or.inl rfl⟩
          · rw [not_or] at hc
            exact ⟨_, [], rfl, by simp, Or.inr ⟨rfl, hc.2, by simpa using hc.1, m, v, k, rfl, hk⟩⟩
        · rename_i m o hk
          split_ifs
          · exact ⟨s.born, [], rfl, by simp, Or.inl rfl⟩
          · refine ⟨s.born, _, rfl, fun e he => ?_, Or.inl rfl⟩
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
            exact ⟨i, o, rfl, hk⟩
        · exact ⟨s.born, [], rfl, by simp, Or.inl rfl⟩
      · rename_i i hp
        split
        · rename_i m named
          split_ifs with hc
          · have hko := h.key x (List.mem_of_getElem? hx)
            obtain ⟨hv, hg, -⟩ := hko.holder (by rw [hp]; rfl)
            have g : Proc.Grows x { x with dealNamed := [named] } := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ h => h,
              by rw [hc.1]; exact List.nil_prefix, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
              fun hh => by simp [hc.2] at hh⟩
            refine { ext := { Extends.refl s with keys := grows_set hx g }, key := fun y hy => ?_, uniq := uniq_set hx g }
            rcases List.mem_or_eq_of_mem_set hy with hy | rfl
            · exact Or.inl hy
            · exact Or.inr ⟨hko.honest, hko.settingA, fun _ => ⟨hv, hg, by simp⟩,
                ⟨hko.counted.got, hko.counted.takeNamed, by simp [hv, takesIn], hko.counted.counts,
                  fun hl => (by rw [hp] at hl; cases hl)⟩, fun j hj => (by rw [hp] at hj; cases hj)⟩
          · exact Adds.refl s
        · exact Adds.refl s
    · exact Adds.refl s
end Steps

/-! ## Moves -/

section Moves
variable {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
theorem getElem?_snoc {α : Type} {l : List α} {z y : α} {m : ℕ} (h : (l ++ [z])[m]? = some y) :
    l[m]? = some y ∨ m = l.length ∧ y = z := by
  by_cases hlt : m < l.length
  · rw [List.getElem?_append_left hlt] at h
    exact Or.inl h
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h
    split_ifs at h
    exact Or.inr ⟨by omega, (Option.some.inj h).symm⟩
theorem counted_start (x : Role p) (r : Run p) (t : TaskNo p) (pk : Rho × Vec 6 Fq) : Counted (Proc.start (κ := κ) x r t pk) :=
  ⟨rfl, rfl, le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem answer_adds (H : Bytes → Out) (h : Core E sl ω s) (hl : LabelInv s) (mv : Move p L) :
    Leaves (fun y => Adds E sl ω s y.2) (answer (Q := Q) (R := R) H E sl ω mv s) := by
  cases mv with
  | coin x => exact leaves_map _ (leaves_all _ fun _ => Adds.refl s)
  | oracle x => exact leaves_map _ (leaves_all _ fun _ => Adds.refl s)
  | start j r t =>
    simp only [answerWith]; split
    · rename_i o ho
      split_ifs with hc
      · have e : Extends s { s with batches := s.batches ++ [Proc.start (.inl j) r t (o.rho, o.t)] } :=
          { Extends.refl s with batches := grows_append _ _ }
        refine { ext := e, frozen := fun m y y' hy hy' _ => ?_, batch := fun m y hy => ?_ }
        · dsimp only at hy'
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1] at hy'
          rw [Option.some.inj (hy'.symm.trans hy)]
        · rcases getElem?_snoc hy with hy | ⟨rfl, rfl⟩
          · exact Or.inl hy
          · exact Or.inr ⟨⟨j, rfl, hc.1, hc.2, fun ns hn => (by cases hn), fun _ => ⟨rfl, rfl, rfl, rfl⟩, o,
              helperKey_stable E sl ω e (fun x hx => (h.key x hx).counted) ho, rfl⟩, counted_start .., fun _ _ _ hn => (by cases hn)⟩
      · exact Adds.refl s
    · exact Adds.refl s
  | keygen x r =>
    simp only [answerWith]; split_ifs with hc
    · refine { ext := { Extends.refl s with keys := grows_append _ _ }, key := fun y hy => ?_, uniq := fun hu => ?_ }
      · rcases List.mem_append.1 hy with hy | hy
        · exact Or.inl hy
        · obtain rfl := List.mem_singleton.1 hy
          exact Or.inr ⟨hc.1, hc.2.1, fun _ => ⟨rfl, rfl, Nat.zero_le _⟩, counted_start .., fun _ _ => ViewOk.nil⟩
      · have hno : ∀ (m : ℕ) y, s.keys[m]? = some y → y.party = x → y.run = r → False := fun m y hy h1 h2 => by
          have := List.find?_eq_none.1 (Option.isNone_iff_eq_none.1 hc.2.2.1) y (List.mem_of_getElem? hy)
          simp [h1, h2] at this
        intro a b y z hy hz h1 h2
        rcases getElem?_snoc hy with hy | ⟨rfl, rfl⟩ <;> rcases getElem?_snoc hz with hz | ⟨rfl, rfl⟩
        · exact hu a b y z hy hz h1 h2
        · exact (hno a y hy h1 h2).elim
        · exact (hno b z hz h1.symm h2.symm).elim
        · rfl
    · exact Adds.refl s
  | join n ns =>
    simp only [answerWith]; split
    · rename_i x hx
      have hlt := (List.getElem?_eq_some_iff.1 hx).1
      split_ifs with hj
      · obtain ⟨hn, j, hp, hns⟩ := hj
        have e : Extends s { s with batches := s.batches.set n { x with nonces := some ns } } :=
          { Extends.refl s with batches := grows_set hx ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ e => by simp [hn] at e,
              List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl,
              fun hh => ⟨hh, rfl, rfl, rfl, rfl, rfl⟩⟩ }
        refine { ext := e, frozen := fun m y y' hy hy' _ => ?_, batch := fun m y hy => ?_ }
        · dsimp only at hy'
          by_cases em : n = m
          · subst em
            rw [List.getElem?_set_self hlt] at hy'
            obtain rfl := Option.some.inj hy'
            rw [Option.some.inj (hy.symm.trans hx)]
          · rw [List.getElem?_set_ne em] at hy'
            rw [Option.some.inj (hy'.symm.trans hy)]
        · dsimp only at hy
          by_cases em : n = m
          · subst em
            rw [List.getElem?_set_self hlt] at hy
            obtain rfl := Option.some.inj hy
            obtain ⟨⟨j', h1, h2, h3, -, h5, o, h6, h7⟩, hc, -⟩ := h.batch n x hx
            obtain rfl : j' = j := Sum.inl.inj (h1.symm.trans hp)
            refine Or.inr ⟨⟨j', h1, h2, h3, fun ns' hn' => ?_, fun h0 => (by cases h0), o,
              helperKey_stable E sl ω e (fun x hx => (h.key x hx).counted) h6, h7⟩,
              ⟨hc.got, hc.takeNamed, hc.dealNamed, hc.counts, hc.deals⟩, fun _ _ _ _ => ?_⟩
            · obtain rfl := Option.some.inj hn'
              exact hns
            · dsimp only
              rw [(h5 hn).1]
              exact ViewOk.nil
          · rw [List.getElem?_set_ne em] at hy
            exact Or.inl hy
      · exact Adds.refl s
    · exact Adds.refl s
  | deal n nm => exact procStep_adds h _ _
  | take n nm got => exact procStep_adds h _ _
  | send n => exact procStep_adds h _ _
  | shown n o => exact procStep_adds h _ _
  | echo n => exact procStep_adds h _ _
  | pass n => exact procStep_adds h _ _
  | lists n Ls => exact procStep_adds h _ _
  | sealed n Ls => exact procStep_adds h _ _
  | toss n => exact procStep_adds h _ _
  | handoff n rq named =>
    simp only [answerWith]
    split
    · rename_i x hx
      split
      · rename_i a ns hpa hns
        split
        · rename_i outs key hpass _
          split_ifs with hc
          · refine leaves_bind_all _ fun _ => ?_
            have own := hl.own n x ns a hx hns hpa
            obtain ⟨⟨j', h1, h2, -⟩, -⟩ := h.batch n x hx
            obtain rfl : j' = a := Sum.inl.inj (h1.symm.trans hpa)
            refine { ext := { extends_said s [_] with spent := List.prefix_append _ _ }, said := fun b y hy => ?_,
                     spent := fun m g hg => ?_ }
            · rcases List.mem_cons.1 hy with e1 | hy
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
                refine Or.inr ⟨h2, x, member_iff.2 ⟨own ▸ hx, hpa, hns, rfl, rfl⟩, outs, hpass, hc.1, hc.2.1,
                  fun g hg => ⟨(hc.2.2 g hg).1, List.mem_append_right _ (List.mem_map.2 ⟨g, hg, by simp [own]⟩)⟩, ?_⟩
                refine List.map_congr_left fun g _ => ?_
                split_ifs <;> rfl
              · exact Or.inl hy
            · rcases List.mem_append.1 hg with hg | hg
              · exact Or.inl hg
              · obtain ⟨g', hg', e1⟩ := List.mem_map.1 hg
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
                exact Or.inr ⟨j', _, List.mem_cons_self, own, hg'⟩
          · exact Adds.refl s
        · exact Adds.refl s
      · exact Adds.refl s
    · exact Adds.refl s
  | nonce i =>
    simp only [answerWith]; split_ifs with hc
    · refine { ext := { Extends.refl s with nonces := ⟨by simp, fun k i' h => by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]⟩ }, nonces := fun k i' b hk => ?_ }
      rcases getElem?_snoc hk with hk | ⟨-, e1⟩
      · exact Or.inl hk
      · obtain ⟨rfl, -⟩ := Prod.mk.inj e1
        exact Or.inr hc.1
    · exact Adds.refl s
  | accept i lab named =>
    simp only [answerWith]
    split
    · rename_i i' hk
      have hnon : i ∉ p.Cs → ∀ (k : ℕ) (i₀ : Fin p.N) (b : Bool), (s.nonces.set (lab.req.nonces i).val (i, false))[k]? = some (i₀, b) →
          s.nonces[k]? = some (i₀, b) ∨ i₀ ∉ p.Cs := fun hi k i₀ b hk' => by
        by_cases e : (lab.req.nonces i).val = k
        · subst e
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hk).1] at hk'
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hk')
          exact Or.inr hi
        · rw [List.getElem?_set_ne e] at hk'
          exact Or.inl hk'
      split_ifs with h1 h2
      · refine { ext := { extends_set_nonce (h1.2.1 ▸ hk) with takes := List.prefix_append _ _ }, nonces := hnon h1.1,
                 takes := fun i₀ lab₀ nm₀ ht => ?_ }
        rcases List.mem_append.1 ht with ht | ht
        · exact Or.inl ht
        · simp only [List.mem_singleton, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl⟩ := ht
          exact Or.inr ⟨h1.1, h1.2.2.2, h2.2.2⟩
      · exact { ext := extends_set_nonce (h1.2.1 ▸ hk), nonces := hnon h1.1 }
      · exact Adds.refl s
    · exact Adds.refl s
  | receive i r rc =>
    simp only [answerWith]; split_ifs with hc
    · refine { ext := { Extends.refl s with accepted := List.prefix_append _ _ }, accepted := fun i₀ r₀ rc₀ ht => ?_ }
      rcases List.mem_append.1 ht with ht | ht
      · exact Or.inl ht
      · simp only [List.mem_singleton, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl⟩ := ht
        exact Or.inr hc.2.2.2.2
    · exact Adds.refl s
  | round1 a j msg =>
    simp only [answerWith]
    split
    · rename_i nm _ ht _
      split_ifs with hc
      · refine leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
          { ext := { Extends.refl s with msg1 := update_keeps _ _ hc.2 }, sent := fun a' j' hm => ?_ }
        by_cases e : a' = a ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := e
          exact Or.inr ⟨hc.1, Option.isSome_iff_exists.2 ⟨nm, ht⟩⟩
        · refine Or.inl ?_
          by_cases e1 : a' = a
          · subst e1
            have e2 : j' ≠ j := fun e2 => e ⟨rfl, e2⟩
            simpa [e2] using hm
          · simpa [e1] using hm
      · exact Adds.refl s
    · exact Adds.refl s
  | round2 a j e =>
    simp only [answerWith]
    split
    · split_ifs with hc
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
          { ext := { Extends.refl s with e2 := update_keeps _ _ hc } }
      · exact Adds.refl s
    · exact Adds.refl s
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split_ifs with hc
      · have A : Adds E sl ω s { s with v3 := update s.v3 a (update (s.v3 a) j (some (psi, psi'))) } :=
          { ext := { Extends.refl s with v3 := update_keeps _ _ hc } }
        refine leaves_bind_all _ fun _ => ?_
        split_ifs
        · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
            leaves_bind_all _ fun _ => A
        · exact A
      · exact Adds.refl s
    · exact Adds.refl s

/-- Every reached state meets `Core`. -/
theorem Reached.core {H : Bytes → Out} (h : Reached H E sl ω s) : Core E sl ω s := by
  induction h with
  | refl => exact Core.empty
  | tail hr hn ih =>
    obtain ⟨mv, r, hp⟩ := hn
    exact ih.adds (Leaves.of_possible (P := fun y : mv.Reply × State p L => Adds E sl ω _ y.2)
      (answer_adds (Q := Empty) (R := fun _ => Unit) H ih (Reached.labelInv hr) mv) hp)

theorem Core.basic (h : Core E sl ω s) (hl : LabelInv s) : Basic E sl ω s := by
  have mv : ∀ {rid a x}, s.member rid a = some x →
      ViewOk a (.echo rid) (fun V _ => .echo rid V) (x.signAt E ω) s.said x.view := fun {rid a x} hx => by
    obtain ⟨-, h1, h2, h3, h4⟩ := member_iff.1 hx
    have := (h.member hx).view a rid.nonces h1 h2
    obtain ⟨r, t, ns⟩ := rid
    dsimp only at h3 h4
    subst h3 h4
    exact this
  have kv : ∀ {r a x}, s.keyProc (.inl a) r = some x →
      ViewOk a (.keyEcho r) (.sealed r) (x.keyAt E sl ω) s.said x.view := fun {r a x} hx => by
    obtain ⟨-, h1, rfl⟩ := keyProc_mem hx
    exact (h.keyProc hx).view a h1
  exact {
    batches := fun n x hx => (h.batch n x hx).own
    counted := fun x hx => let ⟨n, hn⟩ := List.getElem?_of_mem hx; let c := (h.batch n x hn).counted
      ⟨c.got, c.takeNamed, c.dealNamed, c.counts⟩
    keyCounted := fun x hx => let c := (h.key x hx).counted; ⟨c.got, c.takeNamed, c.dealNamed, c.counts⟩
    keys := fun n x hx => let k := h.key x (List.mem_of_getElem? hx); ⟨k.honest, find_of_uniq h.uniq hx, k.settingA, k.holder⟩
    said := h.said
    echoed := fun _ _ _ V hx => (mv hx).echoed V
    keyEchoed := fun _ _ _ V hx => (kv hx).echoed V
    listed := fun _ _ _ V ps hx => (mv hx).listed V ps
    keyListed := fun _ _ _ V ps hx => (kv hx).listed V ps
    keySealed := fun _ _ _ V ps hx => (kv hx).sealed V ps
    accepted := h.accepted
    spent := h.spent
    takes := fun i lab nm ht => let a := h.takes i lab nm ht; let b := hl.takes i lab nm ht
      ⟨a.1, b.1, a.2.1, b.2.1, b.2.2, a.2.2⟩
    nonces := h.nonces
    sent := h.sent
    labelOne := hl.labelOne
    takesNodup := hl.takesNodup
    born := h.born
    bornNodup := h.bornNodup }
/-- **Every reached state meets `Basic`.** -/
theorem Reached.basic {H : Bytes → Out} (h : Reached H E sl ω s) : Basic E sl ω s := h.core.basic h.labelInv
end Moves

/-! ## Luck stays -/

section Luck
variable {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s s' : State p L}
theorem Core.memberView (h : Core E sl ω s) {rid : Rid p} {a : Fin p.M} {x : Proc p p.κ} (hx : s.member rid a = some x) :
    ViewOk a (.echo rid) (fun V _ => .echo rid V) (x.signAt E ω) s.said x.view := by
  obtain ⟨-, h1, h2, h3, h4⟩ := member_iff.1 hx
  have := (h.member hx).view a rid.nonces h1 h2
  obtain ⟨r, t, ns⟩ := rid
  dsimp only at h3 h4
  subst h3 h4
  exact this
theorem Core.keyView (h : Core E sl ω s) {r : Run p} {a : Fin p.M} {x : Proc p 1} (hx : s.keyProc (.inl a) r = some x) :
    ViewOk a (.keyEcho r) (.sealed r) (x.keyAt E sl ω) s.said x.view := by
  obtain ⟨-, h1, rfl⟩ := keyProc_mem hx
  exact (h.keyProc hx).view a h1
theorem Core.member_none (h : Core E sl ω s) (rid : Rid p) {b : Fin p.M} (hb : b ∈ p.Ch) : s.member rid b = none := by
  cases hx : s.member rid b with
  | none => rfl
  | some x =>
    obtain ⟨j, h1, h2, -⟩ := (h.member hx).own
    obtain rfl : j = b := Sum.inl.inj (h1.symm.trans (member_iff.1 hx).2.1)
    exact absurd hb h2
theorem Core.keyProc_none (h : Core E sl ω s) (r : Run p) {b : Fin p.M} (hb : b ∈ p.Ch) : s.keyProc (.inl b) r = none := by
  cases hx : s.keyProc (.inl b) r with
  | none => rfl
  | some x =>
    have := (h.keyProc hx).honest
    rw [(keyProc_mem hx).2.1] at this
    exact absurd hb this
/-- At a coin node, an echo passed after the last take, and the plan has taken what it needs. -/
theorem Shape.atCoin {S α : Type} {cap : ℕ} {need : ℕ → ℕ} {fin : α → Mark → Prop} {t : Tag} {k : Ext Fq → Plan κ S α}
    {V : List (Input κ)} (h : Shape cap need fin (.coin t k) (markOf V)) :
    need (sealedIn V) ≤ takesIn V ∧ ∃ U, U ++ [.echoed] <+: V ∧ takesIn U = takesIn V := by
  obtain ⟨h1, -, h3, h4⟩ := markOf_spec V
  exact ⟨h1 ▸ h3 ▸ h.2.1, h4 h.1⟩
theorem signAt_map_stable {y y' : Proc p p.κ} (g : Proc.Grows y y') (hn : y'.nonces = y.nonces) (hc : Counted y)
    {V : List (Input p.κ)} (hV : takesIn V ≤ takesIn y.view) :
    ((y'.signAt E ω V).map id fun _ => ()) = (y.signAt E ω V).map id fun _ => () := by
  obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := g.upd hn
  rw [signAt_stable E ω g hc hV]
theorem ListsTrue.congr {α : Type} {at' at'' : Fin p.M → Option (List (Input κ) → Plan κ Fq α)} {V : List (Input κ)}
    (h : ListsTrue at' V) (ha : ∀ b, b ∉ p.Ch → ∀ f' ∈ at'' b, ∃ f ∈ at' b, ∀ V₀, V₀ <+: V → f' V₀ = f V₀) : ListsTrue at'' V := by
  intro V₀ ps hV b hb f' hf'
  obtain ⟨f, hf, e⟩ := ha b hb f' hf'
  rw [e V₀ ((List.prefix_append _ _).trans hV)]
  exact h V₀ ps hV b hb f hf
theorem sentAfter_congr {α : Type} {at' at'' : Fin p.M → List (Input κ) → Plan κ Fq α} {V : List (Input κ)}
    (ha : ∀ b V', takesIn V' = takesIn V → at'' b V' = at' b V') : sentAfter at'' V = sentAfter at' V := by
  funext δ b
  unfold sentAfter
  rw [ha b _ (by simp [takesIn_snoc])]

/-- Luck in a signing batch stays. -/
theorem lucky_sign (h : Core E sl ω s) (h' : Core E sl ω s') (e : Extends s s') {rid : Rid p} {a : Fin p.M} {x : Proc p p.κ}
    {V : List (Input p.κ)} {r : Ext Fq} (hx : s.member rid a = some x) (hV : V ++ [.coin r] <+: x.view) :
    signTapes ω s' rid = signTapes ω s rid ∧
    (∀ b, b ∉ p.Ch → ∀ f' ∈ (s'.member rid b).map fun y V' => (y.signAt E ω V').map id fun _ => (),
      ∃ f ∈ (s.member rid b).map fun y V' => (y.signAt E ω V').map id fun _ => (), ∀ V₀, V₀ <+: V → f' V₀ = f V₀) ∧
    ∀ b V', takesIn V' = takesIn V → ((s'.member rid b).map fun y => (y.signAt E ω V').map id fun _ => ()).getD .stop =
      ((s.member rid b).map fun y => (y.signAt E ω V').map id fun _ => ()).getD .stop := by
  obtain ⟨t, k, hk⟩ := (h.memberView hx).coined V r hV
  obtain ⟨h2, U, hU, hUt⟩ := Shape.atCoin (hk ▸ shape_sign E ω x V)
  have all : ∀ b, b ∉ p.Ch → ∃ y y', s.member rid b = some y ∧ s'.member rid b = some y' ∧ Proc.Grows y y' ∧
      y'.nonces = y.nonces ∧ Counted y ∧ takesIn V ≤ takesIn y.view := fun b hb => by
    obtain ⟨y, hy, hUy, -⟩ := (h.said _ _ ((h.memberView hx).echoed U (hU.trans ((List.prefix_append _ _).trans hV)) b hb)).2
    obtain ⟨y', hy', g, hn⟩ := e.member hy
    exact ⟨y, y', hy, hy', g, hn, (h.member hy).counted, hUt ▸ takesIn_mono hUy⟩
  refine ⟨funext fun b => ?_, fun b hb f' hf' => ?_, fun b V' hV' => ?_⟩
  · unfold signTapes
    by_cases hb : b ∈ p.Ch
    · rw [h.member_none rid hb, h'.member_none rid hb]
    · obtain ⟨y, y', hy, hy', g, -, hc, ht⟩ := all b hb
      rw [hy, hy']
      simp only [Option.map_some, held_view_stable ω g hc _ (show 0 < takesIn y.view by omega),
        held_view_stable ω g hc _ (show 1 < takesIn y.view by omega)]
  · obtain ⟨y, y', hy, hy', g, hn, hc, ht⟩ := all b hb
    rw [hy'] at hf'
    obtain rfl := Option.some.inj hf'
    exact ⟨_, by rw [hy]; rfl, fun V₀ h₀ => signAt_map_stable g hn hc ((takesIn_mono h₀).trans ht)⟩
  · by_cases hb : b ∈ p.Ch
    · rw [h.member_none rid hb, h'.member_none rid hb]
    · obtain ⟨y, y', hy, hy', g, hn, hc, ht⟩ := all b hb
      rw [hy, hy']
      simp only [Option.map_some, signAt_map_stable g hn hc (hV'.le.trans ht)]

theorem sealedAt_count (V : List (Input 1)) : (V.inits.filterMap fun W => match W.getLast? with
    | some (.sealed ps) => some (W, ps) | _ => none).length = sealedIn V := by
  induction V using List.reverseRecOn with
  | nil => simp [sealedIn]
  | append_singleton V i ih =>
    rw [List.inits_append, List.filterMap_append, List.length_append, ih, sealedIn_snoc]
    cases i <;> simp
theorem sealedAt_some {V : List (Input 1)} {i : ℕ} {y : List (Input 1) × List Fq[X]} (h : sealedAt V i = some y) :
    i < sealedIn V := by
  rw [← sealedAt_count]
  exact (List.getElem?_eq_some_iff.1 h).1
theorem forms_view_stable {y y' : Proc p 1} (g : Proc.Grows y y') (hc : Counted y) (ht : 0 < takesIn y.view) :
    y'.forms sl ω y'.view = y.forms sl ω y.view := by
  rw [← forms_stable sl ω g hc le_rfl]
  have := takesIn_mono g.view
  unfold Proc.forms
  split
  · rw [if_pos ht, if_pos (ht.trans_le this)]
  · rfl
theorem held_of_lt {κ : ℕ} (y : Proc p κ) (d : Dealing p) {V W : List (Input κ)} {k : ℕ} (hV : k < takesIn V) (hW : k < takesIn W) :
    y.held ω d V k = y.held ω d W k := by
  unfold Proc.held
  split
  · rw [if_pos hV, if_pos hW]
  · rfl
/-- A helper whose key generation has not stopped at a view with five takes passed batch 1 at a prefix of it. -/
theorem batch1_passed {y : Proc p 1} {b : Fin p.M} (hp : y.party = .inl b) {U : List (Input 1)} (ht : 5 ≤ takesIn U)
    (hU : y.keyAt E sl ω U ≠ .stop) : ∃ W o, W <+: U ∧ (keyBatch1 ω y b W).run (W.drop 2) = .pass o := by
  unfold Proc.keyAt Proc.keyPlan at hU
  rw [hp] at hU
  dsimp only at hU
  unfold Key.plan at hU
  obtain ⟨U', rfl⟩ : ∃ U', U = .dealt :: .taken :: U' := by
    match U, hU, ht with
    | [], _, ht => simp [takesIn] at ht
    | [i], _, ht => cases i <;> simp [takesIn] at ht
    | i :: i' :: U', hU, _ =>
      cases i <;> try exact absurd (run_stop (i' :: U')) hU
      cases i' <;> first | exact ⟨U', rfl⟩ | exact absurd (run_stop U') hU
  have ht' : 4 ≤ takesIn U' := by
    have : takesIn (Input.dealt :: .taken :: U') = takesIn U' + 1 := by simp [takesIn]
    omega
  have sh : Shape 2 (fun _ => 2) (fun _ m => m.takes = 2) (keyBatch1 ω y b (.dealt :: .taken :: U')) ⟨0, 0, false, 0⟩ :=
    shape_batch (Key.geo p.M p.h) _ _ _ _ _ _ 0 false 0 (by omega) le_rfl fun _ => rfl
  rcases bind_run (keyBatch1 ω y b (.dealt :: .taken :: U')) _ U' hU with ⟨W₁, o, h1, h2⟩ | h
  · have hr := sh.run W₁
    rw [h2] at hr
    have h3 : takesIn W₁ = 2 := (markOf_spec W₁).1.symm.trans hr
    have h4 : takesIn (Input.dealt :: .taken :: W₁) = 3 := by rw [show 3 = takesIn W₁ + 1 by omega]; simp [takesIn]
    refine ⟨.dealt :: .taken :: W₁, o, List.cons_prefix_cons.2 ⟨rfl, List.cons_prefix_cons.2 ⟨rfl, h1⟩⟩, ?_⟩
    have e : keyBatch1 ω y b (.dealt :: .taken :: W₁) = keyBatch1 ω y b (.dealt :: .taken :: U') := by
      unfold keyBatch1
      rw [held_of_lt (W := .dealt :: .taken :: U') y _ (show 1 < _ by omega) (by omega),
        held_of_lt (W := .dealt :: .taken :: U') y _ (show 2 < _ by omega) (by omega)]
    rw [e]
    exact h2
  · have := sh.takes_le (Nat.zero_le _) U' h
    have h3 := (markOf_spec U').1
    unfold markOf at h3
    omega
end Luck

section Stays
variable {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s s' : State p L}
theorem batch1Out_stable (h : Core E sl ω s) (e : Extends s s') {r : Run p} {b : Fin p.M} {y : Proc p 1}
    (hy : s.keyProc (.inl b) r = some y) {U : List (Input 1)} (hU : U <+: y.view) (ht : 5 ≤ takesIn U)
    (hs : y.keyAt E sl ω U ≠ .stop) : batch1Out ω s' b r = batch1Out ω s b r := by
  obtain ⟨y', hy', g⟩ := e.keyProc hy
  obtain ⟨W, o, hW, ho⟩ := batch1_passed (keyProc_mem hy).2.1 ht hs
  have hsome : (lastOut (fun W => (keyBatch1 ω y b W).run (W.drop 2)) y.view).isSome := by
    unfold lastOut
    exact List.findSome?_isSome_iff.2 ⟨W, (List.mem_inits _ _).2 (hW.trans hU), by simp only [ho]; rfl⟩
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 hsome
  unfold batch1Out
  rw [hy, hy', Option.bind_some, Option.bind_some, ho', lastOut_stable ho' (fun W hW => ?_) g.view]
  rw [keyBatch1_stable ω g (h.keyProc hy).counted b (takesIn_mono hW)]

/-- Luck in key generation stays. -/
theorem lucky_key (h : Core E sl ω s) (h' : Core E sl ω s') (e : Extends s s') {r : Run p} {a : Fin p.M} {x : Proc p 1}
    {V : List (Input 1)} {c : Ext Fq} {tag : Tag} {k : Ext Fq → Plan 1 Fq (KeyOut p L sl)} (hx : s.keyProc (.inl a) r = some x)
    (hV : V ++ [.coin c] <+: x.view) (hk : x.keyAt E sl ω V = .coin tag k) :
    keyBad E sl ω s' r V tag = keyBad E sl ω s r V tag ∧
    ∀ b, b ∉ p.Ch → ∀ f' ∈ (s'.keyProc (.inl b) r).map fun y => y.keyAt E sl ω,
      ∃ f ∈ (s.keyProc (.inl b) r).map fun y => y.keyAt E sl ω, ∀ V₀, V₀ <+: V → f' V₀ = f V₀ := by
  obtain ⟨hn, U, hU, hUt⟩ := Shape.atCoin (hk ▸ shape_key E sl ω x V)
  have h3 : 3 ≤ takesIn V := le_trans (by unfold keyNeed; split_ifs <;> omega) hn
  have all : ∀ b, b ∉ p.Ch → ∃ y y', s.keyProc (.inl b) r = some y ∧ s'.keyProc (.inl b) r = some y' ∧ Proc.Grows y y' ∧
      Counted y ∧ takesIn V ≤ takesIn y.view ∧ U <+: y.view ∧ y.keyAt E sl ω U ≠ .stop := fun b hb => by
    obtain ⟨y, hy, hUy, k', hk'⟩ :=
      (h.said _ _ ((h.keyView hx).echoed U (hU.trans ((List.prefix_append _ _).trans hV)) b hb)).2
    obtain ⟨y', hy', g⟩ := e.keyProc hy
    exact ⟨y, y', hy, hy', g, (h.keyProc hy).counted, hUt ▸ takesIn_mono hUy, hUy, by rw [hk']; simp⟩
  have same : ∀ {β : Type} (f : Proc p 1 → β), (∀ y y', Proc.Grows y y' → Counted y → takesIn V ≤ takesIn y.view → f y' = f y) →
      ∀ b, (s'.keyProc (.inl b) r).map f = (s.keyProc (.inl b) r).map f := fun f hf b => by
    by_cases hb : b ∈ p.Ch
    · rw [h.keyProc_none r hb, h'.keyProc_none r hb]
    · obtain ⟨y, y', hy, hy', g, hc, ht, -⟩ := all b hb
      rw [hy, hy', Option.map_some, Option.map_some, hf y y' g hc ht]
  have hheld : ∀ i, i < takesIn V → ∀ b, (s'.keyProc (.inl b) r).map (fun y => (y.held ω (.inr ()) y.view i).1) =
      (s.keyProc (.inl b) r).map (fun y => (y.held ω (.inr ()) y.view i).1) := fun i hi =>
    same _ fun y y' g hc ht => by rw [held_view_stable ω g hc _ (hi.trans_le ht)]
  have hF := same (fun y => y.forms sl ω y.view) fun y y' g hc ht => forms_view_stable g hc (by omega)
  have hS : sentAfter (fun b V' => ((s'.keyProc (.inl b) r).map fun y => y.keyAt E sl ω V').getD .stop) V =
      sentAfter (fun b V' => ((s.keyProc (.inl b) r).map fun y => y.keyAt E sl ω V').getD .stop) V :=
    sentAfter_congr fun b V' hV' => by
      rw [same (fun y => y.keyAt E sl ω V') (fun y y' g hc ht => keyAt_stable E sl ω g hc (hV'.le.trans ht)) b]
  refine ⟨?_, fun b hb f' hf' => ?_⟩
  · unfold keyBad
    dsimp only
    simp only [hF, hS, hheld 1 (by omega), hheld 2 (by omega)]
    cases h1 : sealedAt V 1 with
    | none => cases sealedAt V 0 <;> rfl
    | some y₁ =>
      have h5 : 5 ≤ takesIn V := le_trans (by have := sealedAt_some h1; unfold keyNeed; split_ifs <;> omega) hn
      have hB : ∀ b, batch1Out ω s' b r = batch1Out ω s b r := fun b => by
        by_cases hb : b ∈ p.Ch
        · unfold batch1Out
          rw [h.keyProc_none r hb, h'.keyProc_none r hb]
        · obtain ⟨y, -, hy, -, -, -, -, hUy, hs⟩ := all b hb
          exact batch1Out_stable h e hy hUy (hUt ▸ h5) hs
      simp only [hB, hheld 3 (by omega), hheld 4 (by omega)]
  · obtain ⟨y, y', hy, hy', g, hc, ht, -⟩ := all b hb
    rw [hy'] at hf'
    obtain rfl := Option.some.inj hf'
    exact ⟨_, by rw [hy]; rfl, fun V₀ h₀ => keyAt_stable E sl ω g hc ((takesIn_mono h₀).trans ht)⟩

/-- Luck stays when a state that meets `Core` extends to one that meets it. -/
theorem Lucky.stays (h : Core E sl ω s) (h' : Core E sl ω s') (e : Extends s s') (hl : Lucky E sl ω s) : Lucky E sl ω s' := by
  rcases hl with ⟨rid, a, x, V, r, ha, hx, hV, hT, hb⟩ | ⟨r, a, x, V, c, tag, k, ha, hx, hV, hk, hT, hb⟩
  · obtain ⟨e1, e2, e3⟩ := lucky_sign h h' e hx hV
    obtain ⟨x', hx', g, hn⟩ := e.member hx
    have hc := (h.member hx).counted
    have hVx : takesIn V ≤ takesIn x.view := takesIn_mono ((List.prefix_append _ _).trans hV)
    obtain ⟨dn, cn, tn, gt, vw, hh, rfl⟩ := g.upd hn
    refine Or.inl ⟨rid, a, _, V, r, ha, hx', hV.trans g.view, hT.congr e2, ?_⟩
    dsimp only at hb ⊢
    rw [e1, sentAfter_congr e3, signAt_stable E ω g hc hVx]
    exact hb
  · obtain ⟨e1, e2⟩ := lucky_key h h' e hx hV hk
    obtain ⟨x', hx', g⟩ := e.keyProc hx
    exact Or.inr ⟨r, a, x', V, c, tag, k, ha, hx', hV.trans g.view,
      (keyAt_stable E sl ω g (h.keyProc hx).counted (takesIn_mono ((List.prefix_append _ _).trans hV))).trans hk,
      hT.congr e2, e1 ▸ hb⟩
end Stays

/-- **Growth and the facts with no algebra.** -/
theorem reaches : Reaches := fun _ _ sl H E ω _ =>
  ⟨fun _ _ hs hl => ⟨Later.extends H E sl ω hl,
      Lucky.stays (Reached.core hs) (Reached.core (Relation.ReflTransGen.trans hs hl)) (Later.extends H E sl ω hl)⟩,
    fun _ hs => Reached.basic hs⟩
end GyreHelped.Engine
