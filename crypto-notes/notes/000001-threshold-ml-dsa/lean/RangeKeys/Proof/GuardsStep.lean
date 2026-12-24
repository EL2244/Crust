import RangeKeys.Proof.GuardsSpy
/-! # On a fixed table, the guard changes a step only at a clash -/
noncomputable section
namespace RangeKeys.Guard
open Common Common.Hop ShortLived Classical Finset Function Clash
variable {G : Setting} {α β : Type} (g : (z : Cell G) → Cell.Ans G z) {a : Rho × Mat} {s : State G} {κ : Fin G.U} {l : Party G}

def hashOf (x : Bytes) : Out := g (.inl x)
def sealOf (e : Label G) : Dig × Cover G := g (.inr (.sealed e))
def muOf (pk msg : Bytes) : Bytes := take 64 (hashOf g (take 64 (hashOf g pk) ++ msg))
/-- The digests that a process took from honest dealers and the digests of its requests are those of the table. -/
structure Tied (a : Rho × Mat) (κ : Fin G.U) (p : Process G) : Prop where
  got : ∀ i cm, i ∉ G.C → p.got i = some cm → ∀ b, cm b = (sealOf g (κ, i, b)).1
  req : ∀ v r t, p.req v = some r → p.t = some t → r.mu = muOf g (PK.of a t).encode r.msg
def AllTied (a : Rho × Mat) (s : State G) : Prop := ∀ κ l, Tied g a κ (s.proc κ l)
def trueN : (y : Need G) → y.Ans → Prop | .hash x, o => o = hashOf g x | .sealed e, o => o = sealOf g e | _, _ => True
def trueA : (y : Need G ⊕ Party G × Bytes) → Below G y → Prop | .inl y, o => trueN g y o | .inr _, _ => True
variable {g}
theorem AllTied.put (h : AllTied g a s) {p : Process G} (hp : Tied g a κ p) : AllTied g a (s.put κ l p) := fun κ' l' => by
  rw [put_proc]; split
  · rename_i e; rw [e.1]; exact hp
  · exact h κ' l'
theorem act_tied (hI : Inv a s) (h : AllTied g a s) (x : Ask G) : On (trueN g) (fun r => AllTied g a r.2) (act s κ l a x) := by
  have o := h κ l
  cases x with
  | deal =>
    simp only [act]; split
    · exact h
    · exact On.any _ fun _ => On.any _ fun _ => h
  | take i =>
    simp only [act]; split
    · refine (On.each fun b => On.call (ok := trueN g) (Need.sealed (κ, i, b))).seq fun v hv => h.put ⟨fun j cm hj e b => ?_, o.req⟩
      by_cases c : j = i
      · subst c
        have : (fun b => (v b).1) = cm := by simpa using e
        rw [← this]; exact congrArg Prod.fst (hv b)
      · exact o.got j cm hj (by simpa [c] using e) b
    · exact h
  | give i cm =>
    simp only [act]; show AllTied _ _ _; split
    · rename_i c
      exact h.put ⟨fun j cm hj e b => o.got j cm hj ((update_of_ne (by rintro rfl; exact hj c.1) _ _).symm.trans e) b, o.req⟩
    · exact h
  | echoDeal d =>
    simp only [act]; show AllTied _ _ _; split
    · exact h.put ⟨o.got, o.req⟩
    · exact h
  | spares =>
    simp only [act]; split
    · split
      · exact On.any _ fun _ => h
      · exact h
    · exact h
  | echoPlan π =>
    simp only [act]; show AllTied _ _ _; split
    · exact h.put ⟨o.got, o.req⟩
    · exact h
  | openKey =>
    simp only [act]; split
    · split
      · exact On.any _ fun _ => h
      · exact h
    · exact h
  | vouch ops terms =>
    simp only [act]; split
    · split
      · rename_i c
        refine On.any _ fun y => ?_
        cases y with
        | none => exact h
        | some pad => exact h.put ⟨o.got, fun v r t e _ => absurd c.2 ((hI.proc κ l).req v (e.trans_ne (Option.some_ne_none _))).1⟩
      · exact h
    · exact h
  | request v msg sum =>
    simp only [act]; split
    · split
      · rename_i π t _ ht _
        intro o1 e1 o2 e2
        refine h.put ⟨o.got, fun u r t' e e' => ?_⟩
        by_cases c : u = v
        · subst c
          obtain rfl : t = t' := Option.some.inj (ht.symm.trans e')
          obtain rfl : _ = r := by simpa using e
          simp only [trueN] at e1 e2
          rw [muOf, ← e1, ← e2]
        · exact o.req u r t' (by simpa [c] using e) e'
      · exact h
    · exact h
  | «open» v =>
    simp only [act]; split
    · split
      · exact On.any _ fun _ => h
      · exact h
    · exact h
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact .of_leaves (leaves_mono (respond_state ..) fun r hr => hr ▸ h)
        | none =>
          refine On.any _ fun y => ?_
          cases y with
          | none => exact h
          | some pad =>
            refine On.any _ fun c => ?_
            split
            · exact .of_leaves (leaves_mono (respond_state ..) fun r hr => hr ▸ h.put ⟨o.got, o.req⟩)
            · exact h
      · exact h
    · exact h
theorem host_tied (hI : Inv a s) (h : AllTied g a s) (x : Move G) :
    On (trueA g) (fun r => Inv a r.2 ∧ AllTied g a r.2) (host a x s) := by
  refine (On.of_leaves (leaves_mono (host_inv x hI) fun _ => And.left)).and ?_
  cases x with
  | hash y => exact On.any _ fun _ => h
  | commit e op => exact On.any _ fun _ => h
  | ask κ l x =>
    simp only [host]; split
    · exact h
    · exact (act_tied hI h x).via fun y => On.call (ok := trueA g) (Sum.inl y)
  | sign i m =>
    simp only [host]; split
    · exact On.any _ fun _ => h
    · exact h

/-! ## Tests -/
variable (E : Fin G.f ↪ Party G) (A : Mat) (k : Pairs G) (u : Shown G)
/-- A step, run under a way to meet needs. -/
def runStep (M : Ideal G) (p : Step G α) : Prog (Cell G) (Cell.Ans G) (α × Shown G) :=
  raise ((p.via fun y => (call (Sum.inl y) : Prog _ (Below G) _)).serve (meetAll cellH M A k) u)
def padsOf (π : Plan G) (w : Option ℕ) (o : Fin G.D → Option (Dig × Cover G)) : Option (Cover G) :=
  if ∀ i, (o i).map (·.1) = some (π.deal.cm (π.place w i).1 (π.place w i).2) then some (∑ i, (o i).elim 0 (·.2)) else none
theorem runStep_pads {M : Ideal G} {T : Label G → Op → Under Nothing (Cell.Ans G) (Option (Dig × Cover G))}
    (hM : ∀ e op, M A (.test e op) u = (·, u) <$> T e op) (π : Plan G) (w ops) (f : Option (Cover G) → Step G α) :
    runStep A k u M (pads κ π w ops >>= f) =
      (each G.D fun i => raise (T (κ, π.place w i) (ops i))) >>= fun o => runStep A k u M (f (padsOf π w o)) := by
  unfold runStep pads
  simp only [Common.via_bind, via_each, via_call, serve_seq]
  rw [serve_each_still (t := fun i => T (κ, π.place w i) (ops i)) fun i => by rw [serve_call]; exact hM _ _]
  simp only [bind_map_left, raise_bind]
  rw [raise, via_each, LawfulMonad.bind_assoc]; rfl
def isTestN (y : Need G) : Bool := isTest (.inl y)
theorem calls_inl {p : Step G α} (h : p.Calls isTestN 0) :
    (p.via fun y => (call (Sum.inl y) : Prog _ (Below G) _)).Calls isTest 0 := by
  simpa using Prog.Calls.via (k := 1) (o' := isTest) (fun y => by simpa [isTestN] using Prog.Calls.call _) h
theorem meetAll_plain {y} (h : isTest y = false) : meetAll cellH (meetI E false) A k y = meetAll cellH (meetI E true) A k y := by
  rcases y with y | y
  · funext u; simp only [meetAll, meetI_plain E _ A h]
  · rfl
theorem runStep_plain {p : Step G α} (h : p.Calls isTestN 0) : runStep A k u (meetI E false) p = runStep A k u (meetI E true) p :=
  congrArg raise (serve_unmarked (fun _ => meetAll_plain E A k) (calls_inl h) u)
variable (g) in
/-- The guard does not change the step, or the step logs a clash. -/
def Split (p : Step G α) : Prop := fixed g (runStep A k u (meetI E false) p) = fixed g (runStep A k u (meetI E true) p) ∨
  Hits g watched marked (runStep A k u (meetS E) p)
theorem Split.plain {p : Step G α} (h : p.Calls isTestN 0) : Split g E A k u p := .inl (by rw [runStep_plain E A k u h])
theorem noDraw_raise {p : Under Nothing (Cell.Ans G) α} (h : NoDraw p) : NoDraw (raise p) :=
  noDraw_via h fun | .inl e => e.elim | .inr z => noDraw_call z
theorem noDraw_answerAt (e op) : NoDraw (answerAt (R' := Nothing) u e op) := by
  unfold answerAt; split
  · exact noDraw_map _ (noDraw_call _)
  · exact noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_call _)
theorem Split.pads (π : Plan G) (w ops) {f : Option (Cover G) → Step G α} (hf : ∀ o, (f o).Calls isTestN 0)
    (cm : ∀ i, (π.place w i).1 ∉ G.C → π.deal.cm (π.place w i).1 (π.place w i).2 = (sealOf g (κ, π.place w i)).1) :
    Split g E A k u (pads κ π w ops >>= f) := by
  unfold Split
  rw [runStep_pads A k u (meetI_test E A · · u), runStep_pads A k u (meetG_test E A · · u), runStep_pads A k u (meetS_test E A · · u),
    fixed_bind, fixed_bind, fixed_eval g (noDraw_each fun i => noDraw_raise (noDraw_map _ (noDraw_answerAt u _ _))),
    fixed_eval g (noDraw_each fun i => noDraw_raise (by
      split
      · exact noDraw_map _ (noDraw_answerAt u _ _)
      · trivial)), PMF.pure_bind, PMF.pure_bind, eval_each, eval_each, runStep_plain E A k u (hf _)]
  by_cases pass : ∀ i, (eval g (raise (answerAt u (κ, π.place w i) (ops i)))).1 = π.deal.cm (π.place w i).1 (π.place w i).2
  · by_cases all : ∀ i, (π.place w i).1 ∈ G.C ∨ (u (κ, π.place w i)).map (·.1) = some (ops i)
    · exact .inl (by simp only [all, if_true])
    · obtain ⟨i, hi⟩ := not_forall.1 all
      rw [not_or] at hi
      have no : (u (κ, π.place w i)).filter (·.1 = ops i) = none := by
        rw [Option.filter_eq_none_iff]; intro y hy; simpa [hy] using hi.2
      refine .inr (Hits.seq (Hits.of_asked (z := .inr (.cm (κ, π.place w i) (ops i))) (z' := .inr (.sealed (κ, π.place w i)))
        (noDraw_each fun i => noDraw_raise (noDraw_map _ (noDraw_bind (noDraw_call _) fun _ => noDraw_answerAt u _ _)))
        (asked_each i ?_) (asked_each i ?_) rfl rfl (by simp) ?_) _)
      · rw [raise_map, asked_map, raise_bind, asked_bind, answerAt, no]; exact List.mem_append_left _ (by simp [raise, cell])
      · rw [raise_map, asked_map, raise_bind, asked_bind]; exact List.mem_append_right _ (by simp [raise])
      · have := (pass i).trans (cm i hi.1)
        rw [answerAt, no] at this
        exact congrArg List.ofFn this
  · obtain ⟨i, hi⟩ := not_forall.1 pass
    refine .inl ?_
    rw [padsOf, padsOf, if_neg fun c => hi (by simpa [raise_map] using c i), if_neg fun c => hi ?_]
    have := c i
    split at this
    · simpa [raise_map] using this
    · simp [raise] at this
theorem seq0 {p : Step G α} {f : α → Step G β} (h : p.Calls isTestN 0) (h' : ∀ x, (f x).Calls isTestN 0) :
    (p >>= f).Calls isTestN 0 := h.bind h'
theorem each0 {n : ℕ} {f : Fin n → Step G α} (h : ∀ i, (f i).Calls isTestN 0) : (each n f).Calls isTestN 0 := Prog.Calls.each h
theorem respond_plain (s : State G) (κ l π v c) : (respond s κ l π v c).Calls isTestN 0 := by
  unfold respond; split
  · exact (Prog.Calls.call_zero rfl 0).map
  · trivial
theorem place_counted {π : Plan G} (h : π.Ok) (w i) : (π.place w i).1 ∈ π.deal.counted := by
  cases w with
  | none => obtain ⟨j, hj⟩ := h.2 i; simpa [Plan.place, ← hj] using h.1 j
  | some v => exact h.1 _
theorem act_split (hI : Inv a s) (h : AllTied g a s) (x : Ask G) : Split g E A k u (act s κ l a x) := by
  have cm (π : Plan G) (e : (s.proc κ l).plan = some π) (w i) (hi : (π.place w i).1 ∉ G.C) :
      π.deal.cm (π.place w i).1 (π.place w i).2 = (sealOf g (κ, π.place w i)).1 :=
    let y := hI.plan_ok e
    (h κ l).got _ _ hi (((hI.proc κ l).deal _ y.2.2.2.1).2.2 _ (place_counted y.2.1 w i)) _
  have two (x : Bytes) (y : Out → Bytes) {γ : Type} (z : Out → Out → γ) :
      (needHash x >>= fun o => needHash (y o) >>= fun o' => pure (z o o') : Step G γ).Calls isTestN 0 :=
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  cases x with
  | vouch ops terms =>
    simp only [act]; split
    · split
      · rename_i e _; exact .pads E A k u _ _ _ (fun _ => trivial) (cm _ e none)
      · exact .plain E A k u trivial
    · exact .plain E A k u trivial
  | answer v ops =>
    simp only [act]; split
    · split
      · rename_i e _ _
        cases (s.proc κ l).known v with
        | some c => exact .plain E A k u (respond_plain ..)
        | none =>
          refine .pads E A k u _ _ _ (fun o => ?_) (cm _ e (some v))
          cases o with
          | none => trivial
          | some pad => exact seq0 (two ..) fun _ => Prog.Calls.ite (respond_plain ..) (Prog.Calls.pure _ 0)
      · exact .plain E A k u trivial
    · exact .plain E A k u trivial
  | deal =>
    exact .plain E A k u (Prog.Calls.ite trivial (seq0 (each0 fun _ => Prog.Calls.call_zero rfl 0)
      fun _ => seq0 (each0 fun _ => Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ 0))
  | take i =>
    exact .plain E A k u (Prog.Calls.ite (seq0 (each0 fun _ => Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ 0) trivial)
  | give i cm => exact .plain E A k u trivial
  | echoDeal d => exact .plain E A k u trivial
  | echoPlan π => exact .plain E A k u trivial
  | spares =>
    refine .plain E A k u ?_
    simp only [act]; split
    · exact Prog.Calls.ite (seq0 (each0 fun _ => each0 fun _ =>
        Prog.Calls.ite (Prog.Calls.call_zero rfl 0) (Prog.Calls.pure _ 0)) fun _ => Prog.Calls.pure _ 0) trivial
    · trivial
  | openKey =>
    refine .plain E A k u ?_
    simp only [act]; split
    · exact Prog.Calls.ite (Prog.Calls.call_zero rfl 0).map trivial
    · trivial
  | request v msg sum =>
    refine .plain E A k u ?_
    simp only [act]; split
    · exact Prog.Calls.ite (Prog.Calls.bind (two ..) fun _ => Prog.Calls.pure _ 0) trivial
    · trivial
  | «open» v =>
    refine .plain E A k u ?_
    simp only [act]; split
    · exact Prog.Calls.ite (Prog.Calls.call_zero rfl 0).map trivial
    · trivial
end RangeKeys.Guard
