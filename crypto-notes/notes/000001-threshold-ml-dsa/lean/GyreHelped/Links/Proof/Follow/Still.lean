import GyreHelped.Links.Proof.Follow.Calc
import Common.Tools.Coupled
/-! # Code that draws nothing is a function on whole tables -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {Z Q Q' α β σ : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type}

/-- The program draws nothing, and each of its calls meets `ok`. -/
def Still (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => ok x ∧ ∀ r, Still ok (k r)
namespace Still
variable {ok : Q → Prop} {ok' : Q' → Prop}
theorem pure (a : α) : Still ok (pure a : Prog Q R α) := trivial
theorem call {x : Q} (h : ok x) : Still ok (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Still ok c) (hf : ∀ a, Still ok (f a)) : Still ok (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact h
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem mono {ok₁ : Q → Prop} {c : Prog Q R α} (h : Still ok c) (i : ∀ x, ok x → ok₁ x) : Still ok₁ c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih => exact ⟨i x h.1, fun r => ih r (h.2 r)⟩
theorem calls {o : Q → Bool} {c : Prog Q R α} (h : Still ok c) (i : ∀ x, ok x → o x = false) : c.Calls o 0 := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact False.elim h
  | ask x k ih => exact ⟨by simp [i x h.1], fun r => by rw [Nat.zero_sub]; exact ih r (h.2 r)⟩
theorem map {c : Prog Q R α} (f : α → β) (h : Still ok c) : Still ok (f <$> c) := h.bind fun _ => trivial
theorem ite {a : Prop} [Decidable a] {c d : Prog Q R α} (h : Still ok c) (h' : Still ok d) : Still ok (if a then c else d) := by
  split <;> assumption
theorem elim {o : Option β} {c : Prog Q R α} {f : β → Prog Q R α} (h : Still ok c) (hf : ∀ b, Still ok (f b)) :
    Still ok (o.elim c f) := by cases o; exacts [h, hf _]
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Still ok (f i)) : Still ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem eachOf {ι : Type} [Fintype ι] {f : ι → Prog Q R α} (h : ∀ i, Still ok (f i)) : Still ok (eachOf f) :=
  map _ (each fun _ => h _)
theorem mapM {f : β → Prog Q R α} (h : ∀ b, Still ok (f b)) (l : List β) : Still ok (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => trivial
theorem via {c : Prog Q R α} (h : Still ok c) {k : (x : Q) → Prog Q' R' (R x)} (hk : ∀ x, ok x → Still ok' (k x)) :
    Still ok' (c.via k) := by
  induction c with
  | ret a => trivial
  | draw l f ih => exact h
  | ask x f ih => exact (hk x h.1).bind fun r => ih r (h.2 r)
theorem serve {c : Prog Q R α} (h : Still ok c) {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, ok x → Still ok' (k x s))
    (s : σ) : Still ok' (c.serve k s) := by
  induction c generalizing s with
  | ret a => trivial
  | draw l f ih => exact h
  | ask x f ih => exact (hk x s h.1).bind fun r => ih r.1 (h.2 r.1) r.2
theorem digest (H : Bytes → Out) (k : PK) (m : Bytes) : Still ok (digest (fun x => (Pure.pure (H x) : Prog Q R Out)) k m) := trivial
end Still
theorem fixed_seq (g : (z : Z) → V z) (c : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (c >>= f) = (fixed g c).bind fun a => fixed g (f a) := by
  induction c with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_map' (g : (z : Z) → V z) (c : Prog Z V α) (f : α → β) : fixed g (f <$> c) = (fixed g c).map f := fixed_seq ..
theorem fixed_still (g : (z : Z) → V z) {ok} {c : Prog Z V α} (h : Still ok c) : fixed g c = .pure (eval g c) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact False.elim h
  | ask x k ih => exact ih _ (h.2 _)
theorem fixed_served (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (c : Prog Q R α) (s : σ) :
    fixed g (c.serve h s) = lawWith (fun x s => fixed g (h x s)) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_seq ..).trans (congrArg _ (funext fun r => ih r.1 r.2))

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}
/-- The calls but the first two steps of the links. -/
def Call.Firm : Call p L κ → Prop | .inl (.first ..) | .inl (.second ..) => False | _ => True
theorem still_ideal {S : ℕ} (z : Seeds p L κ S) (x : (net p L).Ask κ) (hx : Call.Firm (.inl x)) (b) :
    Still (fun _ => True) (Net.ideal z x b) := by
  have pu (w) : Still (fun _ => True) (Net.pub (N := net p L) (κ := κ) w) := Still.call trivial
  have pr (w) : Still (fun _ => True) (Net.priv (N := net p L) (κ := κ) w) := Still.call trivial
  cases x with
  | first => exact hx.elim
  | second => exact hx.elim
  | third r a cts tags =>
    simp only [Net.ideal]
    split
    · refine Still.bind (Still.eachOf fun _ => .ite (.map _ (.ite (.ite (.map _ (pr _)) trivial) (.map _ (pu _)))) trivial) fun _ => ?_
      exact .ite (Still.bind (Still.eachOf fun _ => .ite (.map _ (.ite trivial (.ite (pr _) (pu _)))) trivial) fun _ => trivial) trivial
    · trivial
  | raw w => exact .map _ (pu _)
  | use => exact .elim trivial fun _ => .ite (.ite (.map _ (pr _)) (.map _ (pr _))) (.map _ (.ite (pu _) (pu _)))
  | tag => exact .elim trivial fun _ => .ite (.map _ (pr _)) (.map _ (pu _))
  | test => exact .ite (Still.bind (Still.eachOf fun _ => .ite (.elim trivial fun _ => .ite (.ite (pr _) trivial) (pu _)) trivial)
      fun _ => trivial) trivial
  | nonce => exact .ite (.map _ (pr _)) trivial
theorem still_down (ω : Table p L) (x : Far p L κ) : Still (fun _ => True) (down ω x) := by
  rcases x with x | x
  · exact Still.call trivial
  · cases x <;> first | trivial | exact Still.call trivial | exact .map _ (Still.call trivial)
theorem still_hostA (cap : Cap p) {S : ℕ} (z : Seeds p L κ S) (x : Call p L κ) (hx : x.Firm) (u) : Still (fun _ => True) (hostA cap z x u) := by
  have w (y) (s : Ghost p L κ) (_ : True) : Still (fun _ => True) (watch cap y s) := .map _ (Still.call trivial)
  rcases x with x | x | x
  · refine .map _ (Still.serve (ok := fun _ => True) (c := host₂ z (.inl x) u.1) ?_ w _)
    exact (still_ideal z x hx _).via fun _ _ => Still.call trivial
  · exact .map _ (Still.serve (ok := fun _ => True) (.map _ (Still.call trivial)) w _)
  · trivial

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
theorem still_shareOf (a : Name p) (j named) : Still (fun _ => True) (shareOf (Q := Empty) (R := fun _ => Unit) (L := L) a j named) := by
  unfold shareOf
  exact Still.bind (Still.each fun _ => .ite (.ite (.pure _) (Still.call trivial)) (.pure _)) fun _ => .pure _
theorem still_stepPlan {k : ℕ} {γ : Type} (mk : Marks p k) (j cv sent) (c : Plan k Fq γ) (mv : Engine.Move p L) (x said) :
    Still (fun _ => True) (stepPlan (Q := Empty) (R := fun _ => Unit) mk j cv sent c mv x said) := by
  unfold stepPlan
  refine .ite (.pure _) ?_
  split <;> first | trivial | exact .map _ (Still.call trivial)
theorem still_procStep (ω : Table p L) (plant) (mv n s) :
    Still (fun _ => True) (Engine.procStep (Q := Empty) (R := fun _ => Unit) E sl plant ω mv n s) := by
  unfold Engine.procStep
  repeat' split
  all_goals first | trivial | exact .map _ (still_stepPlan ..)
theorem still_oracleOf (x : Empty ⊕ Oracle p L) (_ : True) : Still (fun _ => True) (oracleOf (κ := κ) x) := by
  rcases x with e | x
  · exact e.elim
  · cases x <;> first | exact Still.call trivial | exact .map _ (Still.call trivial)
theorem still_answerD (ω : Table p L) (mv s) : Still (fun _ => True) (answerD (κ := κ) H E sl ω mv s) := by
  have a (y : Oracle p L) : Still (fun _ => True) (Engine.ask (Q := Empty) (R := fun _ => Unit) y) := Still.call trivial
  cases mv
  case round3 =>
    simp only [answerD]
    split
    · refine .ite (Still.bind (.digest ..) fun _ => .ite ?_ (.pure _)) (.pure _)
      exact (Still.call trivial).bind fun _ => (Still.call trivial).bind fun _ => (still_oracleOf _ trivial).bind fun _ =>
        ((still_shareOf ..).via still_oracleOf).bind fun _ => .pure _
    · trivial
  all_goals
    refine Still.via (ok := fun _ => True) ?_ still_oracleOf
    simp only [answer, Engine.answerWith]
  all_goals repeat' first
    | exact Still.pure _ | exact a _ | exact Still.digest .. | exact still_shareOf .. | exact still_procStep ..
    | refine Still.map _ ?_ | refine Still.each fun _ => ?_ | refine Still.mapM (fun _ => ?_) _
    | refine Still.bind ?_ fun _ => ?_ | split | dsimp only
theorem still_hear (cap : Cap p) (c : Core p) (x : Signal p L) : Still (fun _ => True) (hear (κ := κ) cap c x) := by
  have m (y : Engine.Move p L) : Still (fun _ => True) (move (κ := κ) y) := Still.call trivial
  cases x <;> simp only [hear, done]
  all_goals repeat' split
  all_goals first
    | trivial | exact m _ | exact .map _ (m _) | exact .elim (.pure _) fun _ => m _ | exact .elim (.pure _) fun _ => .map _ (m _)
theorem still_hostI (cap : Cap p) {S : ℕ} (z : Seeds p L κ S) (ω : Table p L) (x : Call p L κ) (hx : x.Firm) (u) :
    Still (fun _ => True) (hostI cap H E sl z ω x u) := by
  refine .map _ (Still.serve (ok := fun _ => True) ?_ (fun y s _ => ?_) _)
  · rcases x with x | x | x
    · exact .map _ ((still_ideal z x hx _).via fun _ _ => Still.call trivial)
    · refine .map _ ?_
      cases x
      · exact .map _ (Still.call trivial)
      all_goals exact .map _ (.elim (Still.call trivial) fun _ => Still.call trivial)
    · exact .map _ (still_hear ..)
  · cases y
    · exact still_answerD ..
    · exact .map _ (Still.call trivial)

/-! ## The parties' code -/
/-- The calls but the three steps of the links. -/
def Call.Plain : Call p L κ → Prop | .inl (.first ..) | .inl (.second ..) | .inl (.third ..) => False | _ => True
variable (sees : Role p → Prop) (cap : ℕ)
theorem still_ask (x : In p L) : Still Call.Plain (ask (κ := κ) x) := Still.call trivial
theorem still_signal (x : Signal p L) : Still Call.Plain (signal (κ := κ) x) := Still.call trivial
theorem still_use (r a b o y) : Still Call.Plain (use (p := p) (L := L) (κ := κ) r a b o y) := Still.call trivial
theorem still_tag (r a b y) : Still Call.Plain (tag (p := p) (L := L) (κ := κ) r a b y) := Still.call trivial
theorem still_tested (r a y τ) : Still Call.Plain (tested (p := p) (L := L) (κ := κ) r a y τ) :=
  .map _ (.each fun _ => .ite (.pure _) (Still.call trivial))
theorem still_streams (r rid k a o) : Still Call.Plain (streams (p := p) (L := L) (κ := κ) sees r rid k a o) := by
  unfold streams
  split
  · refine .eachOf fun _ => .ite ?_ (.pure _)
    split <;> exact .map _ (still_use ..)
  · trivial
theorem still_prepare {k : ℕ} (x : Proc p L k) (d) : Still Call.Plain (prepare (κ := κ) sees x d) := by
  unfold prepare
  repeat' first
    | exact Still.pure _ | exact still_ask _ | exact still_signal _ | exact still_use .. | exact still_tag .. | exact still_streams ..
    | refine Still.map _ ?_ | refine Still.each fun _ => ?_ | refine Still.eachOf fun _ => ?_ | refine Still.mapM (fun _ => ?_) _
    | refine Still.bind ?_ fun _ => ?_ | split | dsimp only
theorem still_stepProc {k : ℕ} {γ : Type} (n j node echo sent last) (c : Plan k Fq γ) (st) (x : Proc p L k) :
    Still Call.Plain (stepProc (κ := κ) sees n j node echo sent last c st x) := by
  unfold stepProc hash
  repeat' first
    | exact Still.pure _ | exact still_ask _ | exact still_signal _ | exact still_use .. | exact still_tag .. | exact still_prepare .. | exact still_tested ..
    | refine Still.map _ ?_ | refine Still.each fun _ => ?_ | refine Still.eachOf fun _ => ?_ | refine Still.mapM (fun _ => ?_) _
    | refine Still.bind ?_ fun _ => ?_ | split | dsimp only
theorem still_pad {Γ : Type} [AddCommGroup Γ] (j S) (read : Fin p.N → Bool → Code p L κ Γ) (h : ∀ i o, Still Call.Plain (read i o)) :
    Still Call.Plain (pad sees j S read) := .map _ (.each fun _ => .ite (.ite (h ..) (.map _ (h ..))) (.pure _))
/-- The moves but the first two steps of the links. -/
def Move.Firm : Move p L κ → Prop | .first .. | .second .. => False | _ => True
theorem still_plain (mv : Move p L κ) (hm : mv.Firm) (ht : ∀ x r c t, mv ≠ .third x r c t) (s) :
    Still Call.Plain (answerWith sees cap H E sl mv s) := by
  cases mv <;> simp only [answerWith, procStep, hash]
  case first => exact hm.elim
  case second => exact hm.elim
  case third => exact (ht _ _ _ _ rfl).elim
  all_goals repeat' first
    | exact Still.pure _ | exact still_ask _ | exact still_signal _ | exact still_use .. | exact still_tag .. | exact still_prepare .. | exact still_tested ..
    | exact still_streams .. | exact still_stepProc .. | exact Still.call trivial | with_reducible_and_instances exact Still.digest ..
    | exact still_pad _ _ _ _ fun _ _ => still_use ..
    | refine Still.map _ ?_ | refine Still.each fun _ => ?_ | refine Still.eachOf fun _ => ?_ | refine Still.mapM (fun _ => ?_) _
    | refine Still.bind ?_ fun _ => ?_ | split | dsimp only
theorem still_answer (mv : Move p L κ) (hm : mv.Firm) (s) : Still Call.Firm (answerWith sees cap H E sl mv s) := by
  by_cases ht : ∃ x r c t, mv = .third x r c t
  · obtain ⟨x, r, c, t, rfl⟩ := ht
    exact .ite (Still.bind (Still.call trivial) fun _ => .ite (Still.bind (Still.call trivial) fun _ =>
      Still.bind (Still.call trivial) fun _ => .pure _) (.pure _)) (.pure _)
  · refine (still_plain H E sl sees cap mv hm (fun x r c t e => ht ⟨x, r, c, t, e⟩) s).mono fun x h => ?_
    rcases x with x | x
    · cases x <;> first | exact h | trivial
    · trivial
end GyreHelped.Links
