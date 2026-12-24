import Model.RO.Stmt2
/-! The ideal store neither reads nor changes the table of early tests. -/
namespace E2E.RO.ISt
open MM Fields Classical Skel Skel.Prog E2E
variable {K : Kem1} {α β : Type}

abbrev ET (K : Kem1) := Table (KN K × KCall K) Big
def setE (s : ISt K) (e : ET K) : ISt K := { s with early := e }
section
variable (s : ISt K) (e : ET K)
theorem e_ro : (s.setE e).ro = s.ro := rfl
theorem e_encs : (s.setE e).encs = s.encs := rfl
theorem e_made : (s.setE e).made = s.made := rfl
theorem e_priv : (s.setE e).priv = s.priv := rfl
theorem e_pend : (s.setE e).pend = s.pend := rfl
theorem e_name : (s.setE e).name = s.name := rfl
theorem e_bytes : (s.setE e).bytes = s.bytes := rfl
theorem e_owner : (s.setE e).owner = s.owner := rfl
theorem e_oldest : (s.setE e).oldest = s.oldest := rfl
theorem e_waiting : (s.setE e).waiting = s.waiting := rfl
end

variable {φ : β → α} {e : ET K}
theorem fail_e : (Prog.fail : KP K α) = (Prog.fail : KP K β).map φ := congrArg (Prog.coin _) (funext fun b => b.elim)
theorem coin_e {γ : Type} (d : Dist γ) {f : γ → KP K α} {g : γ → KP K β} (h : ∀ b, f b = (g b).map φ) :
    Prog.coin d f = (Prog.coin d g).map φ := congrArg (Prog.coin d) (funext h)
theorem ask_e (q) {f : _ → KP K α} {g : _ → KP K β} (h : ∀ b, f b = (g b).map φ) :
    Prog.ask q f = (Prog.ask q g).map φ := congrArg (Prog.ask q) (funext h)
theorem ite_e {p : Prop} {i : Decidable p} {a b : KP K α} {c d : KP K β} (h1 : a = c.map φ) (h2 : b = d.map φ) :
    @ite _ p i a b = (@ite _ p i c d).map φ := by split <;> assumption
section
variable {f : ISt K → KP K α} {g : ISt K → KP K β} (h : ∀ s, f (s.setE e) = (g s).map φ)
include h
theorem reveal_e (l) (s : ISt K) : reveal l (s.setE e) f = (reveal l s g).map φ := by
  induction l generalizing s with
  | nil => exact h s
  | cons x l ih => exact ite_e fail_e (ih { s with opened := x :: s.opened })
theorem expose_e (n) (s : ISt K) : (s.setE e).expose n f = (s.expose n g).map φ :=
  ite_e (h s) (coin_e _ fun _ => reveal_e h _ s)
theorem exposeAll_e (l) (s : ISt K) : exposeAll l (s.setE e) f = (exposeAll l s g).map φ := by
  induction l generalizing s with
  | nil => exact h s
  | cons x l ih => exact expose_e ih x s
theorem unlock_e (cd n) (s : ISt K) : (s.setE e).unlock cd n f = (s.unlock cd n g).map φ := by
  cases n with
  | vk th i w ids l => exact exposeAll_e (fun t => ite_e fail_e (h { t with opened := _, ro := _ })) _ s
  | _ => exact h s
theorem unlockAll_e (cd l) (s : ISt K) : unlockAll cd l (s.setE e) f = (unlockAll cd l s g).map φ := by
  induction l generalizing s with
  | nil => exact h s
  | cons x l ih => exact unlock_e ih cd x s
end
section
variable {f : ISt K → Big → KP K α} {g : ISt K → Big → KP K β} (h : ∀ s x, f (s.setE e) x = (g s x).map φ)
include h
theorem under_e (n c) (s : ISt K) : (s.setE e).under n c f = (s.under n c g).map φ :=
  coin_e _ fun r => h { s with priv := r.2 } r.1
theorem call_e (c) (s : ISt K) : (s.setE e).call c f = (s.call c g).map φ := by
  unfold call
  rw [e_owner, e_ro]
  split
  · exact under_e h _ _ s
  · exact h s _
  · exact coin_e _ fun b => ite_e fail_e (h { s with ro := _, seen := _ } b)
  · exact coin_e _ fun b => ite_e fail_e (h { s with ro := _, seen := _ } b)
  · exact coin_e _ fun b => h { s with ro := _ } b
theorem send_e (cd n c) (s : ISt K) : (s.setE e).send cd n c f = (s.send cd n c g).map φ := by
  unfold send
  rw [e_priv]
  split
  · exact h s _
  · exact coin_e _ fun x => reveal_e (fun t => unlockAll_e (fun t => h t x) cd t.due t) _ { s with priv := _ }
end
theorem sendAll_e {f : ISt K → KP K α} {g : ISt K → KP K β} (h : ∀ s, f (s.setE e) = (g s).map φ) (cd l) (s : ISt K) :
    sendAll cd l (s.setE e) f = (sendAll cd l s g).map φ := by
  induction l generalizing s with
  | nil => exact h s
  | cons x l ih => exact send_e (fun t _ => ih t) cd _ _ s
theorem half_e {f : ISt K → KN K → KP K α} {g : ISt K → KN K → KP K β} (h : ∀ s x, f (s.setE e) x = (g s x).map φ) (n c) (s : ISt K) :
    (s.setE e).half n c f = (s.half n c g).map φ := by
  cases n with
  | val v => exact call_e (f := fun s x => f s (.val (x.take 64))) (g := fun s x => g s (.val (x.take 64))) (fun t _ => h t _) (.key v c) s
  | _ => exact h s _
theorem tie_e {f : ISt K → Bytes → KP K α} {g : ISt K → Bytes → KP K β} (h : ∀ s x, f (s.setE e) x = (g s x).map φ) (a b) (s : ISt K) :
    (s.setE e).tie a b f = (s.tie a b g).map φ :=
  ite_e (h s _) (ite_e (coin_e _ fun _ => h { s with link := _ } _) (expose_e (fun t => expose_e (fun t => h t _) b t) a s))
theorem tieAll_e (l) {f : ISt K → List Bytes → KP K α} {g : ISt K → List Bytes → KP K β} (h : ∀ s x, f (s.setE e) x = (g s x).map φ)
    (s : ISt K) : tieAll l (s.setE e) f = (tieAll l s g).map φ := by
  induction l generalizing s f g with
  | nil => exact h s _
  | cons x l ih => exact tie_e (fun t d => ih (fun t r => h t (d :: r)) t) _ _ s
theorem comps_e (th i w l) {f : ISt K → List (Id × KN K) → KP K α} {g : ISt K → List (Id × KN K) → KP K β}
    (h : ∀ s x, f (s.setE e) x = (g s x).map φ) (s : ISt K) : comps th i w l (s.setE e) f = (comps th i w l s g).map φ := by
  induction l generalizing s f g with
  | nil => exact h s _
  | cons x l ih =>
    obtain ⟨j, n⟩ := x
    cases n with
    | val v => exact call_e (fun t a => ih (fun t r => h t ((0, .val (a.take 64)) :: r)) t) _ s
    | _ => exact ih (fun t r => h t (_ :: r)) s

theorem boxI_e (cd : Codec) (kem : Bool) (s : ISt K) (e : ET K) (q : BQ K) :
    boxI cd kem (s.setE e) q = (boxI cd kem s q).map fun r => (r.1, r.2.setE e) := by
  cases q with
  | hash x => exact coin_e _ fun _ => rfl
  | ro c => exact call_e (fun _ _ => rfl) c s
  | ek p => exact ask_e _ fun a => by cases a <;> first | rfl | exact fail_e
  | derive h c =>
    simp only [boxI, e_name, e_priv]
    split
    · exact call_e (fun _ _ => rfl) _ s
    · exact ite_e rfl (under_e (fun _ _ => rfl) _ _ s)
    · split <;> rfl
    · rfl
  | enc sv tk i j p =>
    simp only [boxI, e_name, e_encs]
    split
    · rfl
    · exact ask_e _ fun a => by cases a <;> first | exact fail_e | exact ite_e fail_e rfl
  | encTo sv tk i j k =>
    simp only [boxI, e_name, e_encs]
    split
    · rfl
    · exact coin_e _ fun _ => rfl
  | dec p ct =>
    refine ask_e _ fun a => ?_
    simp only [e_made]
    split <;> first | rfl | exact fail_e
  | pair a b i j cx lo hi =>
    simp only [boxI]
    rw [e_name]
    apply half_e; intro t u
    rw [e_name]
    apply half_e; intro t v
    split <;> rfl
  | eval h c =>
    simp only [boxI, e_name, e_priv]
    split
    · exact call_e (fun _ _ => rfl) _ s
    · exact send_e (fun _ _ => rfl) _ _ _ s
    · split
      · rfl
      · exact coin_e _ fun _ => ite_e fail_e rfl
    · exact under_e (fun _ _ => rfl) _ _ s
  | check h c n tag =>
    simp only [boxI, e_name, e_priv]
    split
    · exact call_e (fun _ _ => rfl) _ s
    · rfl
  | vkey th i w l =>
    simp only [boxI]
    rw [e_name]
    apply comps_e; intro t r
    apply ite_e; rfl
    apply ite_e; rfl
    rw [e_waiting]
    apply sendAll_e; intro _; rfl
  | «seal» sk th i w m hs =>
    simp only [boxI]
    rw [e_name, e_bytes, e_oldest, e_pend]
    split
    · apply exposeAll_e; intro t
      apply call_e; intro _ _; rfl
    · rfl
    · exact coin_e _ fun _ => rfl
    · apply ite_e
      · apply tieAll_e; intro _ _; rfl
      · apply exposeAll_e; intro _; rfl
  | _ => rfl

end E2E.RO.ISt
