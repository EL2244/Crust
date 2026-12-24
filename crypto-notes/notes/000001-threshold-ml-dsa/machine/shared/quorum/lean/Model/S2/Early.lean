import Model.SK.Early
import Model.S2.BoxG
namespace E2E.RO.ISt
open MM Fields Classical Skel Skel.Prog E2E
variable {K : Kem1} [Tb K] {α β : Type} {φ : β → α} {e : ET K}

theorem callG_e {f : ISt K → Big → KP K α} {g : ISt K → Big → KP K β} (h : ∀ s x, f (s.setE e) x = (g s x).map φ) (c) (s : ISt K) :
    (s.setE e).callG c f = (s.callG c g).map φ := by
  have r : ∀ b, S2.record (s.setE e) c b = (S2.record s c b).setE e := fun b => by unfold S2.record; split <;> rfl
  unfold callG
  rw [show S2.own (s.setE e) c = S2.own s c from rfl, e_ro]
  split
  · exact under_e h _ _ s
  · exact h s _
  · exact coin_e _ fun b => ite_e fail_e (by rw [r]; exact h _ b)
theorem halfG_e {f : ISt K → KN K → KP K α} {g : ISt K → KN K → KP K β} (h : ∀ s x, f (s.setE e) x = (g s x).map φ) (n c) (s : ISt K) :
    (s.setE e).halfG n c f = (s.halfG n c g).map φ := by
  cases n with
  | val v => exact callG_e (f := fun s x => f s (.val (x.take 64))) (g := fun s x => g s (.val (x.take 64))) (fun t _ => h t _) _ s
  | _ => exact h s _
theorem compsG_e (th i w l) {f : ISt K → List (Id × KN K) → KP K α} {g : ISt K → List (Id × KN K) → KP K β}
    (h : ∀ s x, f (s.setE e) x = (g s x).map φ) (s : ISt K) : compsG th i w l (s.setE e) f = (compsG th i w l s g).map φ := by
  induction l generalizing s f g with
  | nil => exact h s _
  | cons x l ih =>
    obtain ⟨j, n⟩ := x
    cases n with
    | val v => exact callG_e (fun t a => ih (fun t r => h t ((0, .val (a.take 64)) :: r)) t) _ s
    | _ => exact ih (fun t r => h t (_ :: r)) s

theorem boxG_e (cd : Codec) (kem : Bool) (s : ISt K) (e : ET K) (q : BQ K) :
    boxG cd kem (s.setE e) q = (boxG cd kem s q).map fun r => (r.1, r.2.setE e) := by
  cases q with
  | hash x => exact coin_e _ fun _ => rfl
  | ro c => exact ite_e rfl (callG_e (fun _ _ => rfl) c s)
  | ek p => exact ask_e _ fun a => by cases a <;> first | rfl | exact fail_e
  | derive h c =>
    simp only [boxG, e_name, e_priv]
    split
    · exact callG_e (fun _ _ => rfl) _ s
    · exact ite_e rfl (under_e (fun _ _ => rfl) _ _ s)
    · split <;> rfl
    · rfl
  | enc sv tk i j p =>
    simp only [boxG, e_name, e_encs]
    split
    · rfl
    · exact ask_e _ fun a => by cases a <;> first | exact fail_e | exact ite_e fail_e rfl
  | encTo sv tk i j k =>
    simp only [boxG, e_name, e_encs]
    split
    · rfl
    · exact coin_e _ fun _ => rfl
  | dec p ct =>
    refine ask_e _ fun a => ?_
    simp only [e_made]
    split <;> first | rfl | exact fail_e
  | pair a b i j cx lo hi =>
    simp only [boxG]
    rw [e_name]
    apply halfG_e; intro t u
    rw [e_name]
    apply halfG_e; intro t v
    split <;> rfl
  | eval h c =>
    simp only [boxG, e_name, e_priv]
    split
    · exact callG_e (fun _ _ => rfl) _ s
    · exact send_e (fun _ _ => rfl) _ _ _ s
    · split
      · rfl
      · exact coin_e _ fun _ => ite_e fail_e rfl
    · exact under_e (fun _ _ => rfl) _ _ s
  | check h c n tag =>
    simp only [boxG, e_name, e_priv]
    split
    · exact callG_e (fun _ _ => rfl) _ s
    · rfl
  | vkey th i w l =>
    simp only [boxG]
    rw [e_name]
    apply compsG_e; intro t r
    apply ite_e; rfl
    apply ite_e; rfl
    rw [e_waiting]
    apply sendAll_e; intro _; rfl
  | «seal» sk th i w m hs =>
    simp only [boxG]
    rw [e_name, e_bytes, e_oldest, e_pend]
    split
    · apply exposeAll_e; intro t
      apply callG_e; intro _ _; rfl
    · rfl
    · exact coin_e _ fun _ => rfl
    · apply ite_e
      · apply tieAll_e; intro _ _; rfl
      · apply exposeAll_e; intro _; rfl
  | _ => rfl

end E2E.RO.ISt
namespace E2E.RO
open Classical Skel E2E ISt
theorem hopEarlyG (K : Kem1) [Tb K] (cd : Codec) (nk cm : Nat) : StmtEarly K (boxGSys K cd nk cm true false) (boxFSys K cd nk cm) :=
  early_of _ _ (boxG_e cd true)
    (fun s h c n t a => by
      simp only [boxG]
      split
      · exact absurd ‹_› (a.2.1 _)
      · rw [a.2.2])
    fun s h c a => by
      obtain ⟨nm, i, j, th, x, rfl⟩ := echo_of a.1
      have := a.2.1
      simp only [boxG]

end E2E.RO
