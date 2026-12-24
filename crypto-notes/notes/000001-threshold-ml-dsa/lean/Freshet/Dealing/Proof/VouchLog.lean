import Freshet.Dealing.Proof.VouchGrow
/-! # The log of a challenged identity key holds only strings that its party may sign -/
noncomputable section
namespace Freshet.Dealing
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {α : Type}

theorem host_grows (a : Rho × Mat) (s : State G) (x : Move G) : Leaves (fun r => Grows s r.2) (host a x s) := by
  cases x with
  | call z =>
    simp only [host]; split
    · exact leaves_pure' fun _ hy => hy
    · exact leaves_ite (RangeKeys.leaves_map (P' := fun r : Option _ × State G => Grows s r.2) _ fun _ _ hy => hy) (leaves_pure' fun _ hy => hy)
    · exact RangeKeys.leaves_map (P' := fun r : Option _ × State G => Grows s r.2) _ fun _ _ hy => hy
  | submit κ i sub =>
    simp only [host]; refine leaves_pure' ?_; split <;> (intro y hy; simp_all)
  | ask κ l x =>
    simp only [host]; split
    · exact leaves_pure' fun _ hy => hy
    · exact RangeKeys.leaves_via (act_grows s κ l a x) _
  | sign i m =>
    simp only [host]; split
    · exact RangeKeys.leaves_map _ fun _ _ hy => hy
    · exact leaves_pure' fun _ hy => hy

theorem leaves_and' {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ k ih => exact fun b => ih b (h b) (h' b)
  | ask _ k ih => exact fun b => ih b (h b) (h' b)

variable (i : Party G) (sk : G.Γ.SK) (k : Pairs G) (a : Rho × Mat)
theorem logged_needs (p : O G α) (log) :
    Leaves (fun r => r.2 = log) ((p.via fun y => call (Sum.inl y)).serve (logged i sk k) log) := by
  rw [serve_via]
  exact RangeKeys.leaves_serve_inv (I := (· = log)) (fun x s hs => by
    rw [serve_call]; exact RangeKeys.leaves_map _ fun _ => hs) p rfl
/-- Every string in the log is one that party `i` vouched for, or one that has no form of a vouch. -/
def Allowed (s : State G) (log : Log G) : Prop :=
  ∀ m ∈ log.map Prod.fst, (i, m) ∈ s.vouched ∨ ∀ pk terms, m ≠ G.str pk terms
theorem logged_step (x : Move G) (s : State G) (log) (h : Allowed i s log) :
    Leaves (fun r => Allowed i r.1.2 r.2) ((host a x s).serve (logged i sk k) log) := by
  have grow : Leaves (fun r => Grows s r.1.2) ((host a x s).serve (logged i sk k) log) :=
    RangeKeys.leaves_serve (P := fun r : x.Reply × State G => Grows s r.2) (host_grows a s x) _ _
  have kept : Leaves (fun r => Allowed i s r.2) ((host a x s).serve (logged i sk k) log) := by
    cases x with
    | call z =>
      simp only [host]; split
      · exact h
      · split
        · simp only [serve_map, serve_call, logged]
          exact RangeKeys.leaves_bind (P := fun r => Allowed i s r.2) (RangeKeys.leaves_map _ fun _ => h) fun _ => id
        · exact h
      · simp only [serve_map, serve_call, logged]
        exact RangeKeys.leaves_bind (P := fun r => Allowed i s r.2) (RangeKeys.leaves_map _ fun _ => h) fun _ => id
    | submit κ j sub => simp only [host]; exact h
    | ask κ l x =>
      simp only [host]; split
      · exact h
      · exact RangeKeys.leaves_mono (logged_needs i sk k _ log) fun r hr => hr ▸ h
    | sign j m =>
      simp only [host]; split
      · rename_i may
        simp only [serve_map, serve_call, logged]; split
        · rename_i e
          refine RangeKeys.leaves_bind (P := fun r => Allowed i s r.2) (RangeKeys.leaves_map _ fun σ m' hm => ?_) fun _ => id
          rcases List.mem_cons.1 hm with rfl | hm
          · exact e ▸ may.2
          · exact h m' hm
        · exact RangeKeys.leaves_bind (P := fun r => Allowed i s r.2) (RangeKeys.leaves_map _ fun _ => h) fun _ => id
      · exact h
  exact RangeKeys.leaves_mono (leaves_and' grow kept) fun r hr m hm => (hr.2 m hm).imp_left (hr.1 _)
theorem logged_run (p : Prog (Move G) Move.Reply α) :
    Leaves (fun r => Allowed i r.1.2 r.2) ((p.serve (host a) .empty).serve (logged i sk k) []) := by
  rw [serve_serve_pair]
  refine RangeKeys.leaves_bind (RangeKeys.leaves_serve_inv (I := fun u : State G × Log G => Allowed i u.1 u.2)
    (fun x u hu => ?_) p (fun _ hm => by simp at hm)) fun _ => id
  exact RangeKeys.leaves_bind (logged_step i sk k a x u.1 u.2 hu) fun _ => id
/-- Without its log, the run is that of the protocol under the keys with `k₀` at party `i`. -/
theorem logged_fst (k₀ : G.Γ.PK × G.Γ.SK) (p : Prog _ (Below G) α) (log) :
    Prod.fst <$> p.serve (logged i k₀.2 k) log = p.via (below fun j => (update k i k₀ j).2) := by
  induction p using Prog.induction_do generalizing log with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih, Common.via_bind, Common.via_sample]
  | hc x f ih =>
    simp only [serve_seq, serve_call, _root_.map_bind, ih, Common.via_bind, Common.via_call]
    rcases x with y | ⟨j, m⟩
    · simp only [logged, bind_map_left]; rfl
    · simp only [logged, below]; split
      · rename_i e; subst e; simp only [bind_map_left, update_self]; rfl
      · rename_i e; simp only [bind_map_left, update_of_ne e]; rfl
end Freshet.Dealing
