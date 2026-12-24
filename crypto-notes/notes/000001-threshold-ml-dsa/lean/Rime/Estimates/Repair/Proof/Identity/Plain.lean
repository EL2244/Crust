import Rime.Estimates.Repair.Proof.Identity.Form
import Rime.Estimates.Repair.Proof.Identity.PlainFresh
import Rime.Proof.Identity.Plain
open Common.Hop Rime.Bound
noncomputable section
namespace Rime.Estimates.Repair.Still.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell Rime.Tool
open Rime.Identity (asks_any asks_map asks_route asks_run asks_then hedged leaves_aside leaves_run short_ack short_certify short_round)
set_option linter.unusedSectionVars false
variable [Spares]
variable {G : Setting} {T : Signer G} {α β ι : Type}

abbrev Brief : Sg G ⊕ Ora T ⊕ Cell G → Prop := Sum.elim (·.2.1.1.length < 256) fun _ => True
theorem brief_low (p : Low T α) : Rime.Keygen.Asks Brief (Shell.low p) := by
  unfold Shell.low; refine Rime.Keygen.asks_via (fun _ => ?_) p; exact ⟨trivial, fun _ => trivial⟩
def Small : Job G.W.identity β → Prop | .done _ => True | .sign c .. => (context c).length < 256
theorem brief_job (vk) (i : Party G) {j : Option (Job G.W.identity β)} (h : ∀ x ∈ j, Small x) : Rime.Keygen.Asks Brief (Job.run (T := T) vk i j) := by
  rcases j with _ | b | ⟨c, m, rnd, k⟩
  · trivial
  · trivial
  · simp only [Job.run]
    split_ifs
    exacts [⟨h _ rfl, fun _ => trivial⟩, trivial]
theorem ends_as {P : α → Prop} (i : Party G) {p : Y T α} (h : Ends P p) : Leaves (∀ a ∈ ·, P a) (as i p) :=
  Rime.Keygen.leaves_via _ (Rime.Keygen.leaves_via _ h)
theorem small_plan (p : Description G) (i : Party G) (a : Run G) (r : Reply G) : Ends (Small ·.1) (plan (T := T) p i a r) := by
  rw [plan_todo]
  refine leaves_bind (p := (todo p i a r).run) (shape_todo p i a r) ?_
  rintro (_ | ⟨b | ⟨c, m, U, k⟩, g⟩) h
  · exact ends_failure (T := T)
  · exact ends_pure (T := T) trivial
  · exact ends_bind (T := T) fun _ => ends_pure (h _ rfl).2.1
theorem small_away (vk) (x : Away G) : Ends Small (planAway (T := T) vk x) := by
  cases x <;> rw [planAway]
  · exact ends_map (Rime.Keygen.leaves_mono (leaves_true _) fun _ _ _ _ => trivial)
  · exact ends_bind fun _ => ends_bind fun _ => ends_pure short_round
  · repeat with_reducible refine ends_bind fun _ => ?_
    exact ends_pure short_certify
  · repeat with_reducible refine ends_bind fun _ => ?_
    exact ends_map (Rime.Keygen.leaves_mono (leaves_true _) fun _ _ _ _ => trivial)
  · exact ends_pure short_ack
theorem brief_serve (x : Call T) (s : Now T) : Rime.Keygen.Asks Brief (Shell.serve x s) := by
  have re : Rime.Keygen.Asks Brief (refused x) := by cases x <;> first | exact brief_low _ | trivial
  rw [serve_eq]
  split_ifs
  · exact asks_map _ re
  refine Rime.Keygen.asks_bind (brief_low _) fun l => ?_
  split
  · exact asks_map _ re
  cases x with
  | step m r =>
    simp only [work']
    split
    · refine asks_then (brief_low _) (ends_as _ (small_plan ..)) fun j hj => Rime.Keygen.asks_bind (brief_job _ _ ?_) fun o => Rime.Keygen.asks_bind ?_ fun _ => trivial
      · intro x e
        obtain ⟨y, hy, rfl⟩ := Option.mem_map.1 e
        exact hj y hy
      · cases o.1
        exacts [brief_low _, trivial]
    · trivial
  | away i a =>
    simp only [work']
    split_ifs
    · exact asks_then (brief_low _) (ends_as _ (small_away ..)) fun j hj => Rime.Keygen.asks_bind (brief_job _ _ hj) fun _ => trivial
    · trivial
  | _ => simp only [work']; exact asks_map _ (brief_low _)
theorem brief_served (x : Call T) (s : Now T) : Rime.Keygen.Asks Brief (served Spares.free x s) := by
  obtain e | ⟨n, o, q, rfl, e⟩ := served_cases (free := Spares.free) x s <;> rw [e]
  exacts [brief_serve x s, trivial]
theorem brief_lift (τ : Route T) {p : Full T α} (h : Rime.Keygen.Asks Brief p) : Rime.Keygen.Asks Brief (p.via (liftR τ)) :=
  asks_route (fun | .inl _, h => fun _ => ⟨h, fun _ => trivial⟩ | .inr _, _ => brief_low _) h
theorem asks_forger (A : Attacker T) (i : HonestParty G) (vk) :
    Rime.Keygen.Asks (·.1.1.length < 256) ((toSigner G.W.identity i).run ((toRedraw Spares.free T).run A) vk) := by
  refine asks_run (toSigner G.W.identity i) (c := (·.2.1.1.length < 256)) (fun _ _ => trivial) (fun c x h => ?_) (fun _ _ => trivial)
    (asks_run (toRedraw Spares.free T) (c := fun _ => True) (fun _ => trivial) (fun x s _ => brief_lift _ (brief_served x s)) (fun _ _ => brief_low _)
      fun _ => asks_any _) vk
  simp only [toSigner]
  split_ifs
  exacts [⟨h, fun _ => trivial⟩, trivial]

def Slim (f : Forged G) : Prop := f.2.1.1.length < 256
theorem ends_mapM {P : α → Prop} {l : List ι} {f : ι → Y T α} (h : ∀ i, Ends P (f i)) : Ends (∀ a ∈ ·, P a) (l.mapM f) := by
  induction l with
  | nil => exact ends_pure (T := T) nofun
  | cons i l ih =>
    rw [List.mapM_cons]
    refine leaves_bind (p := (f i).run) (h i) ?_
    rintro (_ | a) u
    · exact ends_failure (T := T)
    refine leaves_bind (p := (l.mapM f).run) ih ?_
    rintro (_ | b) u'
    · exact ends_failure (T := T)
    · exact ends_pure (T := T) (List.forall_mem_cons.2 ⟨u a rfl, u' b rfl⟩)
theorem slim_certs (p : Description G) (r : RecoveryData G) : Ends (∀ f ∈ ·, Slim f) (seals (T := T) p r) :=
  ends_bind fun _ => ends_bind fun _ => ends_bind fun _ => ends_mapM fun _ => ends_bind fun _ => ends_pure short_certify
theorem slim_brought (s : State T) (x : Call T) : Ends (∀ f ∈ ·, Slim f) (brought s x) := by
  unfold brought
  split
  · split
    · exact ends_mapM fun _ => ends_bind fun _ => ends_bind fun _ => ends_pure short_round
    · exact ends_pure nofun
  · cases s.description
    exacts [ends_pure nofun, slim_certs _ _]
  · cases s.description
    exacts [ends_pure nofun, slim_certs _ _]
  · split
    · exact ends_bind fun _ => ends_bind fun _ => ends_bind fun _ => ends_pure (List.forall_mem_singleton.2 short_certify)
    · exact ends_pure nofun
  · exact ends_pure nofun
theorem slim_spot (s : Now T) {l : Option (List (Forged G))} (h : ∀ a ∈ l, ∀ f ∈ a, Slim f) : ∀ f ∈ spot s l, Slim f := fun f e => by
  have := List.mem_of_find?_eq_some e
  cases l with
  | none => cases this
  | some a => exact h a rfl f this
theorem work_forged (x : Call T) (s : Now T) : Leaves (fun r => r.2.2.forged = s.2.forged) (work' x s) := by
  cases x with
  | step m r =>
    simp only [work']
    split
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
    · exact rfl
  | away i a =>
    simp only [work']
    split_ifs
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
    · exact rfl
  | start i => simp only [work']; exact leaves_map _ fun _ => by split <;> rfl
  | _ => simp only [work']; exact leaves_map _ fun _ => rfl
theorem slim_serve (x : Call T) (s : Now T) (h : ∀ f ∈ s.2.forged, Slim f) : Leaves (∀ f ∈ ·.2.2.forged, Slim f) (Shell.serve x s) := by
  rw [serve_eq]
  split_ifs
  · exact leaves_map _ fun _ => h
  refine leaves_bind (Rime.Keygen.leaves_via _ (Rime.Keygen.leaves_via _ (slim_brought s.1 x))) fun l hl => ?_
  split
  · rename_i f e; exact leaves_map _ fun _ y hy => by cases hy; exact slim_spot s hl _ e
  · exact Rime.Keygen.leaves_mono (work_forged x s) fun r e => e ▸ h
theorem slim_served (x : Call T) (s : Now T) (h : ∀ f ∈ s.2.forged, Slim f) :
    Leaves (∀ f ∈ ·.2.2.forged, Slim f) (served Spares.free x s) := by
  obtain e | ⟨n, o, q, rfl, e⟩ := served_cases (free := Spares.free) x s <;> rw [e]
  exacts [slim_serve x s h, h]
theorem slim_found (f : Forgery G) (s : Now T) (h : ∀ y ∈ s.2.forged, Slim y) : Leaves (∀ y ∈ ·, Slim y) (Shell.found f s) := by
  unfold Shell.found
  cases e : s.2.forged with
  | none =>
    refine Rime.Keygen.leaves_fmap (Rime.Keygen.leaves_via _ (Rime.Keygen.leaves_mono (P := (∀ a ∈ ·, ∀ y ∈ a, Slim y)) ?_ fun _ u => slim_spot s u))
    cases s.1.description
    exacts [ends_pure (T := T) nofun, slim_certs _ _]
  | some y => exact fun _ u => by cases u; exact h y e
theorem leaves_forger (A : Attacker T) (i : HonestParty G) (vk) :
    Leaves (∀ y ∈ ·, y.1.1.length < 256) ((toSigner G.W.identity i).run ((toRedraw Spares.free T).run A) vk) := by
  have X (v) : Leaves (∀ y ∈ ·, Slim y) ((toRedraw Spares.free T).run A v) := leaves_run (toRedraw Spares.free T) (∀ f ∈ ·.2.forged, Slim f) A (fun _ => nofun)
    (fun x s h => Rime.Keygen.leaves_via _ (slim_served x s h)) (fun f s h => Rime.Keygen.leaves_via _ (slim_found f s h)) v
  refine leaves_aside _ (leaves_bind (leaves_true _) fun y _ => leaves_bind
    (Rime.Keygen.leaves_serve (K := fun _ => True) (fun _ _ _ _ => leaves_true _) (asks_any _) (X y.1) _ trivial) fun r h => ?_)
  intro z e
  obtain ⟨u, hu, e⟩ := Option.mem_bind_iff.1 e
  split_ifs at e <;> cases e
  exact h.1 u hu
theorem plains (tl : Tools) : Plains := fun G T C' ld w i A N fit hN => by
  refine ⟨fresh_redraw A i, asks_forger A i, leaves_forger A i, fun vk => ?_⟩
  obtain ⟨a, -, c⟩ := freshShape (free := Spares.free) fit
  obtain ⟨_, b⟩ := (made_signer G.W.identity i 1).reads
  exact Law.calls_mono (sends_on tl b (signer_steps _ i) (sends_on tl a c hN) vk) (by omega)
end Rime.Estimates.Repair.Still.Identity
