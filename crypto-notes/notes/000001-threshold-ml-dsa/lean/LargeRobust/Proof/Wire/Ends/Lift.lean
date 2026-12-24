import LargeRobust.Proof.Wire.Ends.Sem

/-! # Code that reads the tables alone is the same beside any other calls -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Function Classical Finset
open LargeTables (Profile)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {α β : Type} {X : Type} {Y : X → Type}

def lift (q : Bare R α) : With R X Y α := q.via fun | .inr z => look z
theorem lift_pure (a : α) : lift (pure a) = (pure a : With R X Y α) := rfl
theorem lift_bind (q : Bare R α) (f : α → Bare R β) : lift (q >>= f) = (lift q >>= fun a => lift (f a) : With R X Y β) := via_bind ..
theorem lift_map (f : α → β) (q : Bare R α) : lift (f <$> q) = (f <$> lift q : With R X Y β) := via_map ..
theorem lift_look (z : Table R) : lift (look z) = (look z : With R X Y _) := via_call ..
theorem lift_sample (l : PMF α) : lift (sample l) = (sample l : With R X Y α) := rfl
theorem lift_each {n} (f : Fin n → Bare R α) : lift (each n f) = (each n fun i => lift (f i) : With R X Y _) := via_each ..
theorem lift_ite (c : Prop) [Decidable c] (q q' : Bare R α) : lift (if c then q else q') = (if c then lift q else lift q' : With R X Y α) := via_ite ..
theorem lift_elim {γ : Type} (o : Option γ) (q : Bare R α) (f : γ → Bare R α) : lift (o.elim q f) = (o.elim (lift q) fun a => lift (f a) : With R X Y α) := by
  cases o <;> rfl
theorem lift_foldlM {γ : Type} (f : α → γ → Bare R α) (l : List γ) (a : α) : lift (l.foldlM f a) = (l.foldlM (fun a c => lift (f a c)) a : With R X Y _) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [List.foldlM_cons, lift_bind, ih]

variable (C C' : Finset p.Party)
theorem lift_send (v m j) : lift (send C v m j) = (send C v m j : With R X Y _) := by simp only [send, lift_bind, lift_map, lift_ite, lift_look, lift_pure] <;> rfl
theorem lift_voting (w j) : lift (voting C w j) = (voting C w j : With R X Y _) := by simp only [voting, lift_map, lift_each, lift_ite, lift_look, lift_pure] <;> rfl
theorem lift_counted (w j G t) : lift (counted C w j G t) = (counted C w j G t : With R X Y _) := by
  simp only [counted, lift_map, lift_each, lift_ite, lift_look, lift_pure] <;> rfl
theorem lift_bare (o v m j b) : lift (bare C o v m j b) = (bare C o v m j b : With R X Y _) := by
  simp only [bare, lift_bind, lift_ite, lift_elim, lift_look, lift_pure] <;> rfl
theorem lift_points (M : Notes W) (v) : lift (M.points C' v) = (M.points C' v : With R X Y _) := by simp only [Notes.points, lift_map, lift_look] <;> rfl
theorem lift_terms (M : Notes W) (u v) : lift (M.terms C C' u v) = (M.terms C C' u v : With R X Y _) := by
  simp only [Notes.terms, lift_bind, lift_map, lift_each, lift_ite, lift_look, lift_pure, lift_points] <;> rfl
theorem lift_say (M : Notes W) (u v j b) : lift (M.say C C' u v j b) = (M.say C C' u v j b : With R X Y _) := by
  simp only [Notes.say, lift_bind, lift_map, lift_ite, lift_elim, lift_pure, lift_sample, lift_terms] <;> rfl
theorem lift_fix (M : Notes W) (u v) : lift (M.fix C C' u v) = (M.fix C C' u v : With R X Y _) := by
  simp only [Notes.fix, lift_bind, lift_ite, lift_look, lift_pure, lift_terms] <;> rfl
theorem lift_reveal (M : Notes W) (v) : lift (M.reveal C C' v) = (M.reveal C C' v : With R X Y _) := by
  simp only [Notes.reveal, lift_bind, lift_foldlM, lift_look, lift_pure, lift_points] <;> rfl
theorem lift_baring (M : Notes W) (o v j) : lift (M.baring C C' o v j) = (M.baring C C' o v j : With R X Y _) := by
  simp only [Notes.baring, lift_bind, lift_ite, lift_elim, lift_look, lift_pure, lift_points, lift_fix, lift_reveal] <;> rfl

variable (g : Bytes → Out) (Q : ℕ) (key : Key)
theorem hashed_lift (q : Bare R α) : hashed g (lift q) = onCells q := by
  rw [hashed, lift, via_via, onCells]; congr 1; funext x; rcases x with x | x; exacts [x.elim, via_call ..]
theorem relayed_lift (q : Bare R α) (u) : relayed g C C' Q key (lift q) u = (·, u) <$> onCells q := by
  rw [relayed, lift, serve_via, onCells, ← serve_still]; congr 1; funext x u; rcases x with x | x; exacts [x.elim, serve_call ..]
theorem onCells_map (f : α → β) (q : Bare R α) : onCells (f <$> q) = f <$> onCells q := via_map ..
theorem onCells_bind (q : Bare R α) (f : α → Bare R β) : onCells (q >>= f) = onCells q >>= fun a => onCells (f a) := via_bind ..
theorem hashed_bind (c : With R Bytes (fun _ => Out) α) (f : α → With R Bytes (fun _ => Out) β) : hashed g (c >>= f) = hashed g c >>= fun a => hashed g (f a) := via_bind ..
theorem hashed_map (c : With R Bytes (fun _ => Out) α) (f : α → β) : hashed g (f <$> c) = f <$> hashed g c := via_map ..
theorem relayed_bind (c : Relay R α) (f : α → Relay R β) (u) : relayed g C C' Q key (c >>= f) u = relayed g C C' Q key c u >>= fun r => relayed g C C' Q key (f r.1) r.2 :=
  serve_seq ..
theorem relayed_map (c : Relay R α) (f : α → β) (u) : relayed g C C' Q key (f <$> c) u = (fun r => (f r.1, r.2)) <$> relayed g C C' Q key c u := serve_map ..
theorem same_pure {Z : Type} {V : Z → Type} (a : α) : (sample (PMF.pure a) : Prog Z V α).Same (pure a) := fun _ _ _ => by rw [lawWith_sample, PMF.pure_map, lawWith_pure]

end LargeRobust.Wire.Ends
