import Ogive.Proof.Three.PartsLaw
/-! # The game on split cells is the game on whole cells, read through a route -/
noncomputable section
namespace Ogive.Three.Proof
namespace PartsStep
open Classical Function Common Common.Hop Three.Front
variable {Γ : Setting} {α β : Type} {A : Mat} {w : Written Γ}

/-- The program p reads whole cells, and the route makes p' of it. -/
def Routes (A : Mat) (p p' : L Γ α) : Prop := Within Whole p ∧ p.via (route A) = p'
theorem r_pure (a : α) : Routes A (pure a : L Γ α) (pure a) := ⟨trivial, rfl⟩
theorem r_bind {p p' : L Γ α} {f f' : α → L Γ β} (h : Routes A p p') (h' : ∀ a, Routes A (f a) (f' a)) : Routes A (p >>= f) (p' >>= f') :=
  ⟨within_bind h.1 fun a => (h' a).1, by rw [Common.via_bind, h.2]; exact congrArg _ (funext fun a => (h' a).2)⟩
theorem r_map {p p' : L Γ α} (f : α → β) (h : Routes A p p') : Routes A (f <$> p) (f <$> p') := r_bind h fun _ => r_pure _
theorem r_cell {z : Cell Γ} (h : Whole z := by trivial) (e : route A z = cell z := by rfl) : Routes A (cell z) (cell z) := ⟨within_call h, (via_call ..).trans e⟩
theorem r_ite {c : Prop} {_ : Decidable c} {p p' q q' : L Γ α} (h : Routes A p p') (h' : Routes A q q') : Routes A (if c then p else q) (if c then p' else q') := by
  split_ifs; exacts [h, h']
theorem r_each {n : ℕ} {f f' : Fin n → L Γ α} (h : ∀ i, Routes A (f i) (f' i)) : Routes A (each n f) (each n f') := by
  induction n with
  | zero => exact r_pure _
  | succ n ih => exact r_bind (h 0) fun _ => r_bind (ih fun i => h i.succ) fun _ => r_pure _
theorem r_mapM {ι : Type} {l : List ι} {f f' : ι → L Γ α} (h : ∀ i, Routes A (f i) (f' i)) : Routes A (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact r_pure _
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons]; exact r_bind (h i) fun _ => r_bind ih fun _ => r_pure _
theorem r_pub (z : Ora .three Γ) : Routes A (pub w z) (pub w z) := by
  rcases z with y | x | x
  · exact r_cell
  · show Routes A ((w x).elim (cell (.ora (pt x))) pure) ((w x).elim (cell (.ora (pt x))) pure)
    cases w x; exacts [r_cell, r_pure _]
  · exact r_cell
theorem r_look (z : Ora .three Γ) : Routes A (look .late A w z) (look .split A w z) := by
  by_cases h : ∃ k pid G x, z = pt (.stream k pid G x)
  · obtain ⟨k, pid, G, x, rfl⟩ := h
    rw [look_stream, look_stream, hidden_late]
    exact r_ite (r_pub (pt (.stream k pid G x))) ⟨within_call trivial, via_call ..⟩
  by_cases h' : ∃ G pid, z = ky (.pool G pid)
  · obtain ⟨G, pid, rfl⟩ := h'; exact r_ite r_cell (r_pure _)
  have p (m) := look_pub m A w (fun k pid G x e => h ⟨k, pid, G, x, e⟩) fun G pid e => h' ⟨G, pid, e⟩
  rw [p, p]; exact r_pub z
theorem r_low (p : Three.Code Γ α) : Routes A (low .late A w p) (low .split A w p) :=
  ⟨within_via (within_all (U := fun _ => True) p fun _ => trivial) fun z _ => (r_look z).1, (via_via ..).trans (congrArg (p.via ·) (funext fun z => (r_look z).2))⟩
theorem r_writes {l l' : L Γ (Entries Γ)} (h : Routes A l l') : Routes A (writes .late w l) (writes .split w l') := r_map _ h
theorem r_gather {n} {l l' : Fin n → L Γ (Entries Γ)} (h : ∀ i, Routes A (l i) (l' i)) : Routes A (gather l) (gather l') := r_map _ (r_each h)
/-- The answer to the call in the late mode is routed to that in the split mode. -/
def Good (A : Mat) (c : Sec Γ) : Prop := ∀ w, Routes A (serveSec .late A c w) (serveSec .split A c w)
theorem usual : Usual (Good (Γ := Γ) A) strung where
  look z _ := r_map _ (r_look z)
  pub z _ := r_map _ (r_pub z)
  toss _ _ _ _ := r_bind r_cell fun _ => r_map _ (r_writes (r_gather fun _ => r_gather fun _ => r_ite (r_pure _)
    (r_bind r_cell fun _ => r_bind r_cell fun _ => r_bind r_cell fun _ => r_pure _)))
  cmt _ _ _ _ _ := r_map _ r_cell
  gated _ _ _ _ _ _ _ := r_map _ (r_low _)
  reveal _ _ _ _ _ := r_map _ (r_writes (r_gather fun _ => r_ite (r_pure _) (r_bind (r_low _) fun _ => r_bind r_cell fun _ => r_pure _)))
  opening _ _ _ _ _ := r_map _ (r_writes (r_bind (r_low _) fun _ => r_gather fun _ => r_bind r_cell fun _ => r_pure _))
  coin _ _ _ _ _ _ := r_map _ (r_pure _)
  guess _ _ _ _ _ := r_map _ (r_pure _)
  note _ _ := r_pure _
  write _ _ := r_pure _
  num _ _ _ := r_map _ r_cell
  parts := nofun
  shf := nofun
theorem masked : Masked (Good (Γ := Γ) A) where
  mask _ _ _ _ _ := r_map _ r_cell
  unmask _ _ _ _ := r_bind (r_low _) fun _ => r_map _ (r_writes (r_mapM fun _ => r_bind r_cell fun _ => r_pure _))
  blind _ _ _ _ := r_map _ r_cell
theorem r_under {p : C Γ α} (h : Within (Good A) p) : ∀ w, Routes A (under .late A w p) (under .split A w p) := by
  induction p with
  | ret a => exact fun _ => r_pure _
  | draw q k ih => exact fun w => ⟨fun b => (ih b (h b) w).1, congrArg (Prog.draw q) (funext fun b => (ih b (h b) w).2)⟩
  | ask c k ih => exact fun w => r_bind (h.1 w) fun y => ih y.1 (h.2 y.1) y.2
theorem step_eq (a x₀) (x : Op Γ) (b e) : step parted a x₀ x b e = step strung a x₀ x b e := by cases x <;> rfl
theorem r_run (p : Prog (Op Γ) Op.Reply Forgery) : ∀ s : All Γ, Routes s.1.2 (p.serve (host strung) s >>= fun r => final strung r.1 r.2)
    (p.serve (host parted) s >>= fun r => final parted r.1 r.2) := by
  induction p with
  | ret o => exact fun s => r_map _ (r_under (usual.verdict ..) _)
  | draw q k ih => exact fun s => ⟨fun b => (ih b s).1, congrArg (Prog.draw q) (funext fun b => (ih b s).2)⟩
  | ask x k ih =>
    intro s
    show Routes _ ((host strung x s >>= fun r => (k r.1).serve (host strung) r.2) >>= _) ((host parted x s >>= fun r => (k r.1).serve (host parted) r.2) >>= _)
    have e : answer parted s.1 s.2.1 x s.2.2.1 s.2.2.2.1 = answer strung s.1 s.2.1 x s.2.2.1 s.2.2.2.1 := by unfold answer; rw [step_eq]; rfl
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, host_eq, host_eq, e, bind_map_left, bind_map_left]
    exact r_bind (r_under (usual.answer _ _ x (fun _ _ _ _ _ => masked) _ _) _) fun y => ih y.1.1 (s.1, s.2.1, y.1.2.1, y.1.2.2, y.2)
end PartsStep
theorem parts : Parts := fun _ B => hop_after fun a x => by
  have h := PartsStep.r_run (B a) (first a x)
  refine ((PartsStep.lazy_route (A := a.2) _ h.1 _ _ ⟨fun _ => .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩).symm.trans ?_).le
  exact congrArg (fun p => Common.lazy _ p _ true) h.2
end Ogive.Three.Proof
