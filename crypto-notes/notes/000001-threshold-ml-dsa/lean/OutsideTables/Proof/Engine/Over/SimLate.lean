import OutsideTables.Proof.Engine.Over.Plain
import OutsideTables.Proof.Engine.Over.SimTouch

/-! # The two sides agree on enrolment, on a signer's request and on signing -/
noncomputable section
namespace OutsideTables.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Kernel
open MoulinTables (Name Item)
open MoulinCores (coupled_maps)
attribute [local instance] MoulinTables.Run.exactDraws
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {X : F.Rules C C'} {key : Key}
variable {g : (z : Z F C C') → ZV F C C' z} {s : F.Home} {f : (F.setting C C').Func} {ρ : F.Dg → Option F.Rounds} {c : F.Copy C C'} {W : Desk F.R} {V : Vault p}

/-- A new book with the same key, which keeps all filed requests. -/
theorem rel_book (R : Rel X g key (s, f, ρ) (c, W, V)) (B : Book p) (σ) (y : Prop) (hk : B.key = s.desk.book.key)
    (ho : ∀ b x, s.desk.book.orders b = some x → B.orders b = some x) :
    Rel X g key ({ s with desk := { s.desk with book := B }, shifts := σ, clash := y }, f, ρ) (c, { W with book := wear W.book.made B }, { V with shifts := σ }) :=
  { R with
    noted := { R.noted with key := hk ▸ R.noted.key, keyed := hk ▸ R.noted.keyed }
    secrets := { R.secrets with }
    desks := { R.desks with
      book := rfl, shifts := rfl, copy := R.desks.copy.trans hk.symm, pub := hk ▸ R.desks.pub
      orders := fun a n rid o e => ho _ _ (R.desks.orders a n rid o e) } }
/-- The host of `outer`. -/
def beside : (z : Bytes ⊕ Wire.Table F.R) → O F C C' (Two (fun _ => Out) Table.Val z) | .inl z => hashed z | .inr z => look z
omit [Draws] in
theorem outer_eq {α : Type} (x : With F.R Bytes (fun _ => Out) α) : (outer x : O F C C' α) = x.via beside := by
  unfold outer; congr 1
/-- A move of signers, from a related state. -/
theorem signing_agree (R : Rel X g key (s, f, ρ) (c, W, V)) (x : Move F.R) (hx : Signing x) :
    Coupled (fun (a : x.Reply × F.Home) (b : x.Reply × Desk F.R × Vault p) => a.1 = b.1 ∧ Rel X g key (a.2, f, ρ) (c, b.2)) 1 0
      (fixed g (wired C C' Cs cap key x s : O F C C' _)) (fixed g (outer (move C C'.1 Cs cap key x (W, V)) : O F C C' _)) := by
  have e := ((move_same (C := C) (C' := C'.1) (Cs := Cs) (cap := cap) (key := key) (V₀ := { shifts := s.shifts }) x hx R.desks.book R.desks.shifts).via
    (beside (C := C) (C' := C'))).fixed_eq g
  have k := leaves_via (move_still (C := C) (C' := C'.1) (Cs := Cs) (cap := cap) (key := key) (W₀ := s.desk) (V₀ := { shifts := s.shifts }) x hx)
    (beside (C := C) (C' := C'))
  rw [wired_eq, fixed_map, outer_eq, outer_eq, e, via_map, fixed_map]
  refine coupled_maps _ fun r hr => ⟨rfl, ?_⟩
  rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at hr
  obtain ⟨u, hu, rfl⟩ := hr
  obtain ⟨a, b, d⟩ := lawWith_leaves k _ u hu
  have := rel_book R u.1.2.1.book u.1.2.2.shifts s.clash b fun _ _ e => by rw [d]; exact e
  rw [a]; exact this
theorem serveRuns_wired (x s) : serveRuns X (wired C C' Cs cap key x s) f = (·, f) <$> wired C C' Cs cap key x s := by
  simp only [wired_eq, serveRuns_map, serveRuns_outer, Functor.map_map]
theorem moveBy_late (x : Move F.R) (hx : Frame.Late x) (w) : moveBy C C'.1 Cs cap key x w = move C C'.1 Cs cap key x w := by
  cases x <;> first | exact hx.elim | rfl
omit [Draws] in
/-- The rows of enrolment read the key part alone. -/
theorem enrol_congr {Q : Type} {A : Q → Type} {m m' : Mine F.R} (e : m.toKeyPart = m'.toKeyPart) (a S) :
    (enrol Cs m a S : With F.R Q A _) = enrol Cs m' a S := by
  have v : m.vectors 0 (.enrol S) = m'.vectors 0 (.enrol S) := by
    have e₁ : m.s₁ = m'.s₁ := congrArg (·.s₁) e
    have e₂ : m.gram = m'.gram := congrArg (·.gram) e
    have e₃ : m.lock = m'.lock := congrArg (·.lock) e
    funext k t; cases k <;> simp only [Mine.vectors, e₁, e₂, e₃]
  unfold enrol Mine.rows Mine.packed; rw [v]
omit [Draws] in
theorem fixed_look (z : Wire.Table F.R) : fixed g (look z : O F C C' _) = .pure (g (.inr z)) := rfl
omit [Draws] in
theorem outer_enrol {Q : Type} {A : Q → Type} (m : Mine F.R) (a S) : (outer (enrol Cs m a S) : F.Code Q A _) = enrol Cs m a S := by
  rw [enrol, outer_map]; exact congrArg _ (outer_look _)
theorem serveRuns_enrol (m : Mine F.R) (a S) : serveRuns X (enrol Cs m a S) f = (·, f) <$> enrol Cs m a S := by
  rw [← outer_enrol (Q := (F.setting C C').Both), serveRuns_outer, outer_enrol]
omit [Draws] in
theorem fixed_points (ν : Named F.R) (b a) : fixed g (outer (points C'.1 key V ν b a) : O F C C' _) =
    .pure ((truth key V (g (.inr .locks)) fun n => beyond (fun i : Fin p.most => g (.inr (.guards (nameOf b i)))) n.unpair.2).fill C'.1 ν.slot ν.points a) := by
  have e (z : Wire.Table F.R) : fixed g (outer (look z) : O F C C' _) = .pure (g (.inr z)) := by rw [outer_look, fixed_look]
  simp only [points, outer_bind, outer_each, outer_pure]
  rw [fixed_bind, e .locks, PMF.pure_bind, fixed_bind,
    MoulinTables.Run.Touch.each_pure g _ (fun i : Fin p.most => g (.inr (.guards (nameOf b i)))) fun _ => e (.guards _), PMF.pure_bind, fixed_pure]
theorem agree_enrol (a S) : Agree Cs cap X g key (.late (.enrol a S)) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have k : W.book.key = s.desk.book.key := by rw [R.desks.book]
  have pts : W.key = s.desk.key := R.desks.points
  simp only [lateLeft, left, trimmed, right, Copy.move, if_pos (show Frame.Late (Move.enrol a S : Move F.R) from trivial), if_true, serveWire_map]
  erw [serveWire_move]
  simp only [moveBy, move, k]
  split_ifs with h
  swap
  · simp only [serveRuns_pure, outer_pure, map_pure, fixed_pure]
    exact Coupled.pure (.inr ⟨rfl, R⟩)
  have l : fixed g (serveRuns X (look .locks) f) = .pure (g (.inr .locks), f) := rfl
  simp only [serveRuns_bind, serveRuns_map, serveRuns_enrol, outer_bind, outer_map, outer_enrol, _root_.map_bind,
    Functor.map_map, fixed_bind, l, fixed_points, PMF.pure_bind, fixed_map]
  have e := enrol_congr (Cs := Cs) (Q := (F.setting C C').Hash ⊕ Bytes) (A := Two (Hash.Ans _) fun _ => Out)
    (m := (truth key V (g (.inr .locks)) fun n => beyond (fun i : Fin p.most => g (.inr (.guards (nameOf 0 i)))) n.unpair.2).fill C'.1 (W.naming 0).slot (W.naming 0).points a)
    (m' := (truth key {} (g (.inr .locks)) 0).fill C'.1 0 (fun l => { toKeyPart := s.desk.key l }) a) (by simp only [Mine.fill, truth, Desk.naming, pts]) a S
  rw [e]
  exact coupled_maps _ fun _ _ => .inr ⟨rfl, R⟩
theorem trimmed_late {x : Move F.R} (he : ¬ ∃ a S, x = .enrol a S) : trimmed Cs cap true (F.runPorts C C') key 0 (.late x) s =
    if Frame.Late x then wired C C' Cs cap key x s else pure (F.refuse x, s) := by
  cases x
  case enrol => exact (he ⟨_, _, rfl⟩).elim
  all_goals simp only [trimmed, turnBy, turn]
omit [Draws] in
theorem signing_of {x : Move F.R} (h : Frame.Late x) (he : ¬ ∃ a S, x = .enrol a S) : Signing x := by
  cases x
  case call y => cases y <;> first | exact h.elim | exact fun _ => trivial | exact id
  case enrol => exact he ⟨_, _, rfl⟩
  all_goals first | exact h.elim | trivial
theorem agree_late (x : Move F.R) : Agree Cs cap X g key (.late x) := by
  by_cases he : ∃ a S, x = .enrol a S
  · obtain ⟨a, S, rfl⟩ := he; exact agree_enrol a S
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  simp only [lateLeft, left, trimmed_late he, right, Copy.move]
  by_cases h : Frame.Late x
  · simp only [if_pos h, serveWire_map]
    erw [serveRuns_wired, serveWire_move, moveBy_late x h]
    simp only [Functor.map_map, fixed_map]
    exact Coupled.map ((signing_agree R x (signing_of h he)).mono (fun _ _ e => .inr e) le_rfl le_rfl)
  · simp only [if_neg h, serveRuns_pure, serveWire_pure, map_pure, fixed_pure]
    exact Coupled.pure (.inr ⟨rfl, R⟩)
theorem agree_join (j o) : Agree Cs cap X g key (.join j o) := by
  rintro ⟨s, f, ρ⟩ ⟨c, W, V⟩ R
  have ck : c.key = s.desk.book.key := R.desks.copy
  simp only [lateLeft, left, trimmed, turnBy, turn, right, Copy.move, ck]
  split_ifs with h
  · exact Coupled.pure (.inr ⟨rfl, R⟩)
  have u : serveRuns X (port ((F.runPorts C C').name o)) f = port (adversary matching (.hash (.name (.inl o))) f) := serveRuns_adversary f _
  have one : fixed g (port (call (Hash.name (G := F.setting C C') (.inl o))) : O F C C' _) = .pure (g (.inl (.inl (.name (.inl o))))) := rfl
  have wk : W.book.key ≠ none := by rw [R.desks.book]; exact h
  have order (b x) : fixed g (serveWire (C := C) (C' := C') Cs cap key (ideal' (.order b x)) (W, V)) = _ := Touch.order_law Cs cap b x W V wk
  have w (s) : serveRuns X (wired C C' Cs cap key (.call (.join j (F.number (g (.inl (.inl (.name (.inl o)))))))) s) f = _ := serveRuns_wired _ s
  simp only [serveRuns_bind, serveRuns_map, u, adversary, port_map, serveWire_bind, serveWire_map, serveWire_inner,
    bind_map_left, _root_.map_bind, Functor.map_map, fixed_bind, one, PMF.pure_bind, fixed_map, order]
  erw [w]
  generalize g (.inl (.inl (.name (.inl o)))) = rid
  rcases Touch.rel_file (rid := rid) (o := o) R with bad | ⟨R', -⟩
  · refine Touch.coupled_left _ fun a ha => ?_
    rw [wired_eq, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp] at ha
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact bad
  simp only [ideal', serveWire_map]
  erw [serveWire_move]
  simp only [fixed_map, PMF.map_comp]
  exact Coupled.map ((signing_agree R' (.call (.join j (F.number rid))) fun _ => trivial).mono (fun _ _ e => Or.inr ⟨congrArg Prod.fst e.1, e.2⟩) le_rfl le_rfl)
end Over

theorem simLate : SimLate := fun _ _ _ _ _ _ _ _ _ _ _ x _ h => by
  cases x <;> first | exact h.elim | exact agree_join _ _ | exact agree_late _

end OutsideTables.Run
