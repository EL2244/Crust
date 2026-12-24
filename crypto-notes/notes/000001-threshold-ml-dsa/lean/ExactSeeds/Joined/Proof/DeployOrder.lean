import ExactSeeds.Joined.Proof.DeployShape
/-! # The program of a moved order is the moved program -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Deploy
open Classical Finset Function Common Move Prep Prep.Design

variable {N : ℕ} {D : Design N} {C : Finset D.base.H} {U : D.base.Sets} (y : D.Order)

/-! ## The design -/
theorem opened_eq : (forSets D C U).opened = D.opened := by funext o x; cases x <;> rfl
theorem since_eq : (forSets D C U).since = D.since := by funext r x; cases x <;> rfl
theorem round_eq : (forSets D C U).when = D.when := by funext r x; cases x <;> rfl
theorem eval_eq : (forSets D C U).eval = D.eval := by
  funext r o ρ v x
  unfold Design.eval
  rw [since_eq]; rfl
theorem through_eq (r o v ρ) : (forSets D C U).through r o v ρ = D.through r o v ρ := by
  induction ρ with
  | zero => rfl
  | succ ρ ih => rw [Design.through, Design.through, ih, eval_eq]
theorem bits_eq (w x) : (forSets D C U).value w .bit x = D.value w .bit x := by
  rcases x with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;> rfl
theorem computes (h : D.Computes) : (forSets D C U).Computes := fun s ξ v a b => by
  simp only [eval_eq, through_eq, opened_eq, bits_eq]
  exact h s ξ v a b
theorem design_ok (h : D.Ok) (within : C ⊆ U.1) : (forSets D C U).Ok :=
  let s := h.setting
  ⟨@SeedEngine.Setting.Ok.mk _ (_) s.one within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes,
    h.rows, h.unit, h.most, h.cover, h.times, computes h.computes⟩
theorem order_ok (h : y.Ok) : (order C U y).Ok := ⟨h.hides, h.fits, h.once⟩

/-! ## Wires -/
/-- A wire of the design under the other sets. -/
abbrev moved (C : Finset D.base.H) (U : D.base.Sets) {k} (w : D.setting.Wire k) : (forSets D C U).setting.Wire k :=
  wire (E := D.setting) C w
theorem linear_move {k} {α : Type} [Fintype α] (w : α → D.setting.Wire k) {w' : α → (forSets D C U).setting.Wire k}
    (e : ∀ a, w' a = moved C U (w a)) (c z) : linear (D := forSets D C U) w' c z = moved C U (linear w c z) := by
  obtain rfl := funext e
  unfold linear
  induction (univ : Finset α).toList with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih]; rfl
theorem pub_move : pub (order C U y) = pub y := by funext e p; cases p <;> rfl
theorem seen_move : Design.seen (order C U y) = Design.seen y := by funext e; unfold Design.seen; rw [pub_move]; rfl
theorem owner_move : owner (order C U y) = owner y := by funext l; cases l <;> rfl
theorem rows_move (s c z) : rows (order C U y) s c z = moved C U (rows y s c z) := by
  unfold rows
  rw [seen_move]
  exact linear_move (D := D) (C := C) (U := U) (k := D.base.residue (D.mod s)) (fun x : Fin D.n × D.ι => column y (s, x)) (fun _ => rfl) _ _
theorem bitWire_move (ρ x) : bitWire (order C U y) ρ x = moved C U (bitWire y ρ x) := by
  unfold bitWire
  rw [seen_move, since_eq]
  exact linear_move _ (fun ⟨a, _⟩ => by cases a <;> rfl) _ _
theorem part_move (P i t) : partWire (order C U y) P i t = moved C U (partWire y P i t) := rows_move y _ _ _
theorem ite_move {k} {q : Prop} {d d' : Decidable q} {a b : D.setting.Wire k} {a' b'} (e : a' = moved C U a) (e' : b' = moved C U b) :
    @ite _ q d a' b' = moved C U (@ite _ q d' a b) := by
  split_ifs <;> assumption
theorem ite_map {α β : Type} (f : α → β) {q : Prop} {d d' : Decidable q} {a b : α} {a' b'} (e : a' = f a) (e' : b' = f b) :
    @ite _ q d a' b' = f (@ite _ q d' a b) := by
  split_ifs <;> assumption
theorem nonce_move (x) : nonceWire (order C U y) x = moved C U (nonceWire y x) :=
  ite_move rfl (ite_move (part_move y _ _ _) (part_move y _ _ _))
theorem diff_move (l) : diffWire (order C U y) l = moved C U (diffWire y l) := by
  unfold diffWire
  rw [rows_move, linear_move _ fun _ => nonce_move (C := C) (U := U) y _]; rfl
theorem power_move (u l e) : powerWire (order C U y) u l e = moved C U (powerWire y u l e) :=
  ite_move rfl (ite_move (rows_move y _ _ _) rfl)
theorem given_move {m} (P i) (w : D.setting.Wire (D.base.residue m)) :
    Design.given (order C U y) P i (moved C U w) = moved C U (Design.given y P i w) := by
  unfold Design.given
  rw [seen_move]; rfl
theorem form_move (s x) : Design.outForm (order C U y) s x = (Design.outForm y s x).map (moved C U) := by
  rcases s with _ | _ | _ <;> rcases x with ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;> try rfl
  all_goals simp only [Design.outForm, bitWire_move, part_move, rows_move, given_move, Option.map_some, pub_move, seen_move]
  all_goals try rfl
  · exact ite_map (Option.map (moved C U)) rfl rfl
  · rw [linear_move _ fun _ => power_move (C := C) (U := U) y _ _ _, given_move]; rfl
theorem out_move (s x) : outWire (order C U y) s x = (outWire y s x).map (moved C U) := by
  have e : Design.Makes (D := forSets D C U) (order C U y).r x ↔ Design.Makes (D := D) y.r x := by cases x <;> rfl
  unfold outWire
  by_cases c : Design.Makes (D := D) y.r x
  · rw [if_pos (e.2 c), if_pos c, form_move]
  · rw [if_neg (c ∘ e.1), if_neg c]; rfl
theorem role_move (p) : Design.role (order C U y) p = Move.role (E := D.setting) C (Design.role y p) := by
  cases p <;> simp only [Design.role, bitWire_move, diff_move, power_move, since_eq, seen_move]
  · exact ite_map (Move.role (E := D.setting) C) rfl rfl
  · simp only [Move.role, form, List.map_map]; rfl
  · rfl
  all_goals exact ite_map (Move.role (E := D.setting) C) rfl rfl
theorem side_move (ι) : side (order C U y) ι = moved C U (side y ι) := by
  obtain ⟨_, c | l, rfl⟩ := ι <;> simp only [side, seen_move, pub_move] <;> exact ite_move rfl rfl

theorem program_move : Design.program (order C U y) = Move.program (E := D.setting) C (Design.program y) := by
  simp only [Design.program, Move.program, owner_move, round_eq]
  congr 1
  · exact funext (role_move y)
  · exact funext fun c => c.elim
  · funext s x
    refine ite_map (Option.map (Move.address (E := D.setting) C)) ?_ rfl
    exact Eq.trans (by rfl) (apply_dite (Option.map (Move.address (E := D.setting) C)) _ _ _).symm
  · funext s x
    rw [out_move, Option.map_map, Option.map_map]; rfl
  · funext j l i
    cases l
    exacts [ite_move rfl rfl, rfl]
  · exact funext (side_move y)
end ExactSeeds.Joined.Proof.Deploy
