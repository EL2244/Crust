import RobustTables.Proof.Batches.Program.Places
import RobustTables.Proof.Batches.Program.Wires

/-! # The program of a batch has its shape -/
noncomputable section
namespace RobustTables.Batch.Wiring
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinTables.Run.Wired (all_scaleTo round_in)
open MoulinCores.Run (Lin Quad)
open MoulinCores.Run.Wired (Closed In all_left all_right all_squared closed_placed)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : Request F} {L : F.Layout C C'}

section Placed
variable {P : (F.setting C C').Program} {b : Prop}
theorem placed_draw (s k g) : In (G := F.setting C C') s (P.Placed b) (draw s k g) := ⟨placed_family _ _ _ _, rfl⟩
theorem placed_heldAt (x) : In (G := F.setting C C') (slotOf x.item) (P.Placed b) (held x) := ⟨placed_held _ _ _ _ _, rfl⟩
theorem placed_wide (a : F.Index) (i v) : In (G := F.setting C C') (F.nonceSlot a) (P.Placed b) (wideWire a i v) := by
  rcases v with (_ | _) | x
  exacts [placed_draw _ .bit _, placed_draw _ .bit _, placed_heldAt (.wide a i x)]
theorem placed_narrow (a : F.Index) (i v) : In (G := F.setting C C') (F.nonceSlot a) (P.Placed b) (narrowWire a i v) := by
  rcases v with (_ | _) | x
  exacts [placed_draw _ .bit _, placed_draw _ .bit _, placed_heldAt (.narrow a i x)]
theorem placed_toss (a : F.Index) (v) : In (G := F.setting C C') (F.kitSlot a) (P.Placed b) (tossWire a v) := by
  rcases v with _ | x
  exacts [placed_draw _ .bit _, placed_heldAt (.toss a x)]
theorem placed_cells (a : F.Index) (v) : In (G := F.setting C C') (F.kitSlot a) (P.Placed b) (cellsWire a v) := by
  rcases v with (_ | _) | x
  exacts [placed_draw _ .bit _, (closed_placed _ b).lin (fun _ => rfl) (Lin.reads_all _) fun v _ => placed_toss a v, placed_heldAt (.cells a x)]
theorem placed_lifted (l) : (liftedForm l).All (In (G := F.setting C C') (slotOf l.item) (P.Placed b)) := by
  rcases l with ⟨a, i, c⟩ | ⟨a, i, c⟩ | ⟨a, c⟩
  exacts [(closed_placed _ b).quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_wide a i v,
    (closed_placed _ b).quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_narrow a i v,
    (closed_placed _ b).quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_toss a v]
theorem placed_mapped {k k' : Kind p.Party F.R.Slot} {w : (F.setting C C').Wire k} (m : k.Map k') (h : P.Placed b w) :
    P.Placed b (w.map fun _ => m) := placed_map _ h _
end Placed

/-- The wires of a kept or open place read no lasting wire, and lie in the slot of the place. -/
theorem form_in {x S φ} (h : (o.program L).role x = .kept S φ ∨ ∃ how, (o.program L).role x = .opened S φ how) (b : Prop) :
    φ.All (In (G := F.setting C C') (slotOf x.item) ((o.program L).Placed b)) := by
  have hu : Uses o x := uses_of_role (L := L) fun z => by rcases h with h | ⟨_, h⟩ <;> cases z.symm.trans h
  have hx := hu.1
  have cl := closed_placed (o.program L) b
  cases x with
  | square r => rw [role_square hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h; exact all_squared (placed_draw _ _ _)
  | wide a i x =>
    rw [role_wide hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_wide a i v
  | narrow a i x =>
    rw [role_narrow hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_narrow a i v
  | toss a x =>
    rw [role_toss hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_toss a v
  | cells a x =>
    rw [role_cells hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact cl.quad (fun _ => rfl) (Quad.reads_all _) fun v _ => placed_cells a v
  | lifted l =>
    rw [role_lifted hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    exact ⟨(placed_lifted l).1, fun w hw => (List.mem_cons.1 hw).elim (· ▸ placed_draw _ .bit _) ((placed_lifted l).2 w)⟩
  | cover a c => exact hu.2.elim False.elim False.elim
  | difference a =>
    rw [role_difference hx] at h; rcases h with h | ⟨_, h⟩ <;> cases h
    refine ⟨nofun, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact placed_draw _ _ _
    · rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      · exact all_scaleTo placed_mapped _ _ (all_upWire cl (placed_draw _ _ _).1 fun _ => rfl)
      · exact all_scaleTo placed_mapped _ _ (all_bitWire cl (placed_draw _ _ _).1 (fun _ => rfl) fun _ => rfl)
theorem packs_of {x b} (hc : (o.program L).Checked x) (hr : (o.program L).round x = (o.program L).when (.bundle b)) :
    (o.program L).Packs x b := by
  unfold Program.Packs
  rcases hc with ⟨S, φ, e⟩ | ⟨how, S, φ, e⟩
  · have := all_right (form_in (.inl e) False); rw [e]; exact ⟨hr, this⟩
  · have := all_right (form_in (.inr ⟨how, e⟩) False); rw [e]; exact ⟨hr, this⟩
/-- A ring with rows is one of the two that the batch names. -/
theorem into_mem {s c} (h : ((o.program L).into s c).isSome) : c = .two ∨ c = .more L.small := by
  rcases c with _ | m | _ | _
  exacts [.inl rfl, m.elim, .inr (by cases s <;> cases z : L.small <;> simp [Request.program, Order.program, z] at h ⊢),
    .inr (by cases s <;> cases z : L.small <;> simp [Request.program, Order.program, z] at h ⊢)]
theorem placed_out (s y u) (hu : (o.program L).out s y = some u) :
    (o.program L).Placed False u.wire ∧ ∀ j ∈ u.knows, (o.program L).Known j u.wire := by
  have cl := closed_placed (o.program L) False
  have own {s k l g} : (o.program L).Placed False (owned s k l g) ∧ ∀ j ∈ ({l} : Finset p.Party), (o.program L).Known j (owned s k l g) :=
    ⟨placed_family _ _ _ _, fun j hj => mem_singleton.1 hj ▸ known_known _ _ _⟩
  change o.out s y = some u at hu
  rcases s with _ | n | _ | s | _ | _ | _ | _
  · obtain ⟨a, j⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact ⟨(cl.lin (fun _ => rfl) (Lin.reads_all _) fun v _ => placed_cells a v).1, nofun⟩
  · obtain ⟨a, i⟩ := y
    simp only [Request.out] at hu; split_ifs at hu; cases hu
    exact ⟨(all_nonceWire cl placed_mapped (fun _ _ => (placed_draw _ _ _).1) (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) _ _).1, nofun⟩
  · obtain ⟨a, i⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact ⟨(placed_draw _ .zero _).1, nofun⟩
  · obtain ⟨a, i⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact ⟨(placed_draw _ (.lane s) _).1, nofun⟩
  · rcases y with ⟨a, _ | c⟩
    swap
    · cases hu
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact ⟨(cl.plus (placed_draw _ .wide _) (cl.const fun _ => rfl)).1, nofun⟩
  · obtain ⟨a, l, b⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact own
  · obtain ⟨a, x⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    split
    exacts [own, ⟨(placed_draw _ .toss _).1, nofun⟩]
  · obtain ⟨a, l, b⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu <;> cases hu
    exacts [⟨(placed_draw _ .guard _).1, nofun⟩, own]

variable (hF : F.Ok)
include hF
theorem fitted (panel : ∀ x S φ, ((o.program L).role x = .kept S φ ∨ ∃ how, (o.program L).role x = .opened S φ how) → (o.program L).Panel S φ)
    (checks : ∀ x, (o.program L).Checked x → (o.program L).Checks x.sort) (x) : (o.program L).Fitted x := by
  unfold Program.Fitted
  rcases role_of o L x with ⟨n, e⟩ | ⟨u, -, -, _, _, -, e⟩ | ⟨u, -, -, _, e⟩
  · rw [e]; exact round_idle n
  · have := And.intro ((round_in hF x).1.trans_eq (round_uses (L := L) u).symm) (And.intro (panel _ _ _ (.inr ⟨_, e⟩))
      (And.intro (all_left (form_in (.inr ⟨_, e⟩) ((o.program L).Sealed ∧ ¬ (o.program L).Opens x .fixed))) (checks x (.inr ⟨_, _, _, e⟩))))
    rwa [e]
  · have := And.intro ((round_in hF x).1.trans_eq (round_uses (L := L) u).symm) (And.intro (panel _ _ _ (.inl e))
      (And.intro (all_left (form_in (.inl e) ((o.program L).Sealed ∧ ¬ (o.program L).Opens x .fixed))) (checks x (.inl ⟨_, _, e⟩))))
    rwa [e]
/-- **The shape.** -/
theorem shape {X : Rules F C C'} (hX : X.Ok) (hT : 2 * p.f + 1 ≤ p.T) (ho : o.Fits) : (o.program (X.layout o)).Shape X.profile where
  preparers := ⟨subset_rfl, hT.trans ho.2.1⟩
  places x := ⟨fitted hF (hX o ho).1 (hX o ho).2.2.2.2.2.2.2.2.2.1 x, by
    by_cases hx : Uses o x
    exacts [(round_uses hx).trans_le (round_in hF x).2, (round_idle hx).trans_le (Nat.zero_le _)]⟩
  depth := by change 1 ≤ F.depth; unfold Frame.depth; omega
  claims c := c.elim
  outputs := placed_out
  link hl := (not_linked hl).elim
  dealers _ hj := absurd hj (notMem_empty _)
  sides ι := ι.1.elim
  wide := (hX o ho).2.1
  narrow := (hX o ho).2.2.1
  rowed _ _ _ := mem_univ _
  lines := (hX o ho).2.2.2.1
  blocks c := ⟨((hX o ho).2.2.2.2.1 c).1, ((hX o ho).2.2.2.2.1 c).2, fun _ => mem_univ _⟩
  folds := (hX o ho).2.2.2.2.2.1
  packs x b h := let ⟨s, c, r⟩ := (hX o ho).2.2.2.2.2.2.2.1 x b h; ⟨s, packs_of c r⟩
  fair := (hX o ho).2.2.2.2.2.2.2.2.1
  rings R e := by
    cases e
    refine ⟨insert_nonempty _ _, subset_univ _, fun c h => ?_⟩
    have : c = .two ∨ c = .more (X.layout o).small := by
      rcases h with ⟨s, h⟩ | h | h
      · exact into_mem h
      · rcases c with _ | m | b
        exacts [.inl rfl, m.elim, .inr (congrArg _ (by_contra fun z => (hX o ho).2.2.2.2.2.2.2.2.2.2 (Bool.eq_not.2 z ▸ h)))]
      · exact (not_linked h.1).elim
    simpa using this

end RobustTables.Batch.Wiring
