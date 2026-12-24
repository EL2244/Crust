import MoulinCores.Proof.Engine.Deployed

/-! # A program may leave out the rings in which it tests nothing, and no other -/
noncomputable section
namespace MoulinCores.Run.Reading
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame
variable {p : Profile} {F : Frame p}

/-- The rings in which a request has something to test. -/
def Needed (o : F.Order) : Ring → Prop
  | .two => True | .odd _ => o.dealers.Nonempty | .more false => o.program = .nonces | .more true => o.program = .kits
/-- The plan that names these rings alone, and folds no other. -/
def least (L : F.Plan) (o : F.Order) : F.Plan := { L with rings := some (univ.filter (Needed o)), blocks c := if Needed o c then L.blocks c else [] }
/-- The deployment with these plans. -/
def leastAll (D : F.Deployment) : F.Deployment := ⟨fun o => least (D.plan o) o, D.read⟩

theorem row_none {L : F.Plan} {o : F.Order} {c} (h : ¬ Needed o c) (l) : o.row L c l = none := by
  have two : c ≠ .two := fun e => h (e ▸ trivial)
  cases l with
  | place x =>
    refine ite_eq_right_iff.2 fun e => ?_
    cases x <;> cases e <;> first | exact (two rfl).elim | exact if_neg fun z => h z.1
  | _ => exact if_neg fun z => two z.1
theorem least_ok {L : F.Plan} {o : F.Order} (ok : L.Ok o) : (least L o).Ok o := by
  refine ⟨ok.panels, ok.wide, ok.narrow, ok.trees, ok.rows, ⟨fun c => ?_, ite_eq_right_iff.2 fun _ => ok.blocks.2⟩, fun c s => ?_, ok.groups,
    ok.bundles, ok.tags, fun R h => ?_, ok.fair⟩
  · by_cases h : Needed o c
    · rw [show (least L o).blocks c = L.blocks c from if_pos h]; exact ok.blocks.1 c
    · rw [show (least L o).blocks c = [] from if_neg h]; exact ⟨Nat.zero_le _, nofun⟩
  · by_cases h : Needed o c
    · rw [show (least L o).blocks c = L.blocks c from if_pos h]; exact ok.folds c s
    · rw [show (least L o).blocks c = [] from if_neg h]
      refine (if_neg fun z => z rfl).mpr (.inl (List.sum_eq_zero fun x hx => ?_))
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      rw [row_none h]; exact ite_self _
  · cases h
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨trivial, id, id, id, fun c z => by_contra fun n => z (if_neg n)⟩
theorem no_dealers {o : F.Order} : ¬ o.dealers.Nonempty ↔ ∀ a g, ¬ o.New a (F.home g) ∨ F.e.dealers = 0 := by
  refine ⟨fun h a g => by_contra fun z => ?_, fun h ⟨j, hj⟩ => ?_⟩
  · obtain ⟨x, y⟩ := not_or.1 z
    exact h ⟨_, mem_image_of_mem _ (a := (a, g, ⟨0, Nat.pos_of_ne_zero y⟩)) (mem_filter.2 ⟨mem_univ _, not_not.1 x⟩)⟩
  · obtain ⟨⟨a, g, d⟩, hc, -⟩ := mem_image.1 hj
    exact (h a g).elim (· (mem_filter.1 hc).2) fun z => (z ▸ d).elim0

/-- **The least set of rings.** A deployment in bounds stays in bounds if each plan names only the rings in which its request has something to test,
and folds no other. A batch of kits then names the ring for bits and the ring modulo `2^41`, a batch of nonces the ring for bits and the ring modulo
`2^17`, and a batch of attempts the ring for bits and, if it has a dealer, the ring for residues. Each plan in bounds that names rings names these. -/
theorem least_rings (D : F.Deployment) (k : ℕ) (ok : D.Ok k) : (leastAll D).Ok k ∧ ∀ o : F.Order,
    (o.program = .kits → ((leastAll D).plan o).rings = some {.two, .more true}) ∧
    (o.program = .nonces → ((leastAll D).plan o).rings = some {.two, .more false}) ∧
    (o.program = .attempts → ((leastAll D).plan o).rings = some (if o.dealers.Nonempty then {.two, .odd ()} else {.two})) ∧
    ∀ L : F.Plan, L.Ok o → ∀ R R', ((leastAll D).plan o).rings = some R → L.rings = some R' → R ⊆ R' := by
  refine ⟨⟨ok.profile, ok.frame, ok.sizes, ok.link, fun o h => least_ok (ok.plans o h), ok.fields⟩, fun o => ?_⟩
  have none (h : o.program ≠ .attempts) : ¬ o.dealers.Nonempty := no_dealers.2 fun _ _ => .inl fun z => h z.1.1
  refine ⟨fun h => congrArg some (ext fun c => ?_), fun h => congrArg some (ext fun c => ?_), fun h => congrArg some (ext fun c => ?_),
    fun L hL R R' e e' c hc => ?_⟩
  · have := none (by simp [h]); rcases c with _ | _ | _ | _ <;> simp [Needed, h, this]
  · have := none (by simp [h]); rcases c with _ | _ | _ | _ <;> simp [Needed, h, this]
  · split_ifs with z <;> rcases c with _ | _ | _ | _ <;> simp [Needed, h, z]
  · cases e
    obtain ⟨a, b, x, y, -⟩ := hL.rings R' e'
    have hc := (mem_filter.1 hc).2
    rcases c with _ | _ | _ | _
    exacts [a, b hc, x hc, y hc]

/-- **Control.** Let the layout for a batch of nonces name rings and leave out the ring modulo `2^17`. Then the rules are not in bounds, the program
fails the engine's premise on its shape, and no ring has a row for the square of a sign, so its reply is never checked. -/
theorem no_short {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (o : F.Order) (a : F.Index) (has : o.Has .nonces a)
    (size : o.size ≤ F.most) {R} (named : (X.layout o).rings = some R) (out : .more false ∉ R) :
    let P := o.program' (X.layout o)
    ¬ X.Ok ∧ ¬ P.Shape X.profile ∧ ∀ i c u W v, (P.row c u W v (.place (.sign a i))).prods = [] ∧ (P.row c u W v (.place (.sign a i))).lin = 0 := by
  intro P
  have none (n c) : P.into (.short n) c = none := by
    rcases c with _ | _ | _ | _ <;> first | rfl | exact if_neg fun z => out (z R named)
  refine ⟨fun ok => out (((ok o size).2.2.2.2.2.2.2.2.2.1 R named).2.1 has.1), fun s => ?_, fun i c u W v => ?_⟩
  · have f := (s.places (.sign a 0)).1
    unfold Program.Fitted at f
    rw [Wired.role_sign has] at f
    obtain ⟨c, e⟩ := f.2.2.2
    exact nomatch (congrArg Option.isSome (none _ c)).symm.trans e
  · simp only [Program.row]
    split
    · rename_i e; exact nomatch (none _ c).symm.trans e
    · rename_i e; exact nomatch (none _ c).symm.trans e
    · exact ⟨rfl, rfl⟩

end MoulinCores.Run.Reading
