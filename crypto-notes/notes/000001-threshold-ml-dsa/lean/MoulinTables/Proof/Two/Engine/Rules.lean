import MoulinTables.Proof.Two.Engine.Rules.Order

/-! # The program of a batch meets the rules of the engine -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain _root_.MoulinTables.Two.Run.Frame _root_.MoulinTables.Two.Run.Frame.Order
open MoulinCores.Run (Lin Quad Circuit)
open MoulinCores.Circuits (Bit number square)
namespace Wired
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-- **Masks cancel.** Equal replies at covered places fix all hidden sources, and the gates compute their circuits. -/
theorem cancels (hF : F.Ok) : (o.program L).Cancels (Frame.matching (o.program L)) := by
  intro h h' x named r hV ha hl e e' cov
  refine ⟨fun y _ => ⟨fun z => ?_, summed_sealed sealed unread hV ha _ _ y⟩,
    fun hd => ⟨fun c => c.elim, funext fun ι => ι.1.elim, fun _ => rfl, fun _ s y u hu => ?_⟩⟩
  · exact (opens_iff.1 z).2.elim (nomatch ·.1) (nomatch ·.1)
  have n := near_of (ρ := 0) ha nofun
  have hV' := values_alike hV hl
  replace hd : F.depth ≤ r := hd
  have deep : F.wide.gates.depth ≤ r ∧ F.narrow.gates.depth ≤ r ∧ F.kit.toss.depth + F.kit.cells.depth ≤ r := by unfold Frame.depth at hd; omega
  have tr (y : F.Spot) (hy : o.Has y.index) := And.intro (run_true hF (L := L) (h := h) (x := x) (named := named) hy ((round_in hF y).2.trans hd))
    (run_true hF (L := L) (h := h') (x := x) (named := named) hy ((round_in hF y).2.trans hd))
  have cv (y : F.Spot) (hy : o.Has y.index) (hc : cls y = .covered) : e y = e' y :=
    cov y (opens_covered.2 ⟨hy, hc⟩) ((round_has hy).trans_le ((round_in hF y).2.trans hd))
  have sq (y : F.Root) (hy : o.Has y.index) : e (.square y) = e' (.square y) :=
    (tr (.square y) hy).1.trans (((unread.1 h h' hV ha).1 x x _ _ (.square y) (opens_fixed.2 ⟨hy, rfl⟩)).trans (tr (.square y) hy).2.symm)
  have pub : (o.program L).pub e = (o.program L).pub e' := funext fun y => by
    by_cases hy : o.Has y.index
    · by_cases k : cls y = .kept
      · unfold Program.pub
        cases y <;> first | (cases k; done) | rw [role_wide hy] | rw [role_narrow hy] | rw [role_toss hy] | rw [role_cells hy]
      · rw [pub_has hy k, pub_has hy k]
        cases y <;> first | exact sq _ hy | exact cv _ hy rfl | exact absurd rfl k
    · unfold Program.pub; rw [role_idle hy]
  have coin (a : F.Index) : (fun b => tot h.t (·.1.coin a b)) = fun b => tot h'.t (·.1.coin a b) :=
    funext fun b => (tot_iff n.known (·.1.coin a b)).2 (congrArg (· a b) n.coin :)
  have bit (l : F.Lifted) (hy : o.Has l.index) : liftedBit h.t e l = liftedBit h'.t e' l := by
    rcases l with ⟨a, i, b⟩ | ⟨a, i, b⟩ | ⟨a, b⟩
    · exact congrArg ((F.wide.out b).value ()) ((wide_run hF hy deep.1 i).trans ((congrArg _ (funext fun v => n.wideBits 0 hy i (.inl v) nofun)).trans
        (wide_run hF hy deep.1 i).symm))
    · exact congrArg ((F.narrow.out b).value ()) ((narrow_run hF hy deep.2.1 i).trans ((congrArg _ (funext fun v => n.narrowBits 0 hy i (.inl v) nofun)).trans
        (narrow_run hF hy deep.2.1 i).symm))
    · exact congrArg ((F.kit.low b).value ()) ((toss_run hF hy (by omega)).trans ((congrArg _ (coin a)).trans (toss_run hF hy (by omega)).symm))
  have mask (l : F.Lifted) (hy : o.Has l.index) : rootAt h.t (.mask l) = rootAt h'.t (.mask l) := by
    have := (tr (.lifted l) hy).1.symm.trans ((cv (.lifted l) hy rfl).trans (tr (.lifted l) hy).2)
    rw [truth_lifted h x _ hy, truth_lifted h' x _ hy, liftedBit_prior hF hy, liftedBit_prior hF hy, bit l hy] at this
    exact Proof.eq_of_square (n.squares _ ⟨hy, trivial⟩) (add_left_cancel this)
  -- What a covered place reads of the earlier replies.
  have early (z : F.Spot) : (o.program L).pub (prior o L z e) = (o.program L).pub (prior o L z e') := funext fun y => by
    have := congrFun pub y
    unfold Program.pub at this ⊢
    split <;> rename_i k <;> first | (rw [k] at this; exact ite_congr rfl (fun _ => this) fun _ => rfl) | rfl
  have seen (b : Bool) {a : F.Index} (ha : o.Has a) (g : F.Values) : (∀ r : F.Root, r.part = (b, a) → (o.program L).pub g (.square r) = g (.square r)) ∧
      ∀ l : F.Lifted, l.part = (b, a) → (o.program L).pub g (.lifted l) = g (.lifted l) :=
    ⟨fun r z => pub_has (x := .square r) (show o.Has r.index from root_part z ▸ ha) nofun g,
      fun l z => pub_has (x := .lifted l) (show o.Has l.index from lifted_part z ▸ ha) nofun g⟩
  have cell (a : F.Index) (hy : o.Has a) (b) : rootAt h.t (.cell a b) = rootAt h'.t (.cell a b) := by
    have := (tr (.difference a) hy).1.symm.trans ((cv (.difference a) hy rfl).trans (tr (.difference a) hy).2)
    have s (b : Fin 22) := n.squares (.cell a b) ⟨hy, trivial⟩
    have θ (b : Fin 22) : prior o L (.difference a) e' (.square (.cell a b)) = prior o L (.difference a) e (.square (.cell a b)) :=
      ((seen false hy _).1 _ rfl).symm.trans ((congrFun (early _) _).symm.trans ((seen false hy _).1 _ rfl))
    rw [truth_difference x _ hV hy, truth_difference x _ hV' hy, low_sum n.known (fun b => mask _ hy) (early _)
      (fun g b => ⟨(seen false hy g).1 _ rfl, (seen false hy g).2 _ rfl⟩),
      (tot_iff n.known fun t => (-(t.1.piece a).turn (t.1.round a) : Dial)).2 (by simp only [Piece.turn, n.mask, n.round]), add_right_inj, add_left_inj] at this
    exact Proof.eq_of_square (s b) (MoulinTables.Run.Wired.weighed_inj (n := 21) le_rfl s (this.trans (congrArg _ (funext fun b => congrArg _ (θ b)))) b)
  have roots (r : F.Root) (hy : o.Has r.index) : rootAt h.t r = rootAt h'.t r := by
    rcases r with l | ⟨a, i⟩ | ⟨a, b⟩
    exacts [mask l hy, n.sign a i, cell a hy b]
  have src : ∀ U, (h.t U).1 = (h'.t U).1 := fun U => if hU : U = C' then hU ▸ n.toSameRest.sources n.known (fun r z => roots r z.1)
    (fun a hy => funext fun c => by
      have := (tr (.cover a c) hy).1.symm.trans ((cv (.cover a c) hy rfl).trans (tr (.cover a c) hy).2)
      rw [truth_cover x _ hV hy, truth_cover x _ hV' hy, cover_prods n.known hl (fun r z => roots r (root_part z ▸ hy)) (early _) (seen true hy)] at this
      exact (word p.row).injective ((tot_iff n.known fun t => word p.row ((t.1.piece a).1 c)).1 (sub_right_injective this)))
    fun a hy => funext fun i => by
      have := (tr (.gram a i) hy).1.symm.trans ((cv (.gram a i) hy rfl).trans (tr (.gram a i) hy).2)
      rw [truth_gram h x _ hy, truth_gram h' x _ hy, hl] at this
      exact (tot_iff n.known fun t => (t.1.piece a).2.1 i).1 (sub_right_injective this)
    else congrArg _ (n.known U hU)
  have cl := closed_same (o := o) (L := L) (h := h) (h' := h') pub
  have dr (s k) (g : F.Sources → (F.kind k).V) : MoulinCores.Run.Wired.In (G := F.setting C C') s (Same o L h h' e e') (draw s k g) :=
    ⟨same_family src _ _ fun t => MoulinCores.Run.val _ (g t), rfl⟩
  have own (s k l) (g : F.Sources → (F.kind k).V) : Same o L h h' e e' (owned s k l g) := same_family src _ _ fun t => MoulinCores.Run.val _ (g t)
  change o.out s y = some u at hu
  change Same o L h h' e e' u.wire
  rcases s with _ | m | _ | s | _ | i | _ | _
  · obtain ⟨a, j⟩ := y
    simp only [Order.out] at hu; split_ifs at hu with hy; cases hu
    rw [Same, wire_verdict, wire_verdict, cells_run hF hy deep.2.2, cells_run hF hy deep.2.2, coin a]
    simp only [cell a hy]
  · obtain ⟨a, i⟩ := y
    simp only [Order.out] at hu; split_ifs at hu with hy; cases hu
    exact (all_nonceWire cl same_map (fun r z => same_root n.known (roots r (root_part z ▸ hy.1))) (seen true hy.1) _ _ _).1
  · obtain ⟨a, i⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    exact (dr _ .zero _).1
  · obtain ⟨a, i⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    exact (dr _ (.lane s) _).1
  · exact y.elim
  · rcases y with ⟨a, c⟩ | ⟨a, c⟩ | a | _ | _ <;> simp only [Order.out] at hu <;> split_ifs at hu with hy <;> cases hu
    · exact (cl.plus (dr _ (.small i) _) (cl.const fun g => by beta_reduce; rw [pub_has (x := .cover a c) hy nofun])).1
    · exact (cl.plus (dr _ (.small i) _) (cl.const fun g => by beta_reduce; rw [pub_has (x := .gram a c) hy nofun])).1
    · exact (cl.plus (dr _ (.small i) _) (cl.const fun g => by beta_reduce; rw [pub_has (x := .difference a) hy nofun])).1
    exacts [own _ (.small i) _ _, own _ (.small i) _ _]
  · obtain ⟨a, l, b⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    exact own _ .key _ _
  · obtain ⟨a, x⟩ := y
    simp only [Order.out] at hu; split_ifs at hu; cases hu
    split
    exacts [own _ .toss _ _, (dr _ .toss _).1]

theorem good (hF : F.Ok) {X : F.Rules C C'} (hX : X.Ok) (ho : o.Fits) :
    (o.program (X.layout o)).Good (Frame.matching (o.program (X.layout o))) X.profile :=
  { shape := shape hF hX ho, separates := (hX o ho).2.2.2.2.2.2.1, meets := fun _ _ _ c => c.elim, splits := splits, ordered := ordered hF
    unread := unread, cancels := cancels hF, apart := fun z => (z sealed).elim, gaps := fun z => (not_linked z).elim }
end Wired

/-- **The program is sealed and meets the rules of the engine.** -/
theorem programGood : ProgramGood := fun p F C C' X hF hX => by
  refine ⟨⟨fun x y hy => ?_, Nat.le_add_left _ _, ⟨.two, mem_univ _⟩, subset_univ _⟩, fun _ => ⟨Wired.sealed, Wired.not_linked⟩⟩
  rcases x with o | x
  · simp only [Frame.Rules.profile] at hy
    split_ifs at hy with hs
    cases hy
    refine ⟨Wired.good hF hX hs, (card_union_le _ _).trans (add_le_add (card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))) ?_)⟩
    rw [filter_false_of_mem fun _ _ ⟨_, c, _⟩ => c.elim]
    exact Nat.zero_le _
  · cases hy

/-- **The setting is in bounds.** The field `K` has characteristic 2, since the points of bits embed in it. -/
theorem setting_ok {p : Profile} (F : Frame p) {C : Finset p.Party} {C' : Sets p.Party p.f} (one : 1 ≤ p.f) (within : C ⊆ C'.1) :
    (F.setting C C').Ok where
  one := one
  within := within
  field := Field.toIsField F.R.K
  char := by
    have two : ((2 : ℕ) : F.R.K) = 0 := by rw [← map_natCast F.embE, CharP.cast_eq_zero, map_zero]
    exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 two
  order := orderOf_one
  pointE := F.pointsE.1
  slotE := F.pointsE.2
  pointQ m := m.elim
  slotQ m := m.elim
  free m := m.elim
  sizes m := m.elim

end MoulinTables.Two.Run
