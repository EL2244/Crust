import RobustTables.Proof.Batches.Program.Runs
import RobustTables.Proof.Batches.Program.Shape
import SeedEngine.Proof.PlainCovered

/-! # The program of a batch meets the rules of the engine and of robust batches -/
noncomputable section
namespace RobustTables.Batch
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinTables.Run.Over (shown wideBits narrowBits coinBits)
open MoulinTables.Run.Worth (keptAt wideAll narrowAll tossAll cellsAll topBits wire_cells)
open MoulinCores.Run (Lin Quad val lin)
open MoulinCores.Run.Wired (Closed In all_left wire_plus lin_value)
namespace Wiring
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : Request F} {L : F.Layout C C'}
  {P : (F.setting C C').Program} {h h' : (F.setting C C').Hand}

/-! ## Streams with the same sources -/
/-- A value that reads no mask is the same on streams with the same sources. -/
theorem of_sources {β : Type} {t t' : F.Streams} (hs : ∀ U, (t U).1 = (t' U).1) (g : F.Streams → β)
    (hg : ∀ m : Sets p.Party p.f → F.Values, g (fun U => ((t U).1, m U)) = g t) : g t = g t' :=
  (hg fun U => (t' U).2).symm.trans (congrArg g (funext fun U => Prod.ext (hs U) rfl))
theorem shown_sources {t t' : F.Streams} (hs : ∀ U, (t U).1 = (t' U).1) : shown t 0 = shown t' 0 :=
  of_sources hs (shown · 0) fun _ => funext fun y => by
    rcases y with _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ <;> rfl
theorem sources (ha : (matching P).Alike h h') (U) : (h.t U).1 = (h'.t U).1 :=
  if hU : U = C' then by rw [hU]; exact (congrArg (fun y : F.Sources × F.Values => y.1) ha.2.1 :) else congrArg _ (known_eq ha.1 hU)
theorem mask_sub (ha : (matching P).Alike h h') (y) : ∑ U, (h.t U).2 y - ∑ U, (h'.t U).2 y = (h.t C').2 y - (h'.t C').2 y := by
  rw [← sum_sub_distrib]
  exact sum_eq_single C' (fun U _ hU => by rw [known_eq ha.1 hU, sub_self]) fun z => (z (mem_univ _)).elim
theorem mask_iff (ha : (matching P).Alike h h') (y) : ∑ U, (h.t U).2 y = ∑ U, (h'.t U).2 y ↔ (h.t C').2 y = (h'.t C').2 y := by
  rw [← sub_eq_zero, mask_sub ha, sub_eq_zero]

theorem splits : P.Splits (matching P) := fun t => by
  have s (a) : Setting.pick (G := F.setting C C') a t C' = a := pick_plus (G := F.setting C C') a t
  refine ⟨fun a hr hp => ?_, fun m => ⟨((t C').1, fun x => if P.Matched x then m x else (t C').2 x), ?_, fun x hx => ?_⟩⟩
  · simp only [matching, s] at hr hp
    refine Prod.ext (congrArg (fun y : F.Sources × F.Values => y.1) hr :) (funext fun x => ?_)
    by_cases hx : P.Matched x
    · exact hp x hx
    · exact (if_neg hx).symm.trans ((congrArg (fun y : F.Sources × F.Values => y.2 x) hr :).trans (if_neg hx))
  · simp only [matching, s]
    exact Prod.ext rfl (funext fun x => ite_congr rfl (fun _ => rfl) fun hx => if_neg hx)
  · simp only [matching, s]
    exact if_pos hx

theorem ordered (hF : F.Ok) : (o.program L).Ordered (matching (o.program L)) := fun h h' x e y _ ha _ hm hp => by
  obtain ⟨hy, k⟩ := matched_iff.1 hm
  have c := hF.circuits
  have src := sources ha
  have low (z : F.Spot) (hz : o.Has z.item) (g : Gate z) (hr : z.round < y.round) (e) : keptAt h.t e z = keptAt h'.t e z :=
    congrArg (· + e z) ((mask_iff ha z).2 (hp z (matched_iff.2 ⟨hz, g⟩)
      ((round_uses (L := L) ⟨hz, .inr g⟩).trans_lt (hr.trans_eq (round_uses (L := L) ⟨hy, .inr k⟩).symm))))
  have kept {u u' : (F.kind y.sort).V} (hu : u = u') : u - ∑ U, (h.t U).2 y = u' - ∑ U, (h'.t U).2 y ↔ (h.t C').2 y = (h'.t C').2 y := by
    rw [hu, sub_right_inj, mask_iff ha]
  have coin (a) : coinBits h.t a = coinBits h'.t a := of_sources src (coinBits · a) fun _ => rfl
  change _ ↔ (h.t C').2 y = (h'.t C').2 y
  cases y with
  | wide a i y =>
    rw [truth_wide hy, truth_wide hy]
    refine kept (Quad.value_congr (c.1.1 y).2.2 _ ?_)
    rintro (v | v) hv
    exacts [of_sources src (wideBits · a i v) fun _ => by cases v <;> rfl, low (.wide a i v) hy trivial hv _]
  | narrow a i y =>
    rw [truth_narrow hy, truth_narrow hy]
    refine kept (Quad.value_congr (c.2.1.1 y).2.2 _ ?_)
    rintro (v | v) hv
    exacts [of_sources src (narrowBits · a i v) fun _ => by cases v <;> rfl, low (.narrow a i v) hy trivial hv _]
  | toss a y =>
    rw [truth_toss hy, truth_toss hy]
    refine kept (Quad.value_congr (c.2.2.layered.1 y).2.2 _ ?_)
    rintro (v | v) hv
    exacts [congrFun (coin a) v, low (.toss a v) hy trivial hv _]
  | cells a y =>
    have l := c.2.2.layered.2 y
    rw [truth_cells hy, truth_cells hy]
    refine kept (Quad.value_congr l.2.2 _ ?_)
    rintro ((b | b) | z) hv
    · exact of_sources src (topBits · a b) fun _ => rfl
    · refine Lin.value_congr (Lin.reads_all _) _ ?_
      rintro (v | v) -
      exacts [congrFun (coin a) v, low (.toss a v) hy trivial (by have := (c.2.2.layered.1 v).2.1; have := l.1; simp only [Spot.round]; omega) _]
    · exact low (.cells a z) hy trivial (Nat.add_lt_add_left hv _) _
  | _ => exact k.elim

theorem unread : (o.program L).Unread (matching (o.program L)) := by
  refine ⟨fun h h' _ ha => ⟨fun x x' e e' y hy => ?_, fun _ _ _ _ _ _ _ hy => (not_sum hy).elim, fun j x e u y => ?_,
    fun _ _ _ _ _ _ hy => (not_note hy).elim, fun _ => rfl⟩, fun _ hy => (not_covered hy).elim⟩
  · obtain ⟨r, rfl, hr⟩ := opens_fixed hy
    rw [truth_square hr, truth_square hr, shown_sources (sources ha)]
  · unfold Program.privately
    split
    exacts [(not_sum ‹_›).elim, rfl]

theorem apart : (o.program L).Apart (matching (o.program L)) := fun _ h h' e _ ha hp => by
  have plus : h.t C' = h'.t C' := Prod.ext (sources ha C') (funext fun x =>
    if hx : (o.program L).Matched x then hp x hx (not_loose x)
    else (if_neg hx).symm.trans ((congrArg (fun y : F.Sources × F.Values => y.2 x) ha.2.1 :).trans (if_neg hx)))
  have ht : h.t = h'.t := funext fun U => if hU : U = C' then by rw [hU, plus] else known_eq ha.1 hU
  have same {x S φ} (r : (o.program L).role x = .kept S φ ∨ ∃ how, (o.program L).role x = .opened S φ how) :
      φ.All (fun w => (o.program L).wire w none h e = (o.program L).wire w none h' e) ∧
        (o.program L).masked x none h = (o.program L).masked x none h' :=
    have := all_left (form_in r False)
    have w {w : (F.setting C C').Wire (F.kind (Spot.sort x))} (hw : (o.program L).Placed False w) := wire_congr (o.program L) none e hw ht ha.2.2.2 ha.2.2.1
    ⟨⟨fun t m => ⟨w (this.1 t m).1, w (this.1 t m).2.1, (this.1 t m).2.2⟩, fun y m => w (this.2 y m)⟩, by unfold Program.masked; rw [ht]⟩
  refine ⟨fun x => ?_, fun c => c.elim, fun _ hj => absurd hj (notMem_empty _), fun ι => ι.1.elim⟩
  rcases role_of o L x with ⟨-, r⟩ | ⟨-, -, -, _, _, -, r⟩ | ⟨-, -, -, _, r⟩
  · rw [r]; trivial
  · have := same (.inr ⟨_, r⟩); rwa [r]
  · have := same (.inl r); rwa [r]

/-! ## Wires with one value in two hands -/
variable (P h h') in
/-- The wire has one value in both hands. -/
def Same (e e' : F.Values) {k : Kind p.Party F.R.Slot} (w : (F.setting C C').Wire k) : Prop := P.wire w none h e = P.wire w none h' e'
section Same
variable {e e' : F.Values}
theorem closed_same {view : F.Values → F.Values} (hv : view e = view e') : Closed (G := F.setting C C') view (Same P h h' e e') :=
  ⟨fun _ _ => by rw [Same, wire_public, wire_public, hv], fun a b _ => by rw [Same, wire_plus, wire_plus, a, b],
    fun _ _ a => by rw [Same, wire_map, wire_map, hv, a]⟩
theorem same_map {k k' : Kind p.Party F.R.Slot} {w : (F.setting C C').Wire k} (m : k.Map k') (a : Same P h h' e e' w) :
    Same P h h' e e' (w.map fun _ => m) := by rw [Same, wire_map, wire_map, a]
theorem same_family (hs : ∀ U, (h.t U).1 = (h'.t U).1) {k : Kind p.Party F.R.Slot} (s S) (g : F.Sources → k.W) :
    Same P h h' e e' (Wire.family (G := F.setting C C') s S fun t => g t.1) := by
  rw [Same, wire_family_none, wire_family_none]; simp only [hs]
end Same

/-- **Masks cancel.** Open places and outputs follow from the sources. -/
theorem cancels (hF : F.Ok) : (o.program L).Cancels (matching (o.program L)) := by
  intro h h' x named r _ ha _ e e' _
  have src := sources ha
  obtain ⟨v, -, w, -⟩ := valuesShown p F C C' L o h x named r hF
  obtain ⟨v', -, w', -⟩ := valuesShown p F C C' L o h' x named r hF
  refine ⟨fun y hr => ⟨fun z => ?_, (summed_zero ..).trans (summed_zero ..).symm⟩,
    fun hd => ⟨fun c => c.elim, funext fun ι => ι.1.elim, fun _ => rfl, fun _ s y u hu => ?_⟩⟩
  · rw [v y _ z hr, v' y _ z hr, shown_sources src]
  replace hd : F.depth ≤ r := hd
  unfold Frame.depth at hd
  have pub : (o.program L).pub e = (o.program L).pub e' := funext fun y => by rw [w, w', shown_sources src]
  have seen {y : F.Spot} (hy : o.Has y.item) (k : Shows y) (g : F.Values) : (o.program L).pub g y = g y := (pub_eq g y).trans (if_pos ⟨hy, k⟩)
  have cl := closed_same (P := o.program L) (h := h) (h' := h') pub
  have dr (s k) (g : F.Sources → (F.kind k).V) : In (G := F.setting C C') s (Same (o.program L) h h' e e') (draw s k g) :=
    ⟨same_family src _ _ fun t => val _ (g t), rfl⟩
  have own (s k l) (g : F.Sources → (F.kind k).V) : Same (o.program L) h h' e e' (owned s k l g) := same_family src _ _ fun t => val _ (g t)
  change o.out s y = some u at hu
  change Same (o.program L) h h' e e' u.wire
  rcases s with _ | m | _ | s | _ | _ | _ | _
  · obtain ⟨a, j⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu with hy; cases hu
    have c := hF.circuits.2.2.layered
    refine (lin_value _ h _ _ _ _ _ (Lin.reads_all _) fun v _ => wire_cells _ h _ a v).trans
      (Eq.trans ?_ (lin_value _ h' _ _ _ _ _ (Lin.reads_all _) fun v _ => wire_cells _ h' _ a v).symm)
    rw [cells_run c.1 c.2 (show o.Has (false, a) from hy) (by omega), cells_run c.1 c.2 (show o.Has (false, a) from hy) (by omega),
      of_sources src (topBits · a) fun _ => rfl, of_sources src (coinBits · a) fun _ => rfl]
  · obtain ⟨a, i⟩ := y
    simp only [Request.out] at hu; split_ifs at hu with hy; cases hu
    exact (all_nonceWire cl same_map (fun _ _ => (dr _ _ _).1) (fun g => ⟨fun r z => seen (y := .square r) (show o.Has r.item from z ▸ hy.1) trivial g,
      fun l z => seen (y := .lifted l) (show o.Has l.item from z ▸ hy.1) trivial g⟩) _ _).1
  · obtain ⟨a, i⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact (dr _ .zero _).1
  · obtain ⟨a, i⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact (dr _ (.lane s) _).1
  · rcases y with ⟨a, _ | c⟩
    swap
    · cases hu
    simp only [Request.out, Order.out] at hu; split_ifs at hu with hy; cases hu
    exact (cl.plus (dr _ .wide _) (cl.const fun g => by rw [seen (y := .difference a) hy trivial])).1
  · obtain ⟨a, l, b⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    exact own _ .key _ _
  · obtain ⟨a, x⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu; cases hu
    split
    exacts [own _ .toss _ _, (dr _ .toss _).1]
  · obtain ⟨a, l, b⟩ := y
    simp only [Request.out, Order.out] at hu; split_ifs at hu <;> cases hu
    exacts [(dr _ .guard _).1, own _ .guard _ _]

theorem good (hF : F.Ok) {X : Rules F C C'} (hX : X.Ok) (hT : 2 * p.f + 1 ≤ p.T) (ho : o.Fits) :
    (o.program (X.layout o)).Good (matching (o.program (X.layout o))) X.profile :=
  { shape := shape hF hX hT ho, separates := (hX o ho).2.2.2.2.2.2.1, meets := fun _ _ _ c => c.elim, splits := splits, ordered := ordered hF
    unread := unread, cancels := cancels hF, apart := apart, gaps := fun z => (not_linked z).elim }
/-- A string that parses holds a request that fits. -/
theorem parse_some {X : Rules F C C'} {x y} (hy : X.profile.parse x = some y) :
    ∃ s o, x = .inr s ∧ X.request s = some o ∧ o.Fits ∧ y = ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩ := by
  rcases x with _ | s
  · cases hy
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact ⟨s, o, rfl, ho, of_decide_eq_true (Option.filter_eq_some_iff.1 ho).2, rfl⟩
end Wiring
open Wiring

/-- **The program meets the rules of the engine and of robust batches, and has no link.** -/
theorem programGood : ProgramGood := fun p F C C' X hF hX hT => by
  refine ⟨⟨fun x y hy => ?_, Nat.le_add_left _ _, ⟨.two, mem_univ _⟩, subset_univ _⟩, fun x y hy => ?_⟩
  all_goals obtain ⟨s, o, -, -, ho, rfl⟩ := parse_some hy
  · refine ⟨good hF hX hT ho, (card_union_le _ _).trans (add_le_add (card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))) ?_)⟩
    rw [filter_false_of_mem fun _ _ ⟨_, c, _⟩ => c.elim]
    exact Nat.zero_le _
  · exact ⟨⟨not_sealed ho, rfl, not_loose, fun _ _ => id⟩, not_linked⟩

end RobustTables.Batch
