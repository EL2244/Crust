import LargeTables.Proof.Join.Mid.Tools
import LargeTables.Proof.Join.Mid.KitsLaw

/-! # The law of a batch of kits -/
noncomputable section
namespace LargeTables.Run.Over.Kits
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
variable {p : Profile} {F : Frame p} (n : ℕ) {L : F.Layout}

theorem begins_of {G : Setting} {P : G.Program} (h : ∀ ρ x feed, P.role ρ x ≠ .chosen feed) (C' given priv) {u shift : G.Vals}
    (hu : u ∈ P.pieces.support) (hs : P.Within shift) : P.Begins (P.start C' given priv u shift) := by
  refine ⟨fun ρ x hx => ?_, fun ρ x y e => by simp only [Program.start, e]⟩
  have a := add_mem (P.mem_pieces hu ρ x) (hs ρ x hx); have b := h ρ x
  simp only [Program.start, Program.slice] at hx ⊢
  split <;> simp_all
theorem no_chosen (ρ x feed) : ((F.kits n).program L).role ρ x ≠ .chosen feed := by
  cases ρ <;> cases x <;> simp only [Sketch.program, kits] <;> (try split_ifs) <;> simp

/-- The value of the kit at a set, slot and lane. -/
def spread (v : F.Index → F.bits.A) (i : F.Set') (s : F.σ) (b : F.bits.Lane) : F.bits.A := ∑ a with a.val < n ∧ F.spot a = (i, s, b), v a
theorem spread_add (v v' : F.Index → F.bits.A) (i s b) : spread n (fun a => v a + v' a) i s b = spread n v i s b + spread n v' i s b := sum_add_distrib
theorem spread_spot (v : F.Index → F.bits.A) {a : F.Index} (ha : a.val < n) : spread n v (F.spot a).1 (F.spot a).2.1 (F.spot a).2.2 = v a := by
  rw [spread, sum_eq_single a (fun a' h e => absurd (F.spot.injective (mem_filter.1 h).2.2) e) fun h => absurd (mem_filter.2 ⟨mem_univ _, ha, rfl⟩) h]
theorem spread_congr {v v' : F.Index → F.bits.A} (h : ∀ a, a.val < n → v a = v' a) : spread n v = spread n v' :=
  funext fun _ => funext fun _ => funext fun _ => sum_congr rfl fun a ha => h a (mem_filter.1 ha).2.1
theorem spread_off (v : F.Index → F.bits.A) {i} (h : ¬ Has n i) (s b) : spread n v i s b = 0 :=
  sum_eq_zero fun a ha => absurd ⟨a, (mem_filter.1 ha).2.1, congrArg Prod.fst (mem_filter.1 ha).2.2⟩ h

/-- A projection onto the elements with trace zero. -/
def traceless : F.long.P →+ LinearMap.ker F.long.tr := .mk'
  (fun y => ⟨y - F.long.tr y • F.long.lane (F.lane F.first .long), by
    have : F.long.tr (F.long.lane (F.lane F.first .long)) = 1 := by simpa [Ring.out_one] using Ring.tr_lane (k := F.long.toRing) (F.lane F.first .long) 1
    simp [this]⟩) fun a b => Subtype.ext (by simp only [map_add, add_smul, Submodule.coe_add]; abel)
theorem traceless_of {y : F.long.P} (h : F.long.tr y = 0) : (traceless y).1 = y := by simp [traceless, h]

def rd : F.setting.Vals →+ F.Index → One F := .mk' (fun w a => if a.val < n then
    (fun b => w.2 .long (.o (F.spot a).1 b) (F.spot a).2.1 (F.spot a).2.2, fun b => w.2 .long (.dither (F.spot a).1 b) (F.spot a).2.1 (F.spot a).2.2,
      fun b => F.bits.out (w.1 .bit (.coinIn (F.spot a).1 b) (F.spot a).2.1) (F.spot a).2.2, traceless (w.1 .long (.cover a) F.base)) else 0)
  fun u v => funext fun a => by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]; split_ifs; exacts [rfl, (add_zero _).symm]
def wires (r : F.Index → One F) : (ρ : Rg) → F.Wires ρ → F.σ → (F.kind ρ).P
  | .bit, .coinIn i b => fun s => F.bits.inn (spread n (fun a => (r a).2.2.1 b) i s)
  | .long, .cover a => if a.val < n then Pi.single F.base (r a).2.2.2.1 else 0
  | _, _ => 0
def lifts (r : F.Index → One F) : (ρ : Rg) → F.Lifts ρ → F.σ → F.bits.Lane → F.bits.A
  | .long, .o i b => spread n (fun a => (r a).1 b) i
  | .long, .dither i b => spread n (fun a => (r a).2.1 b) i
  | _, _ => 0
def wr : (F.Index → One F) →+ F.setting.Vals := .mk' (fun r => (wires n r, lifts n r)) fun u v => by
  refine Prod.ext (funext fun ρ => funext fun x => ?_) (funext fun ρ => funext fun x => ?_)
  · show wires n (u + v) ρ x = wires n u ρ x + wires n v ρ x
    cases ρ <;> cases x <;> simp only [wires, add_zero]
    · funext s; rw [Pi.add_apply, ← map_add]; exact congrArg _ (funext fun b => spread_add ..)
    · split_ifs; exacts [Pi.single_add .., (add_zero _).symm]
  · show lifts n (u + v) ρ x = lifts n u ρ x + lifts n v ρ x
    cases ρ <;> cases x <;> simp only [lifts, add_zero] <;> exact funext fun s => funext fun b => spread_add ..
theorem rd_wr (r : F.Index → One F) (a) : rd n (wr n r) a = if a.val < n then r a else 0 := by
  show (if _ then _ else _) = _
  split_ifs with ha
  · refine Prod.ext (funext fun b => spread_spot n _ ha) (Prod.ext (funext fun b => spread_spot n _ ha) (Prod.ext (funext fun b => ?_) (Subtype.ext ?_)))
    · exact (congrFun (Ring.out_inn (k := F.bits.toRing) _) _).trans (spread_spot n _ ha)
    · show (traceless (wires n r .long (.cover a) F.base)).1 = _
      simp only [wires, if_pos ha, Pi.single_eq_same]; exact traceless_of (r a).2.2.2.2
  · rfl
theorem wr_congr {r r' : F.Index → One F} (h : ∀ a, a.val < n → r a = r' a) : wr n r = wr n r' := by
  refine Prod.ext (funext fun ρ => funext fun x => ?_) (funext fun ρ => funext fun x => ?_)
  · show wires n r ρ x = wires n r' ρ x
    cases ρ <;> cases x <;> simp only [wires]
    · rw [spread_congr n fun a ha => by rw [h a ha]]
    · split_ifs with ha; exacts [by rw [h _ ha], rfl]
  · show lifts n r ρ x = lifts n r' ρ x
    cases ρ <;> cases x <;> simp only [lifts] <;> rw [spread_congr n fun a ha => by rw [h a ha]]
theorem wr_mem (ok : F.Ok) (r : F.Index → One F) (ρ x) : (wr n r).1 ρ x ∈ (((F.kits n).program L).shape ρ x).domain := by
  show wires n r ρ x ∈ _
  cases ρ <;> cases x <;> simp only [wires] <;> try exact zero_mem _
  · have : ∀ i b, ((F.kits n).program L).shape .bit (.coinIn i b) = F.shape .bit .laned := fun i b => by
      simp only [Sketch.program, kits]; split_ifs <;> rfl
    rw [this]; exact ((ok.shapes .bit .laned).2 _).2 fun s => ⟨_, rfl⟩
  · rename_i a
    split_ifs with ha
    · have : ((F.kits n).program L).shape .long (.cover a) = F.shape .long .traceless := by simp only [Sketch.program, kits, if_pos ha]; rfl
      rw [this]; exact ((ok.shapes .long .traceless).2 _).2 ⟨_, (r _).2.2.2.2, rfl⟩
    · exact zero_mem _
theorem hides_coin {i} (h : Has n i) (b) : ((F.kits n).program L).Hides .bit (.coinIn i b) := .inl (by simp only [Sketch.program, kits, if_pos h])
theorem hides_cover {a : F.Index} (h : a.val < n) : ((F.kits n).program L).Hides .long (.cover a) := .inl (by simp only [Sketch.program, kits, if_pos h])
theorem wr_off (r : F.Index → One F) (ρ x) (h : ¬ ((F.kits n).program L).Hides ρ x) : (wr n r).1 ρ x = 0 := by
  show wires n r ρ x = 0
  cases ρ <;> cases x <;> simp only [wires]
  · funext s
    rw [show spread n _ _ s = 0 from funext fun b => spread_off n _ (fun hi => h (hides_coin n hi _)) s b, map_zero]; rfl
  · exact if_neg fun ha => h (hides_cover n ha)
theorem rd_only (δ : F.setting.Vals) (h : ∀ ρ x, ((F.kits n).program L).Hides ρ x → δ.1 ρ x = 0) (h' : δ.2 = 0) : rd n δ = 0 := by
  funext a
  show (if _ then _ else _) = _
  split_ifs with ha
  · simp only [h', h _ _ (hides_coin n ⟨a, ha, rfl⟩ _), h _ _ (hides_cover n ha), Pi.zero_apply, map_zero]; rfl
  · rfl

/-- The kit that a start holds at the place of a. -/
theorem kitAt_rd (w : F.setting.Vals) {a : F.Index} (ha : a.val < n) : kitAt w (F.spot a).1 (F.spot a).2 = (decode (rd n w a)).1 := by
  have e : rd n w a = (fun b => w.2 .long (.o (F.spot a).1 b) (F.spot a).2.1 (F.spot a).2.2,
      fun b => w.2 .long (.dither (F.spot a).1 b) (F.spot a).2.1 (F.spot a).2.2,
      fun b => F.bits.out (w.1 .bit (.coinIn (F.spot a).1 b) (F.spot a).2.1) (F.spot a).2.2, traceless (w.1 .long (.cover a) F.base)) := if_pos ha
  simp only [e, kitAt, decode, liftAt, bitAt]
theorem used_base (ok : F.Ok) {ρ x h m o} (e : (F.kits n).made ρ x = some (h, m, o)) (hh : h = .lanes ∨ h = .one ∨ h = .traceless) {a}
    (ha : a ∈ (((F.kits n).program L).shape ρ x).used) : a = F.base := by
  have : ((F.kits n).program L).shape ρ x = F.shape ρ h := by show F.shape ρ (((F.kits n).made ρ x).map (·.1) |>.getD .laned) = _; rw [e]; rfl
  rw [this, (ok.shapes ρ h).1] at ha
  rcases hh with rfl | rfl | rfl <;> exact mem_singleton.1 ha
theorem cover_source {a : F.Index} (ha : a.val < n) (w : F.setting.Vals) : (((F.kits n).program L).last w).1 .long (.cover a) = w.1 .long (.cover a) :=
  last_source (by simp only [Sketch.program, kits, if_pos ha]; simp) (by simp only [Sketch.program, kits, if_pos ha]; simp)
/-- The outputs on exchanged values are the refilled outputs. -/
theorem refilled (ok : F.Ok) {C' : Finset p.Party} (hC : #C' = p.f) (s : Pair) (f g y) {w : F.setting.Vals} (hw : ((F.kits n).program L).Begins w)
    (r : F.Index → One F) (d : Items F) (hd : ∀ a, (d a).2 = decode (r a)) :
    let P := (F.kits n).program L; let f' := setMade f g (P.outs C' (P.last w) y)
    refill C' f' g (itemSlots s f' g n d) = P.outs C' (P.last (w + wr n (r - rd n w))) y := by
  intro P f'
  have hw' : P.Begins (w + wr n (r - rd n w)) := hw.add (wr_mem n ok _) (wr_off n _)
  have reads {a : F.Index} (ha : a.val < n) : rd n (w + wr n (r - rd n w)) a = r a := by
    rw [map_add, Pi.add_apply, rd_wr, if_pos ha, Pi.sub_apply, add_sub_cancel]
  refine refill_made f g _ _ y _ fun ρ x hx a ha => ?_
  obtain ⟨⟨h, m, o⟩, e, ho⟩ := hx
  have e' : (F.kits n).made ρ x = some (h, m, o) := e
  cases ρ <;> cases x <;> simp only [kits, Option.mem_def, reduceCtorEq] at e <;> (try split_ifs at e with hc) <;>
    simp only [Option.some.injEq, Prod.mk.injEq] at e <;> obtain ⟨rfl, -, rfl⟩ := e <;> (try exact (Bool.false_ne_true ho).elim)
  · obtain rfl := used_base n ok e' (by simp) ha
    rw [kits_verdict ok hw' hc, kitAt_rd n _ hc, reads hc]
    simp only [itemSlots, hd, Option.getD_some, Pi.single_eq_same]
  · rename_i k
    obtain rfl := used_base n ok e' (by simp) ha
    rw [kits_rho ok hw']
    simp only [itemSlots, Option.getD_some, Pi.single_eq_same]
    refine mixed_congr (fun i hi => by rw [kitAt_rd n _ hi.1, reads hi.1, hd]) fun b hb => ?_
    have hx : P.output .long (.rho k) := ⟨_, e', rfl⟩
    rw [slotsAt_made ok hC hx f g _ y ha, kits_rho ok hw, Pi.single_eq_same, out_mixed, named_off _ hb]
    exact congrArg (fun z : F.σ → F.long.P => F.long.out (z F.base) b) (add_zero _)
  · rename_i a'
    obtain rfl := used_base n ok e' (by simp) ha
    rw [cover_source n hc]
    simp only [itemSlots, hd, Option.getD_some, decode]
    have sh : P.shape .long (.cover a') = F.shape .long .traceless := by simp only [P, Sketch.program, kits, if_pos hc]; rfl
    obtain ⟨z, z0, ez⟩ := ((ok.shapes .long .traceless).2 _).1 (sh ▸ hw.1 .long (.cover a') (by simp only [Program.slice, Sketch.program, kits, if_pos hc]; simp))
    have t0 : F.long.tr (w.1 .long (.cover a') F.base) = 0 := by rw [ez, Pi.single_eq_same]; exact z0
    have : (rd n w a').2.2.2.1 = w.1 .long (.cover a') F.base := by
      show (ite _ _ _ : One F).2.2.2.1 = _
      rw [if_pos hc]; exact traceless_of t0
    show w.1 .long (.cover a') F.base + wires n (r - rd n w) .long (.cover a') F.base = _
    simp only [wires, if_pos hc, Pi.single_eq_same, Pi.sub_apply, Prod.snd_sub, AddSubgroupClass.coe_sub, this, add_sub_cancel]

end LargeTables.Run.Over.Kits
namespace LargeTables.Run
open Common Classical Over Kits Setting Frame

theorem Over.Kits.unread {p : Profile} {F : Frame p} {L : F.Layout} (C' n s f g w y) (d : Items F) :
    let f' := setMade f g (((F.kits n).program L).outs C' w y)
    refill C' f' g (itemSlots s f' g n d) = refill C' f' g (itemSlots s f' g n fun a => ((0, 0, default, 0), (d a).2)) := by
  intro f'
  funext j ρ x
  by_cases hx : ((F.kits n).program L).output ρ x
  · have : itemSlots s f' g n d ρ x = itemSlots s f' g n (fun a => ((0, 0, default, 0), (d a).2)) ρ x := by
      obtain ⟨z, e, ho⟩ := hx
      cases ρ <;> cases x <;> first | (simp only [itemSlots]; done) | (simp only [kits, Option.mem_def, reduceCtorEq] at e)
    simp only [refill, this]
  · simp only [refill, f', outs_setMade, Program.outs, if_neg hx, Option.map_none]

theorem lawKits : LawKits := by
  intro p F L C' n s given priv shift y f g ok hC P hs
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_bind]
  have ex := Program.start_exchange P (rd n) (wr n) (wr_mem n ok) (wr_off n) (rd_only n)
    (fun u => funext fun a => by rw [rd_wr]; split_ifs with ha; exacts [rfl, (if_neg ha).symm])
    (fun r => wr_congr n fun a ha => by rw [rd_wr, if_pos ha]) C' given priv shift fun w => φ (P.outs C' (P.last w) y)
  refine ex.trans (mean_congr _ fun u hu => ?_)
  have hw := begins_of (no_chosen n) C' given priv hu hs
  have law := items_law ok.circuits.2.2.1 fun e => φ (refill C' (setMade f g (P.outs C' (P.last (P.start C' given priv u shift)) y)) g
    (itemSlots s (setMade f g (P.outs C' (P.last (P.start C' given priv u shift)) y)) g n fun a => ((0, 0, default, 0), e a)))
  rw [mean_map]
  refine Eq.trans (mean_congr _ fun r _ => congrArg φ (refilled n ok hC s f g y hw r (fun a => ((0, 0, default, 0), decode (r a))) fun _ => rfl).symm) ?_
  exact law.symm.trans (mean_congr _ fun d _ => congrArg φ (unread C' n s f g _ y d).symm)

end LargeTables.Run
