import MoulinTables.Witness.Two.Engine.Honest.Plan
import MoulinCores.Proof.Engine.Wired.Values

/-! # What a party holds after a batch on the messages of the engine -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores.Run.Honest (resultOf)
open SeedEngine.Proof.Plain (wire_drawn wire_known wire_add wire_public)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {write : ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {key : Key} {υ : F.Dg → F.Rounds}
namespace Mail

variable (F C' υ) in
/-- The known streams, with the pieces `υ_U`. -/
def table : (F.setting ∅ C').Table := { zero F C' with src := fun rid => withRounds ((zero F C').src rid) (υ rid) }
variable (X write lead back key υ) in
abbrev truePlan (d : F.Dg) := plan X (order fun _ => d) key.2 0 0 (table F C' υ) write lead back
/-- The state after the batch. -/
def Mailed (q : (F.setting ∅ C').Plan) (key : Key) (hid : (F.setting ∅ C').Table) (rid : F.Dg) (a : F.Index) (s : F.Home) : Prop :=
  ∃ salt e, ∃ out : p.Party → (F.setting ∅ C').Result, (s.shifts = fun _ => none) ∧ s.desk = { book := filled (F.name rid a) p key.pub } ∧
    q.Passed ((hid.mix q.known).src rid) rid e (fun j => some (out j)) ∧ (∀ j ∈ p.preparers, s.mine j = learn (keyMine F C' key j) rid (out j) 0) ∧
    ∃ v : (F.setting ∅ C').View, v.rid = rid ∧ ∀ j, out j = Live.result (q.live salt j v) (hid.mix q.known) j

theorem point_alone {R : Type} [CommRing R] (π : Points p.Party R) (a : R) {g : Sets p.Party p.f → R} (z : ∀ U, U ≠ C' → g U = 0) (j) :
    π.at a (some j) g = π.fill a C'.1 (π.at a none g) 0 j := by
  simp only [Points.at, Points.point, Points.fill, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  rw [sum_eq_single C' (fun U _ u => z U u) fun x => absurd (mem_univ _) x, sum_filter, sum_eq_single C' (fun U _ u => by simp [z U u]) fun x => absurd (mem_univ _) x]
  split_ifs with c
  · rw [π.phi_mem a c, mul_zero]
  · rfl
theorem fill_add {R : Type} [CommRing R] (π : Points p.Party R) (a : R) (B v y j) : π.fill a B v y j = π.fill a B v 0 j + π.fill a B 0 y j := by
  simp [Points.fill]
theorem map_fill' {ι R R' : Type} [CommRing R] [CommRing R'] {π : Points ι R} {π' : Points ι R'} (φ : R →+* R')
    (h : ∀ j, φ (π.x j) = π'.x j) {s s'} (z : π.Slot s) (hs : φ s = s') (B : Finset ι) (y j) :
    φ (π.fill s B 0 y j) = π'.fill s' B 0 (fun l => φ (y l)) j := by
  subst hs
  have inv (a b : R) (u : IsUnit (a - b)) : φ (Ring.inverse (a - b)) = Ring.inverse (φ a - φ b) := by
    obtain ⟨u, e⟩ := u
    rw [← map_sub, ← e, Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map φ.toMonoidHom u)).symm
  simp only [Points.fill, Points.phi, zero_mul, zero_add, map_mul, map_sum, map_prod, map_sub, ← h]
  refine sum_congr rfl fun l _ => ?_
  rw [inv _ _ (by simpa using (z l).neg)]
  exact congrArg _ <| congrArg _ (prod_congr rfl fun u hu => by rw [inv _ _ (π.apart _ _ (ne_of_mem_erase hu).symm)])

theorem scaled_zero {a : ℕ} [NeZero a] (b : ℕ) (y : ZMod a) : scaled b ((0 : ZMod a), y) = 0 := by
  rw [scaled, ZMod.val_zero, mul_zero, zero_add]; exact Nat.div_eq_of_lt (ZMod.val_lt y)
theorem near_zero {a : ℕ} [NeZero a] (b : ℕ) : near b (0 : ZMod a) = 0 := by
  have := NeZero.pos a
  rw [near, ZMod.val_zero, mul_zero, zero_add]; exact Nat.div_eq_of_lt (by omega)
theorem name_index {rid : F.Dg} {a : F.Index} (x : ∃ b, F.name rid a = F.name rid b) : x.choose = a :=
  Fin.ext (Nat.add_left_cancel x.choose_spec).symm

/-- The true points after the batch are those with zeros at `C⁺`, but for the nonce and the bits, if the three replies are zero. -/
theorem moved (sh₀ : ValuesShown) (ok : F.Ok) {d hid rid} {a : F.Index} (ha : a.val = 0) (sl : F.slot 0 = default) {s : F.Home}
    (m : Mailed (truePlan X write lead back key υ d) key hid rid a s)
    (zero₀ : (attemptOf C' ((hid.mix (table F C' υ)).src rid) key.2 a).reply = 0) :
    let q := truePlan X write lead back key υ d; let h := q.hand ((hid.mix q.known).src rid); let n := F.name rid a
    ∃ named, ∃ Y : Cell p → p.Party → F.R.K, ∀ j ∈ p.preparers,
      let m₀ := learn (keyMine F C' key j) rid (resultOf q.prog rid h (q.prog.run h (fun _ => ()) named q.prog.depth) d j) 0
      s.mine j = { m₀ with x₁ := (s.mine j).x₁, x₂ := (s.mine j).x₂, bit := (s.mine j).bit } ∧
        (s.mine j).bit n = fun b => m₀.bit n b + F.R.ptsK.fill (F.R.slotK default) C'.1 0 (Y b) j := by
  intro q h n
  obtain ⟨salt, e₀, out, -, -, ⟨-, -, g', y, sh, ou⟩, mine, v, rfl, ex⟩ := m
  refine ⟨q.prog.inView e₀, fun b j => F.embE (y .bit (a, b) j), fun j hj => ?_⟩
  set e := q.prog.run h (fun _ => ()) (q.prog.inView e₀) q.prog.depth with he
  have o₁ := Option.some.inj (ou j ⟨hj, notMem_empty _⟩)
  have fair : Fair key.2 h := ⟨fun l => by
    show ((storeOf key.2 0 0 (.ring p.row.wideTop) l).map _).getD 0 = _
    rw [storeOf, if_pos rfl]; rfl, fun _ => rfl⟩
  have zero (U) (u : U ≠ C') : h.t U = withRounds (fun _ => (default, 0)) (υ v.rid) U := if_neg u
  let o := order (F := F) fun _ => d
  let res := resultOf q.prog v.rid h e d j
  have val (k w) : ((out j).held k w).bind (·.value) = (res.held k w).bind (·.value) := by
    rw [o₁]; simp only [res, resultOf]; cases q.prog.out k w <;> rfl
  have gen (k w) : (((out j).held k w).map (·.point)).getD 0 = ((res.held k w).map (·.point)).getD 0 +
      ((q.prog.out k w).map fun u => (F.kind k).pts.fill ((F.kind k).slot u.wire.slot) C'.1 0 (y k w) j).getD 0 := by
    rw [o₁]; simp only [res, resultOf]
    cases z : q.prog.out k w with
    | none => simp
    | some u =>
      have := (Proof.fills _ _ (F.kind k).pts _ ((F.kind k).isSlot u.wire.slot) C'.1 _ (y k w)).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh k w u z) j trivial
      exact this.trans (fill_add ..)
  let h' := ((q.live salt j v).world (hid.mix q.known)).toHand
  let e' := q.prog.replies v.seen
  have same (k w) (H : ∀ u, q.prog.out k w = some u → q.prog.wire u.wire (some j) h' e' =
      (F.kind k).pts.fill ((F.kind k).slot u.wire.slot) C'.1 (q.prog.wire u.wire none h e) 0 j) :
      (((out j).held k w).map (·.point)).getD 0 = ((res.held k w).map (·.point)).getD 0 := by
    rw [ex j]; simp only [res, resultOf, Live.result]
    cases z : q.prog.out k w with
    | none => erw [z]; rfl
    | some u => erw [z]; exact H u z
  have dr {k : Sort' p} (s) (f : F.Sources → (F.kind k).V) (z : ∀ r, (F.kind k).up (f { (default : F.Sources) with round := r }) = 0) (e₁ e₂) :
      q.prog.wire (draw s k f) (some j) h' e₁ = (F.kind k).pts.fill ((F.kind k).slot s) C'.1 (q.prog.wire (draw s k f) none h e₂) 0 j := by
    erw [wire_drawn, wire_drawn]; exact point_alone _ _ (fun U u => by rw [show h'.t U = h.t U from rfl, zero U u]; exact z _) j
  have ow {k : Sort' p} (s l) (f : F.Sources → (F.kind k).V) (z : ∀ r, (F.kind k).up (f { (default : F.Sources) with round := r }) = 0) :
      q.prog.wire (owned s k l f) (some j) h' e' = (F.kind k).pts.fill ((F.kind k).slot s) C'.1 (q.prog.wire (owned s k l f) none h e) 0 j := by
    erw [wire_known, wire_known]
    exact point_alone _ _ (fun U u => by
      unfold without; split_ifs
      exacts [rfl, by beta_reduce; rw [show h'.t U = h.t U from rfl, zero U u]; exact z _]) j
  have first {b : F.Index} (hb : b.val < 1) : b = a := Fin.ext (by omega)
  have un {k w u} (hu : q.prog.out k w = some u) : o.out (C := ∅) (C' := C') k w = some u := hu
  have pz (w) := same .zero w fun u hu => by
    obtain ⟨b, i⟩ := w; replace hu := un hu; rw [Order.out] at hu; split_ifs at hu; cases hu
    exact dr (k := .zero) default (·.μ b i) (fun _ => rfl) e' e
  have pl (t w) := same (.lane t) w fun u hu => by
    obtain ⟨b, i⟩ := w; replace hu := un hu; rw [Order.out] at hu; split_ifs at hu; cases hu
    exact dr (k := .lane t) default (·.μ b i) (fun _ => rfl) e' e
  have pk (w) := same .key w fun u hu => by
    obtain ⟨b, l, i⟩ := w; replace hu := un hu; rw [Order.out] at hu; split_ifs at hu; cases hu
    exact ow (k := .key) _ l (·.seed b l i) fun _ => rfl
  have pt (w) := same .toss w fun u hu => by
    obtain ⟨b, x⟩ := w; replace hu := un hu; simp only [Order.out] at hu; split_ifs at hu
    obtain rfl := Option.some.inj hu
    rcases x with x | ⟨l, ⟨_ | _ | _ | i, hi⟩⟩
    exacts [dr (k := .toss) default (·.toss b _) (fun _ => rfl) e' e, ow (k := .toss) default l (·.toss b _) fun _ => rfl,
      dr (k := .toss) default (·.toss b _) (fun _ => rfl) e' e, dr (k := .toss) default (·.toss b _) (fun _ => rfl) e' e, by omega]
  -- A covered place whose true value is zero has the reply zero, in both forms of the run.
  have nil (x : F.Spot) (S φ) (role : q.prog.role x = .opened S φ .covered) (rd : q.prog.round x ≤ q.prog.depth)
      (z : Over.shown h.t key.2 x = 0) : e x = 0 ∧ e' x = 0 := by
    have one := (sh₀ p F ∅ C' (X.layout o) o key.2 h (fun _ => ()) (q.prog.inView e₀) q.prog.depth ok (fun _ => fair)).2.2 x
    rw [if_pos ⟨rd, _, S, φ, role⟩, z] at one
    have two : e x = 0 := by
      simp only [Program.pub] at one
      erw [role] at one
      exact one
    refine ⟨two, ?_⟩
    have := congrFun (congrArg (·.shown) ((ex j).symm.trans o₁)) x
    simp only [Live.result, Program.showing, Program.pub] at this
    erw [role] at this
    exact this.trans two
  have sc (i : Fin 5) (f : F.Sources → ℕ) (r : F.Values → ℕ) (z : ∀ w, f { (default : F.Sources) with round := w } = 0) (z₁ : r e = 0) (z₂ : r e' = 0) :
      q.prog.wire (scaledWire i f r) (some j) h' e' = (F.R.pts i).fill 0 C'.1 (q.prog.wire (scaledWire i f r) none h e) 0 j := by
    have sp (o h₁) (e₁ : (F.setting ∅ C').Replies) (z : r e₁ = 0) :
        q.prog.wire (scaledWire i f r) o h₁ e₁ = q.prog.wire (draw default (.small i) fun t => (f t : Wire.Res p i)) o h₁ e₁ := by
      refine (wire_add q.prog o h₁ e₁ ?_).trans ?_
      · rfl
      · rw [MoulinCores.Run.Wired.wire_const q.prog, z, Nat.cast_zero]; exact add_zero _
    rw [sp _ _ _ z₁, sp _ _ _ z₂]
    exact dr (k := .small i) default (fun t => (f t : Wire.Res p i)) (fun w => by rw [z w]; exact Nat.cast_zero) e' e
  have has : o.Has a := show a.val < 1 by omega
  have ps (i w) := same (.small i) w fun u hu => by
    replace hu := un hu
    rcases w with ⟨b, c⟩ | ⟨b, c⟩ | b | ⟨b, g, c⟩ | ⟨g, c⟩ <;> rw [Order.out] at hu <;> split_ifs at hu with hb <;> cases hu
    · obtain rfl := first hb
      have z := nil (.cover b c) _ _ (if_pos has) ((if_pos has).trans_le (le_max_left ..)) (by
        show (((coverOf h.t key.2 b c).val : ℕ) : ZMod (2 ^ (p.row.wideTop.val + 1))) = 0
        rw [show coverOf h.t key.2 b c = 0 from congrFun (congrArg (·.1) zero₀) c, ZMod.val_zero, Nat.cast_zero])
      exact sc i _ _ (fun _ => scaled_zero ..) (by rw [z.1]; exact near_zero _) (by rw [z.2]; exact near_zero _)
    · obtain rfl := first hb
      have z := nil (.gram b c) _ _ (if_pos has) ((if_pos has).trans_le ((Nat.le_add_left 1 _).trans (le_max_left ..)))
        (congrFun (congrArg (·.2.1) zero₀) c)
      exact sc i _ _ (fun _ => scaled_zero ..) (by rw [z.1]; exact near_zero _) (by rw [z.2]; exact near_zero _)
    · obtain rfl := first hb
      have z := nil (.difference b) _ _ (if_pos has) ((if_pos has).trans_le ((Nat.add_le_add_left (le_max_right ..) _).trans (le_max_right ..)))
        (congrArg (·.2.2) zero₀)
      exact sc i _ _ (fun _ => ZMod.val_zero) (by rw [z.1]; exact near_zero _) (by rw [z.2]; exact near_zero _)
    · exact ow (k := .small i) default g (·.label b g i c) fun _ => rfl
    · exact ow (k := .small i) default g (·.delta g i c) fun _ => rfl
  have ex0 : ∃ b, n = F.name v.rid b := ⟨a, rfl⟩
  rw [mine j hj]
  refine ⟨by simp only [learn, val, pz, pl, pk, pt, ps]; rfl, funext fun b => ?_⟩
  simp only [learn]
  rw [dif_pos ex0, dif_pos ex0, name_index ex0, gen, show q.prog.out .bit (a, b) = _ from if_pos has, map_add]
  exact congrArg _ (map_fill' F.embE F.pointsE.1 (F.isSlotE _) ((F.pointsE.2 _).trans (congrArg _ (ha ▸ sl))) ..)

end Mail
end MoulinTables.Two.Run.Honest
