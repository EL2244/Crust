import MoulinCores.Witness.Engine.Runs.Plan
import MoulinCores.Witness.Engine.Runs.CarriedBatch

/-! # An honest run that carries blocks

A pool, a batch of nonces and a batch of one attempt pass on the functionality. All signers send Top on this attempt and then close it. A
fourth batch names the same nonce by its digest, and all blocks by digest and address. It passes, and its attempt signs another message. -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired MoulinCores.Witness Circuits
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (c : p.Crew)

/-- An act on the attempt of batch 2. -/
def actOn (x : Act p) : F.RunPlayer ∅ C' Unit := do let _ ← late (.inr (.call (.act 2 x) (fun _ => default) (unmarked _)))
/-- All signers send Top, and then close the attempt. -/
def giveUp (msg : Bytes) : F.RunPlayer ∅ C' Unit := do
  (p.signers c).toList.forM fun j => actOn (.top 0 j msg)
  (p.signers c).toList.forM fun j => actOn (.close 0 j)
/-- The coordinator. `a₀` is the first index of a batch, and `g n` the digest with which batch `n` ends. -/
def carrier (a₀ : F.Index) (g : Fin 4 → F.Dg) (msg₀ msg : Bytes) : F.RunPlayer ∅ C' (Option Sig) := do
  let some k ← ask (.inr (.key default 0)) | pure none
  ask (.inr (.engine (.fix fun _ _ _ => (default, 0))))
  let _ ← batch X c .kits 0 (g 0) (g 1); let _ ← batch X c .nonces 1 (g 1) (g 1)
  let y ← batchOn X c 2 (g 2) (g 1) none
  giveUp c msg₀
  let z ← batchOn X c 3 (g 3) (g 1) (some (g 2, y.2))
  (afterAt c 3 k msg fun i => (Order.sumOfCells a₀ z.1 i / 2 ^ (p.r - 4) : ℕ)).via (lateOn _ _)

/-- **A run that carries blocks can sign,** beside random oracles and from key generation on. Both messages count as signed, and the stock
verifier accepts the output on the second. -/
def CarriesOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (k : ℕ) (ε : ℝ) (N : Counts)
  (a₀ : F.Index) (g : Fin 4 ↪ F.Dg) (msg₀ msg : Bytes), Joined X k → F.tagged = false → F.rings.Ok ε → a₀.val = 0 → 2 ≤ N.tries → 1 ≤ N.tests →
  (∀ i, ∃ x, p.Inside i x) → 0 < (func X.profile X.matching).Pr (signingOn N (F.runPorts ∅ C') (carrier X c a₀ g msg₀ msg) msg [msg₀, msg])

variable {X c} {N : Counts} {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z}
  {key : Key} {s : F.Home ∅ C'} {f : (F.setting ∅ C').Func} {m : ℕ}

/-! ## The first attempt is given up -/
theorem meet_act {x : Act p} {r B} (hx : Frame.Late (p := p) (.act 2 x) ∧ s.desk.Admits N (.act 2 x))
    (e : fixed (Late.refusing H) (Book.step ∅ N (.act 2 x) s.desk.book) = .pure (r, B))
    (n : (s.desk.note (fun _ => default) (unmarked _) B (.act 2 x) r).1 = { s.desk with book := B }) :
    Meet false (lawWith (step X N H T hash key) (actOn x) (s, f)) fun y => y.2 = ({ s with desk := { s.desk with book := B } }, f) := by
  refine Meet.seq (Φ := fun y => y.2 = ({ s with desk := { s.desk with book := B } }, f)) ?_ fun _ h => .ret h
  have := Late.onHome_call X N H T hash key (fun _ => default) (unmarked _) s f hx e
  rw [Late.onHome] at this
  rw [this]
  exact .map (.of_all fun _ _ => by rw [← n])
theorem meet_giveUp (msg : Bytes) (hk : s.desk.book.key = some key.pub) (sh : Late.Shaped c s.desk.book) (ne : (p.signers c).Nonempty)
    (ready : ∀ j ∈ p.signers c, s.desk.book.phase j (2, 0) = some (.ready, { msg := [] })) (tops : s.desk.book.tops (2, 0) = fun _ => none) :
    Meet false (lawWith (step X N H T hash key) (giveUp c msg) (s, f)) fun y => ∃ t sg h ph,
      y.2 = ({ s with desk := { s.desk with book := { s.desk.book with tops := t, signed := sg, held := h, phase := ph } } }, f) ∧
      (∀ a, a ≠ (2, 0) → t a = s.desk.book.tops a) ∧ msg ∈ sg ∧
      ∀ j ∈ p.signers c, ∀ z, h j z = if s.desk.book.held j z = some (.bound (2, 0)) then some .free else s.desk.book.held j z := by
  refine (Meet.forM (Inv := fun l y => ∃ t sg ph,
      y = ({ s with desk := { s.desk with book := { s.desk.book with tops := t, signed := sg, phase := ph } } }, f) ∧
      (∀ a, a ≠ (2, 0) → t a = s.desk.book.tops a) ∧ (∀ i, t (2, 0) i = if i ∈ l then some msg else none) ∧
      (∀ i ∉ l, ph i = s.desk.book.phase i) ∧ ((∀ i ∈ p.signers c, i ∈ l) → msg ∈ sg)) (p.signers c).toList []
    (fun l j rest y e ⟨t, sg, ph, hy, a₁, a₂, a₃, _⟩ => ?a)
    ⟨_, _, _, rfl, fun _ _ => rfl, by simp [tops], fun _ _ => rfl, fun z => by obtain ⟨j, hj⟩ := ne; simpa using z j hj⟩).seq
    fun ⟨_, y⟩ ⟨t, sg, ph, hy, a₁, _, _, a₄⟩ => ?b
  case a =>
    obtain ⟨hj, hl, -⟩ := split_toList e
    subst hy
    have g := Late.gives_top (H := H) (N := N) (j := j) (B := { s.desk.book with tops := t, signed := sg, phase := ph }) sh hk msg
      (by simp only [a₃ j hl, ready j hj]; rfl)
    refine (meet_act (x := .top 0 j msg) ⟨trivial, trivial⟩ g.fixed rfl).mono fun y _ hy => ⟨_, _, _, hy, fun a ha => ?_, fun i => ?_, fun i hi => ?_, fun z => ?_⟩
    · exact (update_of_ne ha ..).trans (a₁ a ha)
    · by_cases z : i = j <;> simp [z, a₂]
    · simp only [List.mem_append, List.mem_singleton, not_or] at hi
      exact (update_of_ne hi.2 ..).trans (a₃ i hi.1)
    · rw [if_pos fun i hi => ?_]
      · exact List.mem_cons_self
      · have := z i (mem_sdiff.1 hi).1
        by_cases u : i = j
        · simp [u]
        · simpa [u, a₂] using this
  dsimp only at hy ⊢
  subst hy
  refine (Meet.forM (Inv := fun l y => ∃ h ph',
      y = ({ s with desk := { s.desk with book := { s.desk.book with tops := t, signed := sg, held := h, phase := ph' } } }, f) ∧
      ∀ i z, h i z = if i ∈ l ∧ s.desk.book.held i z = some (.bound (2, 0)) then some .free else s.desk.book.held i z) (p.signers c).toList []
    (fun l j rest y e ⟨h, ph', hy, b⟩ => ?_) ⟨s.desk.book.held, ph, rfl, by simp⟩).mono
    fun y _ ⟨h, ph', hy, b⟩ => ⟨t, sg, h, ph', hy, a₁, a₄ (by simp), fun j hj z => by simpa [hj] using b j z⟩
  obtain ⟨hj, hl, -⟩ := split_toList e
  subst hy
  obtain ⟨⟨r, hr, -⟩, -⟩ := sh
  refine (meet_act (x := .close 0 j) (r := some ()) (B := Book.close { s.desk.book with tops := t, signed := sg, held := h, phase := ph' } j (2, 0)) ⟨trivial, trivial⟩
    (by rw [step_act (k := key.pub) (r := r) (by exact hk) (by exact hr)]; rfl) rfl).mono fun y _ hy => ⟨_, _, hy, fun i z => ?_⟩
  by_cases u : i = j
  · subst u; simp [b, hl]
  · simp [u, b]

/-! ## Carried wires -/
section Carried
variable {g₁ g₂ rid : F.Dg} {salt salt' : p.Party → F.Dg} {h : (F.setting ∅ C').Hand} {e : F.Values} {a : F.Sources × F.Values}
theorem hand_new : handOn' X key f (orderOn c g₁ none salt) a = handOf key a := by
  have z (k x) := reads_none (C' := C') (c := c) (k := .attempts) (g₁ := g₁) salt (X.layout (orderOn c g₁ none salt)) k x
  simp only [handOn', handOf, fresh, Order.request]
  congr 1 <;> funext k x <;> erw [z] <;> rfl
theorem holding_new (j) : Holding X (orderOn c g₁ none salt) f j := by
  have z (k x) := reads_none (C' := C') (c := c) (k := .attempts) (g₁ := g₁) salt (X.layout (orderOn c g₁ none salt)) k x
  exact ⟨fun k x a e => (nomatch (z k x).symm.trans e), fun k x _ e => by erw [z] at e; cases e⟩
theorem has_iff {cd cd'} (i : F.Index) : (orderOn c g₁ cd salt).Has .attempts i ↔ (orderOn c g₁ cd' salt').Has .attempts i := Iff.rfl
theorem new_iff (i : F.Index) (b) : (orderOn c g₁ none salt).New i b ↔ (orderOn c g₁ none salt).Has .attempts i := and_iff_left rfl
theorem not_new (i : F.Index) (b) : ¬ (orderOn c g₁ (some (g₂, rid)) salt).New i b := fun z => nomatch z.2
variable (md : f.made g₂ = some (outputsOf ((orderOn c g₁ none salt).program' (X.layout (orderOn c g₁ none salt))) rid h e))
include md
theorem made_bit {i} (z : (orderOn c g₁ none salt).Has .attempts i) (l n) : (f.made g₂).bind (· .bit (.inl (i, l, n))) =
    some (some ⟨rid, (i, l, some n), F.groupSlot i (F.e.seat l).1, ∅⟩, ((orderOn c g₁ none salt).program' (X.layout (orderOn c g₁ none salt))).wire
      ((orderOn c g₁ none salt).keptWire i l n) none h e) := by
  have sl : ((orderOn c g₁ none salt).keptWire (C := ∅) (C' := C') i l n).slot = F.groupSlot i (F.e.seat l).1 := by
    rw [Order.keptWire, if_pos ((new_iff i _).2 z)]; rfl
  rw [md, ← sl]; exact congrArg (Option.map _) (if_pos ((new_iff i _).2 z))
theorem made_residue {i} (z : (orderOn c g₁ none salt).Has .attempts i) (l) : (f.made g₂).bind (· .residue (false, i, l)) =
    some (some ⟨rid, (i, l, none), default, ∅⟩, ((orderOn c g₁ none salt).program' (X.layout (orderOn c g₁ none salt))).wire
      ((orderOn c g₁ none salt).coreWire i l) none h e) := by
  rw [md, ← slot_core (C' := C') (orderOn c g₁ none salt) i l]; exact congrArg (Option.map _) (if_pos ((new_iff i _).2 z))
theorem holding_carried {j} (hj : f.holds j g₂) : Holding X (orderOn c g₁ (some (g₂, rid)) salt') f j := by
  refine ⟨fun k x a r => ?_, fun k x x' _ _ r => ?_⟩
  · cases k with
    | bit =>
      obtain ⟨i, l, n⟩ := x
      change (if _ then _ else _) = _ at r
      have z := by_contra fun z => nomatch (if_neg z).symm.trans r
      replace r := (if_pos z).symm.trans r
      exact (if_pos hj).trans ((congrArg (·.bind (·.1)) (made_bit md z l n)).trans r)
    | residue =>
      obtain ⟨i, l⟩ := x
      change (if _ then _ else _) = _ at r
      have z := by_contra fun z => nomatch (if_neg z).symm.trans r
      replace r := (if_pos z).symm.trans r
      exact (if_pos hj).trans ((congrArg (·.bind (·.1)) (made_residue md z l)).trans r)
    | _ => exact x.elim
  · cases k with
    | bit => exact Sum.inl.inj (Prod.mk.inj r).2
    | residue => exact (Prod.mk.inj (Prod.mk.inj r).2).2
    | _ => exact x.elim
theorem car_bit (hc : ∀ x, h.car .bit x ∈ (F.kind .bit).W) (i l n) : (fresh X f (orderOn c g₁ (some (g₂, rid)) salt')).car .bit (i, l, n) =
    if (orderOn c g₁ none salt).Has .attempts i then upE F (keptBit (orderOn c g₁ none salt) h.t e h.car i l n) else 0 := by
  change (((orderOn c g₁ (some (g₂, rid)) salt').address (C := ∅) (C' := C') i l (some n)).bind fun _ =>
    ((f.made g₂).bind (· .bit (.inl (i, l, n)))).map (·.2)).getD 0 = _
  unfold Order.address
  by_cases z : (orderOn c g₁ none salt).Has .attempts i
  · rw [if_pos z, if_pos (by exact z), made_bit md z]; exact wire_keptWire _ h e hc i l n
  · rw [if_neg z, if_neg (by exact z)]; rfl
theorem car_residue {i} (z : (orderOn c g₁ none salt).Has .attempts i) (l) :
    (fresh X f (orderOn c g₁ (some (g₂, rid)) salt')).car .residue (i, l) = coreValue (orderOn c g₁ none salt) h.t h.car i l := by
  change (((orderOn c g₁ (some (g₂, rid)) salt').address (C := ∅) (C' := C') i l none).bind fun _ =>
    ((f.made g₂).bind (· .residue (false, i, l))).map (·.2)).getD 0 = _
  rw [Order.address, if_pos (by exact z), made_residue md z]; exact wire_coreWire _ h e i l
end Carried

end MoulinCores.Run.Honest
