import RobustTables.Proof.Coded.Shared

/-! # Accounts on finite data: code that passes through, and both games with whole tables -/
noncomputable section
namespace RobustTables.Coded
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
set_option linter.unusedSectionVars false
namespace Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
variable (T t : Y.Streams C) {α β : Type}

/-- Code of the game on functions, through both translations. -/
def thru (y : Y.Code C α) := (lift (V := Scheme.Call.Reply Y.Γ p.N) (kept y)).via (tabled T t)
theorem thru_bind (y : Y.Code C α) (f : α → Y.Code C β) : thru T t (y >>= f) = thru T t y >>= fun a => thru T t (f a) := by
  simp only [thru, kept, lift, via_bind]
theorem thru_map (y : Y.Code C α) (f : α → β) : thru T t (f <$> y) = f <$> thru T t y := by
  simp only [thru, kept, lift, via_map]
theorem thru_foldlM (f : β → α → Y.Code C β) (l : List α) (b : β) : thru T t (l.foldlM f b) = l.foldlM (fun b a => thru T t (f b a)) b := by
  simp only [thru, kept, lift, via_foldlM]
theorem thru_via {Z : Type} {V : Z → Type} (x : Prog Z V α) (g : (z : Z) → Y.Code C (V z)) : thru T t (x.via g) = x.via fun z => thru T t (g z) := by
  simp only [thru, kept, lift, via_via]
theorem thru_base (z) : thru T t (call (R := Ledger.Oracle.Val) (.inl z)) = lift (call (R := Ledger.Oracle.Val) (.inl z)) := by
  simp only [thru, kept, lift, via_call, inside]; rfl
theorem thru_keys : thru (α := Sym2 p.Party → X.R.K) T t (extra (.inr ())) = lift (α := Sym2 p.Party → X.R.K) (extra (.inr ())) := rfl
theorem thru_pad (l e k) : thru (α := l.Msg X.R) T t (extra (.inl (.pad l e k))) = lift (α := l.Msg X.R) (extra (.inl (.pad l e k))) := rfl
section Lift
variable {Q Z : Type} {A : Q → Type} {V : Z → Type}
theorem lift_bind (y : Prog Q A α) (f : α → Prog Q A β) : lift (V := V) (y >>= f) = lift y >>= fun a => lift (f a) := via_bind ..
theorem lift_map (y : Prog Q A α) (f : α → β) : lift (V := V) (f <$> y) = f <$> lift y := via_map ..
theorem lift_pure (a : α) : lift (V := V) (pure a : Prog Q A α) = pure a := rfl
theorem lift_foldlM (f : β → α → Prog Q A β) (l : List α) (b : β) : lift (V := V) (l.foldlM f b) = l.foldlM (fun b a => lift (f b a)) b := via_foldlM ..
end Lift
theorem thru_keyed (l) : thru T t (keyed l) = lift (keyed l) := by
  simp only [keyed, thru_bind, thru_foldlM, thru_map, thru_keys, thru_pad, lift_bind, lift_foldlM, lift_map]
theorem thru_routed (x : X.Whole α) : thru T t (routed x) = lift (routed x) := by
  rw [Ledger.routed, thru_via, lift, via_via]
  congr 1
  funext z
  split
  · exact thru_keyed ..
  · exact thru_keyed ..
  · exact thru_base ..
theorem thru_world (key s src side) : thru T t (trueWorld key s src side) = lift (trueWorld key s src side) := by
  simp only [trueWorld, thru_bind, thru_foldlM, thru_map, thru_keys, thru_routed, lift_bind, lift_foldlM, lift_map]
  congr 1
  funext k
  congr 2
  funext W y
  cases y <;> simp only [thru_map, thru_routed, lift_map]

theorem kept_holds : Kept := fun _ _ _ _ _ _ T t => ⟨fun _ x => thru_routed T t x, thru_world T t⟩

/-! ## Both games with whole tables -/
variable (Y C) in
abbrev Low := Prog (Y.Oracle C ⊕ Y.Γ.Call p.N) (Two Ledger.Oracle.Val (Scheme.Call.Reply Y.Γ p.N))
/-- Code of the game on data. -/
def left (x : Over Y C (Inside Y C) Inside.Val α) : Low Y C α := (steps x).via (tabled T t)
/-- Code of its ports. -/
def below (z : Inside Y C) : Low Y C z.Val := tabled T t (.inl z)
/-- Code of the game on functions. -/
def right (x : Y.Over C (Y.Oracle C) Ledger.Oracle.Val α) : Low Y C α := x.via (Accounting.real (fun r g e => lift (extra (.inl (.step r g e)))) t.1 t.2)
theorem left_bind (x : Over Y C (Inside Y C) Inside.Val α) (f : α → Over Y C (Inside Y C) Inside.Val β) :
    left T t (x >>= f) = left T t x >>= fun a => left T t (f a) := by simp only [left, steps, via_bind]
theorem left_map (x : Over Y C (Inside Y C) Inside.Val α) (f : α → β) : left T t (f <$> x) = f <$> left T t x := by simp only [left, steps, via_map]
theorem left_pure (a : α) : left T t (pure a) = pure a := rfl
theorem left_ite (c : Prop) [Decidable c] (x y : Over Y C (Inside Y C) Inside.Val α) : left T t (if c then x else y) = if c then left T t x else left T t y :=
  apply_ite ..
theorem left_port (x : Prog (Inside Y C) Inside.Val α) : left T t (port x) = x.via (below T t) := by
  simp only [left, steps, port, lift, via_via, via_call, real]; rfl
theorem left_service (y : Y.Γ.Call p.N) : left T t (service y) = own (V := Scheme.Call.Reply Y.Γ p.N) y := by
  simp only [left, steps, service, lift, own, via_call, real]; rfl
theorem right_bind (x : Y.Over C (Y.Oracle C) Ledger.Oracle.Val α) (f : α → Y.Over C (Y.Oracle C) Ledger.Oracle.Val β) :
    right t (x >>= f) = right t x >>= fun a => right t (f a) := via_bind ..
theorem right_map (x : Y.Over C (Y.Oracle C) Ledger.Oracle.Val α) (f : α → β) : right t (f <$> x) = f <$> right t x := via_map ..
theorem right_pure (a : α) : right t (pure a) = pure a := rfl
theorem right_ite (c : Prop) [Decidable c] (x y : Y.Over C (Y.Oracle C) Ledger.Oracle.Val α) : right t (if c then x else y) = if c then right t x else right t y :=
  apply_ite ..
theorem right_port (x : Y.Code C α) : right t (Ledger.port x) = lift x := by
  simp only [right, Ledger.port, lift, via_via, via_call, Accounting.real]
theorem right_service (y : Y.Γ.Call p.N) : right t (Ledger.service y) = own (V := Scheme.Call.Reply Y.Γ p.N) y := by
  simp only [right, Ledger.service, lift, own, via_call, Accounting.real]
theorem below_kept (y : Y.Code C α) : (kept y).via (below T t) = thru T t y := by
  simp only [thru, lift, via_via, via_call]; rfl
theorem below_inside (z : Inside Y C) : (inside z).via (below T t) = below T t z := via_call ..
variable (key : Key) (s : X.State)
theorem port_early (z) : ((truePorts key s).early z).via (below T t) = lift ((Ledger.truePorts (Y := Y) (C := C) key s).early z) :=
  (below_kept ..).trans (thru_routed ..)
theorem port_late (z) : ((truePorts key s).late z).via (below T t) = lift ((Ledger.truePorts (Y := Y) (C := C) key s).late z) :=
  (below_kept ..).trans (thru_routed ..)
theorem port_world (src side) : ((truePorts key s).world src side).via (below T t) = lift ((Ledger.truePorts (Y := Y) (C := C) key s).world src side) :=
  (below_kept ..).trans (thru_world ..)
theorem port_told (j c) : ((truePorts key s).told j c).via (below T t) = lift ((Ledger.truePorts (Y := Y) (C := C) key s).told j c) := rfl
theorem port_holds (j n l) : ((truePorts key s).holds j n l).via (below T t) = lift ((Ledger.truePorts (Y := Y) (C := C) key s).holds j n l) := rfl
theorem port_known (z) : ((truePorts key s).known z).via (below T t) = pure (tab T z) := below_inside ..
theorem port_keys : ((truePorts key s).extra (.inr ())).via (below T t) = lift ((Ledger.truePorts (Y := Y) (C := C) key s).extra (.inr ())) := below_inside ..
theorem port_name (j c) : ((truePorts key s).extra (.inl (.name j c))).via (below T t) =
    lift ((Ledger.truePorts (Y := Y) (C := C) key s).extra (.inl (.name j c))) := below_inside ..
theorem port_step (r g e) : ((truePorts key s).extra (.inl (.step r g e))).via (below T t) =
    lift ((Ledger.truePorts (Y := Y) (C := C) key s).extra (.inl (.step r g e.mark))) := below_inside ..
theorem port_summary (z) : ((truePorts key s).extra (.inl (.summary z))).via (below T t) =
    lift ((Ledger.truePorts (Y := Y) (C := C) key s).extra (.inl (.summary z.read))) := below_inside ..
theorem port_sketch (e d) : ((truePorts key s).extra (.inl (.sketch e d))).via (below T t) =
    lift ((Ledger.truePorts (Y := Y) (C := C) key s).extra (.inl (.sketch e d))) := below_inside ..
theorem port_pad (l e k) : ((truePorts key s).extra (.inl (.pad l e k))).via (below T t) =
    lift ((Ledger.truePorts (Y := Y) (C := C) key s).extra (.inl (.pad l e k))) := below_inside ..
end Sworn
end RobustTables.Coded
