import LedgerRules.DefaultMemoEnds
import LedgerRules.StaticMemoExample
/-! The guard: recv never reads the reject key; one re-encryption an entry finds what Scan finds, or two keys pass word 0's test. -/
namespace LedgerRules.ChainCircuits.PS
open List Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (X : PS W) (D : W × W → List W → W)
/-- D: the key before the comparison. The test reads word 0 only: version byte, place below n. -/
def pre (n : Nat) (e : List W) (y : W × Nat) : Bool := let s := X.dk o y.1 y.2; let k := pad o 5 0 [D s (X.ct e), o.H DomainTagNumber.se (X.ek s), o.H DomainTagNumber.sc (X.ct e)]
  X.has (X.half o k 0 (X.un (e.headD k) % 2 ^ 128)) && X.plc o k e < n
def keys (iks : List W) : List (W × Nat) := iks.flatMap fun ik => (range X.g).map (ik, ·)
/-- one version, all accounts at once: one trial an entry, under the key that sel picks, as a viewer -/
def fast (sel : List W → Option (W × Nat)) (b : Body W) : List (W × Got W) := List.eraseDups <| (X.parse o b.memo).toList.flatMap (·.2.filterMap fun e =>
  ((sel e).filter (·.2 < X.g)).bind fun y => (recv o P { X with dec := D } y.1 (fun _ u => some u) b.pairs e y.2).map (y.1, ·))
/-- Scan from the fast rows, for each avk of a view root -/
def scanF (sel : List W → Option (W × Nat)) (au vr : W) (b : Body W) : List (Got W) := let pk j := (pakV o au vr j).pk o P
  (((X.fast o P D sel b).filter fun y => y.1 == X.key o vr 0 0 && y.2.nt.pk == pk y.2.j).map (·.2) ++
    (X.sent o P vr b).filter (fun y => X.inner y.j && y.nt.pk == pk y.j) ++ X.change o P au vr b).eraseDups
/-- sel picks a key that passes, if one does (first, or any tie rule) -/
def Picks (iks : List W) (n : Nat) (sel : List W → Option (W × Nat)) : Prop :=
  ∀ e, ∀ y ∈ X.keys iks, X.pre o D n e y = true → ∃ z ∈ X.keys iks, sel e = some z ∧ X.pre o D n e z = true
theorem picks_first (iks n) : X.Picks o D iks n fun e => (X.keys iks).find? (X.pre o D n e) := fun _ y m p =>
  let ⟨z, d⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨y, m, p⟩); ⟨z, mem_of_find?_eq_some d, d, find?_some d⟩
/-- the bad event: c is valid for one key, and another key passes the test with it -/
def Twin (iks : List W) (b : Body W) (ik : W) : Prop := ∃ m ∈ X.parse o b.memo, ∃ e ∈ m.2, ∃ i ∈ range X.g, ∃ y ∈ X.keys iks, y ≠ (ik, i) ∧
  X.re (X.dk o ik i) (X.ct e) = true ∧ X.pre o D b.pairs.length e (ik, i) = true ∧ X.pre o D b.pairs.length e y = true
variable {o P X D} (on : ∀ c, P.off c = false) {ik : W} {pkOf : Nat → W → Option W} {prs : List (W × W)} {e : List W} {i : Nat} {g : Got W}
include on
theorem recv_re (h : X.recv o P ik pkOf prs e i = some g) : X.re (X.dk o ik i) (X.ct e) = true := by
  simp only [recv, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨_, b, _⟩ := h; exact b.2
/-- what is credited was encapsulated to the key, on some coin -/
theorem recv_coin (re : ∀ s c, X.re s c = true → ∃ m, X.enc (X.ek s) m = (c, X.dec s c)) (h : X.recv o P ik pkOf prs e i = some g) :
    ∃ m, X.enc (X.ek (X.dk o ik i)) m = (X.ct e, X.dec (X.dk o ik i) (X.ct e)) := re _ _ (recv_re on h)
variable (hD : ∀ s c, X.re s c = true → D s c = X.dec s c)
include hD
/-- no output reads dec where c is not valid -/
theorem recv_blind : recv o P { X with dec := D } ik pkOf prs e i = X.recv o P ik pkOf prs e i := by
  cases r : X.re (X.dk o ik i) (X.ct e)
  · have n {Y : PS W} (a : Y.re (Y.dk o ik i) (Y.ct e) = false) : Y.recv o P ik pkOf prs e i = none :=
      Option.eq_none_iff_forall_ne_some.2 fun _ h => by rw [recv_re on h] at a; cases a
    rw [n (Y := { X with dec := D }) r, n r]
  · have := hD _ _ r
    conv => rhs; unfold recv; dsimp only; rw [← this]
    rfl
theorem recv_pre (h : X.recv o P ik pkOf prs e i = some g) : X.pre o D prs.length e (ik, i) = true := by
  have r := hD _ _ (recv_re on h)
  simp only [recv, fin, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨_, b, x, a, _⟩ := h
  simp only [pre, r, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨b.1.2, (List.getElem?_eq_some_iff.1 a).1⟩
variable {iks : List W} {b : Body W} {sel} {au vr : W}
/-- SOUND for any selector -/
theorem fast_sub (h : (ik, g) ∈ X.fast o P D sel b) : g ∈ X.incoming o P ik (fun _ u => some u) b := by
  simp only [fast, incoming, recv_blind on hD, mem_eraseDups, mem_flatMap, mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
    Option.filter_eq_some_iff, decide_eq_true_eq] at h ⊢
  obtain ⟨m, a, e, c, ⟨_, i⟩, d, _, r, rfl, rfl⟩ := h
  exact ⟨m, a, e, c, i, mem_range.2 d.2, r⟩
/-- a loss, for any selector: it passed over a key whose trial credits -/
theorem fast_miss (h : g ∈ X.incoming o P ik (fun _ u => some u) b) : (ik, g) ∈ X.fast o P D sel b ∨
    ∃ m ∈ X.parse o b.memo, ∃ e ∈ m.2, ∃ i ∈ range X.g, X.recv o P ik (fun _ u => some u) b.pairs e i = some g ∧ sel e ≠ some (ik, i) := by
  simp only [incoming, mem_eraseDups, mem_flatMap, mem_filterMap] at h
  obtain ⟨m, a, e, c, i, w, r⟩ := h
  refine (Decidable.em (sel e = some (ik, i))).imp (fun d => mem_eraseDups.2 (mem_flatMap.2 ⟨m, a, mem_filterMap.2 ⟨e, c, ?_⟩⟩)) (⟨m, Option.mem_toList.1 a, e, c, i, w, r, ·⟩)
  simp [d, Option.filter_some, mem_range.1 w, recv_blind on hD, r]
theorem fast_all (s : X.Picks o D iks b.pairs.length sel) (u : ik ∈ iks) (h : g ∈ X.incoming o P ik (fun _ u => some u) b) :
    (ik, g) ∈ X.fast o P D sel b ∨ X.Twin o D iks b ik := (fast_miss on hD h).imp_right fun ⟨m, a, e, c, i, w, r, n⟩ =>
  have p := recv_pre on hD r; let ⟨z, k, d, q⟩ := s e _ (mem_flatMap.2 ⟨ik, u, mem_map_of_mem w⟩) p
  ⟨m, a, e, c, i, w, z, k, fun t => n (t ▸ d), recv_re on r, p, q⟩
/-- The fast scan gives no row that Scan does not; if sel picks a passing key and the view key is in iks, it gives all of them unless two keys pass; any order, repeats and number of avk -/
theorem scanF_eq : X.scanF o P D sel au vr b ⊆ X.scan o P au vr b ∧ (X.Picks o D iks b.pairs.length sel → X.key o vr 0 0 ∈ iks →
    X.scan o P au vr b ⊆ X.scanF o P D sel au vr b ∨ X.Twin o D iks b (X.key o vr 0 0)) := by
  have v {g} := DefaultFormat.view_iff on (o := o) (V := .inl X) (ik := X.key o vr 0 0) (b := b) (g := g) (f := fun j => (pakV o au vr j).pk o P)
  refine ⟨fun g h => ?_, fun s u => (Classical.em _).symm.imp_left fun n g h => ?_⟩ <;>
    simp only [mem_scan, scanF, on, Bool.false_or, mem_eraseDups, mem_append, mem_map, mem_filter, or_assoc, Bool.and_eq_true, beq_iff_eq] at h ⊢ <;> refine h.imp_left fun h => ?_
  · obtain ⟨⟨_, _⟩, ⟨a, rfl, c⟩, rfl⟩ := h; exact v.2 ⟨fast_sub on hD a, c⟩
  · exact ⟨_, ⟨(fast_all on hD s u (v.1 h).1).resolve_right n, rfl, (v.1 h).2⟩, rfl⟩
omit on hD in
/-- under standard implicit rejection the test is K ≠ J(z, c): the same but where a valid c has K = J -/
theorem stock {J : W × W → List W → W} (hJ : ∀ s c, X.re s c = false → X.dec s c = J s c) (s c) :
    (X.dec s c != J s c) = X.re s c ∨ X.re s c = true ∧ X.dec s c = J s c := by
  cases r : X.re s c
  · simp [hJ _ _ r]
  · by_cases t : X.dec s c = J s c <;> simp [t]
end LedgerRules.ChainCircuits.PS
namespace LedgerRules.ChainCircuits.DefaultFormat
open Safe
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4}
theorem parsMemos (Ka Kb) : (([vsDf Ka, vsDv Kb, vsLT Ka, vsWG Ka, .inl (ps1 Ka)] : List (Vs W4)).map (·.s.par (opsQuadK net chid pk Kp))).Nodup :=
  show ([(2, 8, 2, 49), (3, 49, 2, 49), (4, 8, 16, 49), (5, 256, 2, 49), (1, 8, 2, 49)].map fun x : Nat × Nat × Nat × Nat =>
    numW (x.1 + 2 ^ 64 * x.2.1 + 2 ^ 128 * x.2.2.1 + 2 ^ 192 * x.2.2.2 : Nat)).Nodup by decide +kernel
theorem lawFormat (Ka) (Kb : PD W4) : PS.Law (opsQuadK net chid pk Kp) (vsWG Ka).s :=
  have L := laws (net := net) (chid := chid) (pk := pk) (Kp := Kp) Ka Kb _ (.head _); ⟨L.xor, L.un, show 0 < 256 by decide, show 5 < 128 by decide⟩
end LedgerRules.ChainCircuits.DefaultFormat
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PS
/-- a toy with a reject key: c = (m + mask, check) -/
def toyJ : PS Nat := { toy with
  len := 2, enc := fun ek m => ([m ^^^ mix 301 ek, mix 303 [m]], mix 302 (m :: ek))
  re := fun s c => c == [c.headD 0, mix 303 [c.headD 0 ^^^ mix 301 (toy.ek s)]]
  dec := fun s c => if c == [c.headD 0, mix 303 [c.headD 0 ^^^ mix 301 (toy.ek s)]] then toy.dec s c else mix 304 (s.2 :: c) }
theorem toyJ_ok : (∀ s c, toyJ.re s c = true → toy.dec s c = toyJ.dec s c) ∧ (∀ s m, ¬ toyJ.Fails s m) ∧
    ∀ s c, toyJ.re s c = true → ∃ m, toyJ.enc (toyJ.ek s) m = (c, toyJ.dec s c) :=
  ⟨fun s c h => (ite_eq_left h).symm, fun s m b => b (by simp [toyJ, toy, Nat.xor_assoc]), fun s c h => ⟨c.headD 0 ^^^ mix 301 (toy.ek s),
    Prod.ext ((by simp [toyJ, Nat.xor_assoc] : _ = _).trans (beq_iff_eq.1 h).symm) (ite_eq_left h).symm⟩⟩
/-- A holder of ik pays under the reject key (true) or honestly (false); P reads. By design, whoever holds a decapsulation key can compute its implicit-rejection keys. The attack is on our scan with its guard off, not on ML-KEM. -/
def payJ (P : Par) (bad : Bool) : Bool := let ik := toyJ.key kS.o 2 0 0; let a := toyJ.adr kS.o kS.P 1 2 (toyJ.idx 5); let i := toyJ.scope kS.o ik a.j
  let n := note kS.o a.pk 9 6 (toyJ.fp kS.o a) 3 [0] (hr kS.o a.ek a.pk)
  let Y := if bad then { toyJ with enc := fun _ _ => ([7, 8], mix 304 [(toyJ.dk kS.o ik i).2, 7, 8]) } else toyJ
  (toyJ.recv kS.o P ik (fun _ _ => some a.pk) [(n.cm kS.o, 9)] (Y.entry kS.o 4 ⟨a, [0], 6, false⟩ n 0) i).isSome
theorem bites : payJ kS.P false = true ∧ payJ kS.P true = false ∧ payJ { kS.P with off := (· == .slot 109) } true = true := by decide +kernel
/-- Twin is not met by an honest payment: one key of two accounts passes -/
theorem no_twin : let ik v := toyJ.key kS.o v 0 0; let a := toyJ.adr kS.o kS.P 1 2 (toyJ.idx 5)
    ((toyJ.keys [ik 3, ik 2]).filter (toyJ.pre kS.o toy.dec 1 (toyJ.entry kS.o 4 ⟨a, [0], 6, false⟩ (note kS.o a.pk 9 6 (toyJ.fp kS.o a) 3 [0] (hr kS.o a.ek a.pk)) 0))).length = 1 := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.ChainCircuits.PS.recv_coin
#print axioms LedgerRules.ChainCircuits.PS.fast_sub
#print axioms LedgerRules.ChainCircuits.PS.scanF_eq
#print axioms LedgerRules.Safe.Demo.no_twin
#print axioms LedgerRules.ChainCircuits.PS.stock
#print axioms LedgerRules.ChainCircuits.DefaultFormat.lawFormat
#print axioms LedgerRules.Safe.Demo.toyJ_ok
#print axioms LedgerRules.Safe.Demo.bites
