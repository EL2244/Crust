import Coordinator.LLine
import Honest.BOut
/-! The verdicts on a line without clashes. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog Orc E2E.RO Fields Spec Lang Classical
variable {room : Setup → E2E.Head → Nat → Nat → Prop} {O : Oracle} {o : Ops} {c : Lot} {l : Line} {P : SP} {F : Ledger} {w : World Store}
theorem tab_get {α : Type} (f : Nat → α) (z : α) {n u : Nat} : (tab n f).getD u z = if u < n then f u else z := by
  split <;> simp [tab, List.getD_eq_getElem?_getD, *]
theorem tab_all {α β : Type} (ys : List α) (z : α) (f : α × Nat → β) : ys.zipIdx.map f = tab ys.length fun u => f (ys.getD u z, u) :=
  List.ext_getElem (by simp [tab]) fun u a _ => by
    have : u < ys.length := by simpa using a
    simp [tab, List.getD_eq_getElem?_getD, this]
abbrev _root_.Threshold.Moulin.Out.Line.y (l : Line) (u : Nat) : Bytes := ((l.ys.take 20).getD u []).nat
abbrev _root_.Threshold.Moulin.Out.Line.n (l : Line) : Nat := (l.ys.take 20).length
/-- The line has come to its last message, and nothing clashes. -/
structure Good (o : Ops) (c : Lot) (l : Line) (P : SP) (F : Ledger) : Prop where
  sent : Lined o c P l.y (fun u => (l.xs.map (·.nat)).getD u []) l.n
  last : 1 < (ansAt o c P l.y l.n).length
  far : Far o c P l.y (fun u => (l.xs.map (·.nat)).getD u []) l.n F
  quiet : Quiet o c P l.y F (fun u => (l.zs.getD u []).nat) (fun u => (l.sums.getD u []).nat) l.tags.nat l.shut.nat
theorem Good.told (g : Good o c l P F) (rm : Prop) {binds : Bytes} (hb : 1 ≤ l.n → binds = bindsAt o c P l.y) :
    let a := outOf (call o c.U (stAt o c P l.y l.n) .close [] []).1; let v := tell o c F rm P.i a l.shut.nat binds; let k := c.R.places.length - 1
    (a ≠ [] → 1 ≤ l.n ∧ l.n ≤ 16) ∧ v.1 = false ∧ (∀ Y, v.2 = some Y → At o c P l.y (fun u => (l.sums.getD u []).nat) F 0 Y) ∧ (rm → l.shut.nat.length = 64 * k →
      (o.ro (.key (tagSum k l.shut.nat) (.stream F.rid P.i true))).take 64 = (a.drop (128 * k)).take 64 → v.2.isSome) := by
  intro a v k
  obtain ⟨f1, f2, f3⟩ := g.far.fol
  have r := g.far.ledger.2
  have t := tell_true f1 f2 rm (tags := l.shut.nat) (binds := binds) (fun h => by
    obtain ⟨k1, k2, k3⟩ := g.far.keys (by omega)
    rw [hb (by omega), k1, k2, k3, f3]) (by rw [f3]; exact g.quiet.shut.to (g.far.same g.sent))
  rw [f3] at t
  refine ⟨fun h => by have := t.2.1 h; omega, t.2.2.1, fun Y e => ?_, t.2.2.2.2⟩
  have n : 1 ≤ l.n := Classical.byContradiction fun h => by
    rw [show v = (false, none) from if_pos fun q => by have := q.2.1; omega] at e; cases e
  rw [t.2.2.2.1 Y e, (g.far.keys n).1, (g.far.keys n).2.1]
  exact at_first g.sent g.last g.far n
theorem Unformed.more {i h a t b} {k : Bool} (u : Unformed o c F i h a t (if k then b else [])) : Unformed o c F i h a t b := by
  cases k
  case true => exact u
  have m : ∀ {p : Prop} [Decidable p] {x y z : Prop}, (y → z) → ite p x y → ite p x z := fun f v => by split at v <;> simp only [*, if_true, if_false]
  exact ⟨u.1, u.2.1, m (m (m (m (m (Or.imp_right (And.imp_right (m fun v => .inl (v.resolve_right fun v => nomatch v.1)))))))) u.2.2⟩
def Opens (o : Ops) (l : Line) (x y a : Bytes) (t v : Bool) : Prop := v = true → x.length = 64 ∧ a ≠ [] ∧
  ∀ z (i : Place), y = bytesOf z → i.val = l.p.2 → (o.ro (.key x (.stream z i t))).take 64 = a.take 64
theorem opens_gives (T : Tied O o) {x y a : Bytes} (bx : IsBytes x) (t : Bool) : ∃ v, Gives O (l.opens x y a t.toNat) v ∧ Opens o l x y a t v := by
  refine ⟨_, (hash_gives ..).map _, fun v => ?_⟩
  obtain ⟨v1, v2⟩ := of_decide_eq_true v
  refine ⟨v1, fun e => ?_, fun z i e1 e2 => ?_⟩
  · have := congrArg List.length v2; rw [length_stream, e] at this; cases this
  · rw [← v2, e1, ← e2, List.append_assoc]; exact (JPf.Tied.take T (c := .key x (.stream z i t)) ⟨v1, bx⟩ rfl (by decide)).symm
theorem not_lost (bg : Begun o room w l c P) (hF : fits c.U c.hd l.a l.b) {R : Record} (eR : R.task = l.task.nat ∧ R.xs = l.xs.map (·.nat)) {as : List Bytes}
    (ea : (tab (l.n + 1) fun u => ansAt o c P l.y u) = as) {xb : Option (Lot × Ledger)} (eb : xb = (ledgerAt o c (R.xs.take 20)).map (c, ·))
    (quiet : ∀ F, xb = some (c, F) → Quiet o c P l.y F (fun u => (l.zs.getD u []).nat) (fun u => (l.sums.getD u []).nat) l.tags.nat l.shut.nat)
    {binds z v₄ : Bytes} (bt : 1 ≤ l.n → binds = bindsAt o c P l.y) {v : Option ((Lot × Ledger) × Bool × Option Rerun)} {xr o₀ o₁} :
    let Q := stAt o c P l.y l.n; let told := outOf (call o c.U Q .close [] []).1; let a := as.getD l.n []
    let un := fun h a t b => [bit (∃ y, xb = some y ∧ Unformed o y.1 y.2 (y.1.at (l.k % 256)) h a t b)]
    (∀ rid, Q.rid = some rid → told ≠ [] → cut z 9216 64 = bytesOf rid ∧ cut z 9280 64 = bytesOf Q.th) →
    (∀ F, xb = some (c, F) → v = some ((c, F), tell o c F (fits c.U c.hd l.a l.b) P.i told l.shut.nat binds)) →
    (∀ F, xb = some (c, F) → Good o c l P F → (∀ k, xr = some k → ∃ Y, k = (c, F, Y) ∧ At o c P l.y (fun u => (l.sums.getD u []).nat) F (min l.n 16 - 1) Y) ∧
      (l.zs = l.ys.take 20 → (v.bind fun v => v.2.2.map (v.1.1, v.1.2, ·)).isSome → xr.isSome)) →
    (∀ F, xb = some (c, F) → Good o c l P F → ∀ y ∈ v₄, y ∈ [(v.elim false (·.2.1)).toNat] ∨ y = 0) →
    Opens o l (sumOf (tab l.g fun u => cut l.shut.nat (64 * u) 64)) (cut z 9216 64) (told.drop (128 * l.g)) true o₀ →
    Opens o l (l.sums.getD (l.n + 1) []).nat (cut z 9280 64) (l.core c.W (l.n + 1) a) false o₁ →
    ¬ Lost c.W l R as (un false a l.tags.nat (if l.kept then binds else [])) (un true (outOf (call o c.U Q .handed l.hand.nat []).1) [] [] ++ [bit (∃ y, xb = some y ∧
        Unloaded o y.1 y.2 (y.1.at (l.k % 256)) (l.zs.getD 18 []).nat (l.sums.getD 20 []).nat a l.sym.nat)] ++ v₄) (un false l.fake.nat l.tags.nat (if l.kept then binds else []))
      [bit (Differs O o c.W l xr (l.n + 1) l.fake.nat)] o₀ o₁ (stream O .shake256 (l.core c.W (l.n + 1) a) 64) (stream O .shake256 (l.core c.W (l.n + 1) l.fake.nat) 64) := by
  dsimp only
  intro hI tv tw z₄ p₀ p₁ ⟨n1, n2, n3, lost⟩
  have ag : ∀ u, u ≤ l.n → as.getD u [] = ansAt o c P l.y u := fun u m => by rw [← ea, tab_get, if_pos (by omega)]
  have n4 : ∀ u, u < l.n → 1 < (as.getD u []).length := fun u m => n3 _ (by
    have : u < as.length := by rw [← ea, tab, List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; exact List.mem_take_iff_getElem.2 ⟨u, Nat.lt_min.2 ⟨m, this⟩, rfl⟩)
  have an := ag l.n (Nat.le_refl _)
  obtain ⟨m1, m2, -, m4, m5, m6⟩ := bg.nums
  have sent : Lined o c P l.y (fun u => R.xs.getD u []) l.n := ⟨⟨bg.start.1, bg.start.2.1⟩, fun u m => ⟨by
    have := m6 R _ eR.1 n1 (by rw [List.length_map]; exact List.length_take_le ..) u (by rw [List.length_map]; exact m)
    rwa [show ([] : Bytes) = Octets.nat [] from rfl, Basics.getD_map] at this, by
      rw [eR.2]; show IsBytes ((l.xs.map (·.nat)).getD u (Octets.nat [])); rw [Basics.getD_map]; exact bytes_nat _, ag u (Nat.le_of_lt m) ▸ n4 u m⟩⟩
  have ex' : R.xs.take 20 = tab l.n fun u => R.xs.getD u [] := by
    have e : R.xs.length = l.n := by rw [eR.2]; exact (List.length_map _).trans n2
    rw [List.take_of_length_le (e ▸ List.length_take_le ..), ← e, ← tab_all R.xs [] (·.1), List.zipIdx_map_fst]
  rw [ex'] at eb
  rw [eR.2] at sent eb
  have ok : ∀ y, xb = some y → ¬ Unformed o y.1 y.2 (y.1.at (l.k % 256)) false (as.getD l.n []) l.tags.nat (if l.kept then binds else []) := fun y e => by
    obtain ⟨F, e', rfl⟩ := Option.map_eq_some_iff.1 (eb.symm.trans e)
    rw [m1, an]
    exact fun k => last_form sent e' (quiet F e) bt k.more
  obtain k | ⟨la, lost⟩ := lost
  · exact k (congrArg (· :: []) (bit_neg fun ⟨y, e, k⟩ => ok y e k))
  obtain ⟨F, far⟩ := far_of _ sent (an ▸ la)
  rw [far.ledger.1] at eb
  have g : Good o c l P F := ⟨sent, an ▸ la, far, quiet F eb⟩
  obtain ⟨t1, t2, -, t4⟩ := g.told (fits c.U c.hd l.a l.b) bt
  have one : ∀ {p : Lot × Ledger → Prop}, (∃ y, xb = some y ∧ p y) ↔ p (c, F) := ⟨fun ⟨_, e, k⟩ => by cases e.symm.trans eb; exact k, fun k => ⟨_, eb, k⟩⟩
  have me : P.i ∈ c.R.places := bg.start.1.facts.1 ▸ bg.start.1.inv.me.1
  obtain ⟨y, m, k⟩ | ⟨k, d⟩ | ⟨k, d1, d2, d3, d4, d5, d6⟩ := lost
  · refine k ((List.mem_append.1 m).elim (fun m => (List.mem_append.1 m).elim (fun m => (List.mem_singleton.1 m).trans (bit_neg fun k => ?_))
      fun m => (List.mem_singleton.1 m).trans (bit_neg fun k => ?_)) fun m => (z₄ F eb g y m).elim (fun m => ?_) id)
    · have k := one.1 k
      rw [m1, ← far.fol.2.2] at k
      exact (hand_true far.fol.1).2 k
    · have k := one.1 k
      rw [m1, an] at k
      exact last_load sent g.last far g.quiet k
    · rw [List.mem_singleton.1 m, tv F eb]; exact congrArg Bool.toNat t2
  · exact k (congrArg (· :: []) (bit_pos (one.2 (form_false (m1 ▸ me) (ok _ eb) la (d.imp (by rw [Octets.nat, List.length_map]; exact id)
      fun ⟨j, a, a'⟩ => ⟨j, a, m1 ▸ m5 j a'⟩)))))
  obtain ⟨-, p2, p3⟩ := p₀ d4
  have ne : outOf (call o c.U (stAt o c P l.y l.n) .close [] []).1 ≠ [] := fun e => p2 (by rw [e, List.drop_nil])
  obtain ⟨n5, n6⟩ := t1 ne
  obtain ⟨i1, i2, -⟩ := far.fol.1.ids (by have := far.ledger.2; omega)
  obtain ⟨i3, i4⟩ := hI _ i1 ne
  have pi := bg.set.2.2.1
  obtain ⟨w1, w2⟩ := tw F eb g
  obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (w2 d1 (by
    rw [tv F eb]
    exact Option.isSome_map.trans (t4 hF (m2 ▸ (List.length_map _).trans d3) (m2 ▸ p3 _ _ i3 pi))))
  obtain ⟨Y, rfl, -, -, -, -, a1, a2⟩ := w1 y ey
  rw [show min l.n 16 - 1 + 2 = l.n + 1 by omega, show min l.n 16 - 1 + 1 = l.n by omega, ← m4] at a1 a2
  refine k (congrArg (· :: []) (bit_pos ⟨_, _, ey, ?_, fun v => d5 ((hash_gives ..).unique v)⟩))
  rw [an]
  rcases d6 with d6 | ⟨d6, d7⟩
  · rw [show l.sums.getD (l.n + 1) [] = l.sums.getD 2 [] by rw [show l.n = 1 from d6]]
    refine a1 (by have : l.n = 1 := d6; omega) _ fun v => d5 (congrArg (stream O .shake256 · 64) ?_)
    have z : ∀ a : Bytes, a.length = l.fake.length → l.core c.W (l.n + 1) a = [] := fun a e => by
      have := congrArg List.length v
      rw [show l.n = 1 from d6, Line.core, if_pos rfl] at this ⊢
      simp only [List.length_take, Octets.nat, List.length_map, List.length_nil] at this
      rw [show a.length - l.bound c.W = 0 by omega]; rfl
    exact (z _ d2.symm).trans (z _ (List.length_map _)).symm
  · obtain ⟨j1, -, j3⟩ := p₁ d6
    rw [← d7, an]
    exact a2 j1 (an ▸ j3 _ _ (by rw [← far.ledger.2, ← i2]; exact i4) pi)
end Threshold.Moulin.Out.L
