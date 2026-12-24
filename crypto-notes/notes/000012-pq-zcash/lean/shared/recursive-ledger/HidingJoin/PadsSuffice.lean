import TowerBytes.NoExtraLeafRow
/-! The pads suffice: the number that V uses is the same on every tape, so under form (a part of okW) the guard of the eighth fold never refuses. -/
namespace TowerProofs.ReferenceVerifier
open VP VO IndexMaps
def VP.All {α} (P : α → Prop) : VP α → Prop
  | .ret a => P a | .rej => True | .rcv _ k => ∀ m, All P (k m) | .ch _ k => ∀ x, All P (k x) | .chv _ k => ∀ x, All P (k x)
theorem VP.All.bind {α β P R} {p : VP α} {f : α → VP β} (h : All P p) (k : ∀ a, P a → All R (f a)) : All R (p.bind f) := by
  induction p with | ret => exact k _ h | rej => trivial | rcv _ _ i | ch _ _ i | chv _ _ i => exact fun m => i m (h m)
/-- n pads are taken, no other is read -/
def At (n : ℕ) (v : PX) : Prop := v.j = n ∧ ∀ y ∈ v.l, y.1 < n
namespace At
variable {n : ℕ} {v : PX}
theorem ad (h : At n v) (x) : At n (v.ad x) := h
theorem sc (h : At n v) (x) : At n (v.sc x) := ⟨h.1, List.forall_mem_map.2 h.2⟩
theorem tk (h : At n v) (a m) : At (n + 1) (v.tk a m) := ⟨congrArg (· + 1) h.1, List.forall_mem_cons.2 ⟨h.1.trans_lt n.lt_succ_self, fun y u => (h.2 y u).trans n.lt_succ_self⟩⟩
theorem on (h : At n v) {i} (l : i < n) (a) : At n (v.on i a) := ⟨h.1, List.forall_mem_cons.2 ⟨l, h.2⟩⟩
theorem qd (h : At n v) (x a m) : At (n + 2) (v.qd x a m) := ((h.sc _).tk ..).tk ..
theorem cr : ∀ l rs {n v}, At n v → All (fun o => o.1.length = rs.length + l.length ∧ At (n + 2 * l.length) o.2) (crM l rs v)
  | [], _, _, _, h => ⟨rfl, h⟩
  | _ :: l, _, _, _, h => fun _ _ => by convert cr l _ ((h.tk ..).tk ..) using 4 <;> simp <;> omega
theorem qr : ∀ l rs {n v}, At n v → All (fun o => At (n + 2 * l) o.2) (qrM l rs v)
  | 0, _, _, _, h => h
  | l + 1, _, _, _, h => fun _ _ => by convert qr l _ (h.qd ..) using 3; omega
theorem ha (g) : ∀ l e {n v}, At n v → All (fun o => At (n + 2 * l) o.1) (haM g l e v)
  | 0, _, _, _, h => fun _ _ => h
  | l + 1, _, n, _, h => fun _ _ => (ha g l _ (h.qd ..)).bind fun _ u => (show n + 2 + 2 * l = n + 2 * (l + 1) by omega) ▸ u
theorem id (h : At n v) (g e) : All (fun o => At (n + 1 + 2 * lg (e + 1)) o.1) (idle g e v) :=
  All.bind (ha g (lg (e + 1)) _ (v := { v with j := v.j + 1 }) ⟨congrArg (· + 1) h.1, fun y u => (h.2 y u).trans n.lt_succ_self⟩) fun _ u => u.on (i := v.j) (by have := h.1; omega) _
theorem lay (p) : ∀ l c U {n v}, At n v → All (fun o => At (n + l * (2 * c.length + 21)) o.2.2) (layM p l c U v)
  | 0, _, _, _, _, h => by rwa [zero_mul]
  | l + 1, c, _, _, _, h => (cr c [] (v := .ad _ _) h).bind fun _ u => (u.2.id ..).bind fun _ w => by convert lay p l _ _ w using 3; rw [u.1, show lg (960 + 1) = 10 by decide, List.length_nil]; ring
attribute [local irreducible] adda Vk.pullA in
theorem st (k : Vk) (p) : ∀ l c w {n v}, At n v → All (fun o => At (n + ((List.range l).map fun i => 2 * (c.length + lg ((k.cov (i + 1) 1).size + 1)) + 1).sum) o.2.2) (k.stM p l c w v)
  | 0, _, _, _, _, h => h
  | l + 1, c, _, _, _, h => (cr c [] (v := .ad _ _) h).bind fun _ u => (u.2.id ..).bind fun o w => by
    by_cases e : o.2.1 = 0; rw [if_pos e]; trivial
    rw [if_neg e]; convert st k p l _ _ (w.sc _) using 3; rw [u.1, List.range_succ]; simp; ring
theorem fo (L P) : ∀ l rs a {n v}, At n v → All (fun o => At (n + 2 * l) o.2.1) (foM L P l rs v a)
  | 0, _, _, _, _, h => h
  | l + 1, _, _, _, _, h => fun _ _ => by convert fo L P l _ _ (h.qd ..) using 3; omega
end At
attribute [local irreducible] Vk.stM layM qrM foM sm ls VP.tb eqA acc PX.ad PX.sc PX.tk PX.on in
theorem Vs.pads {s : Vs} (h : s.NumJ) (L P a x) {y : List Q} (l : s.LN ≤ y.length) : All (fun o => At (16 + 2 * (s.k.LC + s.PB + 12) + 24 * (2 * (s.LN + s.k.LC) + 33) + ((List.range s.k.DM).map fun l => 2 * (s.LN + lg ((s.k.cov (l + 1) 1).size + 1)) + 1).sum) o.2.1)
    (((s.headY x y).bind fun g => s.backM g.1 g.2.1 g.2.2).bind fun o => foM L P 7 [] o.v a) := by
  have z : s.sX.length = s.LN + (s.k.LC + 6) := by simpa [sY] using h.1.1.length_eq
  have b : ∀ c E n v, At n v → All (fun o => At (n + 1 + 2 * (s.k.LC + 6) + 24 * (2 * (s.LN + (s.k.LC + 6)) + 21) + 2 * (s.PB + 6) + 1) o.v) (s.backM c E v) := fun c E n v u _ => (At.qr _ _ (u.tk ..)).bind fun _ v => (At.lay _ _ _ _ v).bind fun _ w _ => by
    rw [IndexMaps.pick, List.length_map, z] at w
    exact (At.qr _ _ ((((w.ad _).sc _).on (by have := u.1; omega) _).ad _)).bind fun _ t _ _ _ _ => (((t.tk ..).ad _).sc _).ad _
  refine All.bind (All.bind (P := fun g => At _ g.2.2) (All.bind (At.st _ _ _ _ _ (n := 0) (v := ⟨0, 0, []⟩) ⟨rfl, nofun⟩) fun _ u => u.ad _) fun g u => b _ _ _ _ u) fun o u => ?_
  convert At.fo L P 7 [] a u using 3; unfold LN at l ⊢; rw [List.length_take_of_le l]; ring
end TowerProofs.ReferenceVerifier
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SliceQuantum ReferenceVerifier VP
attribute [local irreducible] okX okY plcB noIdleRow Vs.headY Vs.backM VO.foM su la in
theorem guard {τ ρ : Type} {I : Im} {f c pin} {aL : ℕ → AdL τ ρ} (p : I.form = true) (o : I.okX f c aL pin = true) {i} (l : i < I.nf) (L P a x) {y : List Q} : let s := (I.vX i).sx I.la x; s.LN ≤ y.length →
    All (fun o => o.2.1.j ≤ 2048 ∧ o.2.1.l.all (·.1 < 2048)) ((((s.headY x y).bind fun g => s.backM g.1 g.2.1 g.2.2).bind fun o => VO.foM L P 7 [] o.v a).bind .ret) := fun u =>
  have k := (of_decide_eq_true (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 p).2 i (List.mem_range.2 l))).1).2.2.2.2
  (Vs.pads (((okX_fm o).2.2 i l).1.sx _ x).num L P a x u).bind fun _ v => ⟨v.1.trans_le k, List.all_eq_true.2 fun z m => decide_eq_true ((v.2 z m).trans_le k)⟩
#print axioms guard
end TowerProofs.ByteImages.FTwoLanes.Im
