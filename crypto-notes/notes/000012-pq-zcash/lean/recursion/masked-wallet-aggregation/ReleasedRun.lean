import HidingJoin.PadsSuffice
import RankTestsPass
/-! The prover of hideZ and its simulator do release: some challenges pass all their tests. -/
open Finset TowerProofs ReferenceVerifier AP VO VP
set_option maxRecDepth 100000
namespace MaskedSeal
attribute [local irreducible] instFintypeQ θ
variable {α β : Type} {φ : α → Prop} {ψ : β → Prop} {d : ℕ → Q}

/-- some challenges lead to a release, with an output in φ -/
def Ex (φ : α → Prop) : AP α → Prop
  | .ret a => φ a | .rej => False | .rcv n m k => Ex φ (k (trunc n m)) | .ch _ k => ∃ x, Ex φ (k x) | .chv _ k => ∃ x, Ex φ (k x) | .tst p k => p ∧ Ex φ k
theorem Ex.bind {p : AP α} {f : α → AP β} (a : Ex φ p) (b : ∀ x, φ x → Ex ψ (f x)) : Ex ψ (p.bind f) := by
  induction p with
  | ret => exact b _ a
  | rej => exact a
  | rcv _ _ _ i => exact i _ a
  | ch _ _ i | chv _ _ i => exact a.imp fun x => i x
  | tst _ _ i => exact ⟨a.1, i a.2⟩
theorem Ex.all {P} {p : AP α} (a : Ex φ p) (b : All P (er p)) : Ex (fun x => φ x ∧ P x) p := by
  induction p with
  | ret => exact ⟨a, b⟩
  | rej => exact a
  | rcv _ _ _ i => exact i _ a (b _)
  | ch _ _ i | chv _ _ i => exact a.imp fun x u => i x u (b x)
  | tst _ _ i => exact ⟨a.1, i a.2 b⟩
theorem all_bind {P} {p : VP α} {f : α → VP β} (a : All P (p.bind f)) : All (fun x => All P (f x)) p := by
  induction p with | ret => exact a | rej => trivial | rcv _ _ i | ch _ _ i | chv _ _ i => exact fun m => i m (a m)
theorem assoc {γ} (p : AP α) (f : α → AP β) (g : β → AP γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p <;> simp only [AP.bind, *]
theorem Ex.play {p : AP α} (a : Ex φ p) : ∀ h, ∃ v, h <+: v ∧ play (fun u => some fun i => v.getD (u.length + i) 0) p h = some v := by
  have k : ∀ {h v : List Q} {n m}, h ++ PT.vec n m <+: v → h <+: v ∧ PT.vec n (fun i => v.getD (h.length + i) 0) = PT.vec n m ∧ ∀ i < n, v.getD (h.length + i) 0 = m i :=
    fun u => have ⟨a, _, b⟩ := pre_vec.1 u; ⟨a, List.map_congr_left fun i l => b i (List.mem_range.1 l), b⟩
  induction p with
  | ret => exact fun h => ⟨h, List.prefix_rfl, rfl⟩
  | rej => exact a.elim
  | rcv _ _ _ i => exact fun h => (i _ a _).imp fun _ u => ⟨(k u.1).1, u.2⟩
  | tst _ _ i => exact fun h => (i a.2 h).imp fun _ u => ⟨u.1, (if_pos a.1).trans u.2⟩
  | ch _ _ i =>
    obtain ⟨x, a⟩ := a; refine fun h => (i x a (h ++ PT.vec 1 fun _ => x)).imp fun v u => ⟨(k u.1).1, ?_⟩
    rw [AP.play, Option.bind_some, (k u.1).2.1]; dsimp only; rw [(k u.1).2.2 0 one_pos]; exact u.2
  | chv n _ i =>
    obtain ⟨x, a⟩ := a; refine fun h => (i x a (h ++ PT.vec n (ex0 x))).imp fun v u => ⟨(k u.1).1, ?_⟩
    rw [AP.play, Option.bind_some, (k u.1).2.1, show (fun i : Fin n => v.getD (h.length + i) 0) = x from funext fun i => ((k u.1).2.2 i i.2).trans (dif_pos i.2)]; exact u.2

theorem ex_cr {T} : ∀ l xs rs v, xs.length = List.length l → Ex (·.1 = rs ++ xs) (crA d T l rs v)
  | [], [], _, _, _ => (List.append_nil _).symm
  | _ :: l, x :: xs, rs, _, e => ⟨x, by rw [List.append_cons]; exact ex_cr l xs _ _ (Nat.succ.inj e)⟩
theorem ex_qr {T} : ∀ xs rs v, Ex (·.1 = rs ++ xs) (qrA d T (List.length xs) rs v)
  | [], _, _ => (List.append_nil _).symm
  | x :: xs, rs, _ => ⟨x, by rw [List.append_cons]; exact ex_qr xs _ _⟩
theorem ex_fo {L sl P} : ∀ xs A f rs v a, Ex (·.1 = rs ++ xs) (foA L d sl P (List.length xs) A f rs v a)
  | [], _, _, _, _, _ => (List.append_nil _).symm
  | x :: xs, _, _, rs, _, _ => ⟨x, by rw [List.append_cons]; exact ex_fo xs ..⟩
theorem ex_ha {g} : ∀ n e a b v, Ex (·.2.1 = 1) (haA d g n e a b v)
  | 0, _, _, _, _ => ⟨0, rfl⟩
  | n + 1, _, _, _, _ => ⟨1, one_ne_zero, (ex_ha n ..).bind fun _ e => (mul_one _).trans e⟩
theorem ex_id {g e a b v} : Ex (·.2.1 = 1) (idA d g e a b v) := (ex_ha ..).bind fun _ e => e
theorem ex_lay {p X} : ∀ l c U v, Ex (fun _ => True) (layA d p X l c U v)
  | 0, _, _, _ => trivial
  | l + 1, c, _, _ => (ex_cr c c _ _ rfl).bind fun _ _ => ex_id.bind fun _ _ => ex_lay l ..
theorem ex_st {k p n X} : ∀ l c w v, Ex (·.1 = c) (stA d k p n X l c w v)
  | 0, _, _, _ => rfl
  | l + 1, c, _, _ => (ex_cr c c _ _ rfl).bind fun y u => ex_id.bind fun o e => by
    rw [if_neg (e ▸ one_ne_zero)]; exact (show y.1 = c from u) ▸ ex_st l ..
theorem ex_hf {s : Vs} {B x y} (xi : List Q) (l : xi.length = s.PB + 6) :
    Ex (fun o => o.c = s.k.unp (y.take s.LN) ∧ o.xr = IndexMaps.pick 0 xi s.κ) (s.hfA B d x y) := by
  refine Ex.bind (φ := fun g : List Q × Vs.En × PX => g.1 = s.k.unp (y.take s.LN)) ((ex_st ..).bind fun _ e => show s.k.unp _ = _ from congrArg _ e) fun g e => ?_
  have := fun T rs v => @ex_qr d T (List.replicate (s.k.LC + 6) 0) rs v; rw [List.length_replicate] at this
  refine (this ..).bind fun _ _ => (ex_lay ..).bind fun _ _ => ⟨0, ?_⟩
  dsimp only; rw [← l]; exact (ex_qr xi ..).bind fun _ u => ⟨e, congrArg (IndexMaps.pick 0 · _) u⟩

/-- The test on the ring unit passes if the point on a unit is 0 on the rows and spans the field on the places. -/
theorem tsSum {s : Vs} (h : s.NumJ) {o : Vs.FO} {es} (e : s.pu o.xr o.c = List.replicate 7 0 ++ es.map (θ ^ ·)) (l : s.ub = 7 + es.length) (c : ∀ m < 128, m ∈ sums es) (a w) :
    s.TsSum (s.res o a 1 w (Array.ofFn fun i : Fin 33 => if i = 0 then 1 else 0)) zs := fun x y => by
  obtain ⟨M, hM⟩ : ∃ M, s.MU = M + 1 := ⟨_, rfl⟩
  generalize hr : s.res o a 1 w _ = r; generalize hE : eqT (es.map (θ ^ ·)) = E; generalize hn : 2 ^ es.length = n
  have u : 2 ^ s.ub = 128 * n := by rw [l, pow_add, hn]; rfl
  have z7 : ∀ k ρ, eqT (List.replicate k (0 : Q)) ρ = if ρ = 0 then 1 else 0 := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k e => intro ρ; rw [List.replicate_succ, eqT, e]; split_ifs <;> first | omega | simp
  have xm : ∀ I < n, ∀ ρ < 128, s.XM r.t (ρ + 128 * (I + n * M)) = (if ρ = 0 then 1 else 0) * E I ∧ s.AwM r (ρ + 128 * (I + n * M)) = (if ρ = 0 then 1 else 0) * E I := fun I i ρ j => by
    have q := dm (m := 2 ^ s.ub) (x := ρ + 128 * I) (by omega) M
    rw [show ρ + 128 * I + 2 ^ s.ub * M = ρ + 128 * (I + n * M) by rw [u]; ring] at q
    have g : ∀ b c t, gd (s.hM b c t) M = b := fun b c t => by rw [Vs.hM, gd_mk, if_pos (by omega), if_pos (by omega), if_pos hM.symm]
    have w0 : s.Wg (s.pu o.xr o.c, s.hM 1 o.c0 (s.hj o.xr o.c)) (ρ + 128 * (I + n * M)) = (if ρ = 0 then 1 else 0) * E I := by
      rw [Vs.Wg, if_neg (not_not.2 ⟨by simp [e, l]; omega, by simpa [Vs.hM, Vs.hj, VP.tb] using h.2.2.2.2.2.2.1.2⟩), q.1, q.2, g, mul_one, e, eqT_app, List.length_replicate, show 2 ^ 7 = 128 from rfl, (dm j I).1, (dm j I).2, z7, hE]
    have w1 : s.Wg (s.pu o.xr o.c', s.hM 0 o.c1 (s.hj o.xr o.c')) (ρ + 128 * (I + n * M)) = 0 := by
      rw [Vs.Wg, q.2, g, mul_zero, ite_self]
    subst hr
    refine ⟨by simp [Vs.XM, Vs.res, Vs.cls, w0, w1], ?_⟩
    have sg : ∀ j < 32, gd (Array.ofFn fun i : Fin 33 => if i = 0 then (1 : Q) else 0) j = if j = 0 then 1 else 0 := by decide +kernel
    simp only [Vs.AwM, Vs.res, Vs.cls, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w0, w1]
    rw [sum_congr rfl fun j m => by rw [sg j (mem_range.1 m)]]; simp
  have fo : ∀ I < n, folds zs (s.AwM r) (I + n * M) = eqT zs 0 * E I := fun I i => by
    rw [folds7 rfl, sum_congr rfl fun ρ m => by rw [(xm I i ρ (mem_range.1 m)).2]]; simp
  have nz : eqT zs 0 * eqT zs 1 ≠ 0 := by unfold zs θ; decide +kernel
  obtain ⟨b0, u0, e0⟩ := sp_bits c x
  obtain ⟨b1, u1, e1⟩ := sp_bits c ((y - eqT zs 0 * eqT zs 0 * x) / (eqT zs 0 * eqT zs 1))
  rw [List.length_map, hE, hn] at e0 e1
  let γ := fun i => if i % 128 = 0 then b0 (i / 128 - n * M) else if i % 128 = 1 then b1 (i / 128 - n * M) else 0
  have sT : ∀ F : ℕ → Q, ∑ i ∈ (Ico s.N1 s.N0).filter (γ · = 1), F i = ∑ I ∈ range n, (F (0 + 128 * (I + n * M)) * b0 I + F (1 + 128 * (I + n * M)) * b1 I) := fun F => by
    rw [sum_filter, sum_Ico_eq_sum_range, Vs.N1, Vs.N0, hM, u, Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel_left, sum_split]
    refine sum_congr rfl fun I _ => ?_
    rw [sum_congr rfl (g := fun ρ => F (ρ + 128 * (I + n * M)) * if ρ = 0 then b0 I else if ρ = 1 then b1 I else 0) fun ρ m => ?_, sum_range_succ', sum_range_succ', sum_eq_zero fun _ _ => by simp]
    · simp [add_comm]
    have j := mem_range.1 m
    rw [show 128 * n * M + (ρ + 128 * I) = ρ + 128 * (I + n * M) by ring]
    simp only [γ, (dm j _).1, (dm j _).2, Nat.add_sub_cancel]
    have : Bit (if ρ = 0 then b0 I else if ρ = 1 then b1 I else 0) := by split_ifs; exacts [u0 _, u1 _, .inl rfl]
    rcases this with t | t <;> simp [t]
  refine ⟨_, filter_subset (γ · = 1) _, ?_, ?_⟩ <;> rw [sT]
  · rw [← e0]; exact sum_congr rfl fun I m => by rw [(xm I (mem_range.1 m) 0 (by omega)).1, (xm I (mem_range.1 m) 1 (by omega)).1]; simp
  rw [sum_congr rfl (g := fun I => eqT zs 0 * eqT zs 0 * (E I * b0 I) + eqT zs 0 * eqT zs 1 * (E I * b1 I)) fun I m => by
    simp only [(dm (show 0 < 128 by omega) _).1, (dm (show 0 < 128 by omega) _).2, (dm (show 1 < 128 by omega) _).1, (dm (show 1 < 128 by omega) _).2, fo I (mem_range.1 m)]; ring,
    sum_add_distrib, ← mul_sum, ← mul_sum, e0, e1, mul_div_cancel₀ _ nz, add_sub_cancel]

/-- the four layouts of a unit: bits of a slot number, and bits of p' less 5 -/
def Layout (s : Vs) : Prop := s.PB = 15 ∧ (s.LN = 4 ∧ s.hb = 5 ∨ s.LN = 5 ∧ s.hb = 4 ∨ 6 ≤ s.LN ∧ s.hb = 3)
/-- the number of pads -/
def pads (s : Vs) : ℕ := 16 + 2 * (s.k.LC + s.PB + 12) + 24 * (2 * (s.LN + s.k.LC) + 33) +
  ((List.range s.k.DM).map fun l => 2 * (s.LN + lg ((s.k.cov (l + 1) 1).size + 1)) + 1).sum

theorem point {s : Vs} (h : Layout s) : ∃ xi es, xi.length = s.PB + 6 ∧ s.ub = 7 + es.length ∧ (∀ m < 128, m ∈ sums es) ∧
    s.pu (IndexMaps.pick 0 xi s.κ) ((List.range s.LN).map (θ ^ 2 ^ ·)) = List.replicate 7 0 ++ es.map (θ ^ ·) := by
  refine ⟨List.replicate 11 0 ++ [0, 16, 32, 64].map (θ ^ ·) ++ List.replicate 6 0, ?_⟩
  obtain ⟨p, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩ := h
  · exact ⟨[1, 2, 4, 64, 32, 16, 0, 8], by simp [p], by simp [Vs.ub, Vs.jj, a, b], by decide +kernel, by simp only [Vs.pu, Vs.pt, Vs.τ, Vs.κ, Vs.ub, Vs.jj, a, b, p]; rfl⟩
  · exact ⟨[1, 2, 4, 64, 32, 16, 8, 16], by simp [p], by simp [Vs.ub, Vs.jj, a, b], by decide +kernel, by simp only [Vs.pu, Vs.pt, Vs.τ, Vs.κ, Vs.ub, Vs.jj, a, b, p]; rfl⟩
  rcases a.eq_or_lt with a | a
  · exact ⟨[1, 2, 4, 64, 32, 8, 16, 32], by simp [p], by simp [Vs.ub, Vs.jj, ← a, b], by decide +kernel, by simp only [Vs.pu, Vs.pt, Vs.τ, Vs.κ, Vs.ub, Vs.jj, ← a, b, p]; rfl⟩
  have j : s.jj = 0 := Nat.sub_eq_zero_of_le a
  exact ⟨[1, 2, 4, 64, 32, 8, 16, 32, 64], by simp [p], by simp [Vs.ub, j, b], by decide +kernel, by
    simp only [Vs.pu, Vs.pt, Vs.τ, Vs.κ, Vs.ub, j, b, p, ← List.map_take, List.take_range, min_eq_left (Nat.succ_le_of_lt a)]; rfl⟩

attribute [local irreducible] Vs.hfA foA Vs.TsSum TsField TsZero in
/-- For every statement, table and row of pads, some strategy of the verifier leads to a released view, with all columns shown.
The last test g may be as strict as that of hideK. -/
theorem released {s : Vs} {L : Lu} (h : s.NumJ) (G : s.Geo L) (y : Layout s) (n : pads s ≤ 2048) (l : L.R = 8 ∧ L.np = 14 ∧ 10 ≤ L.nv ∧ L.N < 2 ^ 32)
    {g} (hg : ∀ η X, Vs.TsPoints L η X → g η X) (x t C p) : ∃ S v, play S (s.prv L x t L.t g C p) [] = some v := by
  suffices Ex (fun _ => True) (s.prv L x t L.t g C p) from have ⟨_, _, e⟩ := this.play []; ⟨_, _, e⟩
  obtain ⟨xi, es, l1, l2, l3, l4⟩ := point y
  let W := fun q i : ℕ => if i = 7 then θ else if i = 8 then θ ^ 2 else if 9 ≤ i ∧ i < 13 ∧ (q + 1).testBit (i - 9) then (1 : Q) else 0
  refine ⟨fun j => W (j / (8 + L.nv)) (j % (8 + L.nv)), fun j => θ ^ 2 ^ (s.LN - 1 - j), ?_⟩
  dsimp only; generalize hw : ex0 (A := Q) (n := L.np * (L.R + L.nv)) _ = w, hy : s.ys _ = ys, trunc (K := Q) (2 * L.np) _ = m
  have ly : ys.length = s.LN + s.k.NRB := by rw [← hy]; exact List.length_ofFn
  have c : s.k.unp (ys.take s.LN) = (List.range s.LN).map (θ ^ 2 ^ ·) := by
    have g : ∀ i (u : i < ys.length), i < s.LN → ys[i] = θ ^ 2 ^ (s.LN - 1 - if i < s.k.f.gg then s.k.f.gg - 1 - i else i) := fun i u v => by
      subst hy; simp only [Vs.ys, List.getElem_ofFn]; exact dif_pos (by unfold Vs.LN at *; split <;> omega)
    have e : s.LN = s.k.f.gg + 3 := rfl
    refine List.ext_getElem (by simp [Vk.unp, ly]; omega) fun i u v => ?_
    have v : i < s.LN := by simpa using v
    simp only [Vk.unp, List.getElem_append, List.getElem_reverse, List.getElem_drop, List.getElem_take, List.getElem_map, List.getElem_range, List.length_reverse, List.length_drop, List.length_take, ly]
    split <;> rw [g _ _ (by omega)] <;> congr 2 <;> split <;> omega
  rw [show (pvM s.k.f L w 0).1 = (pvM s.k.f L w m).1 from rfl]; generalize hP : pvM s.k.f L w m = P
  have t4 : ∀ X, (∀ y ∈ X, y = 0) → g P.1 X := fun X u => hg _ _ <| tsPoints ⟨by have := G.1; have := G.2.1; have : s.N1 ≤ s.N0 := Nat.mul_le_mul_left _ (Nat.sub_le ..); omega, G.2.2.1⟩ l.2.2.2 (by omega) u fun q k => by
    have e : ∀ i < 8 + L.nv, 8 ≤ i → i ≠ 16 → i ≠ 17 → (P.1 q)[i]? = some (W q (i - 1)) := fun i a b c d => by
      have j : pix L.nv i = i - 1 := by unfold pix; rw [if_neg (by omega), if_neg (by omega)]
      have := Nat.mul_le_mul_left (8 + L.nv) (Nat.succ_le_of_lt k)
      simp only [← hP, pvM, if_pos k, List.getElem?_set_ne c.symm, List.getElem?_set_ne d.symm, List.getElem?_map, List.getElem?_range a, Option.map_some, j, ← hw, ex0]
      rw [dif_pos (by rw [l.1, mul_comm L.np]; rw [Nat.mul_succ] at this; omega), (dm (by omega) q).1, (dm (by omega) q).2]
    have len : (P.1 q).length = 8 + L.nv := by simp [← hP, pvM, k]
    refine ⟨(P.1 q).drop 10, ?_, fun j u => ?_, fun j u v => ?_⟩
    · rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (i := 9) (by omega), (List.getElem_eq_iff _).2 (e 8 (by omega) (by omega) (by omega) (by omega)), (List.getElem_eq_iff _).2 (e 9 (by omega) (by omega) (by omega) (by omega))]; rfl
    · rw [List.getElem?_drop, e _ (by omega) (by omega) (by omega) (by omega)]
      simp only [W, show 10 + j - 1 ≠ 7 by omega, show 10 + j - 1 ≠ 8 by omega, show 10 + j - 1 - 9 = j by omega, show 9 ≤ 10 + j - 1 by omega, show 10 + j - 1 < 13 by omega, if_false, true_and]
    · rw [List.length_drop] at u; rw [List.getElem?_drop, e _ (by omega) (by omega) (by omega) (by omega)]
      simp only [W, show 10 + j - 1 ≠ 7 by omega, show 10 + j - 1 ≠ 8 by omega, show ¬ 10 + j - 1 < 13 by omega, if_false, false_and, and_false]
  obtain ⟨V, a, b⟩ := s.hf_tri x ys
  rw [← assoc]
  have u0 : ∀ a, u64 0 a = 0 := fun a => by
    rw [u64, show (fun b : Fin 64 => Q.bit 0 (64 * a + b)) = fun _ => false from funext fun _ => BitVec.getLsbD_zero]; decide
  refine ((Ex.bind (ψ := (s.TsSum · zs)) (f := s.enA C fun i => p (1024 + i)) (ex_hf xi l1) fun o u => ⟨1, _, tsSum h (by rw [u.1, u.2, c, l4]) l2 l3 _ _⟩).all
    (by rw [er_bind, a.1, b]; exact all_bind (Vs.pads h L P P.2.1 x (by omega)))).bind fun r u => Ex.bind (φ := fun _ => True) ?_ fun a _ => ⟨0, t4 _ (by simp [xs, ex0, u0]), trivial⟩
  refine ((ex_fo zs _ _ [] _ _).all (fo_er L ▸ u.2)).bind fun o e => ?_
  rw [if_pos ⟨e.2.1.trans_le n, List.all_eq_true.2 fun z m => decide_eq_true ((e.2.2 z m).trans_le n)⟩, show o.1 = zs from e.1]
  exact ⟨⟨u.1, tsField⟩, θ, by unfold θ; decide, trivial⟩
end MaskedSeal
