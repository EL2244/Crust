import QuantumLedger.RealWidthInstance
import QuantumLedger.MainLemmas
/-! A one-form chain at real widths, for every matrix: H reads its input from the end. With vbal = -2 the form is honest; with vbal = 1 it takes value from an empty pool. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option exponentiation.threshold 600
set_option maxRecDepth 4000
noncomputable section
namespace BindingLedger.Mint
open Par BindingLedger.RealWidths
def rd (l : Str) (i : ℕ) : Bool := l.reverse.getD i false
theorem cardG : Fintype.card G = 2 ^ 64 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 64 (by norm_num)
theorem cardB (n) : Fintype.card (BitVec n) = 2 ^ n := (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)
abbrev D : Free 8 where
  H := rd
  pid := 0
  e9 := Fintype.equivOfCardEq (by rw [cardB, Fintype.card_fun, cardG, ← pow_mul]; rfl)
  e8 := Fintype.equivOfCardEq (by rw [Fintype.card_prod, cardB, Fintype.card_fun, cardG, ← pow_mul, ← pow_add]; rfl)
  DK := Unit
  EK := Unit
  Text := Unit
  Coin := Unit
  sig := 8
  J := 1
  Ver _ _ σ := σ = 0
  Enc _ _ _ := 0
  Dec _ _ := none
  dem _ := ⟨[], by decide⟩
  tins _ := [⟨1, by decide⟩]
  cap _ _ _ := some 128
  ok _ _ := true
variable (α : Fin 16 → G) (vb : ℤ)
def s (i : ℕ) : BitVec 256 := if i = 0 then BitVec.ofNat 256 (2 ^ 254) else BitVec.ofNat 256 (2 ^ 255)
def A : (D.par α).Acct := ⟨⟨[], by decide⟩, 0, fun _ => 0, fun _ => 0, fun _ => (), fun _ => (), 0⟩
def r : (D.par α).Req := ⟨2, vb, ⟨[], by decide⟩, 0, 2, 1, 0, fun _ => none, fun _ => .fill (0, 0, 0) 0 0⟩
def it : (D.par α).Item := (⟨0, (r α vb).form (A α) s 0 1⟩, (r α vb).ports (A α) s 0 1 0 0 0 fun _ => 0)
def w : (D.par α).Wit := ⟨⟨[], by decide⟩, 0, 0, 0, 0, 2, 1, 0,
  fun j => if j = 0 then (D.par α).rv ((r α vb).rcm0 (A α)) else 0, fun j => if j = 0 then 1 else 0,
  fun i => ⟨false, 0, 0, 0, 0, 0, 0, 0, s i, [], fun _ => ⟨0, 0, 0, 0, []⟩⟩⟩
def V : View (D.par α) := ⟨1, [it α vb], 0, fun _ => A α, [], []⟩
def hc (c : Cl 8) : BitVec 512 := win 512 0 (rd (enc 0 c))
def bt (x : BitVec 512) : ℕ := nmf (x.setWidth 256)
theorem pb0 : (D.par α).pb 0 = false := (by decide : decide ((0 - 512) / 2 ^ 15 < (0 + 4096 - 1) / 2 ^ 15) = false)
theorem rd_lt (l t : Str) {i} (h : i < t.length) : rd (l ++ t) i = rd t i := by
  simp [rd, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
theorem rd_ge (l t : Str) (i) : rd (l ++ t) (t.length + i) = rd l i := by
  simp [rd, List.getD_eq_getElem?_getD, List.getElem?_append_right]
theorem hc_bit (c) {i} (h : i < 512) : (hc c).getLsbD i = rd (enc 0 c) i := by
  simp only [hc, win_def, BitVec.getLsbD_ofNat, Nat.testBit_ofBits, h, decide_true, Bool.true_and, dif_pos, zero_add]
theorem cut_rd {a b} (e : (hc a).setWidth 456 = (hc b).setWidth 456) (i) (h : i < 456) : rd (enc 0 a) i = rd (enc 0 b) i := by
  have := congrArg (·.getLsbD i) e
  simpa only [BitVec.getLsbD_setWidth, h, decide_true, Bool.true_and, hc_bit _ (show i < 512 by omega)] using this
theorem bt_rd {a b} (e : bt (hc a) = bt (hc b)) (i) (h : i < 254) : rd (enc 0 a) (i + 1) = rd (enc 0 b) (i + 1) := by
  have : (hc a).toNat % 2 ^ 255 / 2 = (hc b).toNat % 2 ^ 255 / 2 := by simp only [bt, nmf_def, BitVec.toNat_setWidth] at e; omega
  have := congrArg (·.testBit i) this
  simp only [← Nat.testBit_succ, Nat.testBit_mod_two_pow, show i.succ < 255 by omega, decide_true, Bool.true_and] at this
  rw [← hc_bit _ (by omega), ← hc_bit _ (by omega)]; exact this
theorem tags {a b : Cl 8} (ha : (body 0 a).1 < 32) (hb : (body 0 b).1 < 32)
    (e : ∀ i < 7, rd (enc 0 a) (i + 1) = rd (enc 0 b) (i + 1)) : (body 0 a).1 = (body 0 b).1 :=
  (by decide +kernel : ∀ t < 32, ∀ t' < 32, (∀ i < 7, rd (nb 8 t) (i + 1) = rd (nb 8 t') (i + 1)) → t = t') _ ha _ hb fun i hi =>
    (rd_lt _ _ (by rw [nb, bl_len]; omega)).symm.trans ((e i hi).trans (rd_lt _ _ (by rw [nb, bl_len]; omega)))
theorem rd_bl {n} (x : BitVec n) {i} (h : i < n) : rd (bl x) i = x.getLsbD (n - 1 - i) := by
  rw [rd, List.getD_eq_getElem _ _ (by simpa [bl] using h), List.getElem_reverse, BitVec.getLsbD_eq_getElem (by omega)]
  simp [bl]
theorem dm_rd (k f) : rd (enc (m := 8) 0 (.dm k f)) 63 = rd (nb 56 f) 55 ∧
    ∀ i, rd (enc (m := 8) 0 (.dm k f)) (312 + i) = rd (bl k) i := by
  simp only [enc, body, List.append_assoc]
  refine ⟨?_, fun i => ?_⟩
  · rw [rd_lt, rd_lt, ← rd_ge (nb 56 f) (nb 8 11)] <;> simp only [nb, bl_len, List.length_append] <;> omega
  · rw [← rd_ge (bl k) (bl (0 : BitVec 248) ++ (nb 56 f ++ nb 8 11))]; simp only [nb, bl_len, List.length_append]
theorem dms (i) (hi : i < 2) (f) (hf : f < 2) (i') (hi' : i' < 2) (f') (hf' : f' < 2)
    (e : (hc (.dm (s i) f)).setWidth 456 = (hc (.dm (s i') f')).setWidth 456) : i = i' ∧ f = f' := by
  have a := cut_rd e 63 (by omega)
  have b := cut_rd e (312 + 0) (by omega)
  rw [(dm_rd _ _).1, (dm_rd _ _).1, nb, nb, rd_bl _ (by omega), rd_bl _ (by omega)] at a
  rw [(dm_rd _ _).2, (dm_rd _ _).2, rd_bl _ (by omega), rd_bl _ (by omega)] at b
  exact ⟨(by decide : ∀ i < 2, ∀ i' < 2, (s i).getLsbD 255 = (s i').getLsbD 255 → i = i') _ hi _ hi' b,
    (by decide : ∀ f < 2, ∀ f' < 2, (BitVec.ofNat 56 f).getLsbD 0 = (BitVec.ofNat 56 f').getLsbD 0 → f = f') _ hf _ hf' a⟩
def ys (o : Option (Fin 2)) : BitVec 512 := o.elim 0 fun i => hc (.dm (s i) 0)
theorem nms (o o') (e : bt (hc (.nm (ys o))) = bt (hc (.nm (ys o')))) : o = o' := by
  have n : ∀ o, ∀ i < 2, rd (enc (m := 8) 0 (.nm (ys o))) (206 - i + 1) = o.elim false fun j => (s j).getLsbD (255 - i) :=
    fun o i hi => by
      simp only [enc, body]
      rw [show 206 - i + 1 = (nb 8 12).length + (199 - i) by rw [nb, bl_len]; omega, rd_ge, rd_bl _ (by omega),
        show 512 - 1 - (199 - i) = 312 + i by omega]
      cases o with
      | none => simp [ys]
      | some j => simp only [ys, Option.elim]; rw [hc_bit _ (by omega), (dm_rd _ _).2, rd_bl _ (by omega)]
  exact (by decide : ∀ o o' : Option (Fin 2), (∀ i < 2, (o.elim false fun j => (s j).getLsbD (255 - i)) =
    o'.elim false fun j => (s j).getLsbD (255 - i)) → o = o') o o' fun i hi =>
      (n o i hi).symm.trans ((bt_rd e _ (by omega)).trans (n o' i hi))
theorem ix0 : (D.par α).ix 0 = 0 := (by decide : (0 - 512) / 2 ^ 15 = 0)
theorem y0 (i : Fin 2) : (it α vb).2.y0 i = ys (some i) := congrArg (fun f => hc (.dm (s i) f)) (ix0 α)
theorem pre0 : pre [(it α vb).1] 0 = [] := rfl

theorem tie {W : Type} {P : Par W} (r : P.Req) (n : r.n = 2) (A s l fee σ k ν wd) :
    Tie (r.form A s l fee) (r.ports A s l fee σ k ν wd) :=
  ⟨fun _ _ => rfl, fun hp i _ => by simp only [Req.form] at hp; simp [Req.form, Req.ports, hp], rfl,
    by simp only [Req.form, Form.cms, Req.sd, n]; rfl, fun j _ => by simp only [Req.ports]; split_ifs <;> exact msk_lt _ _,
    by simp [Req.ports, Plan.B, Req.plan, Req.form, Req.sd]⟩
theorem clean (h : vb.natAbs < 2 ^ 51) : (V α vb).Clean := by
  have ok : (it α vb).1.Ok := ⟨le_rfl, (by decide : 0 < 0 + 4096), one_pos, (by decide : 1 < 2 ^ 51),
    ⟨le_rfl, (by decide : 2 ≤ 16), h, rfl, rfl, Nat.xor_lt_two_pow (by decide : 2 < 2 ^ 56) ((D.par α).c7_lt _), (D.par α).fmt_lt _⟩,
    fun _ _ _ => if_neg (by rw [pb0]; decide), (by decide : 0 / 2 ^ 15 + 1 < 2 ^ 10), ⟨128, rfl, (ix0 α).trans_le (Nat.zero_le _)⟩, rfl⟩
  refine ⟨⟨List.pairwise_singleton _ _, List.forall_mem_singleton.mpr one_pos, List.forall_mem_singleton.mpr ok,
    List.pairwise_pair.mpr ⟨fun c => ?_, fun c => ?_⟩, fun t => ?_⟩, ⟨List.nodup_singleton _, fun _ _ _ => List.cons_ne_nil _ _⟩,
    List.forall_mem_singleton.mpr (tie _ rfl _ _ _ _ _ _ _ _), nofun, nofun⟩
  · have e : (it α vb).1.f.nf0 (0 : Fin 2) = (it α vb).1.f.nf0 (1 : Fin 2) := Eq.trans (if_pos c.1).symm c.2
    have n : ∀ i, (it α vb).1.f.nf0 i = bt (hc (.nm ((it α vb).2.y0 i))) := fun _ => rfl
    rw [n, n, y0, y0] at e
    exact absurd (nms _ _ e) (by decide)
  · exact absurd ((pb0 α).symm.trans c.1) (by decide)
  · exact le_trans ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _) (by decide : 2 + 0 ≤ 2 ^ 14)
theorem honest : Rel ((V α (-2)).label (it α (-2))).x (it α (-2)).2 (w α (-2)) := by
  refine ⟨nofun, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, nofun, nofun, fun j _ => ?_, rfl, le_rfl, one_le_two,
    (by decide : 2 < 2 ^ 51), le_rfl, (by decide : 0 < 2 ^ 56), rfl, rfl, rfl, rfl, nofun⟩
  simp only [it, Req.ports, w]; split_ifs
  exacts [⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩]
theorem mints : (V α 1).Fls ∧ Sup (V α 1).ch [] := by
  refine ⟨⟨_, List.mem_singleton_self _, fun ⟨Ω, h⟩ => ?_⟩, List.nodup_nil, nofun, (by decide : -(1 + 1 + 0 : ℤ) < 0)⟩
  have b := (h.resolve_left fun c => c ⟨(clean α 1 (by decide)).sound (List.mem_singleton_self _), fun c => c List.nodup_nil⟩).bal
  rw [Finset.sum_eq_zero (f := Ω.vin _ _) fun _ _ => rfl, show ((V α 1).label (it α 1)).x.f.sd.vbal = 1 from rfl] at b
  omega

theorem empty {W : Type} {P : Par W} (z : W) : ∀ d p, P.tn false (fun _ => z) d p = P.tn false (fun _ => z) d 0 ∧
    ∀ c ∈ P.tcalls false (fun _ => z) d p, ∃ e < d, c = .nd false (e + 1) (P.tn false (fun _ => z) e 0) (P.tn false (fun _ => z) e 0)
  | 0, _ => ⟨rfl, nofun⟩
  | d+1, p => by
    refine ⟨by simp only [tn, (empty z d _).1], fun c hc => ?_⟩
    simp only [tcalls, List.mem_cons, List.mem_append, (empty z d _).1] at hc
    rcases hc with h | h | h
    · exact ⟨d, d.lt_succ_self, h⟩
    all_goals obtain ⟨e, he, h⟩ := (empty z d _).2 c h; exact ⟨e, by omega, h⟩
/-- No collision among the calls of witness, label and view. -/
theorem wide : NC (D.par α) ((w α vb).calls (it α vb).1.f ++ (V α vb).wide) := by
  let E := fun e => (D.par α).tn false (fun _ => 0) e 0
  have cls : ∀ c ∈ (w α vb).calls (it α vb).1.f ++ (V α vb).wide, c = .vk (A α).vk ∨ c = .kd (hc (.vk (A α).vk)) 0 ∨
      (∃ i < 2, ∃ f < 2, c = .dm (s i) f) ∨ (∃ e < 39, c = .nd false (e + 1) (E e) (E e)) ∨ ∃ j < 2, c = Leaf.call (it α vb, j) := by
    intro c hc
    have e1 : (w α vb).calls (it α vb).1.f = [.vk (A α).vk, .kd (Mint.hc (.vk (A α).vk)) 0, .dm (s 0) 0, .dm (s 0) 1,
      .dm (s 1) 0, .dm (s 1) 1] := congrArg (fun f => ([.vk (A α).vk, .kd (Mint.hc (.vk (A α).vk)) 0, .dm (s 0) f,
        .dm (s 0) (f + 1), .dm (s 1) f, .dm (s 1) (f + 1)] : List (Cl 8))) (ix0 α)
    have e2 : cmCalls [it α vb] = [Leaf.call (it α vb, 0), Leaf.call (it α vb, 1)] := rfl
    have e3 : nleaf ([] : List (D.par α).Mined) = fun _ => 0 := rfl
    simp only [e1, e2, View.wide, V, View.ch, chain, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      show (it α vb).1.f.l = 0 from rfl, pre0, ix0, hcalls, List.range_zero, e3] at hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (h | h | h | h | h | h) | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl ⟨0, two_pos, 0, two_pos, h⟩)), .inr (.inr (.inl ⟨0, two_pos, 1, one_lt_two, h⟩)),
      .inr (.inr (.inl ⟨1, one_lt_two, 0, two_pos, h⟩)), .inr (.inr (.inl ⟨1, one_lt_two, 1, one_lt_two, h⟩)),
      .inr (.inr (.inr (.inl ((empty _ _ _).2 c h)))), .inr (.inr (.inr (.inr ⟨0, two_pos, h⟩))),
      .inr (.inr (.inr (.inr ⟨1, one_lt_two, h⟩)))]
  intro a ha b hb e
  have k := cut_rd (a := a) (b := b) e
  have t := fun x y => tags x y fun i hi => k (i + 1) (by omega)
  rcases cls a ha with rfl | rfl | ⟨i, hi, f, hf, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨j, hj, rfl⟩ <;>
    rcases cls b hb with rfl | rfl | ⟨i', hi', f', hf', rfl⟩ | ⟨d', hd', rfl⟩ | ⟨j', hj', rfl⟩ <;>
    simp only [body, Leaf.call, ccall] at t <;> (try omega)
  · rfl
  · rfl
  · obtain ⟨rfl, rfl⟩ := dms _ hi _ hf _ hi' _ hf' e; rfl
  · have n : ∀ d i, i < 17 → rd (enc (m := 8) 0 (.nd false d (E (d - 1)) (E (d - 1)))) i = rd (nb 8 d ++ ([false] ++ nb 8 23)) i :=
      fun d i h => by
        simp only [enc, body, List.append_assoc]
        rw [rd_lt, rd_lt] <;> simp [nb, bl_len] <;> omega
    rw [(by decide +kernel : ∀ d < 39, ∀ d' < 39, (∀ i < 17, rd (nb 8 (d + 1) ++ ([false] ++ nb 8 23)) i =
      rd (nb 8 (d' + 1) ++ ([false] ++ nb 8 23)) i) → d = d') d hd d' hd' fun i h =>
        (n (d + 1) i h).symm.trans ((k i (by omega)).trans (n (d' + 1) i h))]
  · have n : ∀ o t a j x, rd (enc (m := 8) 0 (.cm o t a j x)) 319 = rd (nb 8 j) 7 := fun o t a j x => by
      simp only [enc, body, ow, List.append_assoc]
      rw [rd_lt, rd_lt, rd_lt, rd_lt, rd_lt, ← rd_ge (nb 8 j) (bl (0 : BitVec 248) ++ (nb 56 x ++ nb 8 7))] <;>
        simp only [nb, bl_len, List.length_append] <;> omega
    rw [(by decide : ∀ j < 2, ∀ j' < 2, rd (nb 8 j) 7 = rd (nb 8 j') 7 → j = j') j hj j' hj'
      ((n _ _ _ _ _).symm.trans ((k 319 (by omega)).trans (n _ _ _ _ _)))]
theorem rng : AllIn ((w α vb).calls (it α vb).1.f) :=
  .app (.cons trivial (.cons trivial .nil)) (.fm fun _ _ => .cons ((ix0 α).trans_lt (by decide : 0 < 2 ^ 10))
    (.cons ((congrArg (· + 1) (ix0 α)).trans_lt (by decide : 1 < 2 ^ 10)) .nil))
theorem short : NS (D.par α) (V α vb).short := by
  have cls : ∀ c ∈ (V α vb).short, c = .tx (it α vb).1.f.sd ∨ c = acall (it α vb).1.f (it α vb).2 ∨
      ∃ o, c = .nm (ys o) := by
    intro c h
    have e : (V α vb).short = [.tx (it α vb).1.f.sd, acall (it α vb).1.f (it α vb).2, .nm ((it α vb).2.y0 0), .nm ((it α vb).2.y1 0),
      .nm ((it α vb).2.y0 1), .nm ((it α vb).2.y1 1)] := rfl
    have z : ∀ i, (it α vb).2.y1 i = ys none := fun _ => if_neg (by rw [pb0]; decide)
    simp only [e, z, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr ⟨_, y0 α vb 0 ▸ h⟩), .inr (.inr ⟨_, h⟩), .inr (.inr ⟨_, y0 α vb 1 ▸ h⟩), .inr (.inr ⟨_, h⟩)]
  intro a ha b hb e
  have t := fun x y => tags x y fun i hi => bt_rd (a := a) (b := b) e i (by omega)
  rcases cls a ha with rfl | rfl | ⟨y, rfl⟩ <;> rcases cls b hb with rfl | rfl | ⟨y', rfl⟩ <;>
    simp only [body, acall] at t <;> (try omega)
  exacts [rfl, rfl, by rw [nms y y' e]]
theorem tie_y {W : Type} {P : Par W} {f : P.Form} {q} (t : Tie f q) (y : ℕ → W) :
    Tie { f with nf0 := fun i => P.name (y i) } { q with y0 := y } := ⟨fun _ _ => rfl, t.2, t.3, t.4, t.5, t.6⟩
end BindingLedger.Mint
