import WordProgramProof.ColumnChecks
import WordProgramProof.FrobeniusHints
/-! The tree of the text follows the tree of the word-program proof, so it is safe: accepted runs decode to words that meet the rows on the public lanes. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open ReferenceVerifier GeneratorTree IP
open Cx hiding dK TK Tr Run tr_ret
open ReferenceVerifier.NL (co ms)
open Sh (caps ncap)
open FamilyFormats (Cell0 Bn)
open TowerProofs.KeccakPrograms (e lo)
attribute [local irreducible] instFintypeQ
variable (π : FamilyFormats.Par) (s : Sh) (P : Prog)
/-- public lanes, seeds and g, read off the registers -/
def xOf (a : List Q) (n : ℕ) : W := lo ((a.take 12).getD n 0)
noncomputable def oOf (x) (C : Cx (List Q) (Cell0 π)) (z : LV × LV × LV) : (C0 π s x).O := (fun j => (C.D (prs2 z.1 (2 * j)), C.D (prs2 z.1 (2 * j + 1))), cmb XP (s.K0 + s.r) fun i => C.D (ms z.2 i))
/-- THE EXTRACTOR: it decodes the columns keyed by s; it reads no hash -/
noncomputable def exR (T : List (Tab (List TowerField.K))) (a : List Q × List Q) : ℕ → W := let x := xOf a.2
  (F0 π s P x).wit ((C0 π s x).ex T (oOf π s x (cx π (a.2.getD · 0)) (s.body P (16, s.ncap)).1))
variable {π s P} {γ : Type} {ρ : ℕ → Q} {sd : Bn π} {j : ℕ}
theorem exR_key {T T' : List (Tab (List TowerField.K))} {a} (h : ∀ i c, (∀ k < 4, c.getD k 0 = xOf a.2 k) → ((T.headD fun _ => none) i = some c ↔ (T'.headD fun _ => none) i = some c)) : exR π s P T a = exR π s P T' a := by
  unfold exR; dsimp only; rw [PC.ex_key (C0 π s (xOf a.2)) h]
theorem tr_rnds {L b b' len st st'} (hb : b = b' ∧ b ≤ 64) (h : ∀ rs v y m (c : Cell0 π), Got ρ L b y m c → (cx π ρ).D (st rs v y) = st' ((cx π ρ).dl rs) ((cx π ρ).D v) m ((cx π ρ).D (co y 0))) :
    ∀ n rs v v', (cx π ρ).D v = v' → Tr γ ρ sd j (rnds L b st n rs v) (rounds ((cA π).rd b' (· 0)) len st' n ((cx π ρ).dl rs) v') fun a z => z = ((cx π ρ).dl a.1, (cx π ρ).D a.2) ∧ a.1.length = rs.length + n
  | 0, _, _, _, rfl => tr_ret ⟨rfl, rfl⟩
  | n + 1, rs, v, _, rfl => tr_step rfl hb fun y m c G => by
    have := tr_rnds (len := len) hb h n (rs ++ [co y 0]) _ _ (h rs v y m c G)
    rw [dl, List.map_append] at this; rw [G.co (by omega)]
    exact TK.mono this fun _ _ z => ⟨z.1, by rw [z.2]; simp; omega⟩
theorem tk_qry {z} : ∀ t i (x : Fin t → ℕ), (∀ u : Fin t, ∃ r, g z (6 + (i + u) / 4) = .var r ∧ x u = KeccakPrograms.I (i + u, 16 * ((i + u) % 4), s.d) (lo (ρ r)) 0) →
    TK γ ρ sd j ((List.range' i t).mapM (s.qE z)) (readF 0 t x) fun W c => W.length = t ∧ ∀ u : Fin t, (cx π ρ).dl (W.getD u []) = ((c u).take 20).map e
  | 0, _, _, _ => fun _ _ _ _ _ y => y _ ⟨rfl, nofun⟩
  | t + 1, i, x, h => by
    rw [List.range'_succ, List.mapM_cons]
    refine TK.bind (P := IOP.read 0 (x 0)) (U := fun c k => readF 0 t (fun i => x i.succ) fun b => k (Fin.cons (α := fun _ => List TowerField.K) c b)) (R := fun (W : LV) (c : List TowerField.K) => (cx π ρ).dl W = (c.take 20).map e)
      (fun n l k o _ y => ?_) fun W c r => ?_
    swap; refine TK.bind (U := fun b k => k (Fin.cons (α := fun _ => List TowerField.K) c b)) (tk_qry t (i + 1) _ fun u => by simpa only [Fin.val_succ, add_assoc, add_comm 1] using h u.succ) fun _ _ q _ _ _ _ _ y => ?_
    · exact y _ ⟨congrArg (· + 1) q.1, Fin.cases r q.2⟩
    refine fun w a _ => ⟨k, ?_, y w ((dl_vars (C := cx π ρ) ..).trans a.symm)⟩
    obtain ⟨r, a, b⟩ := h 0; rw [b]; simp only [Fin.val_zero, add_zero] at a ⊢; rw [a]
theorem pos_eq (t : s.t ≤ 56) (d : s.d ≤ 16) {x} {c : Cell0 π} (u : Fin s.t) : ((C0 π s x).ps (fun i => (cA π).wd ((cA π).cw c) (1 + i.1)) u : ℕ) = KeccakPrograms.I (u, 16 * (u % 4), s.d) (c.1 ⟨6 + u / 4, by omega⟩) 0 := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  show (Nat.ofBits _ + 2 ^ s.d * u.1).testBit b = _
  rw [add_comm, Nat.testBit_two_pow_mul_add _ (Nat.ofBits_lt_two_pow _), KeccakPrograms.I, Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  split_ifs with l
  · have : ∀ u : Fin 7, (cA π).wd ((cA π).cw c) (1 + (Fin.ofNat 7 u).1) = SlotProgramsModel.q2 (c.1 ⟨6 + u * 2, by omega⟩) (c.1 ⟨7 + u * 2, by omega⟩) := fun u => by fin_cases u <;> rfl
    replace this := this ⟨u / 8, by omega⟩; dsimp only at this
    simp only [Nat.testBit_ofBits, l, dif_pos, this, KL.q2_bit, BitVec.testBit_toNat]
    simp [l, l.not_ge]; split_ifs <;> exact congrArg₂ (fun i => (c.1 i).getLsbD) (Fin.ext (by dsimp only; omega)) (by omega)
  · simp [l, not_lt.mp l]
attribute [local irreducible] NL.step rnds rounds Prog.kT gT eT Prog.pubT Prog.pubK Prog.finT Sh.qT readF cmb Coin.rd
variable {x : ℕ → W} (hx : ∀ i < 12, ρ i = e (x i))
include hx
theorem hd_eq {i} (l : i < 12) : (cx π ρ).D (g (vars 0 12) i) = e (x i) := by rw [← hx i l]; simp [g, vars, l]; rfl
theorem mid_tr (X : s.x ≤ 12) (v : V1 π s P (cx π ρ)) {L gl gm} {c : Cell0 π} (G : Got ρ L (3 + s.x) gl gm c) : TK γ ρ sd j (s.mid P (vars 0 12) gl) (fun k => adv gm c ((F0 π s P x).front.andThen k)) fun y a =>
    y.1.Len s ∧ y.2.1 = (P.kT (gT y.1.s y.1.th), eT y.1.rho 0) ∧ a = (F0 π s P x).out (y.1.v (cx π ρ)) ((cx π ρ).D y.2.2.1) fun i => (cx π ρ).D (ms y.2.2.2 i) := by
  have hP : ∀ rs v y m (c : Cell0 π), Got ρ 4 (1 + s.x) y m c → (cx π ρ).D (tP rs v y) = stP dK ((cx π ρ).dl rs) ((cx π ρ).D v) m ((cx π ρ).D (co y 0)) := fun _ _ _ _ _ G => by
    simp only [tP, stP, D_add, D_mul, D_fr, G.ms (i := 0) (by omega), G.ms (i := 1) (by omega), pow_one]
  rw [SlotPrograms.Fr.front, show (F0 π s P x).cta = (cA π).rd (3 + s.x) _ from rfl, funext (G.chal _ _), Sh.mid]
  generalize ht : [co gl 0, co gl 1, co gl 2, co gl 3, co gl 4, co gl 5, .con tHi, co gl 7, co gl 6] = ta
  rw [show (F0 π s P x).ta _ = (cx π ρ).dl ta by subst ht; simp [Fr.ta, dl, List.ofFn_succ, G.co]; rfl]
  refine (tr_rnds ⟨rfl, by omega⟩ (fun _ _ _ _ _ G => ?_) 9 [] 0 0 rfl).bind ?_
  · simp only [tE, stE, D_add, D_mul, D_fr, D_g, dl_len, F0, G.ms (i := 0) (by omega), G.ms (i := 1) (by omega), pow_one]
  rintro a _ ⟨rfl, la⟩
  refine (tr_rnds ⟨rfl, by omega⟩ hP 6 [] _ _ rfl).bind ?_
  rintro b _ ⟨rfl, lb⟩
  refine tr_step rfl ⟨rfl, by omega⟩ fun y m c G => ?_
  rw [G.co (by omega), show (F0 π s P x).dK m 0 = _ from G.ms (by omega), show (F0 π s P x).dK m 1 = _ from G.ms (by omega)]
  refine (tr_rnds ⟨rfl, by omega⟩ hP 7 [] _ _ ?_).bind ?_
  · simp only [D_add, D_mul, D_fr, pow_one]; exact congrArg _ (v x _ _ _ _ la lb fun n l => (congrArg _ (by simp [g])).trans (hd_eq hx (show 4 + n < 12 by omega)))
  rintro r _ ⟨rfl, lr⟩
  refine (tr_rnds ⟨rfl, by omega⟩ (fun _ _ _ _ _ G => ?_) 7 [] _ _ rfl).bind ?_
  · simp only [tS, stS, D_add, D_mul, D_fr, dl_len, F0, G.ms (i := 0) (by omega)]
  rintro d _ ⟨rfl, ld⟩
  refine (tr_rnds ⟨rfl, by omega⟩ hP _ [] _ _ rfl).bind ?_
  rintro u _ ⟨rfl, lu⟩
  refine tr_step rfl ⟨rfl, by omega⟩ fun y m c G => tr_ret ⟨⟨la, lb, lr, ld, lu.trans (zero_add _)⟩, rfl, ?_⟩
  simp only [Fr.out, G.co (i := 0) (by omega), ← G.ms (i := 0) (by omega), ← G.ms (i := 1) (by omega), ← G.ms (i := 2) (by omega)]; rfl
attribute [local irreducible] Sh.mid SlotPrograms.Fr.front SlotPrograms.Fr.out
theorem body_run (J : π.J = 63) (o : s.ok P = true) (v : V1 π s P (cx π ρ) ∧ V2 π s P (cx π ρ)) (c : Cell0 π) (h : Holds (fun _ _ => 0) ρ (s.cks P)) :
    Run ρ c.2 (oOf π s x (cx π ρ) (s.body P (16, s.ncap)).1) (s.body P (16, s.ncap)).2.2.1 16 0 [] ((C0 π s x).V (F0 π s P x).front ((C0 π s x).seed c)) := by
  obtain ⟨⟨-, -, -, -, -, -, -, a1, -, a3, a4, -, a6, -, -, a7⟩, -⟩ := Sh.el o
  refine (run_seed (s := s0) rfl _ 0 (16, s.ncap)).2 fun w => ?_
  replace h := (holds_app h).2
  change List.map _ (s.sw _).1 = _ at w
  rw [show (s.body P (16, s.ncap)).1 = ((s0.step (2 * (s.K0 + s.r)) (3 + s.x) >>= s.rest P (vars 0 12) (s.sw (16, s.ncap)).1.flatten) (s.sw (16, s.ncap)).2.1).1 from rfl, show List.mapM s0.sE _ = s.sw from rfl]
  beta_reduce at h ⊢
  generalize s.sw (16, s.ncap) = z at w h ⊢
  replace w : ∀ k < 20 * ((s.r + 5) / 5), (cx π ρ).D (g z.1.flatten k) = e (c.2 (.ofNat _ (k / 20)) (.ofNat 25 (k % 20))) := fun k l => by
    rw [D_g, dl, List.map_flatten, show List.map (List.map _) _ = _ from w, flat20 _ (by simp [KeccakPrograms.lanes]) _ 0 k l, zero_add]
    have : k % 20 < 20 := by omega
    simp [KeccakPrograms.lanes, List.getD, -List.ofFn_succ, List.getElem?_take_of_lt this, show k % 20 < 25 by omega, Fin.ofNat, Nat.mod_eq_of_lt (show k % 20 < 25 by omega)]
  have sv : ∀ i < 2 * (s.r + 1), (cS π).wd ((cS π).cw c) i = (cx π ρ).D (prs2 z.1.flatten i) := fun i l => by
    rw [Coin.wd, dif_pos (show i < (cS π).n by rw [nS]; omega), prs2, pk, D_add, D_sc, w _ (by omega), w _ (by omega), sh64, e, SlotProgramsModel.q2_add, show 2 * i / 20 = i / 10 by omega, show (2 * i + 1) / 20 = i / 10 by omega,
      show 2 * i % 20 = 2 * (i % 10) + 0 by omega, show (2 * i + 1) % 20 = 2 * (i % 10) + 1 by omega]
    simp; rfl
  rw [show (C0 π s x).seed c = (oOf π s x (cx π ρ) (z.1.flatten, [], [])).1 from funext fun i => Prod.ext (sv _ (by have : i.1 < s.r + 1 := i.2; omega)) (sv _ (by have : i.1 < s.r + 1 := i.2; omega))]
  generalize z.1.flatten = sw at h ⊢; clear w sv
  rw [← List.append_nil (_ : _ × _ × List KeccakPrograms.HI × _).2.2.1]
  refine tk_step (s := s0) rfl (P := fun k => .send (s.K0 + s.r) fun gm => let q := ((oOf π s x (cx π ρ) (sw, [], [])).1, cmb XP (s.K0 + s.r) (dK gm))
    ((F0 π s P x).front.bind (C0 π s x).tl).andThen fun a => readF 0 s.t (fun u => (C0 π s x).ps a.2.2 u) fun cs => if (C0 π s x).ck q a.1 (dK a.2.1) a.2.2 cs then k q else .rej)
    (R := fun a q => q = oOf π s x (cx π ρ) a) (by omega) (fun gl gm c0 G => ?_) _ [] .ret _ h fun _ q => congrArg _ q
  have ab : ∀ {α β} (p : IP (List Q) (Cell0 π) α) (q : α → IP _ _ β) (k : β → AT π (C0 π s x).O), (p.bind q).andThen k = p.andThen fun a => (q a).andThen k := fun p q k => by induction p <;> simp only [IP.bind, andThen, *]
  simp only [adv, ab]
  rw [show cmb XP _ (dK gm) = (oOf π s x (cx π ρ) (sw, gl)).2 by unfold oOf cmb; exact sum_congr rfl fun i m => by rw [G.ms (by have := mem_range.mp m; omega)]]
  refine (mid_tr hx a7 v.1 G).bind ?_
  rintro ⟨ct, _, S, n⟩ _ ⟨ln, q, rfl⟩; dsimp only at ln q ⊢; subst q
  refine tk_step (s := s0) rfl a6 fun y m c G => ?_
  simp only [show ∀ a (k : _ → AT π (C0 π s x).O), adv m c (((C0 π s x).tl a).andThen k) = k (a, m, fun i : Fin 7 => (cA π).wd ((cA π).cw c) (1 + i)) from fun a k => G.chal (fun w (i : Fin 7) => w (1 + i)) (fun q => ret (a, m, q)) k]
  have pl : ∀ u : Fin s.t, (cx π ρ).D (g y.2 (6 + u / 4)) = e (c.1 ⟨6 + u / 4, by omega⟩) := fun u => G.ln ⟨_, by omega⟩
  refine (tk_qry s.t 0 _ fun u => ?_).bind fun W cs a n4 l k _ z y => ?_
  · obtain ⟨v, a, -⟩ := G.ans
    have q : g y.2 (6 + u / 4) = .var (v + (6 + u / 4)) := by simp [a, g, vars, show 6 + u.1 / 4 < 25 by omega]
    rw [zero_add]; exact ⟨_, q, (pos_eq a3 a4 u).trans (by rw [show ρ _ = _ from q ▸ pl u, KeccakPrograms.lo_e])⟩
  beta_reduce; rw [if_pos]; exact y _ rfl
  replace z := List.forall_mem_cons.1 fun t m => z.1 t (List.mem_map_of_mem m)
  have ym : ∀ i ∈ range s.K0, dK m i = _ := fun i l => G.ms (by have := mem_range.mp l; omega)
  refine ⟨(CharTwo.add_eq_zero.1 ((v.2 x ct S n _ ln).symm.trans z.1)).trans (sum_congr rfl fun i l => congrArg _ ((congrArg _ (ga_tb (mem_range.mp l))).trans (ym i l).symm)), fun u => ?_⟩
  refine (qry_ok (a := (F0 π s P x).out (ct.v (cx π ρ)) ((cx π ρ).D S) fun i => (cx π ρ).D (ms n i)) o ln.2.2.2.2 (fun i l => hd_eq hx (by omega)) (pl u) (pos_eq a3 a4 u) (a.2 u) (by unfold Fr.out; rfl) fun t q => z.2 t (List.mem_flatMap.2 ⟨(W.getD u [], u.1), List.mem_zipIdx_iff_getElem?.2 (by simp [show u.1 < W.length from a.1 ▸ u.2]), q⟩)).imp_right fun q => ?_
  exact Eq.trans (congrArg _ (by unfold cmb; exact sum_congr rfl fun i l => by rw [ym i l])) q
omit hx
attribute [local irreducible] Sh.body in
/-- THE FORMAT THEOREM: the tree of the row's text is knowledge sound round by round at 2^-(128 + x) -/
theorem row_safeX (J : π.J = 63) (p : P.ok = true) (o : s.ok P = true) (k : Ok ((s.evs P).drop (s.ncap + 1)) 16 = true) :
    (treeK (π := π) s.ncap (s.evs P) 0 (s.cks P)).Safe (1 / 2 ^ (128 + s.x)) (fun T a => P.Holds (exR π s P T a) fun n => xOf a.2 (4 + n)) [] := by
  have la : s.caps.length = s.ncap := by simp [caps]
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ (128 + s.x) := by positivity
  rw [Sh.evs, List.drop_append, List.drop_of_length_le (by simp [la]), List.length_map, la, Nat.add_sub_cancel_left] at k
  rw [treeK, IOP.safe_bind, Sh.evs]
  refine cap_safe e0 (fun cp u lc => ?_) _ 0 [] _ (fun z => by have := (Sh.el o).1; rw [z, ncap, Sh.nc] at la; simp at la; omega) (by omega) nofun
  simp only [KeccakPrograms.iop]; split_ifs with f; exact coin_all e0 fun _ => trivial
  generalize hv : (#[] : Array Q) ++ cp.take 16 = z
  have vl : z.toList = cp.take 16 := by simp [← hv]
  have vs : z.size = 16 := by rw [← Array.length_toList, vl, List.length_take_of_le (not_lt.mp f)]
  refine le_trans (Nat.cast_le.mpr (card_le_card fun c m => ?_)) (wp_safe J p o (xOf z.toList) u)
  simp only [mem_filter, mem_univ, true_and] at m ⊢
  refine fun y => m ((run_safe e0 _ z _ 0 [] _ (vs ▸ k) (vl ▸ fun z k => lc z (List.mem_of_mem_take k)) y).mono le_rfl fun T a _ q => ?_)
  obtain ⟨-, ⟨t, a2⟩, a3, a4⟩ := q
  unfold finK; split_ifs with k; swap; trivial
  obtain ⟨hs, k0, k⟩ := k
  rw [List.length_eq_zero_iff.1 k0, List.map_nil, List.append_nil] at k
  have xe : xOf z.toList = xOf a.2 := funext fun _ => by rw [xOf, xOf, ← a2, List.take_append_of_le_length (by rw [Array.length_toList]; omega)]
  rw [vs, xe] at a4
  refine a4 _ _ (fun _ _ => rfl) (body_run (fun i l => ?_) J o ⟨v1 p o, v2 p o⟩ c k)
  have n : i < a.2.length := by rw [← a2]; simp; omega
  obtain ⟨w, q⟩ := a3 _ (List.getElem_mem n)
  simp [xOf, List.getD_eq_getElem?_getD, l, n, q, KeccakPrograms.lo_e]
theorem row_safe (J : π.J = 63) (p : P.ok = true) (o : s.ok P = true) (k : Ok ((s.evs P).drop (s.ncap + 1)) 16 = true) :
    (treeK (π := π) s.ncap (s.evs P) 0 (s.cks P)).Safe (1 / 2 ^ 132) (fun T a => P.Holds (exR π s P T a) fun n => xOf a.2 (4 + n)) [] :=
  (row_safeX J p o k).mono (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by have := (Sh.el o).1; omega))) fun _ _ _ => id
#print axioms row_safeX
#print axioms row_safe
end TowerProofs.SlotPrograms
