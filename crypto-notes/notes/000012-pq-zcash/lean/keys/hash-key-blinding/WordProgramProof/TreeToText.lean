import WordProgramProof.TextTreeSafety
import WordProgramProof.ColumnConverse
import WordProgramProof.RowProofHiding
/-! Converse direction: registers along which the verifier's tree accepts meet every check of the text. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open ReferenceVerifier GeneratorTree IP
open Cx hiding dK TK Tr Run tr_ret
open ReferenceVerifier.NL (co ms)
open FamilyFormats (Cell0 Bn)
open TowerProofs.KeccakPrograms (e lo lanes HI)
attribute [local irreducible] instFintypeQ
variable {π : FamilyFormats.Par} {s : Sh} {P : Prog} {α β γ : Type} (u : Tab (List TowerField.K)) (ρ : ℕ → Q) (sd : Bn π)
/-- p takes the message m, then the empty message, then a coin -/
def Nx (p : AT π γ) (m : List Q) (k : Cell0 π → AT π γ) : Prop := ∃ a b c x y, p = .send a x ∧ x m = .send b y ∧ y [] = .coin c k
/-- the tree p accepts the messages, answers and columns that the registers hold; u = the table -/
def Go : List HI → ℕ → ℕ → List Q → AT π γ → Prop
  | [], _, _, _, p => ∃ (m : List Q) (q : Fin 7 → Q), Acc enc u (.send m (.ret q)) p
  | .step a _ :: l, v, j, b, p => let n := a.countP (· = none)
    if a[16]? = some none then p ≠ .rej ∧ ∃ c : Cell0 π, lanes c.1 = GeneratorTree.vals ρ (v + n) 25 ∧ ∀ k, Nx p (b ++ GeneratorTree.vals ρ v (n - 1)) k → Go l (v + n + 25) j [] (k c) else Go l (v + n + 25) j (b ++ GeneratorTree.vals ρ v n) p
  | .seed _ :: l, v, j, b, p => lanes (sd (.ofNat _ j)) = GeneratorTree.vals ρ v 25 ∧ Go l (v + 25) (j + 1) b p
  | .qry x r n _ _ _ _ :: l, v, j, b, p => (∃ w, u (KeccakPrograms.I x (lo (ρ r)) 0) = some w ∧ (w.take n).map e = GeneratorTree.vals ρ v n) ∧ Go l (v + n) j b p
  | _, _, _, _, _ => False
/-- the steps of a message of L lanes from block i on, r + 1 of them, the first numbered z -/
def evS (L : ℕ) : ℕ → ℕ → ℕ → List HI
  | 0, i, z => [.step (s0.lanes 1 z (min 16 (L - 16 * i)) true) none]
  | r + 1, i, z => .step (s0.lanes 1 z (min 16 (L - 16 * i)) false) none :: evS L r (i + 1) (z + 1)
def T (j : ℕ) (m : GK α) (p : AT π γ) : Prop := ∀ n, Go u ρ sd (m n).2.2.1 n.1 j [] p → Holds (fun _ _ => 0) ρ (m n).2.2.2
variable {u ρ sd} {j : ℕ}
theorem go_rej : ∀ l v j b, ¬ Go u ρ sd l v j b (.rej : AT π γ)
  | [], _, _, _ => nofun
  | .step a _ :: l, _, _, _ => fun h => by unfold Go at h; dsimp only at h; split at h; exacts [h.1 rfl, go_rej l _ _ _ h]
  | .seed _ :: l, _, _, _ | .qry .. :: l, _, _, _ => fun h => go_rej l _ _ _ h.2
  | .ar _ :: _, _, _, _ | .cap _ :: _, _, _, _ | .stm _ :: _, _, _, _ => id
theorem cnt (z) {n} (l : n ≤ 16) (t : Bool) : (s0.lanes 1 z n t).countP (· = none) = n + t.toNat ∧ ((s0.lanes 1 z n t)[16]? = some none ↔ t) := by
  simp only [NL.lanes, show s0.ML = 16 from rfl, ReferenceVerifier.NL.R]; interval_cases n <;> cases t <;> simp [List.range_succ]
theorem holds_join {a b} (x : Holds (fun _ _ => 0) ρ a) (y : Holds (fun _ _ => 0) ρ b) : Holds (fun _ _ => 0) ρ (a ++ b) :=
  ⟨fun t m => (List.mem_append.1 m).elim (x.1 t) (y.1 t), fun t m => (List.mem_append.1 m).elim (x.2 t) (y.2 t)⟩
theorem step_go (L b n) : let y := s0.step L b 0 n; (y.2.2.1 = evS L (s0.nblk L - 1) 0 n.2 ∧ y.2.1.2 = n.2 + s0.nblk L) ∧ y.2.2.2 = [.chk (.view (mat fun i => if i < b then Q.of (2 ^ i) else 0) (g y.1.2 20))] ∧
    ∀ l p, Go u ρ sd (y.2.2.1 ++ l) n.1 j [] (p : AT π γ) → ∃ m c, Got ρ L 0 y.1 m c ∧ ∀ k, Nx p m k → Go u ρ sd l y.2.1.1 j [] (k c) := by
  unfold NL.step; simp only [show s0.ML = 16 from rfl, ReferenceVerifier.NL.R, List.range_eq_range', add_zero]
  generalize hk : s0.nblk L = K
  have k1 : 0 < K ∧ L ≤ 16 * K := by simp only [NL.nblk, show s0.ML = 16 from rfl] at hk; omega
  generalize hF : (fun j => _ <$> NL.ev1 _ _ 1) = F
  have key : ∀ r i n, i + r + 1 = K → let x := (List.range' i (r + 1)).mapM F n
      (x.2.2.1 = evS L r i n.2 ∧ x.2.1.2 = n.2 + (r + 1)) ∧ x.2.2.2 = [] ∧ (x.1.flatMap (·.1)).length = L - 16 * i ∧ ∃ v, (x.1.getLastD ([], [])).2 = vars v 25 ∧
      ∀ bf l p, Go u ρ sd (x.2.2.1 ++ l) n.1 j bf (p : AT π γ) → ∃ c : Cell0 π, lanes c.1 = GeneratorTree.vals ρ v 25 ∧ ∀ k, Nx p (bf ++ (cx π ρ).dl (x.1.flatMap (·.1))) k → Go u ρ sd l x.2.1.1 j [] (k c) := fun r => by
    have tk : ∀ v a b, (vars v (a + b + 25)).take a = vars v a ∧ (vars v (a + b + 25)).drop (a + b) = vars (v + (a + b)) 25 := fun v a b => by simp [vars, ← List.map_take, ← List.map_drop, List.take_range'_of_length_ge, add_assoc, show a + (b + 25) - (a + b) = 25 by omega]
    induction r with
    | zero =>
      intro i n t; subst hF
      have c := cnt n.2 (min_le_left 16 (L - 16 * i)) true
      simp only [zero_add, List.range'_one, List.mapM_cons, List.mapM_nil, show i + 1 = K from t, decide_true]
      refine ⟨⟨rfl, rfl⟩, rfl, by show (List.take _ _ ++ []).length = _; simp [NL.ev1, vars]; omega, _, (tk ..).2, fun bf l p h => ?_⟩
      obtain ⟨-, y, w, h⟩ := (if_pos (c.2.mpr rfl)).mp h
      rw [c.1] at w h; rw [add_assoc] at h
      refine ⟨y, w, ?_⟩
      show ∀ k, Nx p (_ ++ (cx π ρ).dl (List.take _ (vars _ _) ++ [])) k → _
      rw [List.append_nil, (tk ..).1, Cx.dl_vars]; exact h
    | succ r ih =>
      intro i n t
      have c := cnt n.2 (min_le_left 16 (L - 16 * i)) false
      have e : F i n = ((vars n.1 (min 16 (L - 16 * i)), vars (n.1 + (min 16 (L - 16 * i) + 0)) 25), (n.1 + min 16 (L - 16 * i) + 25, n.2 + 1), [.step (s0.lanes 1 n.2 (min 16 (L - 16 * i)) false) none], []) := by
        subst hF; simp only [decide_eq_false (show ¬ i + 1 = K by omega)]; exact Prod.ext (Prod.ext (tk _ _ 0).1 (tk _ _ 0).2) rfl
      obtain ⟨a0, a1, a2, v, a3, a4⟩ := ih (i + 1) (F i n).2.1 (by omega)
      have x : (List.range' i (r + 1 + 1)).mapM F n = (let y := (List.range' (i + 1) (r + 1)).mapM F (F i n).2.1; ((F i n).1 :: y.1, y.2.1, (F i n).2.2.1 ++ (y.2.2.1 ++ []), (F i n).2.2.2 ++ (y.2.2.2 ++ []))) := by
        rw [List.range'_succ, List.mapM_cons]; rfl
      rw [x]; generalize (List.range' (i + 1) (r + 1)).mapM F (F i n).2.1 = y at *
      rw [e] at a0 a4 ⊢
      refine ⟨⟨by simp [a0.1, evS], a0.2.trans (by dsimp only; omega)⟩, by simp [a1], by simp [a2, vars, -List.length_flatMap]; omega, v, ?_, fun bf l p h => ?_⟩
      · rw [← a3]; cases z : y.1; (rw [z] at a3; cases a3); simp [z]
      · replace h := (if_neg (by simp [c.2])).mp h
        rw [c.1, List.append_nil] at h
        simpa [Cx.dl, ← Cx.dl_vars (C := cx π ρ), show ∀ a b, GeneratorTree.vals ρ a b = (cx π ρ).vals a b from fun _ _ => rfl] using a4 _ _ _ h
  obtain ⟨K, rfl⟩ : ∃ r, K = r + 1 := ⟨K - 1, by omega⟩
  obtain ⟨a0, a1, a2, v, a3, a4⟩ := key K 0 n (by omega)
  refine ⟨⟨(List.append_nil _).trans a0.1, a0.2⟩, congrArg₂ (· ++ ·) a1 rfl, fun l p h => ?_⟩
  obtain ⟨c, w, h⟩ := a4 [] l p (by rw [← List.append_nil (_ : _ × _ × List HI × _).2.2.1]; exact h)
  exact ⟨_, c, ⟨a2, List.prefix_rfl, ⟨v, a3, w⟩, nofun⟩, h⟩
theorem t_step {ζ L b b' i} {φ : (ℕ → Q) → ζ} {f : LV × LV → GK α} {p : List Q → ζ → IP _ _ β} {k : List Q → β → AT π γ} (hb : b = b' ∧ b ≤ 64)
    (h : ∀ y m (c : Cell0 π), Got ρ L b y m c → T u ρ sd j (f y) ((p m (φ ((cA π).wd ((cA π).cw c)))).andThen (k m))) : T u ρ sd j (s0.step L b >>= f) (.send i fun m => (chal ((cA π).rd b' φ) (p m)).andThen (k m)) := fun n x => by
  obtain ⟨rfl, hb⟩ := hb
  obtain ⟨-, a, z⟩ := step_go (u := u) (ρ := ρ) (sd := sd) (j := j) (γ := γ) L b n
  obtain ⟨m, c, G, z⟩ := z _ _ x
  replace z := z _ ⟨_, _, _, _, _, rfl, rfl, rfl⟩
  simp only [Coin.rd] at z
  by_cases t : ∀ i < b, ((cA π).tw c).bit i = false; swap; · rw [if_neg t] at z; exact (go_rej _ _ _ _ z).elim
  rw [if_pos t] at z
  refine holds_join (a ▸ ⟨fun _ m => ?_, by simp⟩) (h _ m c ⟨G.1, G.2, G.3, t⟩ _ z)
  cases List.mem_singleton.1 m
  show Q.apl _ ((cx π ρ).D (g _ 20)) 128 = 0
  rw [show (cx π ρ).D (g _ 20) = _ from G.ln 20, KL.apl_eq]
  refine sum_eq_zero fun i m => ?_
  by_cases l : i < b
  · rw [e, KL.q2_bit, if_pos (by omega), show (c.1 20).getLsbD i = false from ((KL.q2_bit ..).trans (if_pos (by omega))).symm.trans (t i l)]; exact mul_zero _
  · simp [mat, l, mem_range.1 m]
theorem t_rnds {L b b' len st st'} {f : LV × Tm → GK α} {k : List Q × Q → AT π γ} (hb : b = b' ∧ b ≤ 64) (h : ∀ rs v y m (c : Cell0 π), Got ρ L b y m c → (cx π ρ).D (st rs v y) = st' ((cx π ρ).dl rs) ((cx π ρ).D v) m ((cx π ρ).D (co y 0))) :
    ∀ n rs v v', (cx π ρ).D v = v' → (∀ a, a.1.length = rs.length + n → T u ρ sd j (f a) (k ((cx π ρ).dl a.1, (cx π ρ).D a.2))) → T u ρ sd j (rnds L b st n rs v >>= f) ((rounds ((cA π).rd b' (· 0)) len st' n ((cx π ρ).dl rs) v').andThen k)
  | 0, _, _, _, rfl, y => y _ rfl
  | n + 1, rs, v, _, rfl, z => by
    rw [rnds, bind_assoc]
    refine t_step (k := fun _ => k) hb fun y m c G => ?_
    have := t_rnds (len := len) hb h n (rs ++ [co y 0]) _ _ (h rs v y m c G) fun a l => z a (by rw [l]; simp; omega)
    rw [dl, List.map_append] at this; rw [G.co (by omega)]; exact this
theorem t_qry {z} {p : AT π γ} : ∀ t i {f : List LV → GK α}, (∀ W, W.length = t → (∀ a < t, ∀ r, g z (6 + (i + a) / 4) = .var r → ∃ w, u (KeccakPrograms.I (i + a, 16 * ((i + a) % 4), s.d) (lo (ρ r)) 0) = some w ∧ (cx π ρ).dl (W.getD a []) = (w.take 20).map e) → T u ρ sd j (f W) p) →
    T u ρ sd j ((List.range' i t).mapM (s.qE z) >>= f) p
  | 0, _, _, h => h [] rfl nofun
  | t + 1, i, f, h => by
    rw [List.range'_succ, List.mapM_cons]; simp only [bind_assoc, pure_bind]
    refine fun n x => t_qry t (i + 1) (fun W l y => h (vars n.1 20 :: W) (congrArg (· + 1) l) fun a b r q => ?_) _ x.2
    cases a with
    | zero => obtain ⟨w, c, d⟩ := x.1; rw [add_zero] at q ⊢; rw [q] at c; exact ⟨w, c, (dl_vars (C := cx π ρ) ..).trans d.symm⟩
    | succ a => rw [show i + (a + 1) = i + 1 + a by omega] at q ⊢; exact y a (by omega) r q
theorem acc_reads {m} {q : β} : ∀ t (x : Fin t → ℕ) (k : _ → AT π γ), Acc enc u (.send m (.ret q)) (readF 0 t x k) → ∃ c, (∀ i, u (x i) = some (c i)) ∧ Acc enc u (.send m (.ret q)) (k c)
  | 0, _, _, h => ⟨_, nofun, h⟩
  | t + 1, _, _, .read a h => have ⟨_, b, h⟩ := acc_reads t _ _ h; ⟨_, Fin.cases a b, h⟩
theorem seed_go {l} {p : AT π γ} : ∀ t i n, let x := (List.range' i t).mapM Sh.sE n; (x.2.2.1 = (List.range' i t).map (fun j => .seed ((s0.lanes 4 j 0 false).map (·.getD 0))) ∧ x.2.1.2 = n.2) ∧ x.2.2.2 = [] ∧
    (Go u ρ sd (x.2.2.1 ++ l) n.1 i [] p → (x.1.map (cx π ρ).dl = (List.range' i t).map fun u => (lanes (sd (.ofNat _ u))).take 20) ∧ Go u ρ sd l x.2.1.1 (i + t) [] p)
  | 0, _, _ => ⟨⟨rfl, rfl⟩, rfl, fun h => ⟨rfl, h⟩⟩
  | t + 1, i, n => by
    obtain ⟨c, a, b⟩ := seed_go (l := l) (p := p) t (i + 1) (n.1 + 25, n.2 + 0)
    have x : (List.range' i (t + 1)).mapM Sh.sE n = (let y := (List.range' (i + 1) t).mapM Sh.sE (n.1 + 25, n.2 + 0); ((vars n.1 25).take 20 :: y.1, y.2.1, .seed ((s0.lanes 4 i 0 false).map (·.getD 0)) :: (y.2.2.1 ++ []), y.2.2.2 ++ [])) := by
      rw [List.range'_succ, List.mapM_cons]; rfl
    rw [x]; simp only [List.append_nil]
    refine ⟨⟨congrArg _ c.1, c.2⟩, a, fun h => ⟨?_, by rw [add_comm t, ← add_assoc]; exact (b h.2).2⟩⟩
    rw [List.range'_succ, List.map_cons, List.map_cons, (b h.2).1, h.1, dl, List.map_take]; exact congrArg (·.take 20 :: _) (dl_vars (C := cx π ρ) ..)
attribute [local irreducible] NL.step rnds rounds Prog.kT gT eT Prog.pubT Prog.pubK Prog.finT Sh.qT readF cmb Coin.rd SlotPrograms.Fr.out
/-- the verifier accepts along the registers => all checks of the text hold -/
theorem body_go {x : ℕ → W} (hx : ∀ i < 12, ρ i = e (x i)) (J : π.J = 63) (p : P.ok = true) (o : s.ok P = true) (c : Cell0 π)
    (h : Go u ρ c.2 (s.body P (16, s.ncap)).2.2.1 16 0 [] ((C0 π s x).V (F0 π s P x).front ((C0 π s x).seed c))) : Holds (fun _ _ => 0) ρ (s.cks P) := by
  obtain ⟨⟨-, -, -, -, -, -, -, a1, -, a3, a4, -, a6, -, -, X⟩, -⟩ := Sh.el o
  obtain ⟨-, a, w⟩ := seed_go (u := u) (ρ := ρ) (sd := c.2) ((s.r + 5) / 5) 0 (16, s.ncap)
  obtain ⟨w, h⟩ := w h
  refine holds_join (a ▸ ⟨nofun, nofun⟩) ?_
  change List.map _ (s.sw _).1 = _ at w; change Go _ _ _ _ (s.sw _).2.1.1 _ _ _ at h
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
  rw [show (C0 π s x).seed c = (oOf π s x (cx π ρ) (z.1.flatten, [], [])).1 from funext fun i => Prod.ext (sv _ (by have : i.1 < s.r + 1 := i.2; omega)) (sv _ (by have : i.1 < s.r + 1 := i.2; omega))] at h
  generalize z.1.flatten = sw at h ⊢; clear w sv
  refine (?_ : T u ρ c.2 _ _ _) _ h
  have hP : ∀ rs v y m (c : Cell0 π), Got ρ 4 (1 + s.x) y m c → (cx π ρ).D (tP rs v y) = stP dK ((cx π ρ).dl rs) ((cx π ρ).D v) m ((cx π ρ).D (co y 0)) := fun _ _ _ _ _ G => by
    simp only [tP, stP, D_add, D_mul, D_fr, G.ms (i := 0) (by omega), G.ms (i := 1) (by omega), pow_one]
  simp only [PC.V, bind_then, SlotPrograms.Fr.front]
  refine t_step ⟨rfl, by omega⟩ fun gl gm c0 G => ?_
  rw [show cmb (C0 π s x).B ((C0 π s x).k + (C0 π s x).r) ((C0 π s x).dK gm) = (oOf π s x (cx π ρ) (sw, gl)).2 by unfold oOf cmb; exact sum_congr rfl fun i (m : i ∈ range (s.K0 + s.r)) => congrArg (Polynomial.C · * _) (G.ms (by have := mem_range.mp m; omega))]
  simp only [Sh.rest, Sh.mid, bind_assoc, pure_bind, bind_then]
  generalize ht : [co gl 0, co gl 1, co gl 2, co gl 3, co gl 4, co gl 5, .con tHi, co gl 7, co gl 6] = ta
  rw [show (F0 π s P x).ta _ = (cx π ρ).dl ta by subst ht; simp [Fr.ta, dl, List.ofFn_succ, G.co]; rfl]
  refine t_rnds ⟨rfl, by omega⟩ (fun _ _ _ _ _ G => ?_) 9 [] 0 0 rfl fun a la => t_rnds ⟨rfl, by omega⟩ hP 6 [] _ _ rfl fun b lb => t_step ⟨rfl, by omega⟩ fun y m c G => ?_
  · simp only [tE, stE, D_add, D_mul, D_fr, D_g, dl_len, F0, G.ms (i := 0) (by omega), G.ms (i := 1) (by omega), pow_one]
  rw [G.co (by omega), show (F0 π s P x).dK m 0 = _ from G.ms (by omega), show (F0 π s P x).dK m 1 = _ from G.ms (by omega)]; simp only [bind_then]
  refine t_rnds ⟨rfl, by omega⟩ hP 7 [] _ _ ?_ fun r lr => t_rnds ⟨rfl, by omega⟩ (fun _ _ _ _ _ G => ?_) 7 [] _ _ rfl fun d ld => t_rnds ⟨rfl, by omega⟩ hP _ [] _ _ rfl fun a5 lu => t_step ⟨rfl, by omega⟩ fun n m c G => ?_
  · simp only [D_add, D_mul, D_fr, pow_one]; exact congrArg _ (v1 p o x _ _ _ _ la lb fun n l => (congrArg _ (by simp [g])).trans (hd_eq hx (show 4 + n < 12 by omega)))
  · simp only [tS, stS, D_add, D_mul, D_fr, dl_len, F0, G.ms (i := 0) (by omega)]
  generalize hc : CT.mk ta a.1 b.1 r.1 d.1 a5.1 (ms y 0) (ms y 1) (co y 0) (co n 0) = ct
  have ln : ct.Len s := hc ▸ ⟨la, lb, lr, ld, lu.trans (zero_add _)⟩
  rw [andThen, show (F0 π s P x).out _ _ _ = (F0 π s P x).out (ct.v (cx π ρ)) ((cx π ρ).D a5.2) fun i => (cx π ρ).D (ms n i) by
    subst hc; unfold Fr.out; simp only [G.co (i := 0) (by omega), ← G.ms (i := 0) (by omega), ← G.ms (i := 1) (by omega), ← G.ms (i := 2) (by omega)]; rfl,
    show (P.kT (gT b.1 (co y 0)), eT a.1 0) = (P.kT (gT ct.s ct.th), eT ct.rho 0) by subst hc; rfl]
  refine t_step ⟨rfl, a6⟩ fun y m c G => t_qry s.t 0 fun W lw a _ ⟨_, _, z⟩ => ⟨fun t m => ?_, by simp [Sh.asks]⟩
  obtain ⟨cs, q, z⟩ := acc_reads _ _ _ z
  split_ifs at z with k; swap; · cases z
  have pl : ∀ u : Fin s.t, (cx π ρ).D (g y.2 (6 + u / 4)) = e (c.1 ⟨6 + u / 4, by omega⟩) := fun u => G.ln ⟨_, by omega⟩
  have ym : ∀ i ∈ range s.K0, dK _ i = _ := fun i l => G.ms (by have := mem_range.mp l; omega)
  obtain ⟨_, m, ⟨⟩⟩ := List.mem_map.1 m
  rcases List.mem_cons.1 m with rfl | m
  · exact (v2 p o x ct _ _ _ ln).trans (CharTwo.add_eq_zero.2 (k.1.trans (sum_congr rfl fun i l => congrArg _ ((congrArg _ (ga_tb (mem_range.mp l))).trans (ym i l).symm).symm)))
  obtain ⟨⟨w, i⟩, m, b⟩ := List.mem_flatMap.1 m
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 (show W[i]? = some w from List.mem_zipIdx_iff_getElem?.1 m)
  obtain ⟨v, e1, -⟩ := G.ans
  let I : Fin s.t := ⟨i, lw ▸ l⟩
  have e2 : g y.2 (6 + I / 4) = .var (v + (6 + I / 4)) := by simp [e1, g, vars, show 6 + I.1 / 4 < 25 by omega]
  obtain ⟨w, c1, c2⟩ := a I I.2 _ (by rw [zero_add]; exact e2)
  rw [zero_add, show ρ _ = _ from e2 ▸ pl I, KeccakPrograms.lo_e, ← pos_eq (x := x) a3 a4 I] at c1
  cases c1.symm.trans (q I)
  refine qry_of (j := I) (a := (F0 π s P x).out (ct.v (cx π ρ)) ((cx π ρ).D a5.2) fun i => (cx π ρ).D (ms n i)) o ln.2.2.2.2 (fun i l => hd_eq hx (by omega)) (pl I) (pos_eq a3 a4 I) ((congrArg _ (List.getD_eq_getElem _ _ l)).symm.trans c2) (by unfold Fr.out; rfl) ((k.2 I).imp_right fun q => ?_) _ b
  exact Eq.trans (congrArg _ (by unfold cmb; exact sum_congr rfl fun i l => congrArg (Polynomial.C · * _) (ym i l).symm)) q
#print axioms body_go
end TowerProofs.SlotPrograms
