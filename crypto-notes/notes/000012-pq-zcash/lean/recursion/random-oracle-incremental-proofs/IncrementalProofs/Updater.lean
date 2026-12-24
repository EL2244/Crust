import IncrementalProofs.ComposedTheorems
/-! The updater: jobs run the R_j+1 passes natively, R_j+1 rows a step. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace IncrementalProofs
namespace Sch
variable {Cf Z In Rec : Type} (S : Sch Cf Z In Rec)
/-- a job as a machine that ends with the honest record after L^J w_J rows -/
structure Mach (σ : ℕ → Type) where
  w : ℕ → ℕ
  init : ∀ J, Cf → σ J
  step : ∀ J, σ J → σ J
  res : ∀ J, σ J → Rec
  ok : ∀ J c, 0 < J → res J ((step J)^[S.L ^ J * w J] (init J c)) = (S.job J).prove J (S.top J c)
variable {S} {σ : ℕ → Type} (M : S.Mach σ)
noncomputable def UA (z0 : Z) (t : ℕ) (x : (ℕ → List Rec) × ∀ J, Option (σ J)) :
    (ℕ → List Rec) × ∀ J, Option (σ J) :=
  let tl := Function.update x.1 0 (x.1 0 ++ [(S.job 0).base (S.top 0 (S.cfg z0 t x.1 0))])
  let js := fun j => (x.2 j).map (M.step j)^[M.w j]
  let tl' := (S.move t ⟨tl, fun j => (js j).elim (.inl []) fun s => .inr (M.res j s)⟩).tiles
  (tl', fun j => if 0 < j ∧ S.L ^ j ∣ t+1 then some (M.init j (S.cfg z0 (t+1) tl' j)) else js j)
noncomputable def PiA (z0 : Z) : ℕ → (ℕ → List Rec) × ∀ J, Option (σ J)
  | 0 => (fun _ => [], fun _ => none)
  | t+1 => UA M z0 t (PiA z0 t)
theorem PiA_eq {Wf} (h : S.Hon Wf) (z0) : ∀ t, PiA M z0 t = ((S.H z0 t 0).tiles, fun j =>
    if S.act t j then some ((M.step j)^[t % S.L ^ j * M.w j]
      (M.init j (S.ct z0 (S.hi t 0 j * S.L ^ j)))) else none)
  | 0 => by
      have ha : ∀ j, ¬ S.act 0 j := fun j h => by have := S.pw_pos j; have := h.2; omega
      simp [PiA, H, hi, ha]
  | t+1 => by
      have hmod : ∀ j, (S.L ^ j ∣ t+1 → t % S.L ^ j + 1 = S.L ^ j) ∧
          (¬ S.L ^ j ∣ t+1 → (t+1) % S.L ^ j = t % S.L ^ j + 1) := by
        intro j
        have h1 := Nat.div_add_mod t (S.L ^ j)
        have h2 := Nat.div_add_mod (t+1) (S.L ^ j)
        rw [Nat.succ_div] at h2
        constructor <;> intro hd
        · rw [if_pos hd, Nat.mod_eq_zero_of_dvd hd, mul_add] at h2; omega
        · rw [if_neg hd, add_zero] at h2; omega
      have e1 := congrArg MS.tiles (Next_H h z0 t 0 (by omega))
      have e2 := congrArg MS.tiles (Next_H h z0 t ((S.mid t).length + 1) le_rfl)
      simp only [Next, nxt, Nat.zero_le, if_true] at e1
      rw [Next, List.getElem?_eq_none le_rfl, nxt, if_neg (by omega)] at e2
      have it : ∀ j a x, (M.step j)^[M.w j] ((M.step j)^[a * M.w j] x) = (M.step j)^[(a+1) * M.w j] x :=
        fun j a x => by rw [← Function.iterate_add_apply]; congr 1; ring
      rw [PiA, PiA_eq h z0 t]
      simp only [UA, e1]
      generalize hx : (S.move t _).tiles = tl'
      obtain rfl : tl' = (S.H z0 (t+1) 0).tiles := by
        rw [← hx, ← e2]; funext j
        simp only [move]
        congr 2
        · simp [H, hi]
        · split
          · rename_i c
            have : S.N t ((S.mid t).length + 1) j = (S.job j).W j := by
              simp only [N, Nat.add_sub_cancel, List.take_length, S.count_mid, if_pos c.1]
              rw [S.hW j c.1.1, ← Nat.succ_mul, Nat.succ_eq_add_one, (hmod j).1 c.2]
            simp [H, c.1, it, (hmod j).1 c.2, M.ok j _ c.1.1, this, Job.honS, hi, c.1.1.ne']
          · rfl
      congr 1; funext j
      rw [cfg_of h z0 (t+1) 0 _ _ fun _ _ => rfl]
      have h1 := S.hi_move t 0 j
      by_cases hc : 0 < j ∧ S.L ^ j ∣ t+1
      · have ha : S.act (t+1) j := ⟨hc.1, Nat.le_of_dvd (by omega) hc.2⟩
        simp [hc, ha, Nat.mod_eq_zero_of_dvd hc.2]
      · rw [if_neg hc]
        by_cases ha : S.act t j
        · have hd : ¬ S.L ^ j ∣ t+1 := fun x => hc ⟨ha.1, x⟩
          have ha' : S.act (t+1) j := ⟨ha.1, ha.2.trans (by omega)⟩
          rw [if_neg (fun x => hd x.2)] at h1
          simp only [if_pos ha, if_pos ha', h1, Option.map_some, it, (hmod j).2 hd]
          simp [hi, ha.1.ne']
        · have ha' : ¬ S.act (t+1) j := by
            rintro ⟨a1, a2⟩
            rcases a2.lt_or_eq with a3 | a3
            · exact ha ⟨a1, by omega⟩
            · exact hc ⟨a1, a3 ▸ dvd_rfl⟩
          simp [ha, ha']
end Sch

namespace Stk
variable {Fi Cf Z Qy A D : Type} {Ω : D → Type} [∀ y, Fintype (Ω y)] {ε : ℝ}
  (S : Stk Fi Cf Z Qy A D Ω ε)
/-- a loop of L^J rows gives the end and the answer -/
structure Loop (φ : Fi) (LS : ℕ → Type) where
  l0 : ∀ J, Cf → LS J
  ls : ∀ J, Qy → LS J → LS J
  lr : ∀ J, Qy → LS J → Cf × A
  ok : ∀ J c Q, S.wf φ J J Q →
    lr J Q ((ls J Q)^[S.L ^ J] (l0 J c)) = ((S.F φ)^[S.L ^ J] c, S.ans φ J J c Q)
variable {S} {φ : Fi} {LS : ℕ → Type} (T : S.Loop φ LS) (O : ∀ y, Ω y)
/-- the query of the running pass, from the transcript so far -/
def curQ (S : Stk Fi Cf Z Qy A D Ω ε) (φ : Fi) (J : ℕ) (c : Cf) : List (Cf × A) → Qy
  | [] => S.emp
  | r :: l => ((S.prot ⟨φ, J, J-1, c, S.emp, r.1, r.2⟩).walk (fun _ m => m) S.emp
      (S.fs.coins O ⟨φ, J, J-1, c, S.emp, r.1, r.2⟩) (l.map (·.2))).2
/-- state = start, transcript, row counter, loop state -/
def row (J : ℕ) (x : Cf × List (Cf × A) × ℕ × LS J) : Cf × List (Cf × A) × ℕ × LS J :=
  let Q := curQ O S φ J x.1 x.2.1
  if x.2.2.1 + 1 = S.L ^ J then (x.1, x.2.1 ++ [T.lr J Q (T.ls J Q x.2.2.2)], 0, T.l0 J x.1)
  else (x.1, x.2.1, x.2.2.1 + 1, T.ls J Q x.2.2.2)
theorem row_pass (J c l) (h : S.wf φ J J (curQ O S φ J c l)) :
    (row T O J)^[S.L ^ J] (c, l, 0, T.l0 J c) =
      (c, l ++ [((S.F φ)^[S.L ^ J] c, S.ans φ J J c (curQ O S φ J c l))], 0, T.l0 J c) := by
  have : ∀ i < S.L ^ J, (row T O J)^[i] (c, l, 0, T.l0 J c) =
      (c, l, i, (T.ls J (curQ O S φ J c l))^[i] (T.l0 J c)) := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      exact if_neg hi.ne
  obtain ⟨n, hn⟩ : ∃ n, S.L ^ J = n+1 := ⟨_, (Nat.succ_pred_eq_of_pos ((S.sch O φ).pw_pos J)).symm⟩
  rw [← T.ok J c _ h]
  conv_lhs => rw [hn, Function.iterate_succ_apply', this n (by omega)]
  conv_rhs => rw [hn, Function.iterate_succ_apply']
  exact if_pos hn.symm
theorem walk_id (an : Qy → A) (e : Qy) : ∀ (p : Prot A Qy) cs,
    (p.walk (fun _ m => m) e cs ((p.hq an cs).map an)).1 = (p.hq an cs).map an
  | .acc, _ => rfl
  | .rej, _ => rfl
  | .msg Q k, _ => congrArg (an Q :: ·) (walk_id an e (k (an Q)) _)
  | @Prot.coin _ _ _ _ _ k, _ => walk_id an e (k _) _
def mach (hε : ε < 1) : (S.sch O φ).Mach fun J => Cf × List (Cf × A) × ℕ × LS J where
  w J := S.R J (J-1) + 1
  init J c := (c, [], 0, T.l0 J c)
  step := row T O
  res J x := match x.2.1 with
    | [] => (S.job O φ J).base (x.1, S.emp)
    | r :: l => (r.1, r.2, l.map (·.2))
  ok J c hJ := by
    obtain ⟨j, rfl⟩ : ∃ j, J = j+1 := ⟨J-1, by omega⟩
    have hx := S.wf_emp φ (j+1)
    let X : Stm Fi Cf Qy A :=
      ⟨φ, j+1, j, c, S.emp, (S.F φ)^[S.L ^ (j+1)] c, S.ans φ (j+1) (j+1) c S.emp⟩
    have hX : S.True_ X := (S.true_iff X hx).2 ⟨rfl, rfl⟩
    obtain ⟨a, b, cw, τ, d1, d2, d3, d4⟩ := Prot.follows (e := S.emp) (cb := fun _ m => m)
      (Y := S.ans φ (j+1) (j+1) c) (fun _ _ => rfl) (S.prot X) (S.fs.coins O X) _ (S.protFollows X hx hX)
    replace d4 := d4.trans (walk_id _ _ _ _)
    generalize Prot.hq (S.ans φ (j+1) (j+1) c) (S.prot X) (S.fs.coins O X) = hq at *
    change hq.length = S.R (j+1) j at a
    have key : ∀ u ≤ S.R (j+1) j, (row T O (j+1))^[S.L ^ (j+1) * (u+1)] (c, [], 0, T.l0 _ c) =
        (c, (X.c', X.y) :: (hq.take u).map fun Q => (X.c', S.ans φ (j+1) (j+1) c Q), 0, T.l0 _ c) := by
      intro u; induction u with
      | zero => intro _; rw [zero_add, mul_one, row_pass T O _ c [] hx]; rfl
      | succ u ih =>
        intro hu
        have e : curQ O S φ (j+1) c ((X.c', X.y) :: (hq.take u).map fun Q =>
            (X.c', S.ans φ (j+1) (j+1) c Q)) = hq[u] := by
          rw [← List.getD_eq_getElem _ S.emp, ← cw u hu, curQ, List.map_map]; rfl
        rw [mul_add, mul_one, add_comm (S.L ^ (j+1) * _), Function.iterate_add_apply, ih (by omega),
          row_pass T O _ c _ (e ▸ b _ (List.getElem_mem _)), e,
          List.take_succ_eq_append_getElem (by omega), List.map_append]
        rfl
    have := key _ le_rfl
    rw [List.take_of_length_le a.le] at this
    erw [this]
    obtain ⟨g1, g2, τ', g3, g4, g5⟩ := S.prove_good O φ (j+1) (j+1) (c, S.emp) hx
    show _ = (S.job O φ (j+1)).prove (j+1) (c, S.emp)
    generalize (S.job O φ (j+1)).prove (j+1) (c, S.emp) = r' at *
    obtain ⟨a', b', c'⟩ := r'
    dsimp only at g1 g2
    subst g1 g2
    obtain rfl := S.fs.honest_unique hε O hX ⟨d1, d2⟩ d3 g3 g4
    have e : c' = _ := g5.symm.trans d4
    simp only [e, List.map_map]; rfl
/-- completeness along the native updater -/
theorem tiled_native (hε : ε < 1) (z0 t) :
    (S.sch O φ).VA z0 ((S.f φ)^[t] z0) t (Sch.PiA (mach T O hε) z0 t).1 := by
  obtain ⟨σ, h1, h2⟩ := S.tiled_complete O φ z0 t
  rw [Sch.Pi_eq (S.hon O φ)] at h1
  rw [Sch.PiA_eq _ (S.hon O φ)]
  cases h1; exact h2
end Stk

namespace Qr
variable {K W Cb : Type} [Field K] [Fintype K] [CharP K 2] [AddCommGroup W] [Module K W] {nb N : ℕ}
  (lam : ℕ) (F : Cb → Cb) (r0 : Cb → W) (j : ℕ)
/-- the loop body for Q at the point X -/
def body (Q : Qr K W nb N) (X : K) :=
  loopS F (fun t c => Q.C.tail.foldr (fun q v => q v) ((fun k : Fin nb =>
      if gx (m := bits lam j) (fun i => t.testBit i) Q.p k then 1 else 0, r0 c, 0) : VV K W nb N))
    (Q.C.headD id) Q.b (fun s => ∏ i : Fin Q.b, Q.thX X i (s.testBit i))
    (fun s => ∏ i : Fin (bits lam j - Q.b), Q.thX X (Q.b + i) (s.testBit i))
theorem body_ok {J δ} {Q : Qr K W nb N} (h : wf lam J δ j Q) (X c) :
    (body lam F r0 j Q X)^[2 ^ bits lam j] (0, c, 0, 0) = (2 ^ bits lam j, F^[2 ^ bits lam j] c, 0,
      ansPt Q.C Q.b (rs (bits lam j) (Q.thX X)) (V0 F r0 _ Q.p c)) := by
  refine (one_pass_loop F _ _ (Nat.add_sub_cancel' h.2.2.2.1) (rs _ (Q.thX X)) c).trans ?_
  simp only [num_bit]
  cases Q.C
  · simp only [List.headD_nil, S_id]; rfl
  · rfl
end Qr

namespace Par
variable {P : Par} {n s : ℕ} [NeZero s] (E : P.Enc n s) (C : Ckt n s)
abbrev Vl (P : Par) (s J : ℕ) :=
  VV (P.K J) (P.K J × (Fin s → P.K J) × (Fin s → P.K J)) (bits P.lam J) (P.wid J s)
noncomputable def pts (J : ℕ) : Fin 3 ↪ P.K J :=
  (Function.Embedding.nonempty_of_card_le ((Fintype.card_fin 3).trans_le (P.card3 J))).some
/-- three loops side by side, one for each value of X; interpolate at the end -/
noncomputable def loop : (stk E).Loop C fun J => Fin 3 → ℕ × (Fin s → Bool) × P.Vl s J × P.Vl s J where
  l0 _ c _ := (0, c, 0, 0)
  ls J Q x i := Qr.body P.lam C.1.FB (fun c => (1, bv c, bv (C.1.FB c))) J (Q J) (pts J i) (x i)
  lr J Q x := ((x 0).2.1, inA (fun _ => Qr.syn P.lam) J (Function.invFun (fun p i => ev p (pts J i))
    fun i => if (Q J).on then (x i).2.2.2 else 0))
  ok J c Q h := by
    have e : (stk E).L ^ J = 2 ^ bits P.lam J := by rw [bits_eq, mul_comm, pow_mul]; rfl
    have it : ∀ {α} (f : Fin 3 → α → α) n x i, (fun x i => f i (x i))^[n] x i = (f i)^[n] (x i) := by
      intro α f n; induction n with
      | zero => intro _ _; rfl
      | succ n ih => intro x i; exact ih _ i
    have := fun i => (it (fun i => Qr.body P.lam C.1.FB (fun c => (1, bv c, bv (C.1.FB c))) J (Q J)
      (pts J i)) _ (fun _ => (0, c, 0, 0)) i).trans (Qr.body_ok _ _ _ _ h.1 _ _)
    rw [e]
    refine Prod.ext (congrArg (·.2.1) (this 0)) (congrArg (inA (fun _ => Qr.syn P.lam) J) ?_)
    refine Eq.trans (congrArg _ (funext fun i => ?_))
      (Function.leftInverse_invFun (values_bij (d := 2) _ (pts (P := P) J).injective).1 _)
    exact (congrArg (fun x : ℕ × _ × P.Vl s J × P.Vl s J => if (Q J).on then x.2.2.2 else 0)
      (this i)).trans
      (ev_coef (Qr.pd_val (F := C.1.FB) (r0 := fun c => (1, bv c, bv (C.1.FB c))) (c := c) h.1)
        (pts (P := P) J i)).symm
theorem tiled_native (O z0 t) : ((stk E).sch O C).VA z0 (C.1.fB^[t] z0) t
    (Sch.PiA (Stk.mach (loop E C) O P.eps1) z0 t).1 := Stk.tiled_native _ O _ z0 t
end Par
#print axioms Qr.body_ok
#print axioms Par.tiled_native
end IncrementalProofs
