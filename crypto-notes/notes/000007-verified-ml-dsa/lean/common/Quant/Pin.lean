import Quant.PinDef
import Signer.Test
/-! Proofs of the claims that fix the meaning of the quantum model. -/
namespace MlDsa.Quant.Pin
open Skel Skel.Q Skel.Dist

section model
variable {X Y Q A α : Type} {R : Reg X Y}
open Classical in
theorem nrm_basis (v : R.V) (o : R.B) : R.nrm (R.app ((basis R).M o) v) = v o * v o :=
  (lsum_congr fun b _ => by
    have e : R.app (fun b c => if o = c ∧ o = b then 1 else 0) v b = if o = b then v o else 0 :=
      (lsum_congr fun c _ => by by_cases h : o = c <;> by_cases g : o = b <;> simp [h, g]).trans
        (lsum_ite_eq R.nodup (R.all o) fun c => if o = b then v c else 0)
    show R.app (fun b c => if o = c ∧ o = b then 1 else 0) v b * R.app (fun b c => if o = c ∧ o = b then 1 else 0) v b = _
    rw [e]; split <;> simp).trans (lsum_ite_eq R.nodup (R.all o) fun _ => v o * v o)
theorem ins_iff {β : Type} (l : List β) (M) : (∃ I : Ins R β, I.l = l ∧ I.M = M) ↔
    ∀ v : R.B → Rat, (lsum l fun o => lsum R.uB fun b => lsum R.uB (fun c => M o b c * v c) ^ 2) ≤ lsum R.uB fun b => v b ^ 2 := by
  simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  exact ⟨fun ⟨I, a, b⟩ => a ▸ b ▸ I.le, fun h => ⟨⟨l, M, h⟩, rfl, rfl⟩⟩
theorem born_rule [DecidableEq X] {β σ : Type} (I : Ins R β) (u h v) (st : Step σ Q A) (s) (f : β × R.B → Rat) (hv : R.nrm v = 1) :
    ((QP.born h (.meas I fun o => .qry u (.meas (basis R) fun b => .ret (o, b))) v).run st s).E (fun r => f r.1) =
      lsum I.l fun o => lsum R.uB fun b =>
        lsum R.uB (fun c => I.M o (R.act ((look u (R.pt b)).getD (h (R.pt b))) b) c * v c) ^ 2 * f (o, b) := by
  simp only [QP.born, Prog.run, E_bind, E_pure]
  rw [← Rat.one_mul (E _ _), ← hv, I.E_law]
  refine lsum_congr fun o _ => ?_
  rw [← Reg.nrm_orc (over u h), (basis R).E_law]
  refine lsum_congr fun b _ => ?_
  rw [nrm_basis, Rat.pow_succ, Rat.pow_one]
  rfl
theorem budget_iff [Nonempty A] (T : QP R Q A α) (c cq n) :
    T.Budget c cq n ↔ ∀ l, Path false T l → (l.map (Sum.elim c fun _ => cq)).sum ≤ n := by
  refine ⟨fun h l p => ?_, fun h => ?_⟩
  · induction p generalizing n with
    | stop T => exact Nat.zero_le _
    | ask q k a l _ ih => have := ih _ (h.2 a); have := h.1; simp only [List.map_cons, List.sum_cons, Sum.elim_inl]; omega
    | coin d k b l s _ ih => exact ih _ (h b (s.resolve_left Bool.false_ne_true))
    | meas I k o l _ ih => exact ih _ (h o)
    | qry u k l _ ih => have := ih _ h.2; have := h.1; simp only [List.map_cons, List.sum_cons, Sum.elim_inr]; omega
  · induction T generalizing n with
    | ret x => trivial
    | ask q k ih =>
      refine ⟨by simpa using h _ (.ask q k Classical.ofNonempty [] (.stop _)), fun a => ih a _ fun l p => ?_⟩
      have := h _ (.ask q k a l p)
      simp only [List.map_cons, List.sum_cons, Sum.elim_inl] at this; omega
    | coin d k ih => exact fun b s => ih b _ fun l p => h l (.coin d k b l (.inr s) p)
    | meas I k ih => exact fun o => ih o _ fun l p => h l (.meas I k o l p)
    | qry u k ih =>
      refine ⟨by simpa using h _ (.qry u k [] (.stop _)), ih _ fun l p => ?_⟩
      have := h _ (.qry u k l p)
      simp only [List.map_cons, List.sum_cons, Sum.elim_inr] at this; omega
theorem plain_iff {G : Reg X Problems.Y} (T : QP G Q A α) : Plain T ↔ ∀ l, Path true T l → ∀ u, .inr u ∈ l → u = [] := by
  refine ⟨fun h l p => ?_, fun h => ?_⟩
  · induction p with
    | stop T => exact fun _ m => nomatch m
    | ask q k a l _ ih => exact fun u m => ih (h a) u ((List.mem_cons.1 m).resolve_left nofun)
    | coin d k b l s _ ih => exact ih (h b)
    | meas I k o l _ ih => exact ih (h o)
    | qry u k l _ ih => exact fun w m => (List.mem_cons.1 m).elim (fun e => (Sum.inr.inj e).trans h.1) (ih h.2 w)
  · induction T with
    | ret x => trivial
    | ask q k ih => exact fun a => ih a fun l p u m => h _ (.ask q k a l p) u (List.mem_cons_of_mem _ m)
    | coin d k ih => exact fun b => ih b fun l p => h l (.coin d k b l (.inl rfl) p)
    | meas I k ih => exact fun o => ih o fun l p => h l (.meas I k o l p)
    | qry u k ih => exact ⟨h _ (.qry u k [] (.stop _)) u List.mem_cons_self, ih fun l p w m => h _ (.qry u k l p) w (List.mem_cons_of_mem _ m)⟩
/-- Without the budget for a call in superposition the table plays no part. -/
theorem born_free [DecidableEq X] {Z V W : Type} [DecidableEq Z] (st : W → Q → Prog Z V (A × W)) (O : Z → V) (g : α × W → Rat)
    {c : Q → Nat} {cq n : Nat} {T : QP R Q A α} (hT : T.Budget c cq n) (hn : n < cq) (h h' : X → Y) (v : R.V) (w : W) :
    pv O g ((T.born h v).via st w) = pv O g ((T.born h' v).via st w) := by
  induction T generalizing n v w with
  | ret x => rfl
  | ask q k ih =>
    simp only [QP.born, Prog.via, pv_bind]
    exact congrArg (pv O · _) (funext fun r => ih r.1 (hT.2 r.1) (by omega) v r.2)
  | coin d k ih => exact E_congr_supp fun b s => ih b (hT b s) hn v w
  | meas I k ih => exact E_congr _ fun o => ih o (hT o) hn _ w
  | qry u k ih => exact absurd hT.1 (by omega)
theorem calls_budget {c : Q → Nat} (cq : Nat) (n : Nat) : (calls (.ofProg .fail) n : QP R Q A α).Budget c cq (cq * n) := by
  induction n with
  | zero => exact fun b _ => b.elim
  | succ n ih => exact ⟨by rw [Nat.mul_succ]; omega, by rw [Nat.mul_succ, Nat.add_sub_cancel]; exact ih⟩
theorem calls_plain {G : Reg X Problems.Y} (n : Nat) : Plain (calls (.ofProg .fail) n : QP G Q A α) := by
  induction n with
  | zero => exact fun b => b.elim
  | succ n ih => exact ⟨rfl, ih⟩
end model

open Signer Signer.Join Test Classical
open Problems (Y)
variable {X α : Type} (run : X → Exec) (x : X)
theorem V_eq {P Q : Orc Bool} (h : ∀ O, pv O ind P = pv O ind Q) : V P = V Q :=
  Rat.le_antisymm (V_le fun O => le_of_eq' (h O)) (V_le fun O => le_of_eq' (h O).symm)
/-- On the oracle function O, the meaning of T in the game is T on the table O. -/
theorem pv_den {G : Reg XQ Y} (T : QP G (Cmd × X) Ans α) (O : XQ → Y) (g : α × World → Rat) (w : World) :
    pv O g ((T.den fun U => (lift U).mapQ (·, x)).via (fun w c => step (run c.2) w c.1) w) =
      pv O g ((T.born O G.v0).via (fun w c => step (run c.2) w c.1) w) := by
  unfold QP.den
  rw [pvia_bind, via_mapQ, lift_via _ fun _ => rfl, pv_bind, Sd.pv_map, Br.pv_read, Br.born_congr fun x hx => Br.rd_mem G.y0 O hx]
theorem embedded {G : Reg XQ Y} (J : α → World → Orc Bool) (P : Prog (Cmd × X) Ans α) :
    Processor.wins (fun w c => step (run c.2) w c.1) {} J ((QP.ofProg P : QP G _ _ _).den fun U => (lift U).mapQ (·, x)) =
      Processor.wins (fun w c => step (run c.2) w c.1) {} J P := by
  rw [wins_eq, wins_eq]
  exact V_eq fun O => by rw [pv_bind, pv_bind, pv_den, QP.born_ofProg]

variable (p : Bool → XQ)
theorem pv_check (O : XQ → Y) (o : Bool) (g : Bool → Rat) : pv O g (check p o) = g (o == (bit (O (p false)) ^^ bit (O (p true)))) := rfl
/-- The outcome of the algorithm of Deutsch is the parity. -/
theorem deutsch_sure (O : XQ → Y) (g : Bool × World → Rat) (hg : ∀ w, g (bit (O (p false)) ^^ bit (O (p true)), w) = 1) (h0 : ∀ r, 0 ≤ g r)
    (h1 : ∀ r, g r ≤ 1) : pv O g (((deutsch p x).born O (reg p).v0).via (fun w c => step (run c.2) w c.1) {}) = 1 := by
  refine Rat.le_antisymm (pv_test O (fun r => ⟨h0 r, h1 r⟩) _).2 ?_
  have a := parity_ev p O
  rw [ev_born, Reg.nrm_v0, Rat.one_mul] at a
  refine Rat.le_trans (le_of_eq' a.symm) (E_mono _ fun _ => E_mono _ fun o => ?_)
  show ind (o == _) ≤ g (o, _)
  by_cases e : o = (bit (O (p false)) ^^ bit (O (p true)))
  · rw [e, hg]; exact ind_le_one _
  · rw [beq_eq_false_iff_ne.2 e]; exact h0 _
theorem deutsch_wins : tells run p ((deutsch p x).den fun U => (lift U).mapQ (·, x)) = 1 := by
  have e : V (.ret true) = 1 := by simp [V, Dist.Pr, Prog.run]
  rw [tells, wins_eq, ← e]
  refine V_eq fun O => ?_
  rw [pv_bind, pv_den]
  exact deutsch_sure run x p O _ (fun _ => by rw [pv_check, beq_self_eq_true]; rfl) (fun _ => ind_nonneg _) fun _ => ind_le_one _
theorem via_budget {P : Prog (Cmd × X) Ans α} {n : Nat} (a : P.Budget (·.1.isXof) n) (b : P.Budget (·.1.isMake) 0)
    (c : P.Budget (·.1.isSign) 0) (w : World) : (P.via (fun w c => step (run c.2) w c.1) w).Budget (fun _ => 1) n := by
  induction P generalizing n w with
  | ret x => trivial
  | coin d k ih => exact fun z s => ih z (a z s) (b z s) (c z s) w
  | ask q k ih =>
    obtain ⟨q, y⟩ := q
    cases q with
    | xof z => exact ⟨a.1, fun r => ih _ (a.2 _) (b.2 _) (c.2 _) w⟩
    | expose z => exact ih _ (a.2 _) (b.2 _) (c.2 _) _
    | make => exact absurd b.1 (Nat.not_succ_le_zero 0)
    | sign => exact absurd c.1 (Nat.not_succ_le_zero 0)
    | again => exact absurd c.1 (Nat.not_succ_le_zero 0)
theorem guess_half (hp : p false ≠ p true) {G : Reg XQ Y} (T : QP G (Cmd × X) Ans Bool)
    (a : T.Budget (·.1.isXof) 1 0 ∨ T.Budget (·.1.isXof) 2 1) (b : T.Budget (·.1.isMake) 0 0) (c : T.Budget (·.1.isSign) 0 0) :
    tells run p (T.den fun U => (lift U).mapQ (·, x)) ≤ 1 / 2 := by
  let h : XQ → Y := fun _ => G.y0
  have a' : (T.born h G.v0).Budget (·.1.isXof) 1 := a.elim (fun a => (born_budget h a _).mono (Nat.zero_le _)) (born_budget h · _)
  refine Rat.le_trans (le_of_eq' ?_) (classical_half p hp _
    (Orc.budget_map (via_budget run a' (born_budget h b _) (born_budget h c _) {}) (·.1)))
  rw [tells, wins_eq]
  refine V_eq fun O => ?_
  rw [pv_bind, pv_bind, Sd.pv_map, pv_den]
  exact a.elim (fun a => born_free _ O _ a (by decide) ..) fun a => born_free _ O _ a (by decide) ..
theorem breaker_wins (s : Bool) : succ (fragile p) s ((breaker p).den fun U => (lift U).mapQ (·, false)) = 1 := by
  have e : V (.ret true) = 1 := by simp [V, Dist.Pr, Prog.run]
  rw [succ, wins_eq, ← e]
  refine V_eq fun O => ?_
  rw [pv_bind, pv_den]
  refine Eq.trans (congrArg (fun P => pv O _ (Prog.via _ P _))
    (QP.born_bind_ofProg O (deutsch p false) (fun o => .ask (.make, o) fun _ => .ret (0, [], [])) _)) ?_
  rw [pvia_bind, pv_bind]
  have t := fun r : Bool × World => pv_test O (g := fun r : Forgery × World => pv O ind (won s r.1 r.2)) (fun r => pv_test O (test_ind id) _)
    ((Prog.ask (Cmd.make, r.1) fun _ => .ret (0, [], [])).via (fun w c => step (fragile p c.2) w c.1) r.2)
  refine deutsch_sure (fragile p) false p O _ (fun w => ?_) (fun r => (t r).1) fun r => (t r).2
  simp only [Prog.via, step, fragile, check, Prog.map, Prog.bind, pv, beq_self_eq_true, if_true]
  rw [E_congr _ fun ξ => pv_gives O (Signer.Test.fault_won O s _ (by simp [Ev.isFault])) ind, E_const, Problems.PF.unifT_mass, Rat.one_mul]
  rfl
theorem idle_adv (G : Reg XQ Y) (s : Bool) : (idle G).den.adv s = 0 := by
  have z : ∀ {α σ : Type} (i : DecidableEq XQ) (st : Step σ XQ Y) (t : σ) (g : α × σ → Rat),
      ((@QP.den _ _ G _ _ _ i id (.ofProg .fail)).run st t).E g = 0 := fun i st t g => by
    simp only [QP.den, QP.born_ofProg, Prog.E_run_bind, E_run_fail, E_zero]
  have d : ∀ M t g, ((idle G).den.dist M t).E g = 0 := fun M t g => by
    show ((@QP.den _ _ G _ _ _ (fun a b => propDecidable (a = b)) id (.ofProg .fail)).out _).E g = 0
    simp only [Prog.out, E_map, E_bind, E_pure]
    exact z ..
  have e : ∀ M g, ((idle G).den.short M).E g = 0 := fun M g => by
    show ((@QP.den _ _ G _ _ _ (fun a b => propDecidable (a = b)) id (.ofProg .fail)).out _).E g = 0
    simp only [Prog.out, E_map, E_bind, E_pure]
    exact z ..
  have a : Problems.advMLWE (idle G).den.dist = 0 := by
    simp only [Problems.advMLWE, Dist.Pr, d, E_zero]
    decide +kernel
  have b : succMSIS (idle G).den.short = 0 := by simp only [succMSIS, Dist.Pr, e, E_zero]
  have c : Problems.succSTM (idle G).den.solve = 0 := by
    have f : ∀ sb M t {σ : Type} (st : Step σ Bytes Y) (s : σ) g, (((idle G).den.solve sb M t).run st s).E g = 0 := fun sb M t _ st s g => by
      show ((((@QP.den _ _ G _ _ Problems.Sol (fun a b => propDecidable (a = b)) id (.ofProg .fail)).via (spare fun _ => none) []).map _).run st s).E g = 0
      refine (Prog.E_run_map ..).trans ?_
      simp only [QP.den, QP.born_ofProg, pvia_bind]
      refine (Prog.E_run_bind ..).trans ((E_congr _ fun r => ?_).trans (E_zero _))
      simp only [Prog.fail, Prog.via, Prog.run, E_bind, E_zero_dist]
    simp only [Problems.succSTM, Prog.out, Dist.Pr, E_map, E_bind, Prog.E_run_bind, f, E_zero]
  unfold Red.adv
  rw [a, b, c]
  cases s <;> decide +kernel
theorem out_ofProg {Z : Type} {R : Reg Z Y} (i j : DecidableEq Z) (P : Prog Z Y α) :
    ((@QP.den _ _ R _ _ _ i id (.ofProg P)).out ⟨_, .pure [], @lazy _ _ j uY⟩).Eqv (P.out ⟨_, .pure [], @lazy _ _ j uY⟩) := fun g => by
  simp only [Prog.out, E_map, E_bind, E_pure, QP.den, QP.born_ofProg, id]
  exact skip_read i j _ _ P [] g
theorem solve_one (B : Signer.QRed) (hp : Bytes → B.X) (h : ∀ p x, B.inH p = some x ↔ p = hp x) (sb M t)
    (judge : Problems.Sol → Prog Bytes Y Bool) : (((B.den.solve sb M t).bind judge).out Problems.sysH).Pr id =
      ((((B.solve sb M t).den id).bind fun x => (judge x).mapQ hp).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩).Pr id := by
  refine (Hard.den_solve B.toQRed (fun x => (h _ x).2 rfl) (fun p x => (h p x).1) judge sb M t).trans ?_
  simp only [val, QP.den_bind_ofProg, Prog.out, Dist.Pr, E_map, E_bind, E_pure, id]
theorem inH_iff (p : XQ) (x : Bytes) : inH p = some x ↔ p = hpt x := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  unfold inH at h
  split at h
  · cases h; rfl
  · cases h

theorem large {a : Rat} (h : let c : Rat := all 1 1 0; 1 ≤ (1 + 1 / 1000) * ((1 + 1 / 2 ^ 60) * a + c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448) +
    (1 + 1 / (1 / 1000)) * ((1 : Nat) : Rat) ^ 2 / 2 ^ 254 + 0) : 99 / 100 ≤ a := by
  have e : let c : Rat := all 1 1 0; c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448 ≤ 1 / 1000 ∧
      (1 + 1 / (1 / 1000)) * ((1 : Nat) : Rat) ^ 2 / 2 ^ 254 ≤ 1 / 1000 := by decide +kernel
  dsimp only at h e
  generalize ((all 1 1 0 : Nat) : Rat) = c at h e
  generalize c / 2 ^ 255 = u, c ^ 2 / 2 ^ 396 = v, c ^ 3 / 2 ^ 448 = w, (1 + 1 / (1 / 1000)) * ((1 : Nat) : Rat) ^ 2 / 2 ^ 254 = z at h e
  grind
theorem broken (red) (s : Bool) (h : SecureQ (fragile p) (fun _ _ => 0) red) : 99 / 100 ≤ (red _ (breaker p) 0).den.adv s := by
  have a := (h s _ (breaker p) false 1 1 0 (1 / 1000) (by decide +kernel) (fun _ _ => ⟨rfl, fun _ _ => trivial⟩)
    (fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩⟩)
    (fun _ => ⟨Nat.zero_le 1, fun _ => ⟨Nat.le_refl 1, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩⟩)
    (fun _ => ⟨Nat.zero_le 1, fun _ => ⟨Nat.zero_le 1, fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩⟩⟩)
    (fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩⟩)).1
  rw [breaker_wins] at a
  exact large a
theorem brokenStd (U F red) (s : Bool) (h : Std.SecureQ U F (fragile p) (fun _ _ => 0) red) : let B := red _ (breaker p) 0
    99 / 100 ≤ Std.adv B.den (Target.termQ U F Target.zeta (all 1 1 0) B.toQRed) s := by
  have a := (h s _ (breaker p) false 1 1 0 (1 / 1000) (by decide +kernel) (fun _ _ => ⟨rfl, fun _ _ => trivial⟩)
    (fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩⟩)
    (fun _ => ⟨Nat.zero_le 1, fun _ => ⟨Nat.le_refl 1, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩⟩)
    (fun _ => ⟨Nat.zero_le 1, fun _ => ⟨Nat.zero_le 1, fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩⟩⟩)
    (fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩⟩)).1
  rw [breaker_wins] at a
  exact large a
theorem not_idle (h : SecureQ (fragile p) (fun _ _ => 0) fun G _ _ => idle G) : False := by
  have a := broken p _ false h
  rw [idle_adv] at a
  exact absurd a (by decide +kernel)
theorem level {a : Rat} : let c : Rat := all (2 ^ 64) (2 ^ 10) (2 ^ 64)
    (1 + 1) * ((1 + 1 / 2 ^ 60) * a + c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448) + (1 + 1 / 1) * ((2 ^ 64 : Nat) : Rat) ^ 2 / 2 ^ 254 ≤
      2 * (1 + 1 / 2 ^ 60) * a + 1 / 2 ^ 124 := by
  have e : let c : Rat := all (2 ^ 64) (2 ^ 10) (2 ^ 64)
      2 * (c / 2 ^ 255 + c ^ 2 / 2 ^ 396 + c ^ 3 / 2 ^ 448) + (1 + 1 / 1) * ((2 ^ 64 : Nat) : Rat) ^ 2 / 2 ^ 254 ≤ 1 / 2 ^ 124 := by decide +kernel
  dsimp only at e ⊢
  generalize ((all (2 ^ 64) (2 ^ 10) (2 ^ 64) : Nat) : Rat) = c at e ⊢
  generalize c / 2 ^ 255 = u, c ^ 2 / 2 ^ 396 = v, c ^ 3 / 2 ^ 448 = w, (1 + 1 / 1) * ((2 ^ 64 : Nat) : Rat) ^ 2 / 2 ^ 254 = z,
    (1 + 1 / 2 ^ 60 : Rat) = y, (1 / 2 ^ 124 : Rat) = m at e ⊢
  grind
include x in
theorem counts {off red} (h : SecureQ run off red) (G q g M t sb) : let B := red G (calls (.ofProg .fail) q) g
    (B.short M).Budget (fun _ => 1) 1 (q + 2 ^ 19) ∧ (B.dist M t).Budget (fun _ => 1) 1 (q + 2 ^ 19) ∧
      (B.solve sb M t).Budget (fun _ => 1) 1 (q + 2 ^ 19) := by
  have z : ∀ c, (calls (.ofProg .fail) q : QP G (Cmd × X) Ans Forgery).Budget c 0 0 := fun c => (calls_budget 0 q).mono (by omega)
  have a := (h false G _ x q 0 0 1 (by decide) (calls_plain q) (z _) ((calls_budget 1 q).mono (by omega)) (z _) (z _)).2 g M
  have e : all q 0 0 ≤ q + 2 ^ 19 := by unfold all; omega
  exact ⟨a.1.mono e, (a.2 t).1.mono e, ((a.2 t).2 sb).mono e⟩
theorem levels {off red} (h : SecureQ run off red) (s G) (A : QP G (Cmd × X) Ans Forgery) (a : Plain A)
    (b : A.Budget (fun c => off c.2 c.1) 0 0) (c : A.Budget (·.1.isXof) 1 (2 ^ 64)) (d : A.Budget (·.1.isMake) 0 (2 ^ 10))
    (e : A.Budget (·.1.isSign) 0 (2 ^ 64)) : succ run s (A.den fun U => (lift U).mapQ (·, x)) ≤
      lsum (List.range (2 ^ 10)) (fun g => 2 * (1 + 1 / 2 ^ 60) * (red G A g).den.adv s + 1 / 2 ^ 124) ∧
    ∀ g M t sb, ((red G A g).solve sb M t).Budget (fun _ => 1) 1 (2 ^ 84) :=
  have z := h s G A x _ _ _ 1 (by decide) a b c d e
  ⟨Rat.le_trans z.1 (lsum_le fun _ _ => level), fun g M t sb => (((z.2 g M).2 t).2 sb).mono (by decide +kernel)⟩
end MlDsa.Quant.Pin
