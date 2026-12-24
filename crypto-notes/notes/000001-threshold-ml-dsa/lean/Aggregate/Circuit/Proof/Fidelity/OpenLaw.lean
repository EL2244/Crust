import Aggregate.Circuit.Proof.Fidelity.WalkLaws
import Aggregate.Circuit.Statement.Fidelity.OpeningMeaning
open Aggregate.Iop.Fields

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame Aggregate.Iop.StreamProof
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Fields (K E4)

section Unfold
variable {Row T : Type} [Inhabited Row] {R G : RunQ Row}

theorem joining_none (h : G.code.n ≠ R.code.n) :
    Open.joining R.bare ((some G).map RunQ.bare) = none := by
  have : decide (G.bare.code.n = R.bare.code.n) = false := decide_eq_false h
  simp only [Open.joining, Option.map_some, Option.filter_some, this]; rfl

theorem joining_some (h : G.code.n = R.code.n) :
    Open.joining R.bare ((some G).map RunQ.bare) = some G.bare := by
  have : decide (G.bare.code.n = R.bare.code.n) = true := decide_eq_true h
  simp only [Open.joining, Option.map_some, Option.filter_some, this]; rfl

theorem total_none (h : G.code.n ≠ R.code.n) :
    Open.total R.bare ((some G).map RunQ.bare) = R.code.n := by
  rw [Open.total, joining_none h]; rfl

theorem total_some (h : G.code.n = R.code.n) :
    Open.total R.bare ((some G).map RunQ.bare) = R.code.n + 1 := by
  rw [Open.total, joining_some h]; rfl

theorem count_none (h : G.code.n ≠ R.code.n) :
    Open.count R.bare ((some G).map RunQ.bare) = R.code.queries := by
  rw [Open.count, joining_none h]; rfl

theorem count_some (h : G.code.n = R.code.n) :
    Open.count R.bare ((some G).map RunQ.bare) = R.code.queries + G.code.queries := by
  rw [Open.count, joining_some h]; rfl

variable (g : ℕ) (zj : E4) (k : E4 × ((ℕ → E4) → E4) → E4 → Iop Row T)

theorem queried_none (h : G.code.n ≠ R.code.n) : queried g R (some G) zj k =
    .after (Open.queries g R.code.queries fun fld gq => ret (fld, gq)) fun d =>
      R.opened 0 d.1 fun R' => k (Open.afterQueries cm R' none zj d.1 d.2) d.2 := by
  rw [queried, count_none h]
  simp only [Option.filter_some, decide_eq_false h]; rfl

theorem queried_some (h : G.code.n = R.code.n) : queried g R (some G) zj k =
    .after (Open.queries g (R.code.queries + G.code.queries) fun fld gq => ret (fld, gq)) fun d =>
      R.opened 0 d.1 fun R' => G.opened R.code.queries d.1 fun G' =>
        k (Open.afterQueries cm R' (some G') zj d.1 d.2) d.2 := by
  rw [queried, count_some h]
  simp only [Option.filter_some, decide_eq_true h]; rfl

variable (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4) (pow : ℕ → ℕ) (out : T) (l : ℕ)

theorem boundary_waits (lv : Open.Level) (rest : List Open.Level) (h : G.code.n ≠ R.code.n) :
    boundariesQ wd e4 pow out l (lv :: rest) R (some G) zj =
    let size := R.code.n - lv.fold
    .commit (4 + l) Unit fun _ =>
    .after (draw E4 fun zd => send E4 fun vd => ret (zd, vd)) fun z =>
    .after (Open.queries (pow l) R.code.queries fun fld gq => ret (fld, gq)) fun d =>
    R.opened 0 d.1 fun R' =>
    let s := Open.afterQueries cm R' none zj d.1 d.2
    .after (Open.rounds size lv.fold (s.1 + d.2 * z.2) 0 0 fun h pt zj' =>
      check (Open.Allowed R.bare ((some G).map RunQ.bare) size pt) (ret (h, pt, zj'))) fun o =>
    boundariesQ wd e4 pow out (l + 1) rest
      ⟨o.1, fun r => s.2 (Open.mix size r o.2.1) + Open.oodTerm R.code.n z.1 d.2 (Open.mix size r o.2.1),
        lv.code R.code.n, 4 + l, 4 + l, fun r _ => Open.ext lv.fold (element wd e4 r) (drop size o.2.1)⟩
      (some G) o.2.2 := by
  rw [boundariesQ]
  simp only [queried_none _ _ _ h, total_none h, joining_none h]; rfl

theorem boundary_joins (lv : Open.Level) (rest : List Open.Level) (h : G.code.n = R.code.n) :
    boundariesQ wd e4 pow out l (lv :: rest) R (some G) zj =
    let size := R.code.n + 1 - lv.fold
    .commit (4 + l) Unit fun _ =>
    .after (draw E4 fun zd => send E4 fun vd => ret (zd, vd)) fun z =>
    .after (Open.queries (pow l) (R.code.queries + G.code.queries) fun fld gq => ret (fld, gq)) fun d =>
    R.opened 0 d.1 fun R' => G.opened R.code.queries d.1 fun G' =>
    let s := Open.afterQueries cm R' (some G') zj d.1 d.2
    .after (Open.rounds size lv.fold (s.1 + d.2 * z.2) 0 0 fun h pt zj' =>
      check (Open.Allowed R.bare ((some G).map RunQ.bare) size pt) (ret (h, pt, zj'))) fun o =>
    boundariesQ wd e4 pow out (l + 1) rest
      ⟨o.1, fun r => s.2 (Open.mix size r o.2.1) +
          Open.oodTerm (R.code.n + 1) z.1 d.2 (Open.mix size r o.2.1),
        lv.code (R.code.n + 1), 4 + l, 4 + l,
        fun r _ => Open.ext lv.fold (element wd e4 r) (drop size o.2.1)⟩
      none o.2.2 := by
  rw [boundariesQ]
  simp only [queried_some _ _ _ h, total_some h, joining_some h]; rfl

theorem boundary_last : boundariesQ wd e4 pow out l [] R none zj =
    .send (ℕ → E4) fun fin =>
    .after (Open.queries (pow l) R.code.queries fun fld gq => ret (fld, gq)) fun d =>
    R.opened 0 d.1 fun R' =>
    let s := Open.afterQueries cm R' none zj d.1 d.2
    .after (Open.rounds 0 R.code.n s.1 0 0 fun h pt _ =>
      check (Open.Allowed R.bare none 0 pt ∧ Open.ext R.code.n fin pt ≠ 0 ∧
        s.2 pt * Open.ext R.code.n fin pt = h) (ret ())) fun _ => .done (some out) := by
  rw [boundariesQ]; rfl

theorem allowed_waits (h : G.code.n ≠ R.code.n) (low : ℕ) (pt : ℕ → E4) :
    Open.Allowed R.bare ((some G).map RunQ.bare) low pt ↔ ∀ b, low ≤ b → b < R.code.n → pt b ≠ 0 := by
  rw [Open.Allowed, total_none h, joining_none h]; simp

theorem allowed_joins (h : G.code.n = R.code.n) (low : ℕ) (pt : ℕ → E4) :
    Open.Allowed R.bare ((some G).map RunQ.bare) low pt ↔
      pt R.code.n ≠ 1 ∧ ∀ b, low ≤ b → b < R.code.n + 1 → pt b ≠ 0 := by
  rw [Open.Allowed, total_some h, joining_some h]; simp

theorem allowed_last (low : ℕ) (pt : ℕ → E4) :
    Open.Allowed R.bare none low pt ↔ ∀ b, low ≤ b → b < R.code.n → pt b ≠ 0 :=
  ⟨fun h => h.2, fun h => ⟨fun c => absurd c Bool.false_ne_true, h⟩⟩

end Unfold

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {φ : R →ₐ[K] E4}

theorem Fits.two_levels {S : Sched} {P : Open.Pins} {ids₂ ids₃ : Finset ℕ} (h : Fits X S P ids₂ ids₃) :
    ∃ aa ma ab mb, P.levels =
      [⟨S.a.fold, S.a.rate, S.a.queries, aa, ma⟩, ⟨S.b.fold, S.b.rate, S.b.queries, ab, mb⟩] := by
  have e := h.levels
  rcases hl : P.levels with _ | ⟨⟨_, _, _, aa, ma⟩, _ | ⟨⟨_, _, _, ab, mb⟩, _ | _⟩⟩ <;> rw [hl] at e <;>
    simp at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := e
  exact ⟨aa, ma, ab, mb, rfl⟩

theorem Sched.ok_facts {S : Sched} (h : S.ok = true) : 1 ≤ S.a.fold ∧ 1 ≤ S.b.fold ∧
    S.g1.logMsg + S.a.fold = S.g0.logMsg ∧ S.b.fold + 3 ≤ S.g1.logMsg + 1 ∧ S.tag < 2 ^ 16 := by
  simpa [Sched.ok, and_assoc] using h

theorem number_of_wd (L : Laws X lb) {n : ℕ} (hn : n < 2 ^ 64) : (number X (X.wd n) : ℕ) = n := by
  have h : ∃ m : Fin (2 ^ 64), X.wd m = X.wd n := ⟨⟨n, hn⟩, rfl⟩
  rw [number, dif_pos h]
  exact L.wdInj h.choose.2 hn h.choose_spec

theorem number_bijective (L : Laws X lb) : Function.Bijective (number X) := by
  refine ⟨fun a b h => ?_, fun n => ⟨X.wd n, Fin.ext (number_of_wd L n.2)⟩⟩
  obtain ⟨m, hm, rfl⟩ := L.wdOnto a
  obtain ⟨n, hn, rfl⟩ := L.wdOnto b
  have := congrArg Fin.val h
  rw [number_of_wd L hm, number_of_wd L hn] at this
  rw [this]

def digits (x : Fin (2 ^ 64)) (s : Fin 3) : Fin (2 ^ 21) := Fin.ofNat _ (x / 2 ^ (21 * (s : ℕ)))

theorem keeps_digits : Keeps digits := by
  have h63 : 2 ^ 64 = 2 * (2 ^ 21) ^ 3 := by norm_num
  have h := (keeps_equiv (finFunctionFinEquiv (m := 2 ^ 21) (n := 3)).symm).comp
    ((keeps_snd (X := Fin 2) (C := Fin ((2 ^ 21) ^ 3))).comp
      (keeps_equiv ((finCongr h63).trans finProdFinEquiv.symm)))
  refine Eq.trans (congrArg (fun f => PMF.map f _) ?_) h
  funext x s
  apply Fin.ext
  rw [Function.comp_apply, finFunctionFinEquiv_symm_apply_val]
  show (x : ℕ) / 2 ^ (21 * (s : ℕ)) % 2 ^ 21 = (x : ℕ) % (2 ^ 21) ^ 3 / (2 ^ 21) ^ (s : ℕ) % 2 ^ 21
  have hs := s.2
  rw [← pow_mul, ← pow_mul, show 21 * 3 = 21 * (s : ℕ) + (63 - 21 * (s : ℕ)) by omega, pow_add,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

def spot (t : ℕ) (q : Fin t) : Fin ((t + 2) / 3) × Fin 3 :=
  (⟨q % ((t + 2) / 3), Nat.mod_lt _ (by have := q.2; omega)⟩,
    ⟨q / ((t + 2) / 3), by
      have := q.2
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩)

theorem spot_injective (t : ℕ) : Function.Injective (spot t) := by
  intro q q' h
  have h1 : (q : ℕ) % ((t + 2) / 3) = q' % ((t + 2) / 3) := congrArg (fun p => (p.1 : ℕ)) h
  have h2 : (q : ℕ) / ((t + 2) / 3) = q' / ((t + 2) / 3) := congrArg (fun p => (p.2 : ℕ)) h
  apply Fin.ext
  rw [← Nat.div_add_mod q ((t + 2) / 3), ← Nat.div_add_mod q' ((t + 2) / 3), h1, h2]

variable [Fintype K]

theorem law_fields (H : Tied X φ lb) (t : ℕ) : LawU (1 + ((t + 2) / 3 + 4)) (fields X φ t) := by
  have hn := keeps_bijective (number_bijective H.laws)
  have hw := ((lawU_self (K := K) ((t + 2) / 3)).comp
    (Keeps.piMap (ι := Fin ((t + 2) / 3)) (keeps_digits.comp hn))).comp
    ((StreamProof.keeps_restrict (X := Fin (2 ^ 21)) (spot_injective t)).comp
      (keeps_equiv (Equiv.curry (Fin ((t + 2) / 3)) (Fin 3) (Fin (2 ^ 21))).symm))
  refine ((lawU_word.comp hn).pair (hw.pair H.named.lawU_first)).congr fun ws _ => ?_
  refine Prod.ext ?_ (Prod.ext (funext fun q => ?_) ?_)
  · cases ws <;> rfl
  · have hq : (q : ℕ) % ((t + 2) / 3) < (t + 2) / 3 := (spot t q).1.2
    show digits (number X (((ws.drop 1).take ((t + 2) / 3)).getD (q % ((t + 2) / 3)) 0)) (spot t q).2 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hq, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD]
    rfl
  · show elems X φ ((ws.drop 1).drop ((t + 2) / 3)) 0 = _
    rw [List.drop_drop]; rfl

variable {Row T U : Type} {ss : List (Step K)}

theorem fq_check (b : Prop) [Decidable b] {p : Prot U} {f : U → Iop Row T}
    (h : FollowsQ (Iop.after p f) ss) : FollowsQ (Iop.after (check b p) f) ss := by
  unfold Prot.check
  split_ifs
  · exact h
  · exact .refuse _

theorem fq_rounds (H : Tied X φ lb) (low : ℕ) (f : U → Iop Row T)
    (k : E4 → (ℕ → E4) → E4 → Prot U) (hk : ∀ h pt x, FollowsQ (Iop.after (k h pt x) f) ss) :
    ∀ (m : ℕ) (h : E4) (pt : ℕ → E4) (x : E4),
      FollowsQ (Iop.after (Open.rounds low m h pt x k) f) (roundSteps X φ m ++ ss)
  | 0, h, pt, x => hk h pt x
  | m + 1, _, _, _ => .msg _ _ fun _ => .draw _ _ _ (H.named.lawU_pair.law rfl) fun _ =>
      fq_rounds H low f k hk m _ _ _

theorem fq_switch (H : Tied X φ lb) {c kappa ids a b fw pr pc sl} {f : RunQ Row × E4 → Iop Row T}
    (hf : ∀ s : RunQ Row × E4, s.1.code = c → FollowsQ (f s) ss) :
    FollowsQ (Iop.after (switchQ c kappa ids a b fw pr pc sl) f) (switchSteps X φ kappa ++ ss) := by
  refine .draw _ _ _ (H.named.lawU_pair.law rfl) fun _ =>
    fq_rounds H c.n f _ (fun _ _ _ => ?_) kappa _ _ _
  exact hf _ rfl

theorem fq_queries (H : Tied X φ lb) (g t n : ℕ) {f : (ℕ → ℕ) × E4 → Iop Row T}
    (hf : ∀ d, FollowsQ (f d) (roundSteps X φ n ++ ss)) :
    FollowsQ (Iop.after (Open.queries g t fun fld gq => ret (fld, gq)) f) (drawnSteps X φ t n ++ ss) :=
  .skip _ (.draw _ _ _ ((law_fields H t).law (by simp)) fun _ => fq_check _ (hf _))

variable [Inhabited Row]

theorem fq_opened (r : RunQ Row) (q₀ : ℕ) (fld : ℕ → ℕ) {k : Open.Run E4 → Iop Row T}
    (hk : ∀ x, FollowsQ (k x) ss) : FollowsQ (r.opened q₀ fld k) ss :=
  .read fun _ => .read fun _ => hk _

theorem fq_commit (H : Tied X φ lb) (i g : ℕ) (lv : Lvl) (tot t : ℕ)
    {f : E4 × E4 → (ℕ → ℕ) × E4 → Iop Row T}
    (hf : ∀ z d, FollowsQ (f z d) (roundSteps X φ lv.fold ++ ss)) :
    FollowsQ (.commit i Unit fun _ =>
      .after (draw E4 fun zd => send E4 fun vd => ret (zd, vd)) fun z =>
      .after (Open.queries g t fun fld gq => ret (fld, gq)) (f z)) (commitSteps X φ i lv tot t ++ ss) :=
  .cap _ (.draw _ _ _ (H.named.lawU_first.law rfl) fun _ => .msg _ _ fun _ =>
    fq_queries H g t lv.fold (hf _))

theorem fq_boundaries (H : Tied X φ lb) (S : Sched) (hS : S.ok = true) (wd : Row → ℕ → K)
    (e4 : (Fin 4 → K) → E4) (pow : ℕ → ℕ) (out : T) (aa ma ab mb : ℕ) (r g : RunQ Row) (zj : E4)
    (hr : r.code.n = S.g0.logMsg ∧ r.code.queries = S.g0.queries)
    (hg : g.code.n = S.g1.logMsg ∧ g.code.queries = S.g1.queries) :
    FollowsQ (boundariesQ wd e4 pow out 0
      [⟨S.a.fold, S.a.rate, S.a.queries, aa, ma⟩, ⟨S.b.fold, S.b.rate, S.b.queries, ab, mb⟩] r (some g) zj)
      (commitSteps X φ 4 S.a S.g0.logMsg S.g0.queries ++
        (.more 4 :: commitSteps X φ 5 S.b (S.g1.logMsg + 1) (S.a.queries + S.g1.queries) ++
          listed (2 ^ S.last) id :: drawnSteps X φ S.b.queries S.last)) := by
  obtain ⟨h1, -, h3, -, -⟩ := Sched.ok_facts hS
  rw [boundary_waits _ _ _ _ _ _ _ _ (by omega), hr.2]
  refine fq_commit H 4 _ S.a _ _ fun z d => fq_opened _ _ _ fun _ =>
    fq_rounds H _ _ _ (fun _ _ _ => fq_check _ ?_) _ _ _ _
  show FollowsQ (boundariesQ _ _ _ _ _ _ _ _ _) _
  rw [boundary_joins _ _ _ _ _ _ _ _ (by show g.code.n = r.code.n - S.a.fold; omega), hg.2]
  refine .more _ (fq_commit H 5 _ S.b _ _ fun z d => fq_opened _ _ _ fun _ => fq_opened _ _ _ fun _ =>
    fq_rounds H _ _ _ (fun _ _ _ => fq_check _ ?_) _ _ _ _)
  show FollowsQ (boundariesQ _ _ _ _ _ _ _ _ _) _
  have e : S.last = r.code.n - S.a.fold + 1 - S.b.fold := by rw [Sched.last]; omega
  rw [boundary_last, ← List.append_nil (drawnSteps X φ S.b.queries S.last), e]
  refine .msg _ _ fun _ => fq_queries H _ _ _ fun d => fq_opened _ _ _ fun _ =>
    fq_rounds H _ _ _ (fun _ _ _ => fq_check _ ?_) _ _ _ _
  exact .ret _

theorem open_follows : OpenFollowsStmt := by
  intro R _ _ _ X lb φ S P ids₂ ids₃ H F Row T _ wd e4 out pc cl
  obtain ⟨aa, ma, ab, mb, hl⟩ := F.two_levels
  obtain ⟨k0, m0, -, q0⟩ := F.g0
  obtain ⟨k1, m1, -, q1⟩ := F.g1
  simp only [steps, List.append_assoc, List.cons_append]
  rw [openingQ, hl, ← k0, ← k1]
  refine .more _ (.msg _ _ fun _ => fq_check _ (fq_switch H fun r hr => .more _ ?_))
  have := fun h pt x k hk => fq_rounds (Row := Row) (T := T) (U := RunQ Row × E4) (ss := listed 64 (vec 64) ::
    (switchSteps X φ P.g₁.kappa ++ (commitSteps X φ 4 S.a S.g0.logMsg S.g0.queries ++
      (.more 4 :: commitSteps X φ 5 S.b (S.g1.logMsg + 1) (S.a.queries + S.g1.queries) ++
        listed (2 ^ S.last) id :: drawnSteps X φ S.b.queries S.last)))) H 0
    (fun G => boundariesQ wd e4 P.pow out 0 [⟨S.a.fold, S.a.rate, S.a.queries, aa, ma⟩,
      ⟨S.b.fold, S.b.rate, S.b.queries, ab, mb⟩] r.1 (some G.1) G.2) k hk
    (6 + P.g₁.kappa + P.g₁.logMsg) h pt x
  rw [show 6 + P.g₁.kappa + S.g1.logMsg = 6 + P.g₁.kappa + P.g₁.logMsg by rw [m1]]
  refine this _ _ _ _ fun _ _ _ => .msg _ _ fun _ => fq_check _ (fq_switch H fun g hg => ?_)
  exact fq_boundaries H S F.ok wd e4 P.pow out aa ma ab mb r.1 g.1 g.2
    (by rw [hr]; exact ⟨m0, q0⟩) (by rw [hg]; exact ⟨m1, q1⟩)

end Aggregate.Iop.Fidelity.Opening
