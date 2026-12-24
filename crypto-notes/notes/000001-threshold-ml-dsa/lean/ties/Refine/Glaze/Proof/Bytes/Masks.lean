import Refine.Glaze.Proof.Bytes.Base
import Refine.Glaze.Proof.Bytes.Renyi
import Refine.Glaze.Proof.Carried.Top
import Refine.Glaze.Proof.Carried.RoundBase
import Common.Ladder.Proof.Law
/-! # Masks of 80 bits -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Ladder (calls_mono calls_bind law_calls_of_calls)
variable {Y : Setup} {α β σ Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}

/-! ## Counts on all paths -/
theorem c_ret (a : α) (n) : (pure a : Prog Q A α).Calls o n := trivial
theorem c_bind {p : Prog Q A α} {f : α → Prog Q A β} {n} (h : p.Calls o 0) (hf : ∀ a, (f a).Calls o n) : (p >>= f).Calls o n :=
  calls_mono (calls_bind h hf) (by omega)
theorem c_then {p : Prog Q A α} {f : α → Prog Q A β} {n} (h : p.Calls o n) (hf : ∀ a, (f a).Calls o 0) : (p >>= f).Calls o n := calls_bind h hf
theorem c_map {p : Prog Q A α} {f : α → β} {n} (h : p.Calls o n) : (f <$> p).Calls o n := c_then h fun _ => trivial
theorem c_each {m} : ∀ {n} {f : Fin n → Prog Q A α}, (∀ j, (f j).Calls o m) → (Common.each n f).Calls o (n * m)
  | 0, _, _ => trivial
  | n + 1, _, h => calls_mono (calls_bind (h 0) fun _ => c_then (c_each fun j => h j.succ) fun _ => trivial) (by rw [Nat.succ_mul]; omega)
theorem c_each₀ {n} {f : Fin n → Prog Q A α} (h : ∀ j, (f j).Calls o 0) : (Common.each n f).Calls o 0 := c_each h
theorem c_members {S : Finset (Party Y.ρ)} {d : α} {f : Party Y.ρ → Prog Q A α} (h : ∀ j, (f j).Calls o 0) :
    (forMembers (Γ := Y.G) S d f).Calls o 0 := c_each₀ fun j => by split <;> [exact h j; trivial]
theorem c_call {x : Q} {n} (h : (o x).toNat ≤ n) : (call x : Prog Q A (A x)).Calls o n := ⟨h, fun _ => trivial⟩
theorem c_sample (p : PMF α) (n) : (sample p : Prog Q A α).Calls o n := fun _ => trivial
theorem c_serve {c : ℕ} {h : (x : Q) → σ → Prog Q' A' (A x × σ)} (hh : ∀ x s, (h x s).Calls o' (c * (o x).toNat)) (p : Prog Q A α) :
    ∀ n s, p.Calls o n → (p.serve h s).Calls o' (c * n) := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun n s c b => ih b n s (c b)
  | ask x k ih => exact fun n s e => calls_mono (calls_bind (hh x s) fun r => ih r.1 _ r.2 (e.2 r.1)) (by rw [← Nat.mul_add, Nat.add_sub_cancel' e.1])
theorem c_via {h : (x : Q) → Prog Q' A' (A x)} (hh : ∀ x, (h x).Calls o' (o x).toNat) (p : Prog Q A α) : ∀ n, p.Calls o n → (p.via h).Calls o' n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw l k ih => exact fun n c b => ih b n (c b)
  | ask x k ih => exact fun n e => calls_mono (calls_bind (hh x) fun r => ih r _ (e.2 r)) (by rw [Nat.add_sub_cancel' e.1])
theorem c_none (p : Prog Q A α) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem c_feed {γ : Type} (v : ℕ → γ) (p : Prog Q A α) : ∀ m n, p.Calls o n → (feed v p m).Calls o n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih =>
    intro m n c
    rw [feed]; split
    · exact ih _ _ _ (c _)
    · exact fun b => ih b _ _ (c b)
  | ask x k ih => exact fun m n c => ⟨c.1, fun r => ih r _ _ (c.2 r)⟩
macro "spare_walk" : tactic => `(tactic| repeat' first
  | with_reducible exact c_ret _ _ | with_reducible exact c_sample _ _ | with_reducible refine c_each₀ fun _ => ?_
  | with_reducible refine c_members fun _ => ?_ | with_reducible refine c_bind ?_ fun _ => ?_ | with_reducible refine c_map ?_
  | exact c_call (Nat.zero_le _) | split | dsimp only)

/-! ## The masks of a step -/
def atOp : Op Y.G → Bool | .ora (.mask ..) | .respond .. => true | _ => false
def at₁ : (Bytes ⊕ Ora Y.G) ⊕ Glaze.Game.Ask Y.G → Bool | .inl (.inr (.mask ..)) => true | _ => false
def at₂ : (Bytes ⊕ Ora Y.G ⊕ Ora₂ Y.G) ⊕ Ask₂ Y.G → Bool | .inl (.inr (.inl (.mask ..))) => true | _ => false
def at₅ : Y.Point ⊕ Ask₃ Y.G → Bool | .inl z => atMask z | _ => false
theorem control_calls (k i run x l) : (Glaze.Game.control (Γ := Y.G) k i run x l).Calls atOp 1 := by
  have op₀ {x : Op Y.G} (h : atOp x = false) : (op x).Calls atOp 0 := c_call (by simp [h])
  have up {p : Code Y.G (Said Y.G × Ledger Y.G)} (h : p.Calls atOp 0) : p.Calls atOp 1 := calls_mono h (by omega)
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _)
  case inr.answer =>
    simp only [Glaze.Game.control]
    repeat' split
    any_goals trivial
    refine c_bind (c_members fun _ => op₀ rfl) fun _ => ?_
    split
    · exact c_then (c_call le_rfl) fun _ => trivial
    · trivial
  all_goals
    refine up ?_
    simp only [Glaze.Game.control, Common.digest, steer, JointTest.challenges, Option.elim, op]
    spare_walk
theorem operate_calls (hN : Y.ρ.N ≤ 20) (u : Streams.Supply (Γ := Y.G) Y.N) (k i x s) :
    (Streams.operate u k i x s).Calls at₁ (19 * (atOp x).toNat) := by
  obtain ⟨⟨s, t⟩, m⟩ := s
  cases x
  case respond id S n ct c os =>
    refine c_map (c_then (c_then ?_ fun _ => trivial) fun _ => trivial)
    have (n : ℕ) (P : Fin n → Prop) [DecidablePred P] (f : Fin n → Glaze.Game.Calls Y.G Response) (h : ∀ j, (f j).Calls at₁ 1) :
        (Common.each n fun j => if P j then f j else pure 0).Calls at₁ (Finset.univ.filter P).card := by
      induction n with
      | zero => trivial
      | succ n ih =>
        rw [Fin.card_filter_univ_succ']
        refine calls_bind ?_ fun _ => c_then (ih (fun j => P j.succ) _ fun j => h _) fun _ => trivial
        dsimp only
        split <;> [exact h 0; trivial]
    refine calls_mono (this _ (· ∈ S.erase i) (fun l => ora (.mask (s.pair l) ct n)) fun _ => c_call le_rfl)
      ((Finset.card_le_card (t := Finset.univ.erase i) fun j hj => by simpa using (Finset.mem_erase.1 (Finset.mem_filter.1 hj).2).1).trans ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    show Y.ρ.N - 1 ≤ 19 * 1
    omega
  case ora z => exact c_map (c_map (c_map (c_call (by cases z <;> simp [at₁, atOp]))))
  case join => exact c_map (c_feed _ _ _ _ (by simp only [Draws.operate, ask, atOp]; spare_walk))
  all_goals simp only [Streams.operate, Draws.operate, Glaze.Game.operate, ask, ora, Option.elim, atOp]; spare_walk
theorem adapt_calls (i pair sent x p) : (adapt (Γ := Y.G) i pair sent x p).Calls at₂ (1 * (at₁ x).toNat) := by
  rcases x with (_ | z) | x
  · exact c_map (c_call le_rfl)
  · exact c_map (c_call (by cases z <;> simp [at₁, at₂]))
  · rcases hp : p x.pool with _ | r <;> cases x <;> simp only [Ask.pool] at hp <;>
      simp only [adapt, Ask.pool, hp, ask₂, ora₂, Option.elim, at₁] <;> spare_walk
theorem step₂_calls (hN : Y.ρ.N ≤ 20) (u : Streams.Supply (Γ := Y.G) Y.N) (i run x s t) : (Streams.step₂ u i run x s t).Calls at₂ 19 := by
  refine c_serve (c := 19) (o := fun y => y.elim at₂ fun _ => true) (fun y t => ?_) _ 1 t (c_feed _ _ _ _ ?_)
  · rcases y with y | ⟨sent, y, s⟩
    · exact c_map (c_call (by show (at₂ y).toNat ≤ 19 * (at₂ y).toNat; omega))
    · exact c_map (c_serve (c := 1) (o := at₁) (h := fun z p => feed u.secrets (adapt i s.1.2.2.pair sent z p) 0)
        (fun z p => c_feed _ _ _ _ (adapt_calls _ _ _ z p)) _ 19 _ (c_serve (operate_calls hN u _ i) _ 1 _ (control_calls ..)))
  have pool (id x) : (Prog.via (fun y => call (R := Steps.Ans Y.G) (.inl y)) (roundProg i s id x)).Calls (fun y => y.elim at₂ fun _ => true) 0 := by
    refine c_via (o := at₂) (h := fun y => call (R := Steps.Ans Y.G) (.inl y)) (fun y => ⟨le_rfl, fun _ => trivial⟩) _ 0 ?_
    unfold roundProg
    cases x <;> simp only [Round.next, ora₂, ask₂, Option.elim] <;> spare_walk
  rcases x with _ | x
  · exact c_map (c_call le_rfl)
  cases x
  case pool7 => exact c_bind (pool ..) fun _ => c_map (c_call le_rfl)
  all_goals first | exact calls_mono (pool _ _) (Nat.zero_le _) | exact c_map (c_call le_rfl)
theorem argue_calls (u : Streams.Supply (Γ := Y.G) Y.N) (i os y s) : (Streams.argue u i os y s).Calls at₅ (1 * (at₂ y).toNat) := by
  have up {γ : Type} (p : Calls₃ Y.G γ) (n) (h : p.Calls (fun | .inl (.inr (.inl (.inl (.mask ..)))) => true | _ => false) n) :
      (Streams.raised Y.N p).Calls at₅ n := c_via (fun y => by
    rcases y with (_ | (z | _) | _) | _ <;> first | exact c_call le_rfl | (cases z <;> exact c_call le_rfl)) _ _ h
  have pr {γ : Type} (p : Code₃ Y.G γ) : (proving p).Calls (fun | .inl (.inr (.inl (.inl (.mask ..)))) => true | _ => false) 0 :=
    c_via (o := fun _ => false) (fun _ => c_call le_rfl) _ _ (c_none p)
  rcases y with (_ | z | _) | y
  · exact up _ _ (c_feed _ _ _ _ (c_map (c_call le_rfl)))
  · exact up _ _ (c_feed _ _ _ _ (c_map (c_call (by cases z <;> simp [at₂]))))
  · exact up _ _ (c_feed _ _ _ _ (c_map (c_call le_rfl)))
  cases y
  case commit => exact c_bind (c_each₀ fun _ => c_call le_rfl) fun _ => up _ _ (c_feed _ _ _ _ (c_feed _ _ _ _ (c_map (pr _))))
  all_goals
    refine up _ _ (c_feed _ _ _ _ ?_)
    simp only [Glaze.Game.argue, Option.elim, at₂]
    repeat' first | exact pr _ | exact c_ret _ _ | exact c_call le_rfl | (refine c_map ?_) | split
theorem answer_calls (hN : Y.ρ.N ≤ 20) (x c) :
    Common.Law.Calls atMask (Y.model.answer x c) ((masks₅ x).toNat + 19 * (!x.isOracle).toNat) := by
  refine law_calls_of_calls ?_
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩ <;> unfold Common.Threshold.Model.answer
  · exact c_map (c_call (Nat.le_add_right _ _))
  · dsimp only
    split
    swap; · trivial
    refine c_bind (c_sample _ _) fun seed => c_then (c_serve (c := 1) (o := at₅) (fun y z => ?_) _ 19 _ ?_) fun _ => trivial
    · rcases y with y | y
      · exact c_map (c_call (by simp [at₅]))
      · exact c_sample _ _
    · split
      · trivial
      · refine c_bind ?_ fun u => c_map (c_serve (c := 1) (argue_calls u i _) _ 19 _ (step₂_calls hN ..))
        unfold Streams.supply
        split <;> first | exact c_map (c_call le_rfl) | trivial
  · trivial
  · dsimp only
    split
    · exact c_map (c_sample _ _)
    · trivial
theorem serve_two {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {o₁ o₂ : Q → Bool} {c : ℕ}
    (hh : ∀ x s, Common.Law.Calls o' (h x s) ((o₁ x).toNat + c * (o₂ x).toNat)) (p : Prog Q A α) :
    ∀ m n s, Common.Law.Calls o₁ p m → Common.Law.Calls o₂ p n → Common.Law.Calls o' (p.serve h s) (m + c * n) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw l k ih => exact fun m n s a b v hv => ih v m n s (a v hv) (b v hv)
  | ask x k ih =>
    refine fun m n s a b => Common.Hop.calls_le (hh x s) (fun r => ih r.1 _ _ r.2 (a.2 r.1) (b.2 r.1)) (le_of_eq ?_)
    have := a.1
    rw [add_add_add_comm, ← Nat.mul_add, Nat.add_sub_cancel' b.1, Nat.add_sub_cancel' a.1]

theorem unif_indep {ι γ : Type} [Fintype ι] [Fintype γ] [Nonempty γ] [Fintype (ι → γ)] : Common.unif (ι → γ) = Common.indep fun _ => Common.unif γ :=
  PMF.ext fun v => by
    rw [Common.indep_apply, PMF.uniformOfFintype_apply, ← Nat.card_eq_fintype_card, Nat.card_fun]
    simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]

theorem moment_biased {a : ℝ} (ha : 1 < a) (h14 : a ≤ 2 ^ 14) (z : Y.Point) :
    Common.Hop.moment a (biased z) (Streams.oracles Y.N z) 1 ≤ Common.Hop.Moment.ex (a ^ 2 / 2 ^ (108.8 : ℝ) * (atMask z).toNat) := by
  have same (e : biased z = Streams.oracles Y.N z) :
      Common.Hop.moment a (biased z) (Streams.oracles Y.N z) 1 ≤ Common.Hop.Moment.ex (a ^ 2 / 2 ^ (108.8 : ℝ) * (atMask z).toNat) := by
    rw [e, Common.Hop.Moment.moment_self ha]
    exact le_trans (by simp [Common.avg]) (one_le_ex (by positivity))
  by_cases k : ∃ key ct n, n < 2 ^ 64 ∧ z = .inl (.inr (.inl (.inl (.mask key ct n))))
  swap
  · refine same ?_
    unfold biased
    split
    · exact if_neg fun c => k ⟨_, _, _, c, rfl⟩
    · rfl
  obtain ⟨key, ct, n, c, rfl⟩ := k
  have u : Common.unif Response = Common.indep fun _ => Common.unif Fq := unif_indep
  show Common.Hop.moment a (if n < 2 ^ 64 then Common.indep fun _ => wide80 else _) (Common.unif Response) 1 ≤ _
  rw [if_pos c, u]
  refine (Common.Hop.Moment.moment_map ha _ _ _ 1).trans ?_
  refine (Common.Hop.Moment.moment_each ha _ _ _).trans ((Finset.prod_le_pow_card _ _ _ fun _ _ => moment_wide ha h14).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, Fintype.card_fin, ← ENNReal.rpow_natCast, Common.Hop.Moment.ex_rpow]
  congr 1
  simp only [atMask, Bool.toNat_true]
  push_cast; ring
theorem row_le (row : Y.ρ ∈ rows) : Y.ρ.N ≤ 20 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
theorem unbiased : Unbiased := fun Y B m M a row ha h14 hB => by
  have hN := row_le row
  have calls : Common.Law.Calls atMask (Y.model.game Y.C (Y.model.unapproved 0) B) (m + 19 * M) := by
    refine Common.Hop.calls_add (m := 0) (Common.Hop.calls_le (n := 0) (law_calls_of_calls ?_)
      (fun d => serve_two (answer_calls hN) _ m M _ (hB _).1 (hB _).2) (Nat.zero_add _).le) fun ⟨f, g⟩ => law_calls_of_calls ?_
    · exact fun _ _ _ => trivial
    · exact c_then (c_then (c_via (o := fun y => atMask (Y := Y) (.inl y)) (fun _ => c_call le_rfl) _ 0 (by
        simp only [Common.accepts, Common.verify, Common.recompute, Common.digest, world₃, Common.World.romWith]; spare_walk)) fun _ => trivial) fun _ => trivial
  have hm := moment_biased (Y := Y) ha h14
  have one (p : PMF Prop) : Common.avg p (fun b => if b then 1 else 0) = p True := by
    rw [Common.avg, tsum_eq_single True fun b hb => by rw [if_neg fun h => hb (eq_true h), mul_zero], if_pos trivial, mul_one]
  have key := lazy_renyi ha (by positivity) hm (φ := fun b : Prop => if b then 1 else 0) (fun b => by split <;> simp) _ _ (fun _ => none) calls
  have i1 : 0 ≤ 1 - a⁻¹ := by have := inv_lt_one_of_one_lt₀ ha; linarith
  rw [one, one, ENNReal.mul_rpow_of_nonneg _ _ i1, Common.Hop.Moment.ex_rpow] at key
  unfold Common.Threshold.Model.adv Common.Env.Pr
  rw [Common.Env.law_random, Common.Env.law_random]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg i1 (PMF.apply_ne_top _ _))) key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_rpow, one_div]
  have : a - 1 ≠ 0 := by linarith
  congr 2
  push_cast; field_simp

end Refine.Glaze.Play
