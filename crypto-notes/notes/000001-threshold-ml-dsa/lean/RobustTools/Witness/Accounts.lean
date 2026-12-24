import RobustTools.Proof.Accounts
import RobustTools.Witness.Veils
import SeedEngine.Witness.Chain
/-! # Accounts at work: an honest prover and its holders, a setting among four holders, and one mask for two messages -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Checks Accounting Proof Proof.Form
open SeedEngine (Points Sets Meets)
open scoped ENNReal

namespace Proving
section General
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {Q σ : Type} {R : Q → Type}
  (j : H) (st : G.Dg) (sm : G.Sm) (S : G.Statement) (h : H → G.Hand)
/-- The points of `Δ` for the message `t`, from the streams of masks. -/
def points (t : G.Talk) : G.Masks → H → G.veils.Vals := fun w l c => delta S t c (masked w j st S l (h l) c)
/-- The listed holders answer on the points `y`. -/
def asks (y : G.Masks → H → G.veils.Vals) : List H → Prog (Q ⊕ G.Act) (Two R Act.Ans) (List G.veils.Vals)
  | [] => .ret []
  | l :: ls => .ask (.inr (.answer j sm l y)) fun m => (asks y ls).bind fun ms => .ret (m :: ms)
/-- `j` proves the statement, and if it sends a message the listed holders answer. -/
def session (ls : List H) : Prog (Q ⊕ G.Act) (Two R Act.Ans) (Option G.Talk × List G.veils.Vals) :=
  .ask (.inr (.prove j st S h)) fun o => match o with
    | some t => (asks j sm (points j st S h t) ls).bind fun ms => .ret (o, ms)
    | none => .ret (o, [])
variable {j st sm S h} {hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)} {g : (x : Q) → σ → PMF (R x × σ)}

theorem asks_fair {y : G.Masks → H → G.veils.Vals} (ls : List H) (L : G.Log) (s : σ) (fair : ¬ L.foul) (one : ∀ y', L.first j sm = some y' → y' = y)
    (good : ∀ l ∈ ls, ∀ L' : G.Log, L'.proved = L.proved → (∀ y', L'.first j sm = some y' → y' = y) → ¬ L'.Fouls (.answer j sm l y)) :
    ∀ r ∈ (lawWith g ((asks j sm y ls).serve (ideal hash) L) s).support, ¬ r.1.2.foul := by
  induction ls generalizing L s with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fair
  | cons l ls ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨u, -, ha⟩ := mem_lawWith_seq.1 ha
    obtain rfl := mem_lawWith_pure.1 ha
    rw [show Prog.bind = bind from rfl, serve_seq] at hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine ih _ _ (fun k => ?_) (fun y' e => ?_) (fun l' hl => ?_) z hz
    · exact Or.elim k fair (good l (by simp) L rfl one)
    · simpa using e.symm
    · exact good l' (by simp [hl])

theorem session_fair (ls : List H) (hl : ∀ l ∈ ls, l ∉ G.corrupt) (ok : ¬ (Log.start : G.Log).Fouls (.prove j st S h)) (s : σ) :
    ∀ r ∈ (lawWith g ((session j st sm S h ls).serve (ideal hash) .start) s).support, ¬ r.1.2.foul := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨o, s'⟩, -, ha⟩ := mem_lawWith_seq.1 ha
  obtain rfl := mem_lawWith_pure.1 ha
  cases o with
  | none => rw [mem_lawWith_pure.1 hr]; exact fun k => k.elim id ok
  | some t =>
    dsimp only at hr
    rw [show Prog.bind = bind from rfl, serve_seq] at hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine asks_fair ls _ _ (fun k => ?_) (fun _ e => ?_) (fun l k L' e one => ?_) z hz
    · exact Or.elim k id ok
    · cases e
    rintro (c | ⟨y', e', ne⟩ | c)
    · exact hl l k c
    · exact ne (one y' e')
    · rw [if_neg fun c => ok (.inl c)] at c
      exact c ⟨st, S, h, t, by simp [e], 0, fun c => SeedEngine.Points.Shares.const .., fun _ _ _ => (add_zero _).symm⟩

/-- If no coin meets a node, the prover sends a message. -/
theorem talk_sends {G : Checks} {S : G.Statement} {Dg : Type} (a : G.Coins) (far : ∀ c, ¬ Meets (G.node c) (a c).2) (next : G.Talk → G.Part)
    (n : ℕ) (d : Dg) (t : G.Talk) (old : ∀ y ∈ t, y.2 = a) : ∃ t', t'.length = t.length + n ∧
      (talk S (fun _ d _ => pure (d, a)) (fun t => pure (next t)) n d t : Prog Q R _) = pure (some t') := by
  induction n generalizing t with
  | zero => exact ⟨t, rfl, rfl⟩
  | succ n ih =>
    have new : ∀ y ∈ t ++ [(next t, a)], y.2 = a := fun y hy => (List.mem_append.1 hy).elim (old y) fun k => by rw [List.mem_singleton.1 k]
    obtain ⟨t', l, e⟩ := ih _ new
    refine ⟨t', by simp at l; omega, ?_⟩
    rw [talk, pure_bind, pure_bind, if_neg, e]
    rintro ⟨c, i, -, hi, k⟩
    rw [coin, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, new _ (List.getElem_mem hi)] at k
    exact far c k

/-! ## One mask for two messages -/

/-- A hash with fixed coins. -/
def still (_ : ℕ) (d : G.Dg) (_ : G.Part) : Prog Empty (fun _ => Unit) (G.Dg × G.Coins) := pure (d, 0)
/-- The first input in the ring `c`. -/
def first (c : G.Rg) (o : Option G.Talk) : G.K c := (o.map (said · c 0 0)).getD 0
/-- A prover proves two statements under one digest, and the program compares the first inputs. -/
def twice (j : H) (st : G.Dg) (S S' : G.Statement) (h : H → G.Hand) (c : G.Rg) (v : G.K c) :
    Prog (Empty ⊕ G.Act) (Two (fun _ => Unit) Act.Ans) Prop :=
  .ask (.inr (.prove j st S h)) fun o => .ask (.inr (.prove j st S' h)) fun o' => .ret (first c o - first c o' = v)
/-- The result against the honest steps on uniform streams, and against the simulation. -/
def played {α : Type} (A : Prog (Empty ⊕ G.Act) (Two (fun _ => Unit) Act.Ans) α) : PMF α :=
  (unif (G.Masks × G.veils.Table)).bind fun w => Env.closed.law (A.via (real still w.1 w.2))
def simulated {α : Type} (A : Prog (Empty ⊕ G.Act) (Two (fun _ => Unit) Act.Ans) α) : PMF (α × G.Log) :=
  Env.closed.law (A.serve (ideal still) .start)

theorem talk_flat (flat : ∀ c, (S c).blocks = []) (next : G.Talk → Prog Empty (fun _ => Unit) G.Part) :
    talk S still next (depth S + 2) st [] = (do let e ← next []; let e' ← next [(e, 0)]; pure (some [(e, 0), (e', 0)])) := by
  have no (t) : ¬ Stops S t := fun ⟨_, _, h, _⟩ => by simp [flat] at h
  simp only [show depth S = 0 by simp [depth, flat], talk, still, pure_bind, if_neg (no _), List.nil_append, List.cons_append]

theorem drawn_input {c : G.Rg} (u : Used S c 0 0) (w : 0 < G.wide) (s : (S c).small = 0) (y : G.K c) :
    mean (drawn S []) (fun e => ind (e c 0 = y)) = 1 / Fintype.card (G.K c) := by
  let φ : Account.Draw G →+ G.K c := .mk' (fun u => ((u c).1 ⟨0, w⟩).2) fun _ _ => rfl
  have := SeedEngine.Proof.Check.unif_map_onto φ fun v => ⟨update 0 c (fun _ => (0, v), 0), by simp [φ]⟩
  rw [drawn, mean_map, one_div, ← unif_apply y, ← mean_ind_eq, ← this, mean_map]
  exact mean_congr _ fun x _ => by simp [u, w, s, φ]

theorem twice_real {S' : G.Statement} {c : G.Rg} {v : G.K c} (flat : ∀ c, (S c).blocks = []) (flat' : ∀ c, (S' c).blocks = [])
    (so : ∀ h, Sound S h (part S [] h)) (so' : ∀ h, Sound S' h (part S' [] h))
    (hv : ∀ w, part S [] (masked w j st S j (h j)) c 0 - part S' [] (masked w j st S' j (h j)) c 0 = v) :
    played (twice j st S S' h c v) = .pure True := by
  refine (congrArg _ (funext fun w => ?_)).trans (PMF.bind_const _ _)
  simp only [twice, Prog.via, real, Checks.prove, if_pos (so _), if_pos (so' _), talk_flat flat, talk_flat flat', pure_bind]
  change Env.closed.law (pure (part S [] _ c 0 - part S' [] _ c 0 = v)) = _
  rw [eq_true (hv w.1)]
  exact ext_mean fun g => by simp only [Env.mean_law, mean_lawWith_pure, mean_const, mean_pure]

theorem twice_ideal {S' : G.Statement} {c : G.Rg} (v : G.K c) (flat : ∀ c, (S c).blocks = []) (flat' : ∀ c, (S' c).blocks = [])
    (u : Used S' c 0 0) (w : 0 < G.wide) (s : (S' c).small = 0) :
    mean (simulated (twice j st S S' h c v)) (fun r => ind r.1) = 1 / Fintype.card (G.K c) := by
  have e : (twice j st S S' h c v).serve (ideal still) .start = (do
      let r ← ideal still (.inr (.prove j st S h)) .start
      let r' ← ideal still (.inr (.prove j st S' h)) r.2
      pure (first c r.1 - first c r'.1 = v, r'.2)) := rfl
  simp only [simulated, Env.mean_law, e, ideal, talk_flat flat, talk_flat flat',
    mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, first, said, Option.map_some, Option.getD_some, List.getElem?_cons_zero, mean_const]
  have k (x y : G.K c) : x - y = v ↔ y = x - v := sub_eq_iff_comm.trans eq_comm
  simp only [k, drawn_input u w s, mean_const]
end General

/-! ## Four holders, two rings -/

local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
/-- The points 1 to 4. -/
def pts : Points (Fin 4) (ZMod 8380417) := ⟨fun l => (l.val + 1 : ℕ), fun j l h => isUnit_iff_ne_zero.2 (by revert j l; decide)⟩
theorem slot_zero : pts.Slot 0 := fun l => isUnit_iff_ne_zero.2 (by revert l; decide)
theorem far {m : ℕ} (hm : m < 15) : IsUnit ((100 : ZMod 8380417) - m) := isUnit_iff_ne_zero.2 (by interval_cases m <;> decide)
/-- Two rings of residues modulo 8380417, hands of two wires with the affine forms on them, and holder 0 corrupt. -/
abbrev setting : Accounting (Fin 4) 1 where
  Rg := Bool
  K _ := ZMod 8380417
  η _ := Unit × (Fin 2 → ZMod 8380417)
  A _ := Fin 2
  B _ := Unit
  forms _ := affine ⊤ (Fin 2)
  node _ := Nat.cast
  pair _ p := (if p = 0 then 0 else 1, ())
  cap := 2
  Dg := Unit
  Sm := Unit
  P _ := ZMod 8380417
  emb _ := .id _
  ptsP _ := pts
  pts _ := pts
  slot _ := 0
  wide := 1
  deep := 2
  corrupt := {0}
  hidden := {Places.lone 0}

theorem fine : setting.Fine := ⟨fun _ => ⟨affine_const (A := ⊤) Submodule.mem_top 1, SeedEngine.Witness.numbers_are_nodes, fun p hp q hq e => by
    have hp : p < 2 := hp
    have hq : q < 2 := hq
    interval_cases p <;> interval_cases q <;> simp_all⟩,
  Answers.covers_full (Places.hides_lone 0) rfl, fun _ => ⟨slot_zero, fun _ => rfl⟩⟩

/-- The wires `X + a` and `X + b`, read at each holder. -/
def hands (a b : ZMod 8380417) (l : Fin 4) : setting.Hand := fun _ => (((), ![pts.x l + a, pts.x l + b]), 0)
/-- In one ring the form `u² v = k³` of degree three, with an input for `u v` and two levels. In the other the row `u = k`, with no product. -/
def cube (k : ZMod 8380417) : setting.Statement
  | true => ⟨[⟨[((·.2 0), (·.2 1))], 0⟩], 1, [⟨[((·.2 0), (·.1.2 0))], fun _ => -k ^ 3⟩], [2, 2]⟩
  | false => ⟨[], 0, [⟨[], fun v => v.1.2 0 - k⟩], []⟩

theorem fit (a b : ZMod 8380417) (c : Bool) : Fit (setting.pts c) (setting.forms c) Set.univ 1 (hands a b · c) :=
  ⟨fun φ hφ => affineLies _ _ _ _ pts ⊤ _ 1 φ (fun l => ((), ![pts.x l + a, pts.x l + b])) hφ ⟨fun ψ _ => Lies.const pts _ 1 (ψ ()), fun i =>
    ⟨Polynomial.X + Polynomial.C (![a, b] i), Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_X_le (by simp),
      fun l _ => by fin_cases i <;> simp⟩⟩, fun _ => .const ..⟩

theorem wire (c : Bool) (i : Fin 2) : (fun v => v.1.2 i) ∈ affine (setting.forms c) ℕ := ⟨_, affine_at ⊤ i, 0, fun _ _ => (add_zero _).symm⟩

theorem cube_depth (k : ZMod 8380417) : depth (cube k) = 2 := by simp [depth, cube]

theorem cube_fair (a : ZMod 8380417) : ¬ (Log.start : setting.Log).Fouls (.prove 1 () (cube (2 + a)) (hands a a)) := by
  have one (c : Bool) := (fine.1 c).1
  have x : pts.x 1 = 2 := by simp [pts]; norm_num
  rintro (c | c | c)
  · simp at c
  · exact c rfl
  refine c ⟨fun c => ?_, fun c y hy => ?_, (cube_depth _).le, fun c y hy => ?_, fun c => ⟨by cases c <;> simp [cube], fit a a c, fun _ _ => ⟨_, rfl⟩⟩⟩
  · cases c <;> simp [Claim.Ok, Claim.Plain, Claim.products, Claim.all, cube, Quad.less]
  · cases c <;> simp only [Claim.all, cube, List.mapIdx_nil, List.mapIdx_cons, List.nil_append, List.cons_append, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    · subst hy
      exact ⟨by simp, Form.mem_sub (M := affine (setting.forms false) ℕ) (wire false 0) (affine_const (one false) (2 + a))⟩
    · rcases hy with rfl | rfl
      · exact ⟨fun z hz => by obtain rfl := List.mem_singleton.1 hz; exact ⟨wire _ 0, wire _ 1⟩,
          Form.mem_sub (M := affine (setting.forms true) ℕ) (affine_const (one true) 0) (affine_at _ 0)⟩
      · exact ⟨fun z hz => by obtain rfl := List.mem_singleton.1 hz; exact ⟨affine_at _ 0, wire _ 0⟩, affine_const (one _) _⟩
  · rw [Account.wires_first]
    cases c <;> simp only [Claim.all, cube, List.mapIdx_nil, List.mapIdx_cons, List.nil_append, List.cons_append, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    · subst hy; simp [Quad.eval, hands, x]
    · rcases hy with rfl | rfl <;> simp [Quad.eval, Quad.less, hands, cube, x]
      ring

/-- The statement with one whole input, for the wire `i`, and no further row. -/
def enters (i : Fin 2) : setting.Statement := fun _ => ⟨[⟨[], (·.2 i)⟩], 0, [], []⟩
theorem enters_sound (i : Fin 2) (h : setting.Hand) : Sound (enters i) h (part (enters i) [] h) := fun c y hy => by
  rw [Account.wires_first]
  obtain rfl : y = (Quad.less ⟨[], (·.2 i)⟩ 0, 0) := by simpa [Claim.all, enters] using hy
  simp [Quad.eval, Quad.less, enters]
end Proving
open Proving

/-- **An honest account, with no foul.** If the call of an honest prover keeps its promises and honest holders answer on the points of its
message, then under each hash the simulation marks no foul and has the distribution of the honest steps. -/
theorem accountPlay {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} (ok : G.Fine) {Q : Type} {R : Q → Type} (E : Env Q R) (hash j st sm S h)
    (ls : List H) (hl : ∀ l ∈ ls, l ∉ G.corrupt) (fair : ¬ (Log.start : G.Log).Fouls (.prove j st S h)) :
    let A := session j st sm S h ls
    (∀ r ∈ (E.law (A.serve (ideal hash) .start)).support, ¬ r.2.foul) ∧
    (unif (G.Masks × G.veils.Table)).bind (fun w => E.law (A.via (real hash w.1 w.2))) = (E.law (A.serve (ideal hash) .start)).map Prod.fst := by
  intro A
  have no : ∀ r ∈ (E.law (A.serve (ideal hash) .start)).support, ¬ r.2.foul := fun r hr => by
    obtain ⟨s, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact session_fair ls hl fair s z hz
  exact ⟨no, Table.eq_of_fair (accounts H f G ok Q R E hash _ A) no⟩

/-- **The premises can be met.** Among four holders with one corrupt, a statement with an input, two products and two levels in one ring
and with no product in another keeps all promises. Under a hash with weights 1 and other coins 100, its prover sends four parts on all masks, with
`Δ(j) = 0` in both rings. -/
theorem accountMeet (a : ZMod 8380417) : setting.Fine ∧ ¬ (Log.start : setting.Log).Fouls (.prove 1 () (cube (2 + a)) (hands a a)) ∧
    ∀ w, ∃ t : setting.Talk, t.length = 4 ∧ (∀ c, points 1 () (cube (2 + a)) (hands a a) t w 1 c = 0) ∧
      (real (Q := Empty) (R := fun _ => Unit) (fun _ d _ => pure (d, fun _ => (1, 100))) w 0 (.inr (.prove 1 () (cube (2 + a)) (hands a a)))) =
        pure (some t) := by
  refine ⟨fine, cube_fair a, fun w => ?_⟩
  have k := cube_fair a
  simp only [Log.Fouls, not_or, not_not] at k
  have so := (Account.sound_plus (Account.atProver setting 1 () w)).2 k.2.2.2.2.2.1
  obtain ⟨t, l, e⟩ := talk_sends (Q := Empty) (R := fun _ => Unit) (S := cube (2 + a)) (fun _ => (1, 100)) (fun c ⟨m, hm, k⟩ => k (far hm))
    (fun t => part (cube (2 + a)) t (masked w 1 () (cube (2 + a)) 1 (hands a a 1))) (depth (cube (2 + a)) + 2) () [] (by simp)
  have e' : Checks.prove (cube (2 + a)) _ (masked w 1 () (cube (2 + a)) 1 (hands a a 1)) () = pure (some t) := (if_pos so).trans e
  obtain ⟨l', hp, so'⟩ := Account.prove_honest (g := Env.closed.answer) (r := (some t, ())) (s := ()) (by rw [e']; exact mem_lawWith_pure.2 rfl) rfl
  exact ⟨t, by rw [l', cube_depth], trueAccount _ _ t _ fine.1 k.2.2.1 l' hp so', e'⟩

/-- **A corrupt prover may name a hidden mask.** A summary of the corrupt holder 0 whose form is the last mask of an account of holder 1
keeps all promises, though the point of holder 2 on it takes each value as the hidden streams vary. -/
theorem foreignMask (a k : ZMod 8380417) :
    let y : setting.Masks → Fin 4 → setting.veils.Vals := fun w l c => (masked w 1 () (cube k) l (hands a a l) c).2 .last
    ¬ (Log.start : setting.Log).Fouls (.answer 0 () 2 y) ∧ ∀ v, ∃ w, y w 2 true = v := by
  intro y
  refine ⟨?_, fun v => ?_⟩
  · rintro (c | ⟨_, e, _⟩ | c)
    · simp at c
    · cases e
    · rw [if_pos (mem_singleton_self _)] at c
      obtain ⟨w, ⟨c, k⟩ | ⟨l, hl, k⟩⟩ := c
      · exact k ((Account.masked_fit fine w 1 () _ (fit a a c)).2 .last)
      · exact k (by simp only [y, Account.masked_corrupt fine _ _ _ _ hl])
  · obtain ⟨p, hp⟩ := Account.point_onto pts slot_zero (mem_singleton_self (Places.lone 0)) (j := 2) (by simp [Places.lone]) v
    exact ⟨fun _ _ _ => (0, fun _ => p), (zero_add _).trans hp⟩

/-- **Control: one mask for two messages.** If a prover enters two points under one digest, the difference of its inputs is the difference
of its points. The simulation gives this value with chance `1/q`, so the claim on accounts fails if a second message is no foul. -/
theorem oneMaskTwice (a b : ZMod 8380417) : let A := twice 1 () (enters 0) (enters 1) (hands a b) true (a - b)
    played A = .pure True ∧ ¬ Within (played A) (simulated A) (fun _ => False) 0 := by
  intro A
  have all : played A = .pure True := twice_real (fun _ => rfl) (fun _ => rfl) (enters_sound 0) (enters_sound 1) fun w => by
    simp [part, Used, enters, Quad.eval, masked, hands]
  refine ⟨all, fun h => ?_⟩
  have := h ind fun _ => ind_le_one _
  simp only [all, mean_pure, ind_true, if_false, add_zero] at this
  rw [twice_ideal _ (fun _ => rfl) (fun _ => rfl) (by simp [Used, enters]) one_pos rfl, ZMod.card] at this
  exact absurd this (not_le.2 (ENNReal.div_lt_of_lt_mul (by norm_num)))

end RobustTools.Witness
