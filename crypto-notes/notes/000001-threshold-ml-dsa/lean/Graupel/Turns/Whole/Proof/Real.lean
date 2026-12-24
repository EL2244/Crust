import Graupel.Turns.Whole.Proof.Hosting
/-! # Graupel with tokens: the real game as a run, and the keys of honest pairs -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc lazy_of_fixed fixed_sample)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}
variable (F : Primitives E) (Z : Sizes) (C : Finset Party) (win : Goal (scheme F Z) α)
abbrev Answers (E : Evaluator) {Q : Type} (R : Q → Type) := Secrets → (x : Call E ⊕ Extra) → Prog Q R (Two Call.Ans Extra.Ans x)
def stepping (answer : Answers E R) (r : ℕ) (x : Input) (s : State E) (_ : Party → State E) (u : Unit) :
    Prog Q R ((Output × State E) × Unit) := (·, u) <$> (step Z s r x).via (answer s.secrets)
/-- The run of the game with these answers to oracle calls and to the parties' calls. -/
def run (ora : (z : Oracle) → Prog Q R z.Ans) (answer : Answers E R) (A : Adversary F Z α) : Prog Q R Bool :=
  play ((fun y => (y.1, y.2, ())) <$> opening F Z C fun z => ora (.inl z))
    (hosting F Z (fun z _ u => (·, u) <$> ora z) (stepping Z answer)) (fun a g => (fun b => decide b) <$> (win a g.1).via ora) A
theorem run_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer A) : (run F Z C win ora answer A).via f =
    run F Z C win (fun z => (ora z).via f) (fun p x => (answer p x).via f) A := by
  simp only [run, via_play, Hop.via_map, opening_via, hosting_via, via_twice, stepping]; rfl
theorem run_congr (ora : (z : Oracle) → Prog Q R z.Ans) {answer answer' : Answers E R}
    (h : ∀ p x, Paired p.id x → answer p x = answer' p x) (A) : run F Z C win ora answer A = run F Z C win ora answer' A := by
  refine congrArg (play _ · _ A) (funext fun x => funext fun ⟨g, u⟩ => ?_)
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · rw [hosting_step, hosting_step]
    cases e : input Z (g.state i : State E).secrets x with
    | none => rfl
    | some y =>
      have := (paired_step Z (g.state i) r y).via_eq (h _)
      simp only [Option.elim, stepping, this]; rfl
  · rfl
  · exact x.elim
theorem keyed_via (f : (x : Q) → Prog Q' R' (R x)) (hidden : (c : PairCall) → Prog Q R c.Ans) (p j x) :
    (keyed F C hidden p j x).via f = keyed F C (fun c => (hidden c).via f) p j x := by
  simp only [keyed, via_ite, Hop.via_pure]
theorem approving_via (f : (x : Q) → Prog Q' R' (R x)) (hidden : (c : PairCall) → Prog Q R c.Ans) (p j x) :
    (approving F hidden p j x).via f = approving F (fun c => (hidden c).via f) p j x := Hop.via_map ..
theorem routed_via (f : (x : Q) → Prog Q' R' (R x)) (ora hidden approval p x) : (routed F C ora hidden approval p x).via f =
    routed F C (fun z => (ora z).via f) (fun c => (hidden c).via f) (fun p j x => (approval p j x).via f) p x := by
  rcases x with (_ | _ | _) | (_ | _ | _ | _) <;> first | exact keyed_via .. | simp only [routed, via_ite, Hop.via_pure]
theorem playing_run {P : Type} {V : P → Type} (ν : (z : P) → PMF (V z)) (ora hidden approval) (A : Adversary F Z α) :
    (playing F Z C win (R := R) ν ora hidden approval).run A () =
      aside ν (run F Z C win ora (routed F C ora hidden approval) A) := rfl

/-! ## The real game -/
theorem answer_eq (g) (x : Move (scheme F Z)) (s : Conf F Z) : fixed g (hosting F Z (fun z _ u => (·, u) <$> call z)
    (stepping Z fun p => primitives F p.keys) x (s, ())) = (fixed g ((model F Z).answer x s)).map fun r => (r.1, r.2, ()) := by
  rw [← fixed_map]
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · simp only [hosting, Model.answer]
    split_ifs
    swap; rfl
    have link {β : Type} (p : Prog Oracle Oracle.Ans β) (bad) :
        (onOracles p).serve ((scheme F Z).link bad i) s.shared = (·, s.shared) <$> p := by
      rw [onOracles, Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self]
    refine Eq.trans ?_ (PMF.pure_bind () _).symm
    refine congrArg (fixed g) ?_
    show _ = _ <$> ((onOracles _).serve _ _ >>= _)
    erw [link, map_then, then_map]
    rw [show (fun a b : types.Id => propDecidable (a = b)) = instDecidableEqFin 128 from Subsingleton.elim ..]
    cases input Z (s.state i : State E).secrets x
    · rfl
    · simp only [Option.elim, stepping]
      erw [map_twice, map_then]
      rfl
  · rw [Model.answer, if_neg (show ¬ ((model F Z).corruptible s.log i ∧ _) from fun h => h.1)]; rfl
  · exact x.elim
theorem chance_le_run (A : Adversary F Z α) : chance F Z win C A ≤
    (lazy Oracle.dist (run F Z C win call (fun p => primitives F p.keys) A) (fun _ => none) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Out.law_random]
  have one (p : PMF Prop) : p True ≤ p.map (fun b => decide b) true := by
    rw [map_true]; exact le_of_eq_of_le (by simp [indB]) (ENNReal.le_tsum True)
  refine (one _).trans ?_
  rw [← lazy_map]
  have e : (fun b => decide b) <$> (model F Z).game C win A =
      play (opening F Z C fun z => call (Sum.inl z)) (model F Z).answer (fun a g => (fun b => decide b) <$> (win a g).via call) A := by
    simp only [Model.game, Model.play, play, opening, scheme, via_self, then_map, map_then, then_assoc]
  rw [e, run]
  refine lazy_of_fixed _ fun g => Out.play_le g (fun s t => t = (s, ())) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · rw [fixed_map g _ (opening ..), avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rw [answer_eq, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl

/-! ## The keys of honest pairs are those of the problem -/
/-- The dealer's keys of all pairs can be drawn last. -/
theorem deal_eq (g : (z : Graupel.Oracle) → z.Ans) : ∃ (X : Type) (pre : PMF X) (table : X → Table) (own : X → Party → Secrets)
    (s1 : X → Party → Vec 5 Fq), (∀ x i, (own x i).id = i) ∧ fixed g (deal F Z) = pre.bind fun x =>
      (unif (Party × Party → Key)).map fun K => (table x, fun i =>
        (⟨{ own x i with keys := fun j => K (min i j, max i j) }, s1 x i, fun _ => .idle, fun _ => none⟩ : State E)) := by
  refine ⟨_, (fixed g keyGen).bind fun κ => (unif (Fin Z.f → RQ)).bind fun a => (unif (Fin Z.f → Vec 5 Fq)).map fun b => (κ, a, b),
    fun x => x.1.table, fun x i => ⟨i, Z.f + 1, Z.N, x.1.table, F.hash (.inr (.key x.1.table.toPublished Z)),
      ringElement x.1.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x.2.1 k, 0⟩,
    fun x i => if Z.exact then modq x.1.s.1 + ∑ k, ((i.val + 1 : ℕ) : Fq) ^ (k.val + 1) • x.2.2 k else 0, fun _ _ => rfl, ?_⟩
  simp only [deal, fixed_bind, fixed_sample, PMF.bind_bind, PMF.bind_map]
  exact congrArg _ (funext fun κ => congrArg _ (funext fun a => PMF.bind_comm ..))
/-- The answers when K holds the keys of honest pairs. -/
def withKeys (K : Party × Party → Key) : Answers E Oracle.Ans :=
  routed F C call (fun c => pure (F.prf (K c.1) c.2)) (approving F fun c => pure (F.prf (K c.1) c.2))
def Rekeyed (K : Party × Party → Key) (w : Log (scheme F Z)) (s : Party → State E) (_ : Unit) (t : Party → State E) (_ : Unit) :
    Prop := (∀ i ∈ C, w.Corrupt i) ∧ ∀ i ∉ C, ∃ (p : Secrets) (k : Party → Key) (s1 run batch : _), t i = ⟨p, s1, run, batch⟩ ∧
    s i = ⟨{ p with keys := k }, s1, run, batch⟩ ∧ ∀ x, primitives F k x = withKeys F C K p x
theorem keyed_move (K : Party × Party → Key) (g) : ∀ x c c' (G G' : _ → ℝ≥0∞),
    c.1.log = c'.1.log ∧ Rekeyed F Z C K c.1.log c.1.state c.2 c'.1.state c'.2 →
    (∀ r d d', d.1.log = d'.1.log ∧ Rekeyed F Z C K d.1.log d.1.state d.2 d'.1.state d'.2 → G (r, d) ≤ G' (r, d')) →
    avg (fixed g (hosting F Z (fun z _ u => (·, u) <$> call z) (stepping Z fun p => primitives F p.keys) x c)) G ≤
      avg (fixed g (hosting F Z (fun z _ u => (·, u) <$> call z) (stepping Z (withKeys F C K)) x c')) G' := by
  refine hosting_le F Z g g (Rekeyed F Z C K) (fun w s _ t _ i x h c => ?_) (fun w s _ t _ z h G G' le => ?_)
    (fun w s _ t _ i r x h _ _ => ⟨fun j m => List.mem_cons_of_mem _ (h.1 j m), h.2⟩) fun w s _ t _ i r x y h ok e G G' le => ?_
  · obtain ⟨p, k, _, _, _, et, es, -⟩ := h.2 i fun m => c (h.1 i m)
    rw [et, es]; exact input_same Z rfl rfl x
  · exact avg_le_avg fun a _ => le _ _ ⟨rfl, h⟩
  obtain ⟨p, k, s1, run, batch, et, es, ans⟩ := h.2 i fun m => ok.1 (h.1 i m)
  have own : step Z ⟨p, s1, run, batch⟩ r y = reseat p <$> step Z ⟨p, s1, run, batch⟩ r y := step_keys Z p.keys p s1 run batch r y
  rw [et, es, stepping, stepping, step_keys Z k, Hop.via_map, map_twice]
  dsimp only
  rw [funext ans, own, Hop.via_map, map_twice, map_twice, fixed_map, fixed_map, avg_map, avg_map]
  refine avg_le_avg fun a _ => le _ _ ⟨rfl, fun j m => List.mem_cons_of_mem _ (h.1 j m), fun j m => ?_⟩
  by_cases u : j = i
  · subst u; exact ⟨p, k, _, _, _, update_self .., update_self .., ans⟩
  · obtain ⟨p, k, s1, run, batch, et, es, ans⟩ := h.2 j m
    exact ⟨p, k, s1, run, batch, (update_of_ne u ..).trans et, (update_of_ne u ..).trans es, ans⟩
theorem fixed_inl (g : (z : Oracle) → z.Ans) (p : Prog Graupel.Oracle Graupel.Oracle.Ans β) :
    fixed g (p.via fun z => call (R := Oracle.Ans) (Sum.inl z)) = fixed (fun z => g (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact ih _
theorem run_le_keys (log : ∀ a g g', g.log = g'.log → win a g = win a g') (A : Adversary F Z α) :
    lazy Oracle.dist (run F Z C win call (fun p => primitives F p.keys) A) (fun _ => none) true ≤
      avg (unif (Party × Party → Key)) fun K => lazy Oracle.dist (run F Z C win call (withKeys F C K) A) (fun _ => none) true := by
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  obtain ⟨X, pre, table, own, s1, id, deal⟩ := deal_eq F Z fun z => g (.inl z)
  simp only [run, play, opening, map_then, fixed_bind, fixed_sample, fixed_inl, deal, bind_true, Hyb.avg_bind', avg_map]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← Out.avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  dsimp only [Function.comp]
  rw [Out.avg_serve, Out.avg_serve]
  have key {p p'} (e : p = p') (s t) (h) := (val_le_rel
    (fun c c' : Conf F Z × Unit => c.1.log = c'.1.log ∧ Rekeyed F Z C K c.1.log c.1.state c.2 c'.1.state c'.2)
    (fin := fun a s => fixed g ((fun b => decide b) <$> (win a s.1).via call) true)
    (fin' := fun a s => fixed g ((fun b => decide b) <$> (win a s.1).via call) true)
    (fun a s t h => by rw [log a _ _ h.1]) (keyed_move F Z C K g) p s t h).trans_eq (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, _, rfl, rfl, fun y => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with (_ | _ | ⟨j, y⟩) | (_ | _ | ⟨j, y⟩ | ⟨j, y⟩) <;> try rfl
    all_goals
      simp only [primitives, withKeys, routed, keyed, approving, pair, id, h, false_or]
      split_ifs <;> rfl

/-! ## The problem on the PRF under the pairs' keys -/
theorem pair_true (D : Prog PairCall PairCall.Ans Bool) : (pairPrf F true).chance (fun _ => D) =
    (avg (unif (Party × Party → Key)) fun K => fixed (fun c : PairCall => F.prf (K c.1) c.2) D true).toReal := by
  rw [pairPrf, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun K => congrArg (fun p : PMF Bool => p true) ?_)))
  induction D with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask c k ih => exact ih _
theorem le_pair (log : ∀ a g g', g.log = g'.log → win a g = win a g') (A : Adversary F Z α) :
    chance F Z win C A ≤ (pairPrf F true).chance fun _ => (toPairPrf F Z C win).run A () := by
  refine (chance_le_run F Z C win A).trans ?_
  rw [pair_true, toPairPrf, playing_run]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le)) ((run_le_keys F Z C win log A).trans_eq ?_)
  simp only [Out.fixed_side, run_via, routed_via, approving_via, via_call, Out.settle]
  rfl
/-- The chance in the real game is the chance of the run. -/
theorem chance_eq_run (A : Adversary F Z α) : chance F Z win C A =
    (lazy Oracle.dist (run F Z C win call (fun p => primitives F p.keys) A) (fun _ => none) true).toReal := by
  refine le_antisymm (chance_le_run ..) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  rw [Out.law_random]
  have one (p : PMF Prop) : p.map (fun b => decide b) true ≤ p True :=
    ((PMF.map_apply ..).trans ((tsum_eq_single True fun b ne =>
      if_neg fun e => ne (eq_true (of_decide_eq_true e.symm))).trans (if_pos (by simp)))).le
  refine le_trans ?_ (one _)
  rw [← lazy_map]
  have e : (fun b => decide b) <$> (model F Z).game C win A =
      play (opening F Z C fun z => call (Sum.inl z)) (model F Z).answer (fun a g => (fun b => decide b) <$> (win a g).via call) A := by
    simp only [Model.game, Model.play, play, opening, scheme, via_self, then_map, map_then, then_assoc]
  rw [e, run]
  refine lazy_of_fixed _ fun g => Out.play_le g (fun s t => s = (t, ())) (fun G G' le => ?_) (fun x s t G G' e le => ?_)
    (fun a s t e => ?_) A
  · rw [fixed_map g _ (opening ..), avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rw [answer_eq, avg_map]; exact avg_le_avg fun y _ => le _ _ _ rfl
  · cases e; rfl
end Graupel.Turns.Whole
