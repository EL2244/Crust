import Graupel.Proof.Top.OutHash
import Graupel.Turns.Crew.Proof.Hosting
/-! # Graupel by turns: the real game as a run, and the keys of honest pairs -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice serve_kept map_twice map_done map_then then_map then_assoc lazy_of_fixed fixed_sample)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

/-! ## The calls of a step name the pair of parties -/
def Paired (i : Party) : Call E ⊕ Extra → Prop
  | .inl (.prf j (.gate lo hi ..)) => lo = min i j ∧ hi = max i j
  | .inr (.approval j x) => x.lo = min i j ∧ x.hi = max i j
  | _ => True
theorem only_among {P : Call E ⊕ Extra → Prop} {D : Finset Party} {f : Party → Code E Key} (h : ∀ j ∈ D, Only P (f j)) :
    Only P (among D f) := only_each fun j => by split_ifs with u; exacts [(h j u).map, trivial]
theorem paired_old (i : Party) {p : Graupel.Code E β} (h : Only (Usual i) p) : Only (Paired i) (old p) :=
  h.via fun x u => only_call (by
    rcases x with _ | _ | ⟨_, _ | _ | _⟩ <;> trivial)
theorem paired_step (Z : Sizes) (s : State E) (r) {x} (h : ∀ y, x = .other y → NoSign y) :
    Only (Paired s.secrets.id) (step Z s r x) := by
  have dig (pk m) : Only (Paired s.secrets.id) (old (digest (shake (E := E)) pk m)) :=
    paired_old _ (only_digest (fun _ => only_call trivial) ..)
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · unfold step; dsimp only; split
    · refine Only.ite ((dig ..).bind fun _ => Only.bind (only_call (R := Two Call.Ans Extra.Ans) (x := .inl (.hash _)) trivial) fun _ => Only.bind ?_ fun _ =>
        (only_among fun _ _ => only_call ⟨rfl, rfl⟩).bind fun _ => Only.bind (only_each fun a => ?_) fun _ => trivial) trivial
      · exact (only_among fun _ _ => only_call ⟨rfl, rfl⟩).bind fun _ => (only_among fun _ _ => only_call ⟨rfl, rfl⟩).map
      · exact Option.rec trivial (fun _ => Only.map (only_call trivial)) (ite ..)
    · trivial
  · exact Only.ite ((dig ..).bind fun _ => (only_among fun _ _ => only_call ⟨rfl, rfl⟩).map) trivial
  · exact (paired_old _ (usual_step s r (h x rfl))).map

/-! ## A step neither reads nor changes the stored keys -/
def reseat (p : Secrets) (y : Output × State E) : Output × State E := (y.1, { y.2 with secrets := p })
theorem step_keys (Z : Sizes) (k : Party → Key) (p : Secrets) (run batch r x) :
    step (E := E) Z ⟨{ p with keys := k }, run, batch⟩ r x = reseat { p with keys := k } <$> step Z ⟨p, run, batch⟩ r x := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · unfold step; dsimp only; split
    · split_ifs
      · simp only [then_map]; rfl
      · rfl
    · rfl
  · unfold step; dsimp only; split_ifs
    · simp only [then_map, map_twice]; rfl
    · rfl
  · unfold step; dsimp only
    rw [Out.step_keys, old, Hop.via_map, map_twice, map_twice]; rfl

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
      have := (paired_step Z (g.state i) r (x := y) fun z u => input_noSign Z (u ▸ e)).via_eq (h _)
      simp only [Option.elim, stepping, this]; rfl
  · rfl
  · exact x.elim
theorem routed_via (f : (x : Q) → Prog Q' R' (R x)) (ora hidden approval p x) : (routed F C ora hidden approval p x).via f =
    routed F C (fun z => (ora z).via f) (fun c => (hidden c).via f) (fun x => (approval x).via f) p x := by
  rcases x with (_ | _ | _) | (_ | _) <;> simp only [routed, Out.keyed_via, via_ite, Hop.via_pure]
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
/-- The answers when K holds the keys of honest pairs. -/
def withKeys (K : Party × Party → Key) : Answers E Oracle.Ans := routed F C call (fun c => pure (F.prf (K c.1) c.2))
  fun x => pure (F.approve (F.approvalKey (K (x.lo, x.hi)) x.toDirection) x)
def Keyed (K : Party × Party → Key) (w : Log (scheme F Z)) (s : Party → State E) (_ : Unit) (t : Party → State E) (_ : Unit) : Prop :=
  (∀ i ∈ C, w.Corrupt i) ∧ ∀ i ∉ C, ∃ (p : Secrets) (k : Party → Key) (run batch : _), t i = ⟨p, run, batch⟩ ∧
    s i = ⟨{ p with keys := k }, run, batch⟩ ∧ ∀ x, Paired p.id x → primitives F k x = withKeys F C K p x
theorem keyed_move (K : Party × Party → Key) (g) : ∀ x c c' (G G' : _ → ℝ≥0∞),
    c.1.log = c'.1.log ∧ Keyed F Z C K c.1.log c.1.state c.2 c'.1.state c'.2 →
    (∀ r d d', d.1.log = d'.1.log ∧ Keyed F Z C K d.1.log d.1.state d.2 d'.1.state d'.2 → G (r, d) ≤ G' (r, d')) →
    avg (fixed g (hosting F Z (fun z _ u => (·, u) <$> call z) (stepping Z fun p => primitives F p.keys) x c)) G ≤
      avg (fixed g (hosting F Z (fun z _ u => (·, u) <$> call z) (stepping Z (withKeys F C K)) x c')) G' := by
  refine hosting_le F Z g g (Keyed F Z C K) (fun w s _ t _ i x h c => ?_) (fun w s _ t _ z h G G' le => ?_)
    (fun w s _ t _ i r x h _ _ => ⟨fun j m => List.mem_cons_of_mem _ (h.1 j m), h.2⟩) fun w s _ t _ i r x y h ok e G G' le => ?_
  · obtain ⟨p, k, _, _, et, es, -⟩ := h.2 i fun m => c (h.1 i m)
    rw [et, es]; exact input_same Z rfl rfl x
  · exact avg_le_avg fun a _ => le _ _ ⟨rfl, h⟩
  obtain ⟨p, k, run, batch, et, es, ans⟩ := h.2 i fun m => ok.1 (h.1 i m)
  have own : step Z ⟨p, run, batch⟩ r y = reseat p <$> step Z ⟨p, run, batch⟩ r y := step_keys Z p.keys p run batch r y
  have same := (paired_step Z ⟨p, run, batch⟩ r (x := y) fun z u => input_noSign Z (u ▸ e)).via_eq ans
  rw [et, es, stepping, stepping, step_keys Z k, Hop.via_map, map_twice]
  dsimp only
  rw [same, own, Hop.via_map, map_twice, map_twice, fixed_map, fixed_map, avg_map, avg_map]
  refine avg_le_avg fun a _ => le _ _ ⟨rfl, fun j m => List.mem_cons_of_mem _ (h.1 j m), fun j m => ?_⟩
  by_cases u : j = i
  · subst u; exact ⟨p, k, _, _, update_self .., update_self .., ans⟩
  · obtain ⟨p, k, run, batch, et, es, ans⟩ := h.2 j m
    exact ⟨p, k, run, batch, (update_of_ne u ..).trans et, (update_of_ne u ..).trans es, ans⟩
theorem run_le_keys (log : ∀ a g g', g.log = g'.log → win a g = win a g') (A : Adversary F Z α) :
    lazy Oracle.dist (run F Z C win call (fun p => primitives F p.keys) A) (fun _ => none) true ≤
      avg (unif (Party × Party → Key)) fun K => lazy Oracle.dist (run F Z C win call (withKeys F C K) A) (fun _ => none) true := by
  have e {β : Type} (q : PMF β) (f : β → Prog Oracle Oracle.Ans Bool) : avg q (fun b => lazy Oracle.dist (f b) (fun _ => none) true) =
      lazy Oracle.dist (sample q >>= f) (fun _ => none) true := (bind_true ..).symm
  rw [e]
  refine lazy_of_fixed _ fun g => ?_
  obtain ⟨X, pre, table, own, id, deal⟩ := Out.deal_eq F.toPrimitives (Z.f + 1) Z.N
  simp only [run, play, opening, deal, Hop.via_bind, Hop.via_map, via_sample, map_then, then_assoc, fixed_bind, fixed_sample, bind_true]
  refine le_of_le_of_eq (avg_le_avg fun x _ => ?_) (Hyb.avg_comm _ _ _).symm
  rw [← Out.avg_mix fun c : Party × Party => c.1 ∈ C ∨ c.2 ∈ C]
  refine avg_le_avg fun K _ => avg_le_avg fun K₀ _ => ?_
  have pair (i j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
    rcases le_total i j with h | h <;> simp [h, or_comm]
  rw [Out.avg_serve, Out.avg_serve]
  have key {p p'} (e : p = p') (s t) (h) := (val_le_rel
    (fun c c' : Conf F Z × Unit => c.1.log = c'.1.log ∧ Keyed F Z C K c.1.log c.1.state c.2 c'.1.state c'.2)
    (fin := fun a s => fixed g ((fun b => decide b) <$> (win a s.1).via call) true)
    (fin' := fun a s => fixed g ((fun b => decide b) <$> (win a s.1).via call) true)
    (fun a s t h => by rw [log a _ _ h.1]) (keyed_move F Z C K g) p s t h).trans_eq (congrArg (val _ _ · t) e)
  refine key (congrArg (fun f => A (table x, f)) (funext fun i => ?_)) _ _
    ⟨rfl, fun i h => List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩, fun i h => ⟨_, _, _, _, rfl, rfl, fun y u => ?_⟩⟩
  · by_cases h : i ∈ C
    · simp only [pair, h, true_or, if_true]; rfl
    · simp only [h, if_false]; rfl
  · rcases y with (_ | _ | ⟨j, y⟩) | (_ | ⟨j, y⟩) <;> try rfl
    · simp only [primitives, Graupel.primitives, withKeys, routed, keyed, pair, id, h, false_or, Hop.via_pure]
      split_ifs <;> rfl
    · simp only [primitives, withKeys, routed, pair, id, h, false_or, show y.lo = _ from u.1, show y.hi = _ from u.2]
      split_ifs <;> rfl
end Graupel.Turns.Crew
