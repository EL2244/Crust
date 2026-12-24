import Adaptive.Tables.Proof.Tie
import Quantum.Puncture.Proof.More
import Quantum.Puncture.Witness.Examples
/-! # Small boxes: a gap from guessing, a control on the advantage, an exposure, and a quantum query -/
noncomputable section
namespace Adaptive.Tables.Witness
open Classical Common Quantum Box
open Textbook (pr)
open scoped ENNReal

/-- One receiver and one encapsulation, whose secret is its coin. The ciphertext shows the secret, or nothing. -/
abbrev toy (shows : Bool) : Box (Fin 1024) :=
  { Sd := Unit, Cn := Fin 1024, EK := Unit, DK := Unit, CT := Fin 1024, B := Unit, E := Unit, X := Unit, Y := Fin 16, ν := 1
    gen := fun _ => ((), ()), enc := fun _ k => (if shows then k else 0, k), dec := fun _ c => c, dest := fun _ => ()
    may := fun _ _ _ _ => True }
abbrev None : Empty → Type := fun _ => Unit
/-- An honest query under the sender's secret and a query with the string k. It says whether the answers agree. -/
def agree (shows : Bool) (k : Fin 1024) : Tree (Wit.one 1) ((toy shows).Call Empty) (Call.Reply (toy shows) None) Prop :=
  .ask (.hash (fun _ => .sent ()) ()) fun y => .ask (.hash (fun _ => .str k) ()) fun y' => .ret (y = y')
/-- It takes the ciphertext for the secret. -/
def reader (shows : Bool) : (toy shows).Player None Prop := ⟨Wit.one 1, Wit.first 1, fun pub => agree shows (pub.2 ())⟩
/-- It corrupts the sender first. -/
def late : (toy false).Player None Prop := ⟨Wit.one 1, Wit.first 1, fun _ => .ask (.sender ()) fun k => agree false k⟩
/-- One query in superposition over all strings. -/
def spread : (toy false).Player None Prop := ⟨Wit.one 1024, Wit.first 1024, fun _ =>
  .layer {0} (fun k => .ask (.hash (fun _ => .str k) ()) fun y => .ret (if y = some 0 then 1 else 0)) (.ret True)⟩
abbrev Fits {b : Bool} (A : (toy b).Player None Prop) (q d h : ℕ) : Prop :=
  A.Meets strings (Law.Plain (queried fun _ => true) · 1) q d h ∧ Tabled (Env.closed : Env Empty None) fun _ => true
/-- A guess of a hidden secret is right with chance 1/1024, and then the games differ. -/
def Guessed : Prop := Fits (reader false) 0 0 1 ∧ chance State.point .closed (reader false) id = 1 / 1024 + 1023 / 1024 / 16 ∧
  chance State.entry .closed (reader false) id = 1 / 16
/-- If the ciphertext shows the secret, the gap is 15/16 with no failure. So the bound fails without the advantages. -/
def Shown : Prop := Fits (reader true) 0 0 1 ∧ (toy true).fails = 0 ∧ chance State.point .closed (reader true) id = 1 ∧
  chance State.entry .closed (reader true) id = 1 / 16 ∧ ¬ Gap .closed (reader true) 0 (1 / 1024)
/-- After the exposure the string reads the honest entry in both games. -/
def Exposed : Prop := Fits late 0 0 1 ∧ chance State.point .closed late id = 1 ∧ chance State.entry .closed late id = 1
/-- It compares the queries under the receiver's secret and under the sender's. -/
def both : (toy false).Player None Prop := ⟨Wit.one 1, Wit.first 1, fun _ =>
  .ask (.hash (fun _ => .got ()) ()) fun y => .ask (.hash (fun _ => .sent ()) ()) fun y' => .ret (y = y')⟩
/-- With no string and no advantage, failures alone cover the gap. -/
def Failing : Prop := Fits both 0 0 0 ∧ advantage .closed both () = 0 ∧
  chance State.point .closed both id = 1 / 1024 + 1023 / 1024 / 16 ∧ chance State.entry .closed both id = 1
def Claim : Prop := Guessed ∧ Shown ∧ Exposed ∧ Failing ∧ Fits spread 1 1 0

theorem two_reads {Z Y : Type} [Fintype Y] [Nonempty Y] (a b : Z) : avg (Env.closed.law (aside (V := None) (fun _ : Z => unif Y)
    (.ask (.inr a) fun y => .ask (.inr b) fun y' => .ret ((some y : Option Y) = some y')))) (Textbook.ind id) =
    if a = b then 1 else (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  have law {α : Type} (p : Prog Empty None α) : Env.closed.law p = (lawWith Env.closed.answer p ()).map Prod.fst := PMF.pure_bind _ _
  rw [law]
  split_ifs with e
  · subst e
    simp [aside, Prog.serve, keeps, sample, Law.map_eq, Prog.bind, lawWith, PMF.pure_map, avg_pure, Textbook.ind, pure]
  · have e' : b ≠ a := fun h => e h.symm
    simp only [aside, Prog.serve, keeps, sample, Law.map_eq, Prog.bind, lawWith, PMF.map_bind, PMF.pure_map, avg_bind, avg_pure,
      Function.update_of_ne e', pure]
    have one (y : Y) : ∑' y', unif Y y' * Textbook.ind id (some y = some y') = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
      rw [tsum_eq_single y fun y' h => by simp [Textbook.ind, Ne.symm h]]; simp [Textbook.ind, unif]
    simp only [one]; exact Reset.psum_const _ _
theorem entry_str {K : Type} {M : Box K} (s : M.State) (k x) (v : M.E ⊕ K) (h : ∀ j, s.symbol x j (.str k) = v) :
    s.entry (fun _ => .str k) x = (fun _ => v, x) := Prod.ext (funext h) rfl
theorem chance_of {K Z W : Type} [Fintype W] [Nonempty W] {M : Box K} (e : M.Coins ≃ W) (pt) (A : M.Player None Prop) (x y : W → Z)
    (h : ∀ z : M.Coins, let s := M.deal (fun b => (M.gen (z.1 b)).1) z
      ((A.shadow s.pub).serve (game (RG := None) pt Prop).host s >>= fun r => .ret r.1) =
        .ask (.inr (x (e z))) fun u => .ask (.inr (y (e z))) fun u' => .ret ((some u : Option M.Y) = some u')) :
    chance pt .closed A id = (∑' k, unif W k * if x k = y k then 1 else (Fintype.card M.Y : ℝ≥0∞)⁻¹).toReal := by
  let F (k : W) := Env.closed.law (aside (V := None) (fun _ : Z => unif M.Y)
    (.ask (.inr (x k)) fun u => .ask (.inr (y k)) fun u' => .ret ((some u : Option M.Y) = some u')))
  have run : Env.closed.law ((game pt Prop).run A.shadow ()) = (unif M.Coins).bind fun z => F (e z) := by
    simp only [F, Env.law, Env.closed, Env.fixed, PMF.pure_bind, ← PMF.map_bind]
    exact congrArg _ (congrArg (PMF.bind _) (funext fun z => congrArg (fun p => lawWith _ (aside _ p) _) (h z)))
  rw [chance, Textbook.pr_eq, run, Reprogram.unif_equiv e F, avg_bind]
  simp only [F, two_reads]
theorem chance_eq {b : Bool} {Z : Type} (pt) (A : (toy b).Player None Prop) (x y : Fin 1024 → Z)
    (h : ∀ z : (toy b).Coins, let s := (toy b).deal (fun _ => ()) z
      ((A.shadow s.pub).serve (game (RG := None) pt Prop).host s >>= fun r => .ret r.1) =
        .ask (.inr (x (z.2 ()))) fun u => .ask (.inr (y (z.2 ()))) fun u' => .ret ((some u : Option (Fin 16)) = some u')) :
    chance pt .closed A id = (∑' k, unif (Fin 1024) k * if x k = y k then 1 else 1 / 16).toReal :=
  (chance_of ⟨fun z => z.2 (), fun k => (fun _ => (), fun _ => k), fun _ => rfl, fun _ => rfl⟩ pt A x y h).trans (by simp)
theorem still : Tabled (Env.closed : Env Empty None) fun _ => true := Puncture.tabled_still fun x => x.elim
theorem agree_caps (b k) : (agree b k).Caps strings (Law.Plain (queried fun _ => true) · 1) 0 0 1 :=
  ⟨by simp [strings], fun _ => ⟨by simp [strings], fun _ => trivial⟩⟩
theorem one : mass (Wit.first 1) = 1 := Wit.mass_first (by norm_num)
theorem read_point (b : Bool) : chance State.point .closed (reader b) id =
    (∑' k, unif (Fin 1024) k * if k = (if b then k else 0) then 1 else 1 / 16).toReal := by
  refine (chance_eq _ _ (fun k => ((fun _ => k : Fin 1 → Fin 1024), ())) (fun k => (fun _ => if b then k else 0, ())) fun z => ?_).trans ?_
  · simp [reader, agree, Attacker.shadow, Tree.shadow, Prog.serve, game, host, State.Allows, Prog.bind, bind]; exact ⟨rfl, rfl⟩
  · simp only [Prod.mk.injEq, and_true, funext_iff, forall_const]
theorem read_entry (b : Bool) : chance State.entry .closed (reader b) id = 1 / 16 := by
  refine (chance_eq _ _ (fun _ => ((fun _ => .inl () : Fin 1 → Unit ⊕ Fin 1024), ())) (fun k => (fun _ => .inr (if b then k else 0), ()))
    fun z => ?_).trans ?_
  · simp [reader, agree, Attacker.shadow, Tree.shadow, Prog.serve, game, host, State.Allows, Prog.bind, bind]
    rw [entry_str _ _ _ (.inr (if b then z.2 () else 0)) fun j => by
      dsimp only [State.symbol]; unfold pickOne; rw [dif_neg fun ⟨_, h⟩ => h.1]; rfl]
    exact ⟨rfl, rfl⟩
  · simp only [Prod.mk.injEq, and_true, funext_iff, forall_const, reduceCtorEq, if_false, Reset.psum_const]; norm_num
theorem guessed : Guessed := by
  refine ⟨⟨⟨one, fun _ => agree_caps _ _⟩, still⟩, ?_, read_entry _⟩
  rw [read_point, tsum_fintype, Fin.sum_univ_succ]
  simp [unif, Fin.succ_ne_zero]
  rw [ENNReal.toReal_add (by simp) (by finiteness)]; simp; norm_num
theorem shown : Shown := by
  have f : (toy true).fails = 0 := by simp [fails, pr]
  have tw : (toy true).twins = 0 := by
    have : ∀ z : (toy true).Coins, Distinct ((toy true).deal (fun b => ((toy true).gen (z.1 b)).1) z).pub := fun _ e e' _ => Subsingleton.elim e e'
    simp [twins, this, Textbook.pr]
  have p : chance State.point .closed (reader true) id = 1 := by rw [read_point]; simp
  refine ⟨⟨⟨one, fun _ => agree_caps _ _⟩, still⟩, f, p, read_entry _, fun h => ?_⟩
  have := (h id).1
  rw [p, read_entry, f, tw] at this; norm_num at this
theorem exposed : Exposed := by
  refine ⟨⟨⟨one, fun _ => ⟨by simp [strings], fun _ => agree_caps _ _⟩⟩, still⟩, ?_, ?_⟩
  · refine (chance_eq _ _ (fun k => ((fun _ => k : Fin 1 → Fin 1024), ())) (fun k => (fun _ => k, ())) fun z => ?_).trans (by simp)
    simp [late, agree, Attacker.shadow, Tree.shadow, Prog.serve, game, host, State.Allows, Prog.bind, bind]; exact ⟨rfl, rfl⟩
  · refine (chance_eq _ _ (fun _ => ((fun _ => .inl () : Fin 1 → Unit ⊕ Fin 1024), ())) (fun _ => (fun _ => .inl (), ())) fun z => ?_).trans
      (by simp)
    simp [late, agree, Attacker.shadow, Tree.shadow, Prog.serve, game, host, State.Allows, Prog.bind, bind]
    rw [entry_str _ _ _ (.inl ()) fun j => by
      dsimp only [State.symbol]; unfold pickOne; rw [dif_pos ⟨(), .inl rfl, trivial, rfl⟩]; rfl]
    exact ⟨rfl, rfl⟩
theorem failing : Failing := by
  have m : both.Meets strings (Law.Plain (queried fun _ => true) · 1) 0 0 0 :=
    ⟨one, fun _ => ⟨by simp [strings], fun _ => ⟨by simp [strings], fun _ => trivial⟩⟩⟩
  refine ⟨⟨m, still⟩, ?_, ?_, ?_⟩
  · have w (z k) : worth .closed both z (HoldsAs k ()) (·.Ends ()) Puncture.anyFound = 0 := by
      refine le_antisymm ((val_congr still _ (t' := ⟨.ret (), 0⟩) fun E hE g x => ?_).trans (by simp [Puncture.Term.val, avg])) zero_le
      refine ((at_watch m hE (table_pointwise _) _ _ _ _ _ g x).trans ?_).trans_le zero_le
      simp [both, Puncture.watch, HoldsAs, State.Holds, State.Ends, Puncture.fm_after, Puncture.fm_ret, Puncture.anyFound, Textbook.ind]
    have z (b) : accepts .closed both () b = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 (by
      rw [accepts_eq m still]; simp [found, w])) ENNReal.toReal_nonneg
    rw [advantage_eq, z, z, sub_self]
  · refine (chance_eq _ _ (fun _ => ((fun _ => 0 : Fin 1 → Fin 1024), ())) (fun k => (fun _ => k, ())) fun z => ?_).trans ?_
    · simp [both, Attacker.shadow, Tree.shadow, Prog.serve, game, host, State.Allows, Prog.bind, bind]; exact ⟨rfl, rfl⟩
    · simp only [Prod.mk.injEq, and_true, funext_iff, forall_const]
      rw [tsum_fintype, Fin.sum_univ_succ]
      simp [unif, (Fin.succ_ne_zero _).symm]
      rw [ENNReal.toReal_add (by simp) (by finiteness)]; simp; norm_num
  · refine (chance_eq _ _ (fun _ => ((fun _ => .inl () : Fin 1 → Unit ⊕ Fin 1024), ())) (fun _ => (fun _ => .inl (), ())) fun z => ?_).trans
      (by simp)
    simp [both, Attacker.shadow, Tree.shadow, Prog.serve, game, host, State.Allows, Prog.bind, bind]; exact ⟨rfl, rfl⟩
theorem witnesses : Claim := ⟨guessed, shown, exposed, failing,
  ⟨Wit.mass_first (by norm_num), fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, trivial⟩⟩, still⟩
end Adaptive.Tables.Witness
