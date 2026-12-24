import RimeCapped.Levers.Proof.Any.Front.LabelSim
/-! # Any T of N: the game lies below the direct game, unless labels collide -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {D : Draws G} {α β : Type} {m : ℕ}

namespace Twin
theorem digest (k : PK) (msg : Bytes) : Twin none 0 (digest (Any.Code.hash D) k msg) (digest (Code.hash D) k msg) :=
  (hash _).bind₀ fun _ => (hash _).bind₀ fun _ => pure _
theorem challengeOf (mu : Bytes) (w : Vec 6 (ZMod 16)) :
    Twin none 0 (challengeOf (Any.Code.hash D) mu w) (challengeOf (Code.hash D) mu w) := by
  have := via (D := D) (L := none) (Common.challengeOf Common.call mu w)
  rwa [via_challengeOf', via_challengeOf', funext (via_call _), funext (via_call _)] at this
theorem forged (k : PK) (o : Forgery) (new : Bytes → Bytes → Prop) :
    Twin none 0 (forged (Any.Code.hash D) k o new) (forged (Code.hash D) k o new) := by
  have := via (D := D) (L := none) (RimeCapped.forged Common.call k o new)
  simpa only [RimeCapped.forged, via_bind, via_recompute', via_verify', via_call, via_pure] using this
/-- The cell holds a label. -/
def named : Cell G → Bool | .tag .. | .mask .. => true | _ => false
theorem other {c : Cell G} (hc : named c = false) : Twin none 0 (Any.Code.ask D c) (Code.ask D c) :=
  cell fun X e => by subst e; cases X <;> cases hc
theorem plain {c : Cell G} (hc : named c = false) :
    Twin none 0 (liftM (Any.Code.ask D c) : Any.Step D _).run (liftM (Code.ask D c) : Step D _).run := (other hc).lift
variable (i : Party G) (A : Mat) (g : Dig) (key : Key G)
theorem commit : Twin none 0 (Any.commit D i A g).run (Direct.commit D i A g).run :=
  (sample _).lift.obind₀ fun _ => obind₀ (plain (by rfl)) fun _ => (own _ _).lift.obind₀ fun _ =>
    ((each fun _ => (other (by rfl)).map _).mono (mul_zero _).le).lift.obind₀ fun _ => (need _).obind₀ fun _ =>
      obind₀ (plain (by rfl)) fun _ => obind₀ (plain (by rfl)) fun _ => obind₀ (plain (by rfl)) fun _ => (need _).obind₀ fun _ => (need _).obind₀ fun _ => opure _
theorem «open» (pk b s F S list sums) : Twin none 0 (Any.open D i g pk b s F S list sums).run (Direct.open D i g pk b s F S list sums).run :=
  (test _).obind₀ fun _ => obind₀ (plain (by rfl)) fun _ => obind₀ (plain (by rfl)) fun _ => opure _
theorem refine (s sds es) : Twin none 0 (Any.refine D A g s sds es).run (Direct.refine D A g s sds es).run :=
  ((oeach fun _ => obind₀ (plain (by rfl)) fun _ => (test _).obind₀ fun _ => need _).mono (mul_zero _).le).obind₀ fun _ =>
    ((each fun _ => (need _).obind₀ fun _ => obind₀ (plain (by rfl)) fun _ => (need _).obind₀ fun _ => obind₀ (plain (by rfl)) fun _ => (need _).obind₀ fun _ =>
      opure _).mono (mul_zero _).le).lift.obind₀ fun _ => obind₀ (plain (by rfl)) fun _ => opure _
theorem reveal (k s msg live) : Twin none G.N (Any.reveal D i k s msg live).run (Direct.reveal D i k s msg live).run :=
  (test _).obind₀ fun _ => (digest _ _).lift.obind₀ fun _ => obind₀ (plain (by rfl)) fun _ =>
    ((each fun _ => ite _ (tag _ _ _) ((pure _).mono zero_le_one)).mono (mul_one _).le).lift.obind (m' := 0) fun _ => opure _
theorem sign (s sds tags) : Twin none G.N (Any.sign D i g key s sds tags).run (Direct.sign D i g key s sds tags).run :=
  ((oeach fun _ => obind₀ (plain (by rfl)) fun _ => (test _).obind₀ fun _ => need _).mono (mul_zero _).le).obind₀ fun _ =>
    ((oeach fun _ => oite _ ((tag _ _ _).lift.obind (m' := 0) fun _ => test _) ((opure _).mono zero_le_one)).mono
      (mul_one _).le).odiscard.obind (m' := 0) fun _ =>
    ((each fun _ => (need _).obind₀ fun _ => (need _).obind₀ fun _ => ((each fun _ => challengeOf _ _).mono (mul_zero _).le).lift.obind₀ fun _ =>
      obind₀ (plain (by rfl)) fun _ => (need _).obind₀ fun _ => obind₀ (plain (by rfl)) fun _ => (test _).obind₀ fun _ => opure _).mono (mul_zero _).le).lift
theorem respond (s j r) : Twin none 1 (Any.respond D i key s j r) (Direct.respond D i key s j r) := by
  rw [Any.respond, Direct.respond]
  refine label (m := 0) (.mask s.vw j r.2 r.1.c) fun d => bind₀ (mono (each fun l => ?_) (mul_zero _).le) fun _ => pure _
  exact ite _ (maskAt s.vw j r.2 r.1.c (min i l) (max i l) d) (pure _)
theorem take (s : State G) (h : ℕ) {step : Party G → Session G → Any.Step D (β × State G)} {step' : Party G → Session G → Step D (β × State G)}
    (H : ∀ i u, Twin none m (step i u).run (step' i u).run) : Twin none m (s.take D h step) (Direct.take D s h step') :=
  elim _ ((pure _).mono (Nat.zero_le _)) fun _ _ => (H _ _).map _
theorem answer (a : Rho × Mat) (mv : Move G) (s : State G) :
    Twin none (mv.isOracle.toNat + G.N * (!mv.isOracle).toNat) (Any.answer D a key mv s) (Direct.answer D a key mv s) := by
  have z {α : Type} {d : Any.Code D α} {d' n} (h : Twin none 0 d d') : Twin none n d d' := h.mono (Nat.zero_le _)
  have e : false.toNat + G.N * (!false).toNat = G.N := by simp
  cases mv with
  | hash y => exact z ((hash y).map _)
  | ask c => exact ((ask c).map _).mono le_self_add
  | deal => exact z (pure _)
  | name => exact z (pure _)
  | commit i => exact z (elim _ (pure _) fun _ _ => (commit _ _ _).map _)
  | «open» h F S list sums =>
    rw [Any.answer, Direct.answer]
    refine z (take s h fun i u => ?_)
    cases u
    case committed u => exact (need _).obind₀ fun g => (need _).obind₀ fun _ => («open» i g _ _ u F S list sums).obind₀ fun _ => opure _
    all_goals exact fail
  | refine h sds es =>
    rw [Any.answer, Direct.answer]
    refine z (take s h fun i u => ?_)
    cases u
    case opened u => exact (need _).obind₀ fun g => (refine a.2 g u sds es).obind₀ fun _ => opure _
    all_goals exact fail
  | reveal h msg live =>
    rw [Any.answer, Direct.answer]
    refine mono (take s h fun i u => ?_) e.ge
    cases u
    case refined u => exact (need _).obind₀ fun k => (reveal i (.of a k) u msg live).obind (m' := 0) fun _ => opure _
    all_goals exact fail
  | sign h sds tags =>
    rw [Any.answer, Direct.answer]
    refine mono (take s h fun i u => ?_) e.ge
    cases u
    case revealed u => exact (need _).obind₀ fun g => (sign i g key u sds tags).obind (m' := 0) fun _ => opure _
    all_goals exact fail
  | respond h j =>
    rw [Any.answer, Direct.answer]
    refine mono (take s h fun i u => ?_) e.ge
    cases u
    case flagged u ready =>
      exact (need _).obind₀ fun r => (test _).obind₀ fun _ => ((respond i key u j r).mono i.pos).lift.obind (m' := 0) fun _ => opure _
    all_goals exact fail
  | expire h => rw [Any.answer, Direct.answer]; exact z (map (take s h fun _ _ => fail) _)
theorem whole (a : Rho × Mat) (w : Win) (p : Prog (Move G) (Move.Reply D) Forgery) {q n : ℕ} (hq : Law.Calls Move.isOracle p q)
    (hn : Law.Calls (!·.isOracle) p n) (s : State G) : Twin none (q + G.N * n) (p.serve (Any.answer D a key) s >>= fun r => judge₀ D a w r.1 r.2)
      (p.serve (Direct.answer D a key) s >>= fun r => judge D a w r.1 r.2) := by
  induction p generalizing q n s with
  | ret o => exact (elim _ (pure _) fun _ _ => forged _ _ _).mono (Nat.zero_le _)
  | draw l k ih => exact draw l fun v hv => ih v (hq v hv) (hn v hv) s
  | ask mv k ih =>
    have h1 := hq.1; have h2 := hn.1
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + (!mv.isOracle).toNat := ⟨n - _, (Nat.sub_add_cancel h2).symm⟩
    simp only [Prog.ask_eq, serve_seq, serve_call, bind_assoc]
    refine ((answer key a mv s).bind fun r => ih r.1 (hq.2 r.1) (hn.2 r.1) r.2).mono ?_
    simp only [Nat.add_sub_cancel, Nat.mul_add]; omega
end Twin

theorem labels : Labels := fun G D a key w p q n hq hn =>
  (Twin.whole key a w p hq hn first 0 _ _ near_start nofun _ _ (fun _ => ind_le_one _) (Nice.const ind) fun _ _ _ _ _ => le_rfl).trans
    (add_le_add_right (span_le _) _)
end RimeCapped.Levers.Any.Middle
