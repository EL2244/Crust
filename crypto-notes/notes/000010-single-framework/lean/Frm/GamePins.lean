import Frm.SelGame
import Frm.ConWitWin
import Frm.ArrRowsSeed
/-! Short statements that fix the games and budgets on the right side of the bounds, from both sides. -/
namespace Frm.Pin
open Skel Skel.Prog Skel.Dist Comp Classical
variable {K X Pt Pb Pp In Out Sg HX HY Q A Q' A' α τ σ : Type}

/-- The probability that the program returns true on a fresh random oracle. -/
noncomputable def wins (uY : List HY) (T : Prog HX HY Bool) : Rat := (T.out ⟨Table HX HY, .pure [], lazy uY⟩).Pr id
/-- The value G is 0 wherever the state of the wrapper has the property I. -/
def Zero (I : τ → Prop) (G : (α × τ) × σ → Rat) : Prop := ∀ r, I r.1.2 → G r = 0
theorem via_keeps {impl : τ → Q → Prog Q' A' (A × τ)} {st : Step σ Q' A'} {I : τ → Prop}
    (h : ∀ t q s (G : (A × τ) × σ → Rat), I t → Zero I G → ((impl t q).run st s).E G = 0) (T : Prog Q A α) {G} (hG : Zero I G) :
    ∀ t s, I t → ((T.via impl t).run st s).E G = 0 := by
  induction T with
  | ret x => exact fun t s i => (E_ret ..).trans (hG _ i)
  | ask q k ih => exact fun t s i => (E_run_bind ..).trans (h t q s _ i fun r j => ih _ _ _ j)
  | coin d k ih => exact fun t s i => (E_coin ..).trans ((E_congr _ fun b => ih b t s i).trans (E_zero _))
theorem via_map (impl : τ → Q → Prog Q' A' (A × τ)) {β : Type} (f : α → β) (T : Prog Q A α) (st : Step σ Q' A') (G) : ∀ t s,
    (((T.map f).via impl t).run st s).E G = ((T.via impl t).run st s).E fun r => G ((f r.1.1, r.1.2), r.2) := by
  induction T with
  | ret x => intro t s; simp only [Prog.map, Prog.bind, via, E_ret]
  | ask q k ih => intro t s; simp only [via, E_run_bind]; exact (E_run_bind ..).trans (E_congr _ fun r => ih _ _ _)
  | coin d k ih => intro t s; simp only [via, E_coin]; exact (E_coin ..).trans (E_congr _ fun b => ih b t s)
theorem map_zero {st : Step σ Q A} {β : Type} (T : Prog Q A α) (f : α → β) (s) {G : β × σ → Rat} (h : ∀ x s, G (f x, s) = 0) :
    ((T.map f).run st s).E G = 0 := (E_run_map ..).trans ((E_congr _ fun _ => h _ _).trans (E_zero _))

section cma
variable (F : Alg K Pb In Out HX HY) (vf : Pb → In → Out → Prog HX HY Bool) (uY : List HY)
/-- **EUF-CMA with one call of H and one call of the signer.** The adversary gets the public key, the value of H and the output
of the algorithm with the key. It loses on the message that it asked for, and else the verifier decides under the public key. -/
theorem cma_one (x : HX) (m : In) (g : Pb → HY ⊕ Out → HY ⊕ Out → In × Out) :
    cma F vf uY (fun p => .ask (.inl x) fun a => .ask (.inr m) fun b => .ret (g p a b)) =
      F.gen.E fun k => wins uY (.ask x fun y => (F.eval k m).bind fun o =>
        let r := g (F.pub k) (.inl y) (.inr o)
        if r.1 = m then .ret false else vf (F.pub k) r.1 r.2) := by
  refine E_congr _ fun k => ?_
  simp only [wins, Pr, E_out, E_pure, via, E_run_bind, E_run_map, E_call, E_ask, E_ret, List.mem_singleton]
/-- **A message that was asked for never wins**, whatever the adversary does after the call. -/
theorem cma_asked (m : In) (B : Pb → HY ⊕ Out → Prog (HX ⊕ In) (HY ⊕ Out) Out) :
    cma F vf uY (fun p => .ask (.inr m) fun a => (B p a).map (m, ·)) = 0 := by
  refine (E_congr _ fun k => ?_).trans (E_zero _)
  simp only [Pr, E_out, E_pure, via, E_run_bind, E_run_map, via_map]
  refine (E_congr _ fun r => via_keeps (I := (m ∈ ·)) (fun t q s G i z => ?_) _ (fun r i => ?_) _ _ List.mem_cons_self).trans (E_zero _)
  · cases q
    · exact map_zero _ _ _ fun _ _ => z _ i
    · exact map_zero _ _ _ fun _ _ => z _ (List.mem_cons_of_mem _ i)
  · rw [if_pos i]; exact E_ret ..
/-- **A scheme whose signature on m verifies on another message is forged** with one call. -/
theorem cma_won {m m' : In} (h : m' ≠ m) (s : K → Out) (he : ∀ k, F.gen.Supp k → F.eval k m = .ret (s k))
    (hv : ∀ k, F.gen.Supp k → vf (F.pub k) m' (s k) = .ret true) :
    cma F vf uY (fun _ => .ask (.inr m) fun a => match a with | .inr o => .ret (m', o) | _ => Prog.fail) = F.gen.mass := by
  refine E_congr_supp fun k hk => ?_
  simp [Pr, E_out, E_pure, via, he k hk, Prog.map, Prog.bind, h, hv k hk, E_ret, ind]
end cma

section pre
open Frm.Pre
variable (F : Two X Pb Pp In Out HX HY) (vf : Pb → In → Sg → Prog HX HY Bool) (uY : List HY)
/-- **The game with presignatures on one name j.** Fin before Pre, a second Pre and a second Fin get no answer and record
nothing. Pre shows the public part, and Fin finishes the same state with the key and records the message. -/
theorem preEuf_one (j : Nat) (m₀ m m₂ : In) (g : Pb → List (GA Pp Out HY) → In × Sg) :
    preEuf F vf uY (fun p => .ask (.inr (.inr (j, m₀))) fun a => .ask (.inr (.inl j)) fun b => .ask (.inr (.inl j)) fun c =>
        .ask (.inr (.inr (j, m))) fun d => .ask (.inr (.inr (j, m₂))) fun e => .ret (g p [a, b, c, d, e])) =
      F.gen.E fun k => wins uY (.coin (F.pre (F.leaf j k)) fun z => (F.fin k z.1 z.2 m).bind fun o =>
        let r := g (F.pub k) [.inr (.inr none), .inr (.inl (some z.1)), .inr (.inl none), .inr (.inr (some o)), .inr (.inr none)]
        if r.1 = m then .ret false else vf (F.pub k) r.1 r.2) := by
  refine E_congr _ fun k => ?_
  simp only [wins, Pr, E_out, E_pure, via, oracles, put, E_run_bind, E_run_map, E_coin, E_ret, if_true, List.mem_singleton,
    List.not_mem_nil, not_false_eq_true, reduceCtorEq, if_false, not_true_eq_false]
/-- **A message on which a presignature was finished never wins**, whatever the adversary does after the call. -/
theorem preEuf_asked (j : Nat) (m : In) (B : Pb → GA Pp Out HY → GA Pp Out HY → Prog (GQ In HX) (GA Pp Out HY) Sg) :
    preEuf F vf uY (fun p => .ask (.inr (.inl j)) fun a => .ask (.inr (.inr (j, m))) fun b => (B p a b).map (m, ·)) = 0 := by
  refine (E_congr _ fun k => ?_).trans (E_zero _)
  simp only [Pr, E_out, E_pure, via, E_run_bind, via_map]
  simp only [oracles, put, E_run_map, E_coin, E_ret, if_true, List.not_mem_nil, not_false_eq_true]
  refine (E_congr _ fun z => (E_congr _ fun r => via_keeps (impl := oracles F k) (I := fun t => m ∈ t.2.2) (fun t q s G i z => ?_) _
    (fun r i => ?_) _ _ List.mem_cons_self).trans (E_zero _)).trans (E_zero _)
  · rcases q with x | j | ⟨j, m'⟩ <;> simp only [oracles]
    · exact map_zero _ _ _ fun _ _ => z _ i
    · split
      · exact (E_coin ..).trans ((E_congr _ fun _ => (E_ret ..).trans (z _ i)).trans (E_zero _))
      · exact (E_ret ..).trans (z _ i)
    · split
      · split
        · exact map_zero _ _ _ fun _ _ => z _ (List.mem_cons_of_mem _ i)
        · exact (E_ret ..).trans (z _ i)
      · exact (E_ret ..).trans (z _ i)
  · rw [if_pos i]; exact E_ret ..
end pre

section lms
open Frm.Pre Frm.Pre.Lms
variable {h p w : Nat} {V : Type} (L : Lms h p w V In HX HY) (ver : Ver h p V In HX HY) (uY : List HY)
/-- **The stateful game on one leaf j.** A leaf beyond the tree and a second call on j get no answer and record nothing. The
first call on j signs with the seeds and a fresh randomizer and records the message. -/
theorem euf_one {j j' : Nat} (hj : j < 2 ^ h) (hj' : ¬ j' < 2 ^ h) (m₀ m m₂ : In) (g : V → List (SR h p V HY) → In × LSig h p V) :
    L.euf ver uY (fun pk => .ask (.inr (j', m₀)) fun a => .ask (.inr (j, m)) fun b => .ask (.inr (j, m₂)) fun c => .ret (g pk [a, b, c])) =
      L.seeds.E fun x => wins uY (.coin L.rand fun α => (L.sign x j α m).bind fun s =>
        let r := g (L.root x) [.inr none, .inr (some s), .inr none]
        if r.1 = m then .ret false else ver (L.root x) r.1 r.2) := by
  refine E_congr _ fun x => ?_
  simp only [wins, Pr, E_out, E_pure, via, signer, hj, hj', E_run_bind, E_run_map, E_coin, E_ret, if_true, List.mem_singleton,
    List.not_mem_nil, not_false_eq_true, if_false, not_true_eq_false, and_self, and_false, false_and]
/-- **A message that a leaf signed never wins**, whatever the adversary does after the call. -/
theorem euf_asked {j : Nat} (hj : j < 2 ^ h) (m : In) (B : V → SR h p V HY → Prog (SQ In HX) (SR h p V HY) (LSig h p V)) :
    L.euf ver uY (fun pk => .ask (.inr (j, m)) fun a => (B pk a).map (m, ·)) = 0 := by
  refine (E_congr _ fun x => ?_).trans (E_zero _)
  simp only [Pr, E_out, E_pure, via, E_run_bind, via_map]
  simp only [signer, hj, E_run_map, E_coin, List.not_mem_nil, not_false_eq_true, and_self, if_true]
  refine (E_congr _ fun z => (E_congr _ fun r => via_keeps (impl := L.signer x) (I := fun t => m ∈ t.2) (fun t q s G i z => ?_) _
    (fun r i => ?_) _ _ List.mem_cons_self).trans (E_zero _)).trans (E_zero _)
  · rcases q with x | ⟨j, m'⟩ <;> simp only [signer]
    · exact map_zero _ _ _ fun _ _ => z _ i
    · split
      · exact (E_coin ..).trans ((E_congr _ fun _ => map_zero _ _ _ fun _ _ => z _ (List.mem_cons_of_mem _ i)).trans (E_zero _))
      · exact (E_ret ..).trans (z _ i)
  · rw [if_pos i]; exact E_ret ..
end lms

section forge
variable (P : Pol Pt) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool)
/-- **An accepted message never wins**: on any system, whatever the adversary does after an approval that makes m accepted. -/
theorem forge_signed {C : Type} (R : Res (SH Pt In HX) (SB Pb HY) A C) (x : Appr Pt In) (m : In) (hs : P.Signed once [x] m)
    (T : SB Pb HY ⊕ C → Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) (Pt × Out)) :
    forge P once vf R (.ask (.inl (.approve x)) fun a => (T a).map fun r => (r.1, m, r.2)) = 0 := by
  simp only [forge, game, Pr, E_out, via, E_run_bind, via_map, note, E_ask, E_ret]
  refine (E_congr _ fun s => (E_congr _ fun r => via_keeps (impl := note) (I := fun l => P.Signed once l m) (fun t q s G i z => ?_) _
    (fun r i => ?_) _ _ hs).trans (E_zero _)).trans (E_zero _)
  · refine (E_ask ..).trans ((E_congr _ fun _ => (E_ret ..).trans (z _ ?_)).trans (E_zero _))
    dsimp only; split
    · exact Std.signed_cons i _
    · exact i
  · refine (E_congr _ fun a => ?_).trans (E_zero _)
    split
    · rw [if_pos i]; exact E_ret ..
    · exact E_ret ..
variable (F : Alg K Pb In Out HX HY) (uY : List HY)
theorem run_viaHash (T : Prog HX HY Bool) (k l gv) (G : Bool → Rat) : ∀ t,
    ((viaHash T).run (F.res P once uY).sys.step (k, t, l, gv)).E (fun r => G r.1) = (T.run (lazy uY) t).E fun r => G r.1 := by
  induction T with
  | ret b => intro t; exact (E_ret ..).trans (by simp only [E_ret])
  | ask x c ih => intro t; simp only [viaHash, E_ask, Alg.res, E_map]; exact E_congr _ fun r => ih _ _
  | coin d c ih => intro t; simp only [E_coin]; exact (E_coin ..).trans (E_congr _ fun b => ih b t)
/-- **Forgery against the single-party scheme, with one approval and one call.** The party j gets the key and the approval x makes
m accepted. The adversary loses if the party it names has no key or its message is accepted, and else the verifier decides under
the public key. -/
theorem forge_one (i j : Pt) (x : Appr Pt In) (m : In) (hs : P.Signed once [x] m) (g : FC Pt Pb In Out HY → In × Out) :
    forge P once vf (F.res P once uY) (.ask (.inr (.give j)) fun _ => .ask (.inl (.approve x)) fun _ => .ask (.inr (.eval m)) fun a =>
        .ret (i, match a with | .inr c => g c | _ => g .unit)) =
      F.gen.E fun k => wins uY ((F.eval k m).bind fun o => let r := g (.out o)
        if i ≠ j ∨ P.Signed once [x] r.1 then .ret false else vf (F.pub k) r.1 r.2) := by
  simp only [forge, game, wins, Pr, E_out, via, E_run_bind, note, E_ask, E_ret, Alg.res, E_map, E_pure, hs, if_true, List.mem_singleton]
  refine E_congr _ fun k => E_congr _ fun r => ?_
  by_cases e : i = j
  · by_cases s : P.Signed once [x] (g (.out r.1)).1
    · simp only [e, s, if_true, or_true, E_ret]
    · simp only [e, s, if_true, if_false, ne_eq, not_true_eq_false, or_self]
      exact run_viaHash P once F uY _ k [x] [j] (fun b => ind (id b)) _
  · simp only [e, if_false, ne_eq, not_false_eq_true, true_or, if_true, E_ret]
end forge

/-- Three parties in one allowed set, of which party 0 is corrupt, and quorums of two. -/
def three : Pol Nat := ⟨fun i => i == 0, (· = [0, 1, 2])⟩
def twos : Late.Par Nat := ⟨fun _ _ => True, Quo.atLeast 2, fun _ => false, false⟩
/-- **What is accepted.** The approval of the corrupt party accepts nothing. One honest approval accepts on reusable slots and
under quorums of two, and does not on one-time slots, where both honest approvals do. -/
theorem signed_cases : (∀ once, ¬ three.Signed once [(0, (), none)] () ∧ ¬ (Late.quorumPol three twos).Signed once [(0, (), none)] ()) ∧
    three.Signed false [(1, (), none)] () ∧ (Late.quorumPol three twos).Signed true [(1, (), none)] () ∧
    ¬ three.Signed true [(1, (), none)] () ∧ three.Signed true [(1, (), none), (2, (), none)] () := by
  have no : ∀ (P : Pol Nat) once, P.cor 0 = true → (∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) → ¬ P.Signed once [(0, (), none)] () := by
    rintro P once c h ⟨W, o, g⟩
    have : ∀ i, P.cor i = false → ¬ Approved [((0 : Nat), (), none)] i W () := fun i k a => by
      have : i = 0 := by rcases a with a | a <;> exact congrArg Prod.fst (List.mem_singleton.1 a)
      rw [this, c] at k; cases k
    cases once
    · obtain ⟨i, _, k, a⟩ := g; exact this i k a
    · obtain ⟨i, a, k⟩ := h W o; exact this i k (g i a k)
  have h : ∀ W, three.ok W → ∃ i ∈ W, three.cor i = false := fun W o => ⟨1, by rw [show W = [0, 1, 2] from o]; simp, rfl⟩
  refine ⟨fun once => ⟨no _ _ rfl h, no _ _ rfl (Late.quorumPol_honest _ _ h)⟩, ⟨_, rfl, 1, by simp, rfl, .inl (by simp)⟩,
    ⟨[0, 1], .inr ⟨_, rfl, ⟨by simp, by simp, by simp⟩, by simp, 1, by simp, rfl⟩, fun i a c => ?_⟩, ?_, ⟨_, rfl, fun i a c => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at a
    rcases a with rfl | rfl
    · cases c
    · exact .inl (by simp)
  · rintro ⟨W, o, g⟩
    cases (show W = [0, 1, 2] from o)
    simpa [Approved] using g 2 (by simp) rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at a
    rcases a with rfl | rfl | rfl
    · cases c
    · exact .inl (by simp)
    · exact .inl (by simp)

section ko
open Lean.Grind Frm.Sig
open Frm.Mod (smul)
variable {Y : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) {uY : List HY}
/-- Sign with the nonce 0 and the key inv y. -/
def byInverse (inv : Y → X) (m : In) (y : Y) : Prog HX HY (In × Y × X) :=
  .ask (S.enc y 0 m) fun h => .ret (m, 0, smul (S.chal h) (inv y))
/-- **Who inverts φ wins the key-only game** with one call of H. -/
theorem ko_inverse (hY : uY ≠ []) {inv : Y → X} (hi : ∀ x, S.φ (inv (S.φ x)) = S.φ x) (m : In) :
    ko S uY (byInverse S inv m) = S.gen.mass := by
  refine E_congr _ fun x => ?_
  simp only [Pr, E_out, byInverse, Prog.bind, Sigma.vf, E_ask, E_ret, E_pure, id]
  exact Con.E_twice hY _ (fun h h' => ind (decide (S.φ (smul (S.chal h) (inv (S.φ x))) = 0 + smul (S.chal h') (S.φ x)))) fun h => by
    rw [Con.phi_scale, hi]; simp [ind]
/-- **A forger of any power that does not call H wins the key-only game with probability at most p**, if a pair (R, z) fits a
fresh challenge with probability at most p. -/
theorem ko_blind {p : Rat} (hp : 0 ≤ p)
    (h : ∀ x, S.gen.Supp x → ∀ r z, (unif uY).Pr (fun c => decide (S.φ z = r + smul (S.chal c) (S.φ x))) ≤ p)
    (B : Y → Prog HX HY (In × Y × X)) (hB : ∀ y, Budget (fun _ => 1) (B y) 0) : ko S uY B ≤ p := by
  refine E_le_const _ hp fun x hx => ?_
  simp only [Pr, E_out, E_pure, E_run_bind, id]
  have hb := hB (S.φ x)
  generalize B (S.φ x) = T at hb
  induction T with
  | ret o =>
    simp only [E_ret, Sigma.vf, E_ask]
    rw [E_lazy_none rfl]; exact h x hx _ _
  | ask q k _ => exact absurd hb.1 (by simp)
  | coin d k ih => rw [E_coin]; exact E_le_const _ hp fun b s => ih b (hb b s)
end ko

/-- Make the calls of the list in turn. -/
def calls : List Q → Prog Q A Unit
  | [] => .ret ()
  | q :: l => .ask q fun _ => calls l
/-- **A budget counts the sum of the costs**, also after a coin that may lead to the calls. -/
theorem budget_calls [Nonempty A] (c : Q → Nat) (l : List Q) (n : Nat) {d : Dist Bool} (hd : d.Supp true) :
    (Budget c (calls l : Prog Q A Unit) n ↔ (l.map c).sum ≤ n) ∧
    (Budget c (.coin d fun b => if b then (calls l : Prog Q A Unit) else .ret ()) n ↔ (l.map c).sum ≤ n) := by
  have a : Budget c (calls l : Prog Q A Unit) n ↔ (l.map c).sum ≤ n := by
    induction l generalizing n with
    | nil => exact ⟨fun _ => Nat.zero_le _, fun _ => trivial⟩
    | cons q l ih => simp only [calls, Budget, ih, forall_const, List.map_cons, List.sum_cons]; omega
  exact ⟨a, fun h => a.1 (h true hd), fun h b _ => by cases b; trivial; exact a.2 h⟩
/-- **Two call counts**: on an activation, a call at the MPC layer, a call of H by the adversary, an honest call of
H and an approval, the first count is 3 and the second is 1. -/
theorem seed_counts {N M : Type} [Nonempty A] (a : N) (b : M) (x : HX) (y : Appr Pt In) (n : Nat) :
    let T : Prog (SH Pt In HX ⊕ (N ⊕ (M ⊕ HX))) A Unit :=
      calls [.inr (.inl a), .inr (.inr (.inl b)), .inr (.inr (.inr x)), .inl (.hash x), .inl (.approve y)]
    (Budget (Arr.hashes (Arr.tri 1 1)) T n ↔ 3 ≤ n) ∧ (Budget (Sum.elim (fun _ => 0) (Arr.tri 1 0)) T n ↔ 1 ≤ n) :=
  have s : (Dist.pure true).Supp true := ⟨1, List.mem_singleton.2 rfl, by decide⟩
  ⟨(budget_calls _ _ n s).1, (budget_calls _ _ n s).1⟩

end Frm.Pin
