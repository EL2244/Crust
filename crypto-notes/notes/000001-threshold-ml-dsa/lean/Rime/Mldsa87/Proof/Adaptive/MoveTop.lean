import Common.Hops.Proof.On
import Common.Hops.Proof.Table
import Rime.Mldsa87.Proof.Adaptive.MoveFinal
import Rime.Mldsa87.Proof.Game.MovePass
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (cs : Finset (Fin ρ.n) × Fin ρ.n)

section
variable {Q Q' Z Z' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
theorem serve_ren {e : Q → Q'} {back : (x : Q) → R' (e x) → R x} (rn : (z : Z) → Prog Z' V' (V z)) (f : α → β) (φ : σ → τ)
    {H : (x : Q) → σ → Prog Z V (R x × σ)} {H' : (x : Q') → τ → Prog Z' V' (R' x × τ)}
    (same : ∀ x s, (fun r : R' (e x) × τ => (back x r.1, r.2)) <$> H' (e x) (φ s) = (fun r : R x × σ => (r.1, φ r.2)) <$> (H x s).via rn)
    (p : Prog Q R α) (s : σ) :
    (f <$> p.via fun x => .ask (e x) fun r => .ret (back x r)).serve H' (φ s) = (fun r => (f r.1, φ r.2)) <$> (p.serve H s).via rn := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    let K (r : R x × τ) := (f <$> (k r.1).via fun x => .ask (e x) fun r => .ret (back x r)).serve H' r.2
    have a : ((fun r => (back x r.1, r.2)) <$> H' (e x) (φ s)) >>= K = H' (e x) (φ s) >>= fun r => K (back x r.1, r.2) :=
      bind_map_left ..
    refine a.symm.trans ?_
    rw [same, bind_map_left]
    refine (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans ?_
    show _ = _ <$> ((H x s) >>= fun r => (k r.1).serve H r.2).via rn
    rw [Hop.via_bind]
    exact (pm_bind _ _ _).symm
theorem play_named {I Q' α' σ τ : Type} {R' : Q' → Type} (rn : (z : Z) → Prog Z' V' (V z)) (e : Q → Q')
    (back : (y : Q) → R' (e y) → R y) (mo : α → α') (φ : σ → τ)
    (f : Prog Z V (I × σ)) (h : (y : Q) → σ → Prog Z V (R y × σ)) (l : α → σ → Prog Z V Bool)
    (f' : Prog Z' V' (I × τ)) (h' : (y : Q') → τ → Prog Z' V' (R' y × τ)) (l' : α' → τ → Prog Z' V' Bool)
    (hf : f' = (fun r => (r.1, φ r.2)) <$> f.via rn)
    (hh : ∀ y s, (fun r : R' (e y) × τ => (back y r.1, r.2)) <$> h' (e y) (φ s) =
      (fun r : R y × σ => (r.1, φ r.2)) <$> (h y s).via rn)
    (hl : ∀ a s, l' (mo a) (φ s) = (l a s).via rn) (A : I → Prog Q R α) :
    play f' h' l' (fun i => mo <$> (A i).via fun y => .ask (e y) fun r => .ret (back y r)) = (play f h l A).via rn := by
  rw [via_play]
  unfold play
  rw [hf, bind_map_left]
  refine congrArg _ (funext fun y => ?_)
  rw [serve_ren rn mo φ hh, bind_map_left, Hop.via_serve]
  exact congrArg _ (funext fun r => hl r.1 r.2)
end

theorem mvOra_back (z : Ora (signer ρ W)) : mvOra (W := recast W cs) (W.C, W.h) (mvOra cs z) = z := by
  rcases z with x | r | x | y
  · cases x <;> first | rfl | (rename_i u; cases u <;> rfl)
  · rfl
  · cases x <;> rfl
  · rfl
theorem mvOra_inj : Injective (mvOra (W := W) cs) := fun a b e => by
  have h := congrArg (mvOra (W := recast W cs) (W.C, W.h)) e
  rwa [mvOra_back, mvOra_back] at h
theorem law_mv (z : Ora (signer ρ W)) : (Ora.law (mvOra cs z)).map (backOra cs z) = Ora.law z := by
  rcases z with x | r | x | y
  · cases x <;> first | exact PMF.map_id _ | (rename_i u; cases u <;> exact PMF.map_id _)
  · exact PMF.map_id _
  · cases x <;> exact PMF.map_id _
  · exact PMF.map_id _

variable (x : Tests)
theorem opening_typed : (opening (W := recast W cs)).via (typed (signer ρ (recast W cs))).text =
    (fun r => (r.1, mvAState cs r.2)) <$> ((opening (W := W)).via (typed (signer ρ W)).text).via (ren cs) := by
  show (opening (W := recast W cs)).via (fun z => call z) =
    (fun r => (r.1, mvAState cs r.2)) <$> ((opening (W := W)).via (fun z => call z)).via (ren cs)
  rw [via_call_self, via_call_self, opening_up]
theorem host_up (y : (typed (signer ρ W)).O ⊕ Act ρ W) (s : State ρ W) :
    (fun r => (backCall cs y r.1, r.2)) <$> host (typed (signer ρ (recast W cs))) x (mvCall cs y) (mvAState cs s) =
    (fun r => (r.1, mvAState cs r.2)) <$> (host (typed (signer ρ W)) x y s).via (ren cs) := by
  rcases y with z | y
  · rfl
  · show _ <$> (answer x (mvAct cs y) (mvAState cs s)).via (fun z => call z) = _ <$> ((answer x y s).via (fun z => call z)).via (ren cs)
    rw [via_call_self, via_call_self]
    exact answer_up cs x y s
theorem last_up (E : State ρ (recast W cs) → Dig → Bytes → Bytes → Prop) (f : Output ρ W) (s : State ρ W) :
    (judge (E (mvAState cs s)) (mvOut cs f) (mvAState cs s).1).via (typed (signer ρ (recast W cs))).text =
    ((judge (E (mvAState cs s)) f s.1).via (typed (signer ρ W)).text).via (ren cs) := by
  show (judge (E (mvAState cs s)) (mvOut cs f) (mvState cs s.1)).via (fun z => call z) =
    ((judge (E (mvAState cs s)) f s.1).via (fun z => call z)).via (ren cs)
  rw [via_call_self, via_call_self, judge_up]
theorem judged_move (E : State ρ (recast W cs) → Dig → Bytes → Bytes → Prop) (A : Player (typed (signer ρ W)) (Output ρ W)) :
    (judged (typed (signer ρ (recast W cs))) x E).chance (move cs A) =
      (judged (typed (signer ρ W)) x fun s => E (mvAState cs s)).chance A := by
  have e := play_named (ren cs) (mvCall cs) (backCall cs) (mvOut cs) (mvAState cs) _ _
    (fun f s => (judge (E (mvAState cs s)) f s.1).via (typed (signer ρ W)).text) _ _
    (fun f s => (judge (E s) f s.1).via (typed (signer ρ (recast W cs))).text) (opening_typed cs) (host_up cs x) (last_up cs E) A
  unfold judged
  rw [chance_on, chance_on]
  refine (congrArg (fun p => (lazy (typed (signer ρ (recast W cs))).ν p (fun _ => none) true).toReal) e).trans ?_
  exact congrArg ENNReal.toReal (congrArg (· true)
    (Moment.tables.1 _ _ _ _ _ _ _ (mvOra cs) (backOra cs) _ (mvOra_inj cs) (law_mv cs)))

theorem named_calls {I Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (e : Q → Q') (back : (x : Q) → R' (e x) → R x) (f : α → β)
    {o : Q → Bool} {o' : Q' → Bool} (same : ∀ x, o' (e x) = o x) (A : I → Prog Q R α) (q : ℕ) (h : ∀ i, Law.Calls o (A i) q) (i : I) :
    Law.Calls o' (f <$> (A i).via fun x => .ask (e x) fun r => .ret (back x r)) q := by
  have g (p : Prog Q R α) : ∀ n, Law.Calls o p n → Law.Calls o' (f <$> p.via fun x => .ask (e x) fun r => .ret (back x r)) n := by
    induction p with
    | ret x => exact fun _ _ => trivial
    | draw l k ih => exact fun n c y hy => ih y n (c y hy)
    | ask x k ih =>
      intro n c
      show (o' (e x)).toNat ≤ n ∧ ∀ r, Law.Calls _ _ (n - (o' (e x)).toNat)
      rw [same]; exact ⟨c.1, fun r => ih _ _ (c.2 _)⟩
  exact g _ _ (h i)
theorem left_mv (y : (typed (signer ρ W)).O ⊕ Act ρ W) : (mvCall cs y).isLeft = y.isLeft := by cases y <;> rfl
theorem move_bounds (A : Player (typed (signer ρ W)) (Output ρ W)) (v : Gains) (hv : v.Bounds Sum.isLeft A) :
    v.Bounds Sum.isLeft (move cs A) :=
  Moves.named_bounds (mvCall cs) (backCall cs) (mvOut cs) (left_mv cs) A v hv
theorem move_sends (A : Player (typed (signer ρ W)) (Output ρ W)) (N : ℕ) (hN : Sends Sum.isLeft A N) :
    Sends Sum.isLeft (move cs A) N :=
  Moves.named_sends (mvCall cs) (backCall cs) (mvOut cs) (left_mv cs) A N hN
theorem move_calls (A : Player (typed (signer ρ W)) (Output ρ W)) (q : ℕ) (h : ∀ i, Law.Calls Sum.isLeft (A i) q) :
    ∀ i, Law.Calls Sum.isLeft (move cs A i) q :=
  named_calls (mvCall cs) (backCall cs) (mvOut cs) (left_mv cs) A q h
section
variable {O : Type} {Rep : O → Type} (A : Keys ρ W → Prog (O ⊕ Act ρ W) (Two Rep (Act.Reply (ρ := ρ) (W := W))) (Output ρ W))
theorem left_carry (y : O ⊕ Act ρ W) : (carryCall cs y).isLeft = y.isLeft := by cases y <;> rfl
theorem carry_bounds (v : Gains) (hv : v.Bounds Sum.isLeft A) : v.Bounds Sum.isLeft (carry cs A) :=
  Moves.named_bounds (carryCall cs) (carryBack cs) (mvOut cs) (left_carry cs) A v hv
theorem carry_sends (N : ℕ) (hN : Sends Sum.isLeft A N) : Sends Sum.isLeft (carry cs A) N :=
  Moves.named_sends (carryCall cs) (carryBack cs) (mvOut cs) (left_carry cs) A N hN
theorem carry_calls (q : ℕ) (h : ∀ i, Law.Calls Sum.isLeft (A i) q) : ∀ i, Law.Calls Sum.isLeft (carry cs A i) q :=
  named_calls (carryCall cs) (carryBack cs) (mvOut cs) (left_carry cs) A q h
end
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
