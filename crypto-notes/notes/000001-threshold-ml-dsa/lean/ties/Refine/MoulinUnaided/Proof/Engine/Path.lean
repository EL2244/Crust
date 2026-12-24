import Refine.MoulinUnaided.Statement.EnginePath
import Refine.MoulinUnaided.Proof.Engine.Model
import Refine.MoulinUnaided.Proof.Engine.Draws
import Refine.MoulinUnaided.Proof.Engine.Back
/-! # A run of the steps is a run of the model's party -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Finset Common _root_.Moulin.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed)
open _root_.Moulin (Fp)
variable {G : Setup} {α β : Type} {A : Rule}
set_option maxRecDepth 4000

/-- The reply r holds the elements y, and returns the party's own entries of the message m (C2). -/
def Returns (j : Party G) (n : ℕ) (y : Field G → O) (m : Sent G) (r : Got G) : Prop :=
  r.body.ring = y ∧ ∀ f : Field G, f.step = n → f.Of j → y f = m.body.ring f
theorem PathBy.bind {p : PartyProg G α} {f : α → PartyProg G β} {t t' a b} (h : PathBy A p t a) (h' : PathBy A (f a) t' b) :
    PathBy A (p >>= f) (t ++ t') b := by
  induction h with
  | ret a => exact h'
  | coin i c _ ih => exact .coin i c (ih h')
  | draw z c _ ih => exact .draw z c (ih h')
  | send r _ ih => exact .send r (ih h')
/-- The rule leaves large coins free. -/
class Frees (A : Rule) : Prop where free : ∀ n z, 2 ^ 1000 ≤ n → A.coin n z
instance : Frees ⟨fun _ _ => True, fun _ _ => True⟩ := ⟨fun _ _ _ => trivial⟩
instance {H keys} : Frees (Sampled H keys) := ⟨fun _ _ h => .inl h⟩
theorem card_pow {i : Fintype α} {n} {f : α → Fin n → Fp} (onto : Function.Surjective f) : 2 ^ n ≤ Fintype.card α - 1 + 1 := by
  have := Fintype.card_le_of_surjective f onto
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at this
  exact ((Nat.pow_le_pow_left (by norm_num) n).trans this).trans (by omega)
theorem card_ge {i : Fintype α} {f : α → Fin 1000 → Fp} (onto : Function.Surjective f) : 2 ^ 1000 ≤ Fintype.card α - 1 + 1 :=
  card_pow onto
theorem PathBy.path {p : PartyProg G α} {t a} (h : PathBy A p t a) : Path p t a := by
  induction h with
  | ret a => exact .ret a
  | coin i _ _ ih => exact .coin i trivial ih
  | draw z _ _ ih => exact .draw z trivial ih
  | send r _ ih => exact .send r ih
theorem coins_many : 2 ^ 1000 ≤ Fintype.card (Coins G) - 1 + 1 := card_ge (f := fun c i => c.2.1.2 0 (.inr (i.castLE (by decide)))) fun v =>
  ⟨(0, (0, fun _ => Sum.elim 0 fun i => if h : i.val < 1000 then v ⟨i, h⟩ else 0), 1, 0), funext fun i => by simp⟩
theorem cells_many {i : Fintype (Fin 192 → Cell → Fp)} : 2 ^ 1000 ≤ @Fintype.card _ i - 1 + 1 :=
  card_ge (f := fun c i => c 0 (i.castLE (by decide))) fun v => ⟨fun _ i => if h : i.val < 1000 then v ⟨i, h⟩ else 0, funext fun i => by simp⟩
/-- The program can give a with no message. -/
def Can (A : Rule) (p : PartyProg G α) (a : α) : Prop := PathBy A p [] a
theorem Can.map {p : PartyProg G α} {a} (h : Can A p a) (f : α → β) : Can A (f <$> p) (f a) := PathBy.bind (t' := []) h (.ret _)
theorem can_draw {l z} (h : A.draw l z) : Can A (draw (G := G) l) z := .draw z h (.ret _)
theorem can_unif [Fintype α] [Nonempty α] [F : Frees A] (big : 2 ^ 1000 ≤ Fintype.card α - 1 + 1) (a : α) : Can (G := G) A (Coin.unif α) a :=
  .coin (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm a) (F.free _ _ big) (by rw [Equiv.symm_apply_apply]; exact .ret _)
theorem can_each : ∀ (n : ℕ) (p : Fin n → PartyProg G α) (v : Fin n → α), (∀ i, Can A (p i) (v i)) → Can A (each n p) v
  | 0, _, v, _ => (Subsingleton.elim Fin.elim0 v) ▸ .ret _
  | n + 1, p, v, h => by
    have := PathBy.bind (t' := []) (h 0) (f := fun a => each n (fun i => p i.succ) >>= fun v => pure (Fin.cons a v : Fin (n + 1) → α))
      (PathBy.bind (t' := []) (can_each n _ (fun i => v i.succ) fun i => h i.succ) (.ret _))
    rwa [show (Fin.cons (v 0) fun i => v i.succ : Fin (n + 1) → α) = v from Fin.cons_self_tail v] at this
theorem can_family {ι : Type} [Fintype ι] (p : ι → PartyProg G α) (v : ι → α) (h : ∀ i, Can A (p i) (v i)) : Can A (family p) v := by
  have := (can_each _ (fun i => p ((Fintype.equivFin ι).symm i)) (fun i => v ((Fintype.equivFin ι).symm i)) fun _ => h _).map
    (· ∘ Fintype.equivFin ι)
  rwa [show ((fun i => v ((Fintype.equivFin ι).symm i)) ∘ Fintype.equivFin ι) = v from funext fun i => by simp] at this
theorem can_elt {d : ℕ} {p : PartyProg G ℤ} (x : ℕ → ℤ) (k : ℕ) (h : ∀ i, Can A p (x i)) : Can A (elt d p) (elem d x k) := by
  have := (can_each (16384 / d) (fun _ => p) (fun i => x (16384 / d * k + i)) fun _ => h _).map fun v => poly d (nth v)
  rwa [poly_congr d (w := fun i => x (16384 / d * k + i)) fun i hi => by rw [nth, dif_pos hi]] at this
theorem can_below {N : ℕ} {z : ℤ} (h : 0 ≤ z ∧ z < N) (ok : A.coin N z) : Can (G := G) A (below N) z := by
  have e : (((⟨z.toNat, by omega⟩ : Fin (N - 1 + 1)).val : ℕ) : ℤ) = z := by simp; omega
  exact .coin ⟨z.toNat, by omega⟩ (by rw [e, show N - 1 + 1 = N by omega]; exact ok) (by rw [e]; exact .ret _)
theorem can_interval {H keys dk} (hk : dk ∈ keys) {Λ : ℕ} (pos : 0 < Λ) (s k i) :
    Can (Sampled H keys) (Moulin.Engine.interval (G := G) Λ) (Engine.interval H dk Λ s k i) := by
  have := kept_lt (b := Nat.size (2 * Λ)) (m := 2 * Λ) (f := stream H dk s (4 * k)) (z := Λ) (by omega) i
  have := (can_below (G := G) (A := Sampled H keys) (N := 2 * Λ) (z := Engine.interval H dk Λ s k i + Λ) (by unfold Engine.interval; omega)
    (.inr ⟨dk, hk, s, k, i, .inl ⟨by omega, by rw [show 2 * Λ / 2 = Λ by omega]⟩⟩)).map (· - (Λ : ℤ))
  rwa [add_sub_cancel_right] at this
theorem can_chain {H keys dk} (hk : dk ∈ keys) (n last s k i) :
    Can (G := G) (Sampled H keys) (draw (.wide n last)) (chain H dk n last s k i) := can_draw ⟨dk, hk, s, k, i, rfl⟩
/-! Steps -/
theorem PathBy.step {p : Steps G α} {f : α → Steps G β} {t t' a b} (h : PathBy A p.run t (some a)) (h' : PathBy A (f a).run t' b) :
    PathBy A (p >>= f).run (t ++ t') b := PathBy.bind h h'
alias Path.bind := PathBy.bind
alias Path.step := PathBy.step
theorem Can.step {p : PartyProg G α} {f : α → Steps G β} {t a b} (h : Can A p a) (h' : PathBy A (f a).run t b) :
    PathBy A ((monadLift p : Steps G α) >>= f).run t b := PathBy.step (t := []) (PathBy.bind (t' := []) h (.ret _)) h'
theorem uniform {i : Fintype α} {n : Nonempty α} [Frees A] {f : α → Steps G β} {t b} (big : 2 ^ 1000 ≤ Fintype.card α - 1 + 1) (a) (h : PathBy A (f a).run t b) :
    PathBy A ((monadLift (Coin.unif α : PartyProg G α) : Steps G α) >>= f).run t b := Can.step (can_unif big a) h
theorem tossed [Frees A] {f : Coins G → Steps G β} {t b} (c) (h : PathBy A (f c).run t b) : PathBy A (toss >>= f).run t b := by
  unfold toss; exact Can.step (can_unif coins_many c) h
theorem pass {p : Prop} {i : Decidable p} {f : Unit → Steps G β} {t b} (h : p) (h' : PathBy A (f ()).run t b) :
    PathBy A (@guard (Steps G) _ p i >>= f).run t b := PathBy.step (t := []) (by unfold guard; rw [if_pos h]; exact .ret _) h'
theorem exchanged (D : Scene G) {j n y m r} (h : Returns j n y m r) (ins : ∀ f : Field G, f.step = n → In f.stride (y f)) :
    PathBy A (D.exchange j n m).run [(m, r)] (some (r, { D with V := fun f => if f.step = n then y f else D.V f })) := by
  obtain ⟨rfl, own⟩ := h
  exact PathBy.step (t := [(m, r)]) (t' := []) (.send r (.ret _)) (pass (fun f e => ⟨ins f e, own f e⟩) (.ret _))
theorem can_secrets (j : Party G) (l) (v : String → ℕ → ℤ) (hv : ∀ s i, A.draw l (v s i)) : Can A (secrets j l) (secretsOf j v) := by
  have el (d) (s k) : Can A (elt d (draw (G := G) l)) (elem d (v s) k) := can_elt _ k fun _ => can_draw (hv _ _)
  refine PathBy.bind (t := []) (t' := []) (can_family _ (secretsOf j v).1 fun y => ?_)
    (PathBy.bind (t := []) (t' := []) (can_family _ (secretsOf j v).2 fun y => ?_) (.ret _)) <;>
  cases y <;> simp only [secretsOf, Part.stride, Relation.stride, if_true, if_false] <;>
    first | exact el .. | exact .ret _ | (split <;> first | exact el .. | exact .ret _)
/-- No message or test reads the second part of toss 2. -/
theorem c2_free (D : Scene G) (w) : let E : Scene G := { D with c2 := (D.c2.1, w) }
    OwnTerms E = OwnTerms D ∧ commitMessage E = commitMessage D ∧ E.Binds = D.Binds ∧ E.E5 = D.E5 ∧ E.E6 = D.E6 ∧ E.E7 = D.E7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem same_wire {E D : Scene G} (ht : E.t = D.t) (hL : E.L = D.L) : got E = got D ∧ sent E = sent D := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := E
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D
  cases ht; cases hL; exact ⟨rfl, rfl⟩
theorem poly_co (x : O) : poly 1 (co x) = x := ext_co fun i hi => by rw [co_poly]; simp [hi]
theorem ok_of {p : Prop} {a : Wire.Abort} {f : Unit → Except Wire.Abort β} {b} (h : (Wire.check a p >>= f) = .ok b) : p ∧ f () = .ok b := by
  unfold Wire.check at h; split at h
  · exact ⟨‹_›, h⟩
  · cases h
attribute [local irreducible] cell
/-- The scene after a reply that holds y. -/
abbrev upon (D : Scene G) (n : ℕ) (y : Field G → O) : Scene G := { D with V := fun f => if f.step = n then y f else D.V f }
theorem front_path [Frees A] (D : Scene G) (j x m) (r1 r2 r3 : Got G) (y1 y2) (g0 g1 : O) (u) (pm : Fin 192 → O) (c between kept D4)
    (E : Scene G) (hE : { upon (upon D 1 y1) 2 y2 with c1 := r2.coin.1 } = E) :
    let D1 := upon D 1 y1; let w := keyValues x fun _ => g0; let ph := D.phase x
    let m2 : Sent G := ⟨{ ring := keyMessage D1 x w (fun _ => g1) (Moulin.Engine.padOf r1.held) }, some .one,
      D1.dealing j (Sum.elim (fun y => cell (ph y.1) y.2) 0) x.loose, some c⟩
    let m3 : Sent G := ⟨{ ring := fun | .x p => E.third j (productValues E w ph pm (hidden E u)) p | _ => 0
                          pr := x.ym + E.proj (ownValues x w ph) }, if E.t.to.isSome then some .four else none, 0, none⟩
    Returns j 1 y1 { body.ring := m } r1 → (∀ f : Field G, In f.stride (y1 f)) → Returns j 2 y2 m2 r2 → (∀ f : Field G, In f.stride (y2 f)) →
    Can (G := G) A (elt 1 (draw (.wide 13 28143753123))) g0 → Can (G := G) A (elt 1 (draw (.wide 13 28143753123))) g1 →
    (∀ p, Can (G := G) A (elt 1 (draw (.wide 45 0))) (pm p)) → E.E1 → E2 1 m3.body.pr → r3.body.ring = E.V → E2 E.T r3.body.pr →
    PathBy A (E.middle j (Sum.elim (fun y => cell (ph y.1) y.2) fun y => E.back j r3 y - cell (hidden E u y.1) y.2) r2.given x.loose r3).run
      between (some (kept, D4)) →
    PathBy A (frontBy D j x m).run ([({ body.ring := m }, r1), (m2, r2), (m3, r3)] ++ between)
      (some ⟨D4, kept, w, ownValues x w ph, square x, noiseTerm x, fun p => E.dot p ph ph, r3.body.pr⟩) := by
  obtain rfl := hE
  let E : Scene G := { upon (upon D 1 y1) 2 y2 with c1 := r2.coin.1 }
  intro D1 w ph m2 m3 h1 i1 h2 i2 c0 c1 cp e1 e2 v3 e3 mid
  have back : upon E 3 E.V = E := by simp only [upon, ite_self]
  have third : PathBy A (E.products j (productValues E w ph pm (hidden E u)) m3.body.pr).run [(m3, r3)] (some (r3, E)) := by
    have := exchanged (A := A) E (j := j) (n := 3) (m := m3) (r := r3) ⟨v3, fun f e o => by
      rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> first | exact o.elim | cases e⟩ fun f e => by
      rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> first | (simp [Field.step] at e; done) | exact In_all _
    rw [show ({ E with V := fun f => if f.step = 3 then E.V f else E.V f } : Scene G) = E from back] at this
    exact pass e2 (PathBy.step (t' := []) this (pass e3 (.ret _)))
  refine PathBy.step (t := [_]) (exchanged D h1 fun f _ => i1 f) (Can.step (a := ![fun _ => g0, fun _ => g1])
    (can_family _ _ fun i => can_family _ _ fun _ => by fin_cases i <;> assumption) ?_)
  refine tossed c (PathBy.step (t := [_]) (exchanged D1 h2 fun f _ => i2 f) (pass e1 ?_))
  refine uniform cells_many u ?_
  refine Can.step (can_family _ pm cp) ?_
  refine PathBy.step (t := [_]) third ?_
  have := PathBy.step (t' := []) mid (f := fun k => pure (⟨k.2, k.1, w, ownValues x w ph, square x, noiseTerm x, fun p => E.dot p ph ph,
    r3.body.pr⟩ : Front G)) (.ret _)
  rwa [List.append_nil] at this
theorem back_path [Frees A] (j x) (F : Front G) (m mw me) (r6 r7 r8 : Got G) (y6 y8) (a0 a1 g0 g1 : O) (c) :
    let mw' := keyMasks mw fun _ => a0 + g0
    let m6 : Sent G := { body.ring := commitMessage F.D x F.v F.w mw' (errorMasks me fun _ => a1 + g1) }
    let γ := challenge r7.coin.2.2; let D6 := upon F.D 6 y6; let m8 : Sent G := { body.ring := response (mw' + γ • F.w) }
    Returns j 6 y6 m6 r6 → (∀ f : Field G, In f.stride (y6 f)) → Returns j 8 y8 m8 r8 → (∀ f : Field G, In f.stride (y8 f)) →
    Can (G := G) A (elt 1 (Moulin.Engine.interval (3 * 2 ^ 47))) a0 → Can (G := G) A (elt 1 (Moulin.Engine.interval (3 * 2 ^ 47))) a1 →
    Can (G := G) A (elt 1 (draw (.wide 15 881438214802))) g0 → Can (G := G) A (elt 1 (draw (.wide 15 881438214802))) g1 →
    OwnTerms F.D x F.ow → OwnKey γ (fun _ => a0) (fun _ => a1) F.os F.on → D6.Binds {j} 1 γ (m + m6.body.ring) (mw' + γ • F.w) →
    (upon D6 8 y8).E5 γ ∧ (upon D6 8 y8).E6 F.pr ∧ (upon D6 8 y8).E7 →
    PathBy A (backBy j x F m mw me toss).run [(m6, r6), ({ echo := some .three, coin := some c }, r7), (m8, r8)] (some F.kept) := by
  intro mw' m6 γ D6 m8 h6 i6 h8 i8 c0 c1 c2 c3 t1 t2 t3 t4
  refine pass t1 (Can.step (a := ![fun _ => a0, fun _ => a1]) (can_family _ _ fun i => can_family _ _ fun _ => by fin_cases i <;> assumption)
    (Can.step (a := ![fun _ => g0, fun _ => g1]) (can_family _ _ fun i => can_family _ _ fun _ => by fin_cases i <;> assumption) ?_))
  refine PathBy.step (t := [_]) (exchanged F.D h6 fun f _ => i6 f) (tossed c (PathBy.step (t := [_]) (a := r7.coin)
    (.send r7 (.ret _)) (pass t2 (pass t3 ?_))))
  exact PathBy.step (t := [_]) (t' := []) (exchanged D6 h8 fun f _ => i8 f) (pass t4 (.ret _))
/-- The same, on a scene whose second part of toss 2 is free. -/
theorem back_free [Frees A] (j x) (X : Scene G) (v kept w s os on ow pr) (m mw me) (r6 r7 r8 : Got G) (y6 y8) (a0 a1 g0 g1 : O) (c γ) {pr' y6' y8'}
    (e : pr' = pr ∧ challenge r7.coin.2.2 = γ ∧ y6' = y6 ∧ y8' = y8) :
    let mw' := keyMasks mw fun _ => a0 + g0
    let m6 : Sent G := { body.ring := commitMessage X x s w mw' (errorMasks me fun _ => a1 + g1) }
    let D6 := upon X 6 y6; let m8 : Sent G := { body.ring := response (mw' + γ • w) }
    Returns j 6 y6' m6 r6 → (∀ f : Field G, In f.stride (y6 f)) → Returns j 8 y8' m8 r8 → (∀ f : Field G, In f.stride (y8 f)) →
    Can (G := G) A (elt 1 (Moulin.Engine.interval (3 * 2 ^ 47))) a0 → Can (G := G) A (elt 1 (Moulin.Engine.interval (3 * 2 ^ 47))) a1 →
    Can (G := G) A (elt 1 (draw (.wide 15 881438214802))) g0 → Can (G := G) A (elt 1 (draw (.wide 15 881438214802))) g1 →
    OwnTerms X x ow → OwnKey γ (fun _ => a0) (fun _ => a1) os on → D6.Binds {j} 1 γ (m + m6.body.ring) (mw' + γ • w) →
    (upon D6 8 y8).E5 γ ∧ (upon D6 8 y8).E6 pr ∧ (upon D6 8 y8).E7 →
    PathBy A (backBy j x ⟨{ X with c2 := (X.c2.1, v) }, kept, w, s, os, on, ow, pr'⟩ m mw me toss).run
      [(m6, r6), ({ echo := some .three, coin := some c }, r7), (m8, r8)] (some kept) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  intro mw' m6 D6 m8 h6 i6 h8 i8 c0 c1 c2 c3 t1 t2 t3 t4
  obtain ⟨k1, k2, -⟩ := c2_free X v
  obtain ⟨-, -, k3, -⟩ := c2_free D6 v
  obtain ⟨-, -, -, k5, k6, k7⟩ := c2_free (upon D6 8 y8') v
  have := back_path (A := A) j x ⟨{ X with c2 := (X.c2.1, v) }, kept, w, s, os, on, ow, pr'⟩ m mw me r6 r7 r8 y6' y8' a0 a1 g0 g1 c
  dsimp only at this
  rw [k1, k2] at this
  exact this h6 i6 h8 i8 c0 c1 c2 c3 t1 t2 ((congrFun (congrFun (congrFun (congrFun (congrFun k3 _) _) _) _) _).mpr t3)
    ⟨(congrFun k5 _).mpr t4.1, (congrFun k6 _).mpr t4.2.1, k7.mpr t4.2.2⟩
/-- The program draws nothing, and its coins are large. -/
def Bare : PartyProg G α → Prop
  | .ret _ => True
  | .coin n k => 2 ^ 1000 ≤ n + 1 ∧ ∀ i, Bare (k i)
  | .ask (.draw _) _ => False
  | .ask (.send _) k => ∀ r, Bare (k r)
theorem Bare.by [F : Frees A] {p : PartyProg G α} {t a} (h : Path p t a) : Bare p → PathBy A p t a := by
  induction h with
  | ret a => exact fun _ => .ret a
  | coin i _ _ ih => exact fun b => .coin i (F.free _ _ b.1) (ih (b.2 i))
  | draw z _ _ ih => exact False.elim
  | send r _ ih => exact fun b => .send r (ih (b r))
theorem Bare.bind {p : PartyProg G α} {f : α → PartyProg G β} (h : Bare p) (k : ∀ a, Bare (f a)) : Bare (p >>= f) := by
  induction p with
  | ret a => exact k a
  | coin n g ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | ask x g ih => cases x with
    | draw l => exact h.elim
    | send m => exact fun r => ih r (h r)
theorem Bare.step {p : Steps G α} {f : α → Steps G β} (h : Bare p.run) (k : ∀ a, Bare (f a).run) : Bare (p >>= f).run :=
  Bare.bind h fun | none => trivial | some a => k a
theorem bare_guard {p : Prop} {i : Decidable p} : Bare (@guard (Steps G) _ p i).run := by
  unfold guard; cases i <;> trivial
theorem bare_shows (D : Scene G) (j σ given) (F : Rounds G β) : ∀ h seen, Bare (D.shows j σ given F h seen).run := by
  induction F with
  | done b => exact fun _ _ => trivial
  | step toss say v k ih =>
    intro h seen
    unfold Scene.shows
    refine Bare.step (fun _ => trivial) fun r => Bare.step ?_ fun _ => ih _ _ _
    exact bare_guard
theorem bare_middle (D : Scene G) (j σ given lo r) : Bare (D.middle j σ given lo r).run := by
  refine Bare.step (bare_shows D j σ given _ _ _) ?_
  rintro ⟨_ | o, h, seen⟩
  · trivial
  · exact Bare.step ⟨coins_many, fun _ => trivial⟩ fun c => Bare.step (fun _ => trivial) fun _ => trivial
theorem inTurn_lt (m n f i) : 0 ≤ inTurn m n f i ∧ inTurn m n f i < Ring.value m := by
  rw [inTurn]; exact (joined_spec m fun g _ => kept_lt (prime_zero _) i).1
theorem got_ua (D : Scene G) (l a j e) : got D l a .upload (.line (.ua j e)) =
    elem 16 (residuesIn .Q3 6144 (l.entry (a + 0) ((signers D).idxOf j))) e := rfl
theorem got_tau (D : Scene G) (l a j e) : got D l a .commit (.tau (.ua j e)) =
    elem 16 (residuesIn .Q3 6144 (l.entry (a + 36) ((signers D).idxOf j))) e := rfl
theorem got_z (D : Scene G) (l a j e) : got D l a .respond (.z (.rk j e)) =
    elem 16 (fun n => sumsIn 1 14 6144 (l.entry (a + 0) ((signers D).idxOf j)) n - 2 ^ 13) e := rfl
theorem sent_ua (D : Scene G) (j m pr) : (sent D j m pr .upload).getD 0 [] = res .Q3 16 6 fun i => m (.line (.ua j i)) := by
  simp only [sent, Refine.MoulinUnaided.Engine.lines, List.cons_append, List.getD_cons_zero]
theorem sent_tau (D : Scene G) (j m pr) : (sent D j m pr .commit).getD 36 [] = res .Q3 16 6 fun i => m (.tau (.ua j i)) := by
  rw [sent, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]), List.length_ofFn, Nat.sub_self,
    List.cons_append, List.getD_cons_zero, Refine.MoulinUnaided.Engine.lines]
theorem sent_z (D : Scene G) (j m pr) : (sent D j m pr .respond).getD 0 [] =
    shifted 14 6144 (coefs 16 (nth fun i => m (.z (.rk j i)))) := rfl
theorem in_challenge (f) : In 16 (challengeOf f) := (In_iff (by norm_num)).2 fun i hi => by
  rw [challengeOf, co_poly, if_neg]; exact fun h => hi ((show 16 ∣ 128 by norm_num).trans h.1)
attribute [local irreducible] res residuesIn shifted sumsIn Moulin.Engine.pos elem chain Engine.interval kept got sent challengeOf coin1 linkWeights projectionsIn
set_option maxHeartbeats 800000 in
theorem on_path : OnPath := by
  intro G H j D f l a t r weigh s₃ s₅ b shares ran
  unfold Ran at ran
  extract_lets s₁ s₂ Own at ran
  obtain ⟨ae, b1, b2, s₄, s₆, h3, h4, h5, h6, h8, o1, o6, o8, r1, r2, c1, v3, pr, r6, γ, r8⟩ := ran
  dsimp only [Own] at o1 o6 o8
  generalize b 3 = b₃ at h3 ⊢
  generalize b 6 = b₆ at h5 o6 ⊢
  generalize b 8 = b₈ at h6 o8 ⊢
  rw [b1] at o1 ⊢
  rw [b2]
  clear b1 b2
  have S (s l a t f) := on_streams G H j s l a t f
  generalize hx : drawnOf H ((f 1).first 64) j 0 = x
  have e16 (y k) : In 16 (elem 16 y k) := in_elem (.inr (.inl rfl)) y k
  have xin (e) : In 16 (x.w (.rk j e)) ∧ In 16 (x.e (.ua j e)) := by rw [← hx]; simp only [drawnOf, secretsOf, if_true]; exact ⟨e16 .., e16 ..⟩
  have sum16 (v : Fin 6 → O) (hv : ∀ e, In 16 (v e)) (i) : In 16 (∑ e, D.s.Ae i e * v e) :=
    In_sum (by norm_num) _ _ fun e _ => (ae i e).mul (by norm_num) (hv e)
  have e1 : s₁ = ({ D, x, m := D.first x }, sent D j (D.first x) 0 .upload, slotted D.L.cts fun k => cell (D.phase x k)) := hx ▸ rfl
  have lo : x.loose = 0 := by rw [← hx]; simp only [drawnOf]
  have e2 : s₂ = _ := (S s₁.1 (l 1) (a 1) (t 1) (f 2)).2.2.2.1 _
  rw [e1, poly_co] at e2
  rw [(S _ _ _ _ _).2.2.2.2.1, e2] at h3
  obtain ⟨t1, h3⟩ := ok_of h3; obtain ⟨t2, h3⟩ := ok_of h3
  cases h3
  obtain ⟨t3, rfl⟩ := ((S _ _ _ (t 1) (f 1)).2.2.1 _).1 h4
  rw [(S _ (l 1) (a 1) _ _).2.2.2.2.2.1] at h5
  obtain ⟨t4, h5⟩ := ok_of h5
  cases h5
  rw [(S _ _ _ _ (f 1)).2.2.2.2.2.2.1] at h6
  obtain ⟨⟨t5, t6⟩, h6⟩ := ok_of h6
  cases h6
  have t7 := (S _ _ _ (t 1) (f 1)).2.2.2.2.2.2.2.1 h8
  rw [e1] at o1
  rw [e1, e2]
  clear S e1 e2
  have key (n) (hn : n ∈ [1, 2, 3, 6]) : (f n).first 64 ∈ keysOf f := List.mem_map_of_mem hn
  have dr (n a b s k) (hn : n ∈ [1, 2, 3, 6]) : Can (G := G) (Sampled H (keysOf f)) (elt 1 (draw (.wide a b)))
      (elem 1 (chain H ((f n).first 64) a b s k) 0) := can_elt _ _ fun _ => can_chain (key n hn) ..
  have iv (s) : Can (G := G) (Sampled H (keysOf f)) (elt 1 (Moulin.Engine.interval (3 * 2 ^ 47)))
      (elem 1 (Engine.interval H ((f 6).first 64) (3 * 2 ^ 47) s 1) 0) := can_elt _ _ fun _ => can_interval (key 6 (by simp)) (by norm_num) ..
  let c : Coins G := (r 2).coin
  let D1 := took D (l 1) (a 1) 1 .upload
  let w := keyValues x fun _ => elem 1 (chain H ((f 2).first 64) 13 28143753123 "lk" 0) 0
  let E : Scene G := { took D1 (l 2) (a 2) 2 .jointKey with c1 := coin1 D1 ((t 1).stream H) }
  let u (p : Fin 192) (c : Cell) : Fp := 16384 * kept 44 Moulin.P (stream H ((f 3).first 64) "hm" (4 * p)) c
  let pm (p : Fin 192) := elem 1 (chain H ((f 3).first 64) 45 0 "pm" p) 0
  let ph := D.phase x
  let F : Scene G := { E with c2 := (linkWeights ((t 2).stream H), 0), lane := fun i => weigh ((t 2).stream H (12 + i) 0) }
  let dk := (f 6).first 64
  let masks := secretsOf j fun v => chain H dk 3 0 v 1
  let cu (v : String) := elem 1 (Engine.interval H dk (3 * 2 ^ 47) v 1) 0
  let ga (v : String) := elem 1 (chain H dk 15 881438214802 v 2) 0
  let mw := keyMasks masks.1 fun _ => cu "lk" + ga "lk"
  let m : ℕ → Sent G
    | 1 => { body.ring := D.first x }
    | 2 => ⟨{ ring := keyMessage D1 x w (fun _ => elem 1 (chain H ((f 2).first 64) 13 28143753123 "fk" 0) 0) (Moulin.Engine.padOf (r 1).held) },
        some .one, D1.dealing j (Sum.elim (fun y => cell (ph y.1) y.2) 0) x.loose, some c⟩
    | 3 => ⟨{ ring := fun | .x p => E.third j (productValues E w ph pm (hidden E u)) p | _ => 0
              pr := x.ym + E.proj (ownValues x w ph) }, if E.t.to.isSome then some .four else none, 0, none⟩
    | 6 => { body.ring := commitMessage F x (ownValues x w ph) w mw (errorMasks masks.2 fun _ => cu "fk" + ga "fk") }
    | 7 => { echo := some .three, coin := some c }
    | _ => { body.ring := response (mw + challengeOf ((t 3).stream H 0 0) • w) }
  have wire (X : Scene G) (ht : X.t = D.t) (hL : X.L = D.L) := same_wire ht hL
  refine ⟨Sum.elim (fun y => cell (ph y.1) y.2) fun y => E.back j (r 3) y - cell (hidden E u y.1) y.2, m, fun _ _ => Sum.elim_inl .., ?_, rfl,
    congrFun (congrFun (congrFun (congrFun (wire D1 rfl rfl).2 _) _) _) _, congrFun (congrFun (congrFun (congrFun (wire E rfl rfl).2 _) _) _) _,
    congrFun (congrFun (congrFun (congrFun (wire F rfl rfl).2 _) _) _) _,
    congrFun (congrFun (congrFun (congrFun (wire (took F (l 6) (a 6) 6 .commit) rfl rfl).2 _) _) _) _, fun between kept ⟨v, mid⟩ => ?_⟩
  · exact congrArg (slotted _) (funext₂ fun p c => by rw [Sum.elim_inr]; exact (sub_sub_cancel_left _ _).symm)
  have h1 : Returns j 1 (got D (l 1) (a 1) .upload) (m 1) (r 1) := ⟨r1, fun y e o => by
    rcases y with (⟨i, e'⟩ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | (⟨i, e'⟩ | _ | _ | _ | _ | _) | (_ | _ | _ | ⟨i, e'⟩ | _ | _) <;>
      first | exact o.elim | cases e | skip
    obtain rfl : i = j := o
    rw [got_ua, o1, sent_ua]
    exact pos_back (v := fun e => ∑ k, D.s.Ae e k * x.w (.rk i k) + x.e (.ua i e) + 0) (fun e => (sum16 _ (fun e => (xin e).1) e).add (by norm_num) (xin e).2 |>.add (by norm_num) (In_zero (by norm_num))) e'⟩
  have h2 : Returns j 2 (got D (l 2) (a 2) .jointKey) (m 2) (r 2) := ⟨r2, fun y e o => by
    rcases y with (⟨i, e'⟩ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | (⟨i, e'⟩ | _ | _ | _ | _ | _) | (_ | _ | _ | ⟨i, e'⟩ | _ | _) <;>
      first | exact o.elim | cases e⟩
  have min (e) : In 16 (mw (.rk j e)) ∧ In 16 (masks.2 (.ua j e)) := by simp only [mw, keyMasks, masks, secretsOf, if_true]; exact ⟨e16 .., e16 ..⟩
  have h6 : Returns j 6 (got D (l 6) (a 6) .commit) (m 6) (r 6) := ⟨r6, fun y e o => by
    rcases y with (⟨i, e'⟩ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | (⟨i, e'⟩ | _ | _ | _ | _ | _) | (_ | _ | _ | ⟨i, e'⟩ | _ | _) <;>
      first | exact o.elim | cases e | skip
    obtain rfl : i = j := o
    rw [got_tau, o6, sent_tau]
    exact pos_back (v := fun e => ∑ k, D.s.Ae e k * mw (.rk i k) + masks.2 (.ua i e)) (fun e => (sum16 _ (fun e => (min e).1) e).add (by norm_num) (min e).2) e'⟩
  have h8 : Returns j 8 (got D (l 8) (a 8) .respond) (m 8) (r 8) := ⟨r8, fun y e o => by
    rcases y with (⟨i, e'⟩ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | (⟨i, e'⟩ | _ | _ | _ | _ | _) | (_ | _ | _ | ⟨i, e'⟩ | _ | _) <;>
      first | exact o.elim | cases e | skip
    obtain rfl : i = j := o
    rw [got_z, o8, sent_z]
    exact shifted_back (fun e => (min e).1.add (by norm_num) ((in_challenge _).mul (by norm_num) (xin e).1))
      (fun e => (t6.1 i (mem_singleton_self _) e).1) e'⟩
  have eE : ({ upon (upon D 1 (got D (l 1) (a 1) .upload)) 2 (got D (l 2) (a 2) .jointKey) with c1 := (r 2).coin.1 } : Scene G) = E := by
    have g : got D (l 2) (a 2) .jointKey = got D1 (l 2) (a 2) .jointKey := by rw [(wire D1 rfl rfl).1]
    rw [c1, g]; rfl
  have front := front_path (A := Sampled H (keysOf f)) D j x (D.first x) (r 1) (r 2) (r 3) (got D (l 1) (a 1) .upload) (got D (l 2) (a 2) .jointKey)
    (elem 1 (chain H ((f 2).first 64) 13 28143753123 "lk" 0) 0) (elem 1 (chain H ((f 2).first 64) 13 28143753123 "fk" 0) 0) u pm c
    between kept { F with c2 := (F.c2.1, v) } E eE
  have front := front h1 (in_got _ _ _ _) h2 (in_got _ _ _ _) (dr 2 _ _ _ _ (by simp)) (dr 2 _ _ _ _ (by simp)) (fun p => dr 3 _ _ _ _ (by simp))
    (by exact t1) (by exact t2) (by exact v3)
    (by rw [pr]; exact t3) (by rw [lo]; exact Bare.by mid (bare_middle ..))
  have back := back_free (A := Sampled H (keysOf f)) j x F v kept w (ownValues x w ph) (square x) (noiseTerm x) (fun p => E.dot p ph ph) _ (D.first x) masks.1 masks.2
    (r 6) (r 7) (r 8) (got F (l 6) (a 6) .commit) (got (took F (l 6) (a 6) 6 .commit) (l 8) (a 8) .respond) (cu "lk") (cu "fk") (ga "lk")
    (ga "fk") c _ (y6' := got D (l 6) (a 6) .commit) (y8' := got D (l 8) (a 8) .respond)
    ⟨pr, γ, by rw [(wire F rfl rfl).1], by rw [(wire (took F (l 6) (a 6) 6 .commit) rfl rfl).1]⟩
    h6 (in_got _ _ _ _) h8 (in_got _ _ _ _) (iv _) (iv _) (dr 6 _ _ _ _ (by simp)) (dr 6 _ _ _ _ (by simp)) t4 t5 t6 t7
  unfold Scene.party
  rw [((on_draws G j).2 x _).1]
  refine PathBy.step front (Can.step (a := masks) (can_secrets j _ _ fun s i => ⟨_, key 6 (by simp), s, 1, i, rfl⟩) ?_)
  exact (congrArg (fun p => PathBy _ (OptionT.run p) _ _) (((on_draws G j).2 x _).2 _ _ _ _)).mpr back
end Refine.MoulinUnaided.Engine
