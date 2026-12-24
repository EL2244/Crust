import Moulin.Proof.Chain.TopJoin
import Moulin.Proof.Chain.TopRows
import MoulinUnaided.Proof.Box.SecretEnd
import MoulinUnaided.Proof.Box.TopBound
import MoulinUnaided.Proof.Box.TopJoin
open Common.Hop Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Shared.Games Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Chain (steps_below spends_any)
open scoped ENNReal
variable {G : Setup}

theorem leak_run (A : Attacker G Leak) :
    (simLeak G).run A () = (A ()).serve Sim.answer .init >>= fun r => Sim.leak r.1 r.2 := by
  have : (simLeak G).run A () = aside (sim G).ν (below ((A ()).serve Sim.answer .init >>= fun r => Sim.leak r.1 r.2)) := by
    rw [below, via_bind, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_below _ _ _)).trans ?_
  rw [Functor.map_map]
  exact id_map _
def leakLast (o : Leak) (D : Duo G) : Box.X Bool :=
  (Sim.leak o D.1).serve (Moulin.Proof.Box.answer G.caps (step G.caps)) D.2 >>= fun r => Moulin.Proof.Box.verdict r.1 r.2
theorem play_leak (A : Attacker G Leak) :
    play (pure ((), [])) (Moulin.Proof.Box.answer G.caps (step G.caps)) Moulin.Proof.Box.verdict ((simLeak G).run A) =
      play (pure ((), Duo.init)) bothSim leakLast A := by
  have nest : (bothSim : (x : Call G) → _) = Law.nest Sim.answer (Moulin.Proof.Box.answer G.caps (step G.caps)) := rfl
  simp only [play, pure_bind, leak_run, nest, Duo.init, Law.serve_serve, map_eq_pure_bind, serve_bind,
    LawfulMonad.bind_assoc, leakLast]
theorem guessed_ne_top : guessed ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 prime_q.ne_zero))
theorem leak_le (couples : Always fun _ O D => ∀ x, Couples O D x) (keeps : Always fun _ O D => ∀ x, Keeps O D x)
    (start : ∀ (G : Setup) O, (Duo.init : Duo G).Facts O) (same : Until) (stays : StaysFound) (pays : Pays)
    (A : Attacker G Leak) (ok : G.Ok) :
    (game leaked).chance A ≤ (Moulin.Proof.Box.signs G.caps).chance ((simLeak G).run A) + checks G + 1 / q ^ 1280 := by
  have fix (O : Table) : fixed O (play (pure ((), .init)) answer leaked A) true ≤
      1 * fixed O (play (pure ((), Duo.init)) bothSim leakLast A) true +
        fixed O (pure false : Box.X Bool) true + ((State.init : State G).budget * unit + guessed) := by
    have last (o D) : fixed O (leakLast o D) true = leakEnd (G := G) O D o := (congrArg (· true) (fixed_bind ..)).trans (bind_true ..)
    have := link (h := fun x s => fixed O (answer x s)) (b := fun x D => fixed O (both x D))
      (b' := fun x D => fixed O (bothSim x D)) (κ := fun D => (unif (Noises G)).map (D.plus O)) (Inv := (·.Facts O))
      (Done := Duo.Found) (bud := fun D => D.1.s.budget) (c := fun x D => D.1.s.lawCost x)
      (c' := fun x D => D.1.s.checkCost x) (u := unit) (fin := fun o s => fixed O (leaked o s) true)
      (fin' := fun o D => fixed O (leakLast o D) true + guessed) (fun _ _ => PMF.coe_le_one ..)
      (fun o D f => by rw [avg_map, last]; exact leak_ends O D ok f o)
      (fun x D F f hF => by simp only [avg_map]; exact couples G O D ok f x F hF) (fun x D f => keeps G O D ok f x)
      (fun x D f => pays G O D ok f x) (fun x D f => (same G O D ok f x).imp_right (congrArg _))
      (one_le_val (fun x D => stays G O D x) fun o D d => (last o D ▸ leak_found O D d o).trans le_self_add) (A ()) .init
      (start G O)
    rw [avg_map, show Duo.plus O Duo.init = fun _ => State.init from funext (plus_init O), Function.comp_def, avg_const] at this
    rw [play, play, pure_bind, pure_bind, fixed_run, fixed_run O bothSim leakLast, one_mul]
    refine this.trans ?_
    rw [val, mean_add, avg_const, add_assoc, add_comm guessed]
    exact add_le_add_left le_self_add _
  have fin := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (State.init : State G).budget) unit_ne_top
  have := (@fixes _ _ _ _ _ _ _ Box.Ora.law (pure ((), State.init)) answer leaked A).2.2 _ _ _ 1 _ ENNReal.one_ne_top
    (ENNReal.add_ne_top.2 ⟨fin, guessed_ne_top⟩) fix
  rw [ENNReal.toReal_add fin guessed_ne_top, budget_init, guessed, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] at this
  rw [game, Moulin.Proof.Box.signs, chance_on, chance_on, play_leak, one_div, add_assoc]
  simpa only [lazy_pure, ENNReal.toReal_one, one_mul, PMF.pure_apply, Bool.true_eq_false, if_false, ENNReal.toReal_zero,
    add_zero] using this
theorem calls_leak {e : Moulin.Proof.Box.Call → Bool} {a : ℕ} (ha : ∀ z, (e (.ora z)).toNat ≤ a) (o) (m : Sim G) :
    Law.Calls e (Sim.leak o m) a := by
  cases o with
  | modP no x => trivial
  | modQ no y =>
    simp only [Sim.leak]; cases m.s.stored[no]?
    exacts [trivial, Core.calls_map _ (Law.calls_mono (calls_boxed ha (calls_one _)) (by omega))]
theorem reads_leak : (simLeak G).Reads Call.isOra Moulin.Proof.Box.Call.isOra (fun _ => ()) ansSim id := ⟨reads_sim.host, reads_sim.weigh⟩
theorem steps_leak : (simLeak G).Steps Call.isOra (Sum.elim Moulin.Proof.Box.Call.isOra fun _ => true) (fun _ => True) 1024 ∧
    (simLeak G).Steps Call.isOra (onBelow (!Moulin.Proof.Box.Call.isOra ·)) (fun _ => True) 32 := by
  obtain ⟨-, w, m⟩ := profiles G
  exact ⟨⟨w.first, w.host, fun o m _ => calls_below (Law.calls_mono (calls_leak (a := 1) (fun _ => le_rfl) o m) (by omega))⟩,
    m.first, m.host, fun o m _ => calls_below (Law.calls_mono (calls_leak (a := 0) (fun _ => le_rfl) o m) (by omega))⟩
theorem hidden_of (T : Tools) (one : Simulated') (box : Chain.Bound) : Hidden := by
  have main : Each fun G L a => ∀ A v M, v.Bounds Call.isOra A → Sends Call.isOra A M → Kept G L a v M A := by
    intro G L a ok hG hM h1 h2 A v M hv hs
    have p := T.passes _ _ _ _ _ _ _ _ (simLeak G) _ _ id (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reads_leak).1
    have o := (T.owns _ _ _ _ _ _ _ _ (simLeak G) _ _ A M hs).1 _ _ (steps_below steps_leak.1)
    have o' := (T.owns _ _ _ _ _ _ _ _ (simLeak G) _ _ A M hs).1 _ _ steps_leak.2
    exact (one G A ok).trans ((add_le_add_left (add_le_add_left
      (box G.caps L a hG hM h1 h2 _ _ _ (p.1 ⟨.init⟩ A v _ o hv) (p.2.1 A _ o')) _) _).trans_eq (by rw [add_assoc, add_comm]))
  exact fun G L a ok hG hM h1 h2 => have m := main G L a ok hG hM h1 h2
    ⟨m, fun A n M hn => m A _ M ((T.meets _ _ _ _ Call.isOra).1 A n hn),
      fun A n d h M hn => m _ _ M ((T.meets _ _ _ _ Call.isOra).2 A n d h hn)⟩
theorem leaves_served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    {p : Prog Q R α} (hp : Leaves P p) (s : σ) : Leaves (P ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2
theorem leaves_run {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') {P : α → Prop}
    {P' : α' → Prop} {A : I → Prog Q R α} (hA : ∀ i, Leaves P (A i)) (last : ∀ a s, P a → Leaves P' (L.last a s)) (i : I') :
    Leaves P' (L.run A i) :=
  leaves_bind (leaves_served _ (leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_served _ (hA y.1) y.2)
    fun r e => last r.1 r.2 e) _) fun _ e => e
theorem law_false {p : P Prop} (h : Leaves (¬ ·) p) (T) : law p T True = 0 := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_apply ..).trans (if_neg fun e : True = a => h (e ▸ trivial))
  | draw q k ih => exact (PMF.bind_apply ..).trans (by simp only [ih _ (h _), mul_zero, tsum_zero])
  | ask x k ih =>
    unfold law
    split
    · exact ih _ (h _) _
    · exact (PMF.bind_apply ..).trans (by simp only [ih _ (h _), mul_zero, tsum_zero])
theorem no_target {B : Mat × Vec 6 Fq → P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)} (h : ∀ i, Leaves (·.1 = []) (B i)) :
    selfTarget B = 0 := by
  unfold selfTarget Pr
  rw [law_false, ENNReal.toReal_zero]
  refine leaves_bind (leaves_true _) ?_
  rintro ⟨A, t⟩ -
  refine leaves_bind (h (A, t)) ?_
  rintro ⟨mu, w1, z⟩ e _ _ ⟨l, -⟩
  cases e
  exact absurd l (by decide)
open Moulin.Proof.Chain Shared.Gauss.Top in
theorem solved (tl : Tools) (ls : Lasts) : Solved := fun G κ => by
  refine ⟨fun A => ?_, ?_⟩
  · have a : ∀ i, Leaves (·.forgery = none) ((simLeak G).run A i) := leaves_run _ (P := fun _ => True)
      (fun _ => leaves_true _) fun o m _ => Core.leaves_via _ (by
        cases o with
        | modP no x => rfl
        | modQ no y => simp only [Sim.leak]; cases m.s.stored[no]?; exacts [rfl, fun _ => rfl])
    have b := leaves_run (toOne G.caps κ) (P' := (·.forgery = none)) a fun o s e => by show o.forgery.bind _ = none; rw [e]; rfl
    have c := leaves_run (toCore G.caps) (P' := (·.1 = none)) b fun o s e => by show o.forgery.bind _ = none; rw [e]; rfl
    refine no_target (leaves_run (toSis G.caps) c ?_)
    rintro ⟨_, l⟩ ⟨A, T, n, t, set⟩ ⟨⟩
    cases n <;> rfl
  · have lead : ShapedAbove (simLeak G) Call.isOra Moulin.Proof.Box.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 2 True := by
      obtain ⟨ans, Inv, r, -, -, -, e⟩ := leads_sim G 2 True
      refine ⟨ansSim, _, reads_leak, steps_leak.1, steps_leak.2, fun _ _ => trivial, fun _ => ⟨fun _ _ code =>
        ⟨fun z => z.elim, fun _ z => z.elim, fun t x hx => ?_⟩, (e trivial).2⟩⟩
      cases x with
      | ora z => exact .inl ⟨.ora z, id, rfl, rfl, fun _ => rfl⟩
      | _ => cases hx
    refine (widen (c' := fun _ => 2) ((Shaped.comp'' tl ls (j := 2) (by omega) lead (.comp'' tl ls (by omega)
      (leads_one True _ κ) (.comp'' tl ls (by omega) (leads_core le_rfl True _) (made_key le_rfl True ls _)))).mono
        (le_of_eq rfl) fun _ d => d.2.2.2) fun _ => by simp).solver''' tl ls (fun A => ?_) rfl (fun _ => le_rfl) fun _ y => y.elim
    simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _]
theorem secret_of (T : Tools) (ls : Lasts) (couples : Always fun _ O D => ∀ x, Couples O D x)
    (keeps : Always fun _ O D => ∀ x, Keeps O D x) (start : ∀ (G : Setup) O, (Duo.init : Duo G).Facts O) (same : Until)
    (stays : StaysFound) (pays : Pays) (box : Chain.Bound) : Secret :=
  have one : Simulated' := fun _ A ok => leak_le couples keeps start same stays pays A ok
  ⟨one, hidden_of T one box, solved T ls⟩
end MoulinUnaided.Box
