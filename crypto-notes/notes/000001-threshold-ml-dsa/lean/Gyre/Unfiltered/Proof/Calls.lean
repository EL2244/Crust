import Gyre.Unfiltered.Proof.Base
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Top
open Classical

variable {α β : Type} {n : ℕ}

def opHash : Op Fq → Bool
  | .hash _ => true
  | _ => false
def NoHash (c : Circ Fq α) : Prop := c.Calls opHash 0

theorem NoHash.pure (a : α) : NoHash (Pure.pure a : Circ Fq α) := trivial
theorem NoHash.bind {c : Circ Fq α} {f : α → Circ Fq β} (hc : NoHash c) (hf : ∀ a, NoHash (f a)) :
    NoHash (c >>= f) := Calls.bind (m := 0) (m' := 0) hc fun a _ => hf a
theorem NoHash.fresh (n : ℕ) : NoHash (Unfiltered.fresh n) := ⟨le_rfl, fun _ => trivial⟩
theorem NoHash.reveal (v : Fin n → Fq) : NoHash (Unfiltered.reveal v) := ⟨le_rfl, fun _ => trivial⟩
theorem NoHash.discard_reveal (v : Fin n → Fq) : NoHash (discard (Unfiltered.reveal v)) := ⟨le_rfl, fun _ => trivial⟩
theorem NoHash.multiply (x y l : Fin n → Fq) : NoHash (Unfiltered.multiply x y l) := ⟨le_rfl, fun _ => trivial⟩
theorem NoHash.product (x y : Fin n → Fq) : NoHash (Unfiltered.product x y) :=
  (NoHash.fresh n).bind fun l => (NoHash.multiply x y l).bind fun _ => NoHash.pure _
theorem NoHash.differ (u b : Vec 6 Fq) : NoHash (Unfiltered.differ u b) := (NoHash.product u b).bind fun _ => NoHash.pure _
theorem NoHash.borrow (p u b last : Vec 6 Fq) : NoHash (Unfiltered.borrow p u b last) :=
  (NoHash.product _ last).bind fun _ => NoHash.pure _

theorem NoHash.prepare (A : Mat) : NoHash (Unfiltered.prepare A) := by
  unfold Unfiltered.prepare
  refine (NoHash.fresh _).bind fun a => (NoHash.multiply ..).bind fun square => ?_
  split
  swap
  · exact NoHash.pure _
  refine (NoHash.fresh _).bind fun _ => (NoHash.product ..).bind fun f => (NoHash.multiply ..).bind fun test => ?_
  split
  swap
  · exact NoHash.pure _
  refine (NoHash.differ ..).bind fun p0 => (NoHash.differ ..).bind fun p1 => (NoHash.differ ..).bind fun p2 =>
    (NoHash.differ ..).bind fun p3 => (NoHash.product ..).bind fun hi => (NoHash.product ..).bind fun mid =>
    (NoHash.reveal _).bind fun d => (NoHash.product ..).bind fun inner => (NoHash.product ..).bind fun outer => ?_
  exact (NoHash.borrow ..).bind fun _ => (NoHash.borrow ..).bind fun _ => (NoHash.borrow ..).bind fun _ =>
    (NoHash.borrow ..).bind fun _ => NoHash.pure _

theorem NoHash.shown (d : Vec 6 Fq) (v : View) (lam : Vec 5 Fq) (ok : Prop) : NoHash (Unfiltered.shown d v lam ok) := by
  unfold Unfiltered.shown
  refine (NoHash.discard_reveal _).bind fun _ => (NoHash.discard_reveal _).bind fun _ =>
    (NoHash.discard_reveal _).bind fun _ => ?_
  split
  · exact (NoHash.discard_reveal _).bind fun _ => NoHash.pure _
  · exact NoHash.pure _

def Within (m : ℕ) (I : α → Prop) (p : Coin.P α) : Prop := p.Calls (fun _ => true) m ∧ ∀ a, Leaf p a → I a

theorem Within.pure {I : α → Prop} {a : α} (h : I a) : Within 0 I (Pure.pure a) :=
  ⟨trivial, fun _ hb => (leaf_pure.1 hb) ▸ h⟩
theorem Within.bind {m m' : ℕ} {I : α → Prop} {J : β → Prop} {p : Coin.P α} {f : α → Coin.P β} (hp : Within m I p)
    (hf : ∀ a, I a → Within m' J (f a)) : Within (m + m') J (p >>= f) :=
  ⟨Calls.bind hp.1 fun a ha => (hf a (hp.2 a ha)).1, fun b hb => by
    obtain ⟨a, ha, hab⟩ := leaf_bind.1 hb
    exact (hf a (hp.2 a ha)).2 b hab⟩
theorem Within.mono {m m' : ℕ} {I : α → Prop} {p : Coin.P α} (hp : Within m I p) (h : m ≤ m') : Within m' I p :=
  ⟨Calls.mono hp.1 h, hp.2⟩
theorem Within.map {m : ℕ} {I : α → Prop} {J : β → Prop} {p : Coin.P α} {f : α → β} (hp : Within m I p)
    (hf : ∀ a, I a → J (f a)) : Within m J (f <$> p) := by
  rw [map_def]
  exact hp.bind (m' := 0) fun a ha => Within.pure (hf a ha)
theorem Within.of_noAsk {p : Coin.P α} (hp : NoAsk p) : Within 0 (fun _ => True) p := ⟨hp, fun _ _ => trivial⟩
theorem Within.hash (s : St) (x : Bytes) : Within 1 (fun _ => True) (s.hash x) := by
  refine ⟨?_, fun _ _ => trivial⟩
  unfold St.hash
  cases s.set x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial

theorem within_next (H : Bytes → Coin.P Out) (c : Circ Fq α) (hc : NoHash c) :
    Within 0 (fun r => NoHash r.2) (next H c) := by
  induction c with
  | ret a => exact Within.pure (NoHash.pure a)
  | coin n k ih =>
    refine ⟨fun i => (ih i (hc i)).1, fun r hr => ?_⟩
    cases hr with
    | coin i hi => exact (ih i (hc i)).2 r hi
  | ask x k ih =>
    cases x with
    | fresh n => exact (Within.of_noAsk (NoAsk.unif _)).bind (m' := 0) fun v _ => ih v (hc.2 v)
    | reveal n v => exact Within.pure (hc.2 v)
    | multiply n x y l => exact Within.pure (hc.2 (x * y - l))
    | hash x => exact absurd hc.1 (by simp [opHash])

def Quiet (s : St) : Prop := ∀ i, NoHash (s.attempts i)

theorem Quiet.update {s : St} (hs : Quiet s) (i : ℕ) {c : Attempt} (hc : NoHash c) (j : ℕ) :
    NoHash (Function.update s.attempts i c j) := by
  by_cases h : j = i
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hs j

theorem within_step {s : St} (hs : Quiet s) (i : ℕ) : Within 0 (fun r => Quiet r.2) (s.step i) :=
  (within_next _ _ (hs i)).map fun _ hr => hs.update i hr

def OneCall (fin : Finisher) : Prop :=
  ∀ s r mu, Quiet s → Within 1 (fun r => NoHash r.1 ∧ Quiet r.2) (fin s r mu)

theorem oneCall_draw (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) :
    OneCall (draw A s1 s2 t b swap) := by
  intro s r mu hs
  rw [draw_eq]
  refine (Within.of_noAsk (NoAsk.unif _)).bind (m' := 1) fun out _ =>
    (Within.hash s _).bind (m' := 0) fun o _ =>
    (Within.of_noAsk NoAsk.masks).bind (m' := 0) fun ⟨lam, lam', xi, u⟩ _ =>
    (Within.of_noAsk ?_).bind (m' := 0) fun v _ => Within.pure ⟨NoHash.shown .., hs⟩
  split
  · exact (NoAsk.unif _).map _
  · exact NoAsk.pure _

theorem within_respond (tr : Bytes) {fin : Finisher} (hfin : OneCall fin) (x : Call) {s : St} (hs : Quiet s) :
    Within ((isHash x).toNat + 2 * (isMessage x).toNat) (fun r => Quiet r.2) (respond tr fin x s) := by
  cases x with
  | hash x => exact (Within.hash s x).map fun _ _ => hs
  | step i => exact within_step hs i
  | message i m =>
    rw [respond]
    split
    · exact (Within.hash s _).bind (m' := 1) fun o _ => (hfin s _ _ hs).bind (m' := 0) fun ⟨c, s'⟩ h =>
        within_step (s := { s' with attempts := Function.update s'.attempts i c, msgs := m :: s'.msgs })
          (h.2.update i h.1) i
    · exact (Within.pure (a := (([] : List Fq), s)) hs).mono (Nat.zero_le _)

theorem serve_calls (tr : Bytes) {fin : Finisher} (hfin : OneCall fin) (p : Coin.Prog Call Call.Reply α) :
    ∀ (a b : ℕ) (s : St), Quiet s → p.Calls isHash a → p.Calls isMessage b →
      (p.serve (respond tr fin) s).Calls (fun _ => true) (a + 2 * b) := by
  induction p with
  | ret _ => intros; trivial
  | coin n k ih => exact fun a b s hs ha hb i => ih i a b s hs (ha i) (hb i)
  | ask x k ih =>
    intro a b s hs ha hb
    have hx := within_respond tr hfin x hs
    refine Calls.mono (Calls.bind hx.1 fun r hr => ih r.1 _ _ r.2 (hx.2 r hr) (ha.2 r.1) (hb.2 r.1)) ?_
    have := ha.1
    have := hb.1
    omega

theorem recompute_calls (s : St) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 6 Fq) (f : Forgery) :
    Within 3 (fun _ => True) (recompute s.hash rho A t f) :=
  (Within.hash s _).bind (m' := 2) fun _ _ => (Within.hash s _).bind (m' := 1) fun _ _ =>
    (Within.hash s _).bind (m' := 0) fun _ _ => Within.pure trivial

attribute [local irreducible] prepare setup

theorem call_calls (x : Bytes) : (Coin.call x : Coin.P Out).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem quiet_init (A : Mat) : Quiet (St.init A) := fun _ => NoHash.prepare A
theorem noAsk_bind_calls {p : Coin.P α} {f : α → Coin.P β} {m : ℕ} (hp : NoAsk p) (hf : ∀ a, (f a).Calls (fun _ => true) m) :
    (p >>= f).Calls (fun _ => true) m := by
  simpa using Calls.bind hp fun a _ => hf a

theorem play_calls {p : Coin.Prog Call Call.Reply Forgery} {qH N m : ℕ} (hp : Caps p qH N) (A : Mat)
    (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) {fin : Finisher} (hfin : OneCall fin) {last : Forgery → St → Coin.P α}
    (hlast : ∀ f s, (last f s).Calls (fun _ => true) m) :
    (play p A rho t fin last).Calls (fun _ => true) (1 + (qH + 2 * N + m)) := by
  unfold play
  exact Calls.bind (call_calls _) fun _ _ =>
    Calls.bind (serve_calls _ hfin p qH N _ (quiet_init A) hp.1 hp.2) fun r _ => hlast r.1 r.2

end Gyre.Unfiltered.Top

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Top
attribute [local irreducible] setup play

theorem sisCalls : SisCalls := by
  intro 𝒜 qH N hc A t
  unfold toSis
  rw [game_eq]
  rw [show qH + 2 * N + 4 = 1 + (qH + 2 * N + 3) by omega]
  refine noAsk_bind_calls (NoAsk.unif _) fun rho => noAsk_bind_calls (NoAsk.setup A) fun r => ?_
  cases r.2 with
  | none => trivial
  | some key =>
    rw [Option.elim_some]
    dsimp only [keyless]
    refine play_calls (m := 3) (hc rho A t r.1) A rho t (oneCall_draw A 0 0 t _ _) fun f s => ?_
    exact ((recompute_calls s rho A t f).map (J := fun _ => True) fun _ _ => trivial).1

end Gyre.Unfiltered
