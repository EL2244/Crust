import Gyre.Unfiltered.Proof.Base3
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Ahead
open Classical

variable {T β γ : Type}

abbrev Act (T : Type) := Option Bytes → T → Coin.P (List Fq × T × List Bytes)

def value (act : Act T) (last : Forgery → List Bytes → Coin.P β) :
    Coin.Prog Call Call.Reply Forgery → (ℕ → T) → List Bytes → Coin.P β
  | .ret f, _, ms => last f ms
  | .coin n k, ts, ms => .coin n fun j => value act last (k j) ts ms
  | .ask (.hash x) k, ts, ms => Coin.call x >>= fun o => value act last (k o) ts ms
  | .ask (.step i) k, ts, ms =>
    act none (ts i) >>= fun r => value act last (k r.1) (Function.update ts i r.2.1) (r.2.2 ++ ms)
  | .ask (.message i m) k, ts, ms =>
    act (some m) (ts i) >>= fun r => value act last (k r.1) (Function.update ts i r.2.1) (r.2.2 ++ ms)

def Same (act : Act T) (last : Forgery → List Bytes → Coin.P β) (d d' : Coin.P T) : Prop :=
  ∀ p ts ms i, Eqv (d >>= fun c => value act last p (Function.update ts i c) ms)
    (d' >>= fun c => value act last p (Function.update ts i c) ms)

variable {act : Act T} {last : Forgery → List Bytes → Coin.P β}

theorem Same.of_eqv {d d' : Coin.P T} (h : Eqv d d') : Same act last d d' := fun _ _ _ _ => h.bind_left _
theorem Same.symm {d d' : Coin.P T} (h : Same act last d d') : Same act last d' d := fun p ts ms i => (h p ts ms i).symm
theorem Same.trans {d d' d'' : Coin.P T} (h : Same act last d d') (h' : Same act last d' d'') : Same act last d d'' :=
  fun p ts ms i => (h p ts ms i).trans (h' p ts ms i)
theorem Same.bind {g : Coin.P γ} {f f' : γ → Coin.P T} (h : ∀ a, Leaf g a → Same act last (f a) (f' a)) :
    Same act last (g >>= f) (g >>= f') := fun p ts ms i => by
  rw [bind_assoc, bind_assoc]
  exact Eqv.bind_right fun a ha => h a ha p ts ms i

theorem pass {d d' : Coin.P T} (e : Coin.P γ) (K : γ → T → Coin.P β) (h : ∀ a, Eqv (d >>= K a) (d' >>= K a)) :
    Eqv (d >>= fun c => e >>= fun a => K a c) (d' >>= fun c => e >>= fun a => K a c) :=
  (Eqv.comm d e fun c a => K a c).trans <|
    (Eqv.bind_right fun a _ => h a).trans (Eqv.comm d' e fun c a => K a c).symm

def Respects (rel : Coin.P T → Coin.P T → Prop) (K : List Fq × T × List Bytes → Coin.P β) : Prop :=
  ∀ v l e e', rel e e' → Eqv (e >>= fun c => K (v, c, l)) (e' >>= fun c => K (v, c, l))

theorem Same.of_rel (rel : Coin.P T → Coin.P T → Prop)
    (h : ∀ d d', rel d d' → ∀ m K, Respects (β := β) rel K → Respects (Same act last) K →
      Eqv (d >>= fun c => act m c >>= K) (d' >>= fun c => act m c >>= K)) {d d' : Coin.P T} (hd : rel d d') :
    Same act last d d' := by
  intro p
  have acts (k : List Fq → Coin.Prog Call Call.Reply Forgery) (m : Option Bytes) (j : ℕ)
      (ih : ∀ v d d', rel d d' → ∀ ts ms i, Eqv (d >>= fun c => value act last (k v) (Function.update ts i c) ms)
        (d' >>= fun c => value act last (k v) (Function.update ts i c) ms))
      (d d' : Coin.P T) (hd : rel d d') (ts : ℕ → T) (ms : List Bytes) (i : ℕ) :
      Eqv (d >>= fun c => act m (Function.update ts i c j) >>= fun r =>
          value act last (k r.1) (Function.update (Function.update ts i c) j r.2.1) (r.2.2 ++ ms))
        (d' >>= fun c => act m (Function.update ts i c j) >>= fun r =>
          value act last (k r.1) (Function.update (Function.update ts i c) j r.2.1) (r.2.2 ++ ms)) := by
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Function.update_idem]
      exact h d d' hd m _ (fun v l e e' he => ih v e e' he ts (l ++ ms) j) fun v l e e' he => he (k v) ts (l ++ ms) j
    · simp only [Function.update_of_ne hj, Function.update_comm (Ne.symm hj)]
      exact pass (act m (ts j))
        (fun r c => value act last (k r.1) (Function.update (Function.update ts j r.2.1) i c) (r.2.2 ++ ms))
        fun r => ih r.1 d d' hd _ _ i
  induction p generalizing d d' with
  | ret f => exact fun ts ms i => (Eqv.drop d _).trans (Eqv.drop d' _).symm
  | coin n k ih =>
    exact fun ts ms i => pass (.coin n .ret) (fun j c => value act last (k j) (Function.update ts i c) ms)
      fun j => ih j hd ts ms i
  | ask x k ih =>
    cases x with
    | hash x =>
      exact fun ts ms i => pass (Coin.call x) (fun o c => value act last (k o) (Function.update ts i c) ms)
        fun o => ih o hd ts ms i
    | step j => exact acts k none j (fun v _ _ h => ih v h) d d' hd
    | message j m => exact acts k (some m) j (fun v _ _ h => ih v h) d d' hd

theorem value_congr (p : Coin.Prog Call Call.Reply Forgery) {ts ts' : ℕ → T} (ms : List Bytes)
    (h : ∀ i, Same act last (pure (ts i)) (pure (ts' i))) : Eqv (value act last p ts ms) (value act last p ts' ms) := by
  have upd {ts ts' : ℕ → T} (h : ∀ i, Same act last (pure (ts i)) (pure (ts' i))) (j : ℕ) (c : T) (i : ℕ) :
      Same act last (pure (Function.update ts j c i)) (pure (Function.update ts' j c i)) := by
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact Same.of_eqv (Eqv.refl _)
    · simp only [Function.update_of_ne hi]
      exact h i
  induction p generalizing ts ts' ms with
  | ret f => exact Eqv.refl _
  | coin n k ih => exact Eqv.bind_right (p := .coin n .ret) fun j _ => ih j ms h
  | ask x k ih =>
    cases x with
    | hash x => exact Eqv.bind_right fun o _ => ih o ms h
    | step j =>
      have := h j (.ask (.step j) k) ts ms j
      simp only [pure_def, ret_bind, Function.update_eq_self] at this
      refine this.trans ?_
      simp only [value, Function.update_self, Function.update_idem]
      exact Eqv.bind_right fun r _ => ih r.1 _ (upd h j r.2.1)
    | message j m =>
      have := h j (.ask (.message j m) k) ts ms j
      simp only [pure_def, ret_bind, Function.update_eq_self] at this
      refine this.trans ?_
      simp only [value, Function.update_self, Function.update_idem]
      exact Eqv.bind_right fun r _ => ih r.1 _ (upd h j r.2.1)

end Gyre.Unfiltered.Ahead
