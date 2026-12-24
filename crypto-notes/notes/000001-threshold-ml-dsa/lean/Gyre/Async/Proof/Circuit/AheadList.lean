import Gyre.Async.Proof.Arith.Ahead
import Gyre.Async.Proof.Arith.SignsHint
import Gyre.Async.Proof.Arith.StrongAheadRun
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit.Early
open Classical
open Gyre.Async.Arith.Ahead (Good ready replay flag_update)
open Gyre.Async.Arith.StrongAhead (value act Lister ReadsRun NoCoin ahead_whole)

variable {β σ M : Type}

def lefts (l : List (Bytes ⊕ Forgery)) : List Bytes := l.filterMap Sum.getLeft?
def rights (l : List (Bytes ⊕ Forgery)) : List Forgery := l.filterMap Sum.getRight?
def entries (m : Bytes) (l : List Forgery) : List (Bytes ⊕ Forgery) := .inl m :: l.map .inr

theorem lefts_entries (m : Bytes) (l : List Forgery) (ms : List (Bytes ⊕ Forgery)) :
    lefts (entries m l ++ ms) = m :: lefts ms := by
  simp [lefts, entries, List.filterMap_map]
theorem rights_entries (m : Bytes) (l : List Forgery) (ms : List (Bytes ⊕ Forgery)) :
    rights (entries m l ++ ms) = l ++ rights ms := by
  simp [rights, entries, List.filterMap_cons, List.filterMap_map, Function.comp_def]

def beside (G : Lister Forgery) : Lister (Bytes ⊕ Forgery) := fun d m mu c =>
  G d m mu c >>= fun l => pure (entries m l)

theorem readsRun_beside {G : Lister Forgery} (h : ReadsRun G) : ReadsRun (beside G) := fun d m mu c hc => by
  have := (h d m mu c hc).bind_left fun l => pure (entries m l)
  rwa [bind_assoc] at this

theorem readsRun_ahead {G : Lister M} (K : Vec 6 Fq → Bytes → Bytes → List Fq × List Fq × List Fq → Coin.P (List M))
    (h : ∀ d m mu c, G d m mu c = ahead Coin.call c >>= K d m mu) : ReadsRun G := fun d m mu c hc => by
  simp only [h]
  exact ahead_whole hc _

theorem flag_kept {G : Lister M} {tr : Bytes} {fin : Bool → Ready Fq → Bytes → Coin.P Attempt} {m : Option Bytes} {b : Bool}
    {c : Attempt} {r} (h : Leaf (act G tr fin m (b, c)) r) : r.2.1.1 = b := by
  cases m with
  | none =>
    obtain ⟨_, -, h⟩ := leaf_bind.1 h
    rw [leaf_pure.1 h]
  | some m =>
    unfold act at h
    cases hc : ready c with
    | none => simp only [hc, Option.elim_none] at h; rw [leaf_pure.1 h]
    | some r =>
      simp only [hc, Option.elim_some] at h
      obtain ⟨_, -, h⟩ := leaf_bind.1 h
      obtain ⟨_, -, h⟩ := leaf_bind.1 h
      obtain ⟨_, -, h⟩ := leaf_bind.1 h
      obtain ⟨_, -, h⟩ := leaf_bind.1 h
      rw [leaf_pure.1 h]

theorem serve_value {G : Lister M} {tr : Bytes} {fin : Bool → Ready Fq → Bytes → Coin.P Attempt} (b : Bool)
    (h : (x : Call) → σ → Coin.P (x.Reply × σ)) (st : (ℕ → Attempt) → List M → σ)
    (hash : ∀ x ts ms, h (.hash x) (st ts ms) = Coin.call x >>= fun o => pure (o, st ts ms))
    (step : ∀ i ts ms, Eqv (h (.step i) (st ts ms)) (act G tr fin none (b, ts i) >>= fun r =>
      pure (r.1, st (Function.update ts i r.2.1.2) (r.2.2 ++ ms))))
    (message : ∀ i m ts ms, Eqv (h (.message i m) (st ts ms)) (act G tr fin (some m) (b, ts i) >>= fun r =>
      pure (r.1, st (Function.update ts i r.2.1.2) (r.2.2 ++ ms))))
    (last : Forgery × σ → Coin.P β) (last' : Forgery → List M → Coin.P β) (hl : ∀ f ts ms, last (f, st ts ms) = last' f ms)
    (p : Coin.Prog Call Call.Reply Forgery) (ts : ℕ → Attempt) (ms : List M) :
    Eqv (p.serve h (st ts ms) >>= last) (value (act G tr fin) last' p (fun i => (b, ts i)) ms) := by
  have acts (k : List Fq → Coin.Prog Call Call.Reply Forgery) (m : Option Bytes) (i : ℕ) (ts : ℕ → Attempt) (ms : List M)
      (ih : ∀ v ts ms, Eqv ((k v).serve h (st ts ms) >>= last)
        (value (act G tr fin) last' (k v) (fun i => (b, ts i)) ms)) {e : Coin.P (List Fq × σ)}
      (he : Eqv e (act G tr fin m (b, ts i) >>= fun r =>
        pure (r.1, st (Function.update ts i r.2.1.2) (r.2.2 ++ ms)))) :
      Eqv ((e >>= fun r => (k r.1).serve h r.2) >>= last) (act G tr fin m (b, ts i) >>= fun r =>
        value (act G tr fin) last' (k r.1) (Function.update (fun i => (b, ts i)) i r.2.1) (r.2.2 ++ ms)) := by
    rw [bind_assoc]
    refine (he.bind_left _).trans ?_
    rw [bind_assoc]
    refine Eqv.bind_right fun r hr => ?_
    obtain ⟨v, ⟨b', c⟩, l⟩ := r
    obtain rfl : b' = b := flag_kept hr
    rw [← flag_update]
    exact ih _ _ _
  induction p generalizing ts ms with
  | ret f => exact Eqv.of_eq (hl f ts ms)
  | coin n k ih => exact Eqv.bind_right (p := .coin n .ret) fun j _ => ih j ts ms
  | ask x k ih =>
    cases x with
    | hash x =>
      rw [serve_ask, hash, bind_assoc, bind_assoc]
      exact Eqv.bind_right fun o _ => ih o ts ms
    | step i => exact acts k none i ts ms ih (step i ts ms)
    | message i m => exact acts k (some m) i ts ms ih (message i m ts ms)

theorem shifted_back {n len m B : ℕ} {a : ℤ} {v : Fin n → Fq} (h : ∀ i, ∃ x : ℤ, -a ≤ x ∧ x < B - a ∧ v i = x)
    (hm : 0 < m) (hB : B ^ m ≤ q) (hn : n ≤ m * len) (i : Fin n) :
    (((nth (pack len m B (v + const a)) (i / m)).val / B ^ (i % m : ℕ) % B : ℕ) : Fq) - a = v i := by
  choose x h0 h1 hx using h
  have e : ∀ i, (v + const a : Fin n → Fq) i = ((x i + a).toNat : Fq) := fun i => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := h0 i; omega)]
    simp [const, hx]
  rw [Signs.pack_digit (a := fun i => (x i + a).toNat) e (fun i => by have := h0 i; have := h1 i; omega) hm hB hn, ← e]
  simp [const]

end Gyre.Async.Circuit.Early
