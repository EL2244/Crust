import Gyre.Unfiltered.Proof.Base
import Gyre.Unfiltered.Witness.Play2
import Gyre.Unfiltered.Witness.PlayBase
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Witness
open Classical

variable {α : Type} {n : ℕ} {h : Bytes → Out} {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {tr : Bytes}

theorem setup_under (A : Mat) : ∃ v, Under h (setup A) (v, some (0, 0)) := by
  obtain ⟨key, rfl, r⟩ := keygen_ok (h := h) A
  obtain ⟨v1, c1, u1, r⟩ := r.next
  obtain ⟨v2, c2, u2, r⟩ := r.next
  obtain ⟨v3, c3, u3, r⟩ := r.next
  obtain rfl := r.zero
  exact ⟨[v1, v2], u1.bind (u2.bind (u3.bind (.ret _)))⟩

theorem realWith_pos {𝒜 : Attacker} {last : Mat → (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St → Coin.P Bool}
    (H : ∀ rho tr v, ∃ f s, Under h ((𝒜 rho 0 0 v).serve (respond tr (realFin 0 0 0)) (St.init 0)) (f, s) ∧
      Under h (last 0 rho 0 f s) true) : 0 < Coin.Pr (realWith 𝒜 last) := by
  refine Under.Pr_pos (h := h) ((Under.unif (0 : Mat)).bind ?_)
  obtain ⟨v, u⟩ := setup_under (h := h) 0
  obtain ⟨f, s, u1, u2⟩ := H 0 (take 64 (h (pkEncode 0 0))) v
  rw [game_eq]
  exact (Under.unif 0).bind (u.bind ((Under.call _).bind (u1.bind u2)))

theorem hash_eq {s : St} (hs : s.set = fun _ => none) : s.hash = Coin.call := by funext x; rw [St.hash, hs]; rfl

theorem steps_under (fin : Finisher) {c : Attempt} : ∀ (n : ℕ) (s : St), s.set = (fun _ => none) →
    Reach h (s.attempts 0) n c → ∃ s' : St, s'.attempts 0 = c ∧ s'.set = (fun _ => none) ∧ s'.msgs = s.msgs ∧
      ∀ (k : Unit → Coin.Prog Call Call.Reply α) b,
        Under h ((k ()).serve (respond tr fin) s') b → Under h ((steps n >>= k).serve (respond tr fin) s) b
  | 0, s, hs, r => ⟨s, r.zero, hs, rfl, fun _ _ u => u⟩
  | n + 1, s, hs, r => by
    obtain ⟨v, c₁, u, r⟩ := r.next
    rw [← hash_eq hs] at u
    obtain ⟨s', e1, e2, e3, u'⟩ := steps_under fin n { s with attempts := Function.update s.attempts 0 c₁ } hs
      (by simpa using r)
    exact ⟨s', e1, e2, e3, fun k b w => Under.bind (u.map _) (u' k b w)⟩

theorem ready_under (fin : Finisher) : ∃ (s : St) (r : Ready Fq), s.attempts 0 = .ret (some r) ∧ accepts r.d r.xi r.x ∧
    s.set = (fun _ => none) ∧ ∀ (k : Unit → Coin.Prog Call Call.Reply α) b,
      Under h ((k ()).serve (respond tr fin) s) b → Under h ((steps 16 >>= k).serve (respond tr fin) (St.init 0)) b := by
  obtain ⟨r, hr, o⟩ := prepare_ok (h := h)
  have e : (St.init 0).attempts 0 = prepare 0 := by rw [St.init]
  obtain ⟨s, e1, e2, _, u⟩ := steps_under (α := α) (h := h) (tr := tr) fin 16 (St.init 0) rfl (by rw [e]; exact o)
  exact ⟨s, r, e1, hr, e2, u⟩

theorem infNorm_zero : infNorm (0 : Fin n → Fq) = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (Nat.zero_le _)

theorem verify_zeros {s : St} (hs : s.set = fun _ => none) (rho : Fin 32 → Fin 256) (m : Bytes) :
    Under (fun _ _ => 0) (verify s.hash rho A t (zeros m)) true := by
  obtain ⟨⟨mu, w1⟩, u⟩ := Under.total (fun _ _ => 0) (recompute Coin.call rho A t (zeros m))
  have d : decide (infNorm (zeros m).z < 524288 - 196 ∧ (zeros m).ct = take 48 fun _ => 0) = true := by
    refine decide_eq_true ⟨?_, ?_⟩
    · rw [zeros, infNorm_zero]; norm_num
    · rw [zeros, take, List.ofFn_const, List.take_replicate]; rfl
  rw [hash_eq hs, ← d]
  exact u.bind ((Under.call _).bind (.ret _))

theorem leaf_step {s s' : St} {i : ℕ} {v : List Fq} (l : Leaf (s.step i) (v, s')) :
    s'.msgs = s.msgs ∧ s'.set = s.set ∧ ∃ c, Leaf (next s.hash (s.attempts i)) (v, c) := by
  obtain ⟨⟨w, c⟩, l', e⟩ := leaf_map.1 l
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨rfl, rfl, c, l'⟩

theorem leaf_ready {s s' : St} {i : ℕ} {m : Bytes} {v : List Fq} {r : Ready Fq} (hr : s.attempts i = .ret (some r))
    (l : Leaf (respond tr (realFin A t s1) (.message i m) s) (v, s')) :
    v ≠ [] ∧ s'.msgs = m :: s.msgs ∧ s'.set = s.set := by
  rw [respond, hr] at l
  obtain ⟨o, _, l⟩ := leaf_bind.1 l
  obtain ⟨e1, e2, c, l⟩ := leaf_step l
  refine ⟨fun e => ?_, e1, e2⟩
  dsimp only at l
  rw [Function.update_self] at l
  have := congrArg List.length (Prod.mk.inj (leaf_pure.1 l)).1
  rw [e, List.length_ofFn] at this
  cases this

theorem respond_unready (fin : Finisher) {s : St} {i : ℕ} (m : Bytes) (hr : ¬ ∃ r, s.attempts i = .ret (some r)) :
    respond tr fin (.message i m) s = pure ([], s) := by
  rw [respond]
  split
  · exact absurd ⟨_, ‹_›⟩ hr
  · rfl

theorem leaf_respond {x : Call} {s s' : St} {v : x.Reply} (l : Leaf (respond tr (realFin A t s1) x s) (v, s')) :
    s.msgs ⊆ s'.msgs ∧ s'.set = s.set := by
  cases x with
  | hash x =>
    obtain ⟨o, _, e⟩ := leaf_map.1 l
    obtain ⟨_, rfl⟩ := Prod.mk.inj e
    exact ⟨fun _ => id, rfl⟩
  | step i => obtain ⟨e1, e2, _⟩ := leaf_step l; exact ⟨by rewrite [e1]; exact fun _ => id, e2⟩
  | message i m =>
    by_cases hr : ∃ r, s.attempts i = .ret (some r)
    · obtain ⟨r, hr⟩ := hr
      obtain ⟨_, e1, e2⟩ := leaf_ready hr l
      exact ⟨by rw [e1]; exact List.subset_cons_self _ _, e2⟩
    · rw [respond_unready _ m hr] at l
      obtain ⟨_, rfl⟩ := Prod.mk.inj (leaf_pure.1 l)
      exact ⟨fun _ => id, rfl⟩

theorem leaf_game {𝒜 : Attacker} {use : Vec 5 Fq → Vec 6 Fq → Vec 6 Fq × Finisher} {void a : α}
    {last : (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St → Coin.P α} (l : Leaf (game 𝒜 A use void last) a) :
    a = void ∨ ∃ rho s1 t tr v f s,
      Leaf ((𝒜 rho A (use s1 t).1 v).serve (respond tr (use s1 t).2) (St.init A)) (f, s) ∧
      Leaf (last rho (use s1 t).1 f s) a := by
  rw [game_eq] at l
  obtain ⟨rho, _, l⟩ := leaf_bind.1 l
  obtain ⟨⟨v, key⟩, _, l⟩ := leaf_bind.1 l
  cases key with
  | none => exact .inl (leaf_pure.1 l)
  | some key =>
    obtain ⟨o, _, l⟩ := leaf_bind.1 l
    obtain ⟨⟨f, s⟩, l₁, l⟩ := leaf_bind.1 l
    exact .inr ⟨rho, key.1, key.2, _, v, f, s, l₁, l⟩

theorem leaf_wins {rho : Fin 32 → Fin 256} {f : Forgery} {s : St} (l : Leaf (wins A rho t f s) true) :
    infNorm f.z < 524288 - 196 ∧ f.msg ∉ s.msgs := by
  obtain ⟨b, lb, l⟩ := leaf_bind.1 l
  have e := (leaf_pure.1 l).symm
  rw [Bool.and_eq_true] at e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨⟨mu, w1⟩, _, lb⟩ := leaf_bind.1 lb
  obtain ⟨o, _, lb⟩ := leaf_bind.1 lb
  exact ⟨(of_decide_eq_true (leaf_pure.1 lb).symm).1, of_decide_eq_true e⟩

end Gyre.Unfiltered.Witness
