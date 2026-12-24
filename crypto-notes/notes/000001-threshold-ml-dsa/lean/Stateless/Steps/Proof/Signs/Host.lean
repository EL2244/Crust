import Stateless.Steps.Proof.Completes.Late
/-! # The coordinator through the game's host, on fixed answers -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Stateless.Sessions (Index label)

section State
variable {Q α β σ : Type} {R : Q → Type} (o : (x : Q) → R x)
theorem res_st_bind (p : StateT σ (Prog Q R) α) (f : α → StateT σ (Prog Q R) β) (z : σ) :
    res o ((p >>= f) z) = (res o (p z)).bind fun a => res o (f a.1 a.2) := res_bind o (p z) _
theorem res_st_each {n : ℕ} (f : Fin n → StateT σ (Prog Q R) α) (v : Fin n → α) (e : ∀ i z, res o (f i z) = some (v i, z)) (z : σ) :
    res o (each n f z) = some (v, z) := by
  induction n with
  | zero => exact congrArg (fun x => some (x, z)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, res_st_bind, e, Option.bind_some, res_st_bind, ih _ (fun i => v i.succ) fun i => e i.succ]
    exact congrArg (fun x => some (x, z)) (Fin.cons_self_tail v)
theorem res_st_three (f : Fin 3 → StateT σ (Prog Q R) α) (v : Fin 3 → α) (note : Fin 3 → σ → σ)
    (e : ∀ i z, res o (f i z) = some (v i, note i z)) (z : σ) : res o (each 3 f z) = some (v, note 2 (note 1 (note 0 z))) := by
  simp only [each_succ, each_zero, res_st_bind, e, Option.bind_some]
  refine congrArg (fun x => some (x, _)) (funext fun i => ?_)
  fin_cases i <;> rfl
theorem res_run_bind {p : OptionT (Prog Q R) α} {a : α} (e : ev o p = some a) (f : α → OptionT (Prog Q R) β) :
    res o (p >>= f).run = res o (f a).run := by
  rw [OptionT.run_bind, Option.elimM, res_bind, res_of_ev o e]; rfl
end State

variable {P : Setup}
/-- The dealer's rounds do not read `g`. -/
theorem rounds_dealer {Q Memo : Type} {R : Q → Type} (h : Hook P Q R Memo) (A : Mat) (l : Dig) (rq : Request P)
    (g g' : Index → Vec 5 (ZMod 8)) : rounds h A l rq 0 g = rounds h A l rq 0 g' := by
  have : round h A rq.sess l g 0 = round h A rq.sess l g' 0 := by
    funext n V inbox z
    simp only [round, if_true]
  simp only [rounds, this]

theorem party_injective {s : Sess} (h : s.S.Distinct) : Injective s.party := by
  obtain ⟨h1, h2, h3⟩ := h
  intro x y e
  obtain rfl | rfl | rfl := place_cases x <;> obtain rfl | rfl | rfl := place_cases y <;>
    first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›

/-- What the host notes of a request that starts at place `y`. -/
def noted (J : Party) (l : Dig) (s : Sess) (y : Place) (z : Notes) : Notes := if s.party y = J then z else
  ⟨insert (s.party y, l) z.took, if y ≠ 0 ∧ s.kind = .attempts then insert s.S z.started else z.started, insert s.S.msg z.asked⟩

theorem noted_all {J : Party} {l : Dig} {s : Sess} (h : s.S.Distinct) (z : Notes) :
    (noted J l s 2 (noted J l s 1 (noted J l s 0 z))).Approved l ∧ s.S.msg ∈ (noted J l s 2 (noted J l s 1 (noted J l s 0 z))).asked := by
  have ne {x y : Place} (e : x ≠ y) : s.party x ≠ s.party y := (party_injective h).ne e
  let Has (x : Place) (z : Notes) := (s.party x, l) ∈ z.took ∧ s.S.msg ∈ z.asked
  have new {x : Place} (e : s.party x ≠ J) (z) : Has x (noted J l s x z) := by
    rw [noted, if_neg e]; exact ⟨Set.mem_insert .., Set.mem_insert ..⟩
  have old {x : Place} (y : Place) {z} (e : Has x z) : Has x (noted J l s y z) := by
    by_cases c : s.party y = J
    · rwa [noted, if_pos c]
    · rw [noted, if_neg c]; exact ⟨Set.mem_insert_of_mem _ e.1, Set.mem_insert ..⟩
  have h0 (e : s.party 0 ≠ J) := old 2 (old 1 (new e z))
  have h1 (e : s.party 1 ≠ J) := old 2 (new e (noted J l s 0 z))
  have h2 (e : s.party 2 ≠ J) := new e (noted J l s 1 (noted J l s 0 z))
  by_cases e0 : s.party 0 = J
  · have e1 := e0 ▸ ne (x := 1) (y := 0) (by decide)
    exact ⟨⟨_, _, ne (by decide), (h1 e1).1, (h2 (e0 ▸ ne (x := 2) (y := 0) (by decide))).1⟩, (h1 e1).2⟩
  by_cases e1 : s.party 1 = J
  · exact ⟨⟨_, _, ne (by decide), (h0 e0).1, (h2 (e1 ▸ ne (x := 2) (y := 1) (by decide))).1⟩, (h0 e0).2⟩
  · exact ⟨⟨_, _, ne (by decide), (h0 e0).1, (h1 e1).1⟩, (h0 e0).2⟩

theorem res_answer {Z Memo : Type} {V : Z → Type} {H : Bytes → Out} {A : Mat} {pk : PK} {J : Party}
    {h : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Memo} {o : (x : Z ⊕ Own P) → Two V (Own.Reply P) x} {s : Sess} {y : Place}
    {fs : List Given} {ds : List (Delivery P)} {g : Index → Vec 5 (ZMod 8)} {r : Option (Reply P)} {l : Dig}
    (hl : label (muOf H pk s.S.msg) = l) (h₁ : ev o (start h l ⟨s.party y, s, fs, ds⟩) = some (y, g))
    (h₂ : res o (rounds h A l ⟨s.party y, s, [], ds⟩ y g).run = some r) (z : Notes) :
    res o (answer H A pk J h ⟨s.party y, s, fs, ds⟩ z) = some (r, noted J l s y z) := by
  subst hl
  unfold answer noted
  dsimp only
  split_ifs with e
  · rw [res_map, res_run_bind o h₁]
    erw [h₂]; rfl
  all_goals
    rw [host, if_neg e, res_bind, res_of_ev o h₁, Option.bind_some]
    dsimp only
    rw [res_bind]
    erw [h₂]
    simp only [Option.bind_some, res_pure, *, if_true, if_false, and_self, not_false_eq_true, ne_eq]

namespace Scene
variable {Q σ : Type} {R : Q → Type} (w : Scene P Q R)

/-- A coordinator whose requests get the replies of the session gives reply `n` of the session. -/
theorem res_coordinate (ask : Place → Request P → StateT σ (Prog Q R) (Option (Reply P))) (facts : Place → List Given)
    (note : Place → σ → σ) (n : ℕ) (h : ∀ m ≤ n, ∀ y z,
      res w.o (ask y ⟨w.s.party y, w.s, facts y, w.dels m y⟩ z) = some (w.reply (w.dels m) y, note y z)) (z : σ) :
    ∃ z', res w.o (coordinate ask (fun x => StateT.lift (slotOf w.h x)) w.s facts n z) =
      some (w.reply (w.dels n), note 2 (note 1 (note 0 z'))) := by
  have all {m : ℕ} (hm : m ≤ n) := res_st_three w.o _ _ note (h m hm)
  have slot (x : Option (Wire P)) (z : σ) : res w.o ((StateT.lift (slotOf w.h x) : StateT σ (Prog Q R) _) z) = some (w.slot x, z) := by
    rw [StateT.lift, res_bind, w.res_slotOf]; rfl
  have fold (m : ℕ) (hm : m ≤ n) : ∃ z', res w.o ((List.range m).foldlM (m := StateT σ (Prog Q R))
      (fun (ds : Place → List (Delivery P)) _ => do
        let r ← each 3 fun y => ask y ⟨w.s.party y, w.s, facts y, ds y⟩
        let slots ← each 3 fun x => each 3 fun y => StateT.lift (slotOf w.h ((r x).bind fun m => m.out y))
        pure fun y => ds y ++ [⟨fun x => (r x).bind fun m => m.out y, slots⟩]) (fun _ => []) z) = some (w.dels m, z') := by
    induction m with
    | zero => exact ⟨z, rfl⟩
    | succ m ih =>
      obtain ⟨z', e⟩ := ih (by omega)
      rw [List.range_succ, List.foldlM_append, res_st_bind, e, Option.bind_some, List.foldlM_cons, res_st_bind, res_st_bind,
        all (by omega), Option.bind_some, res_st_bind, res_st_each _ _ _ fun x => res_st_each _ _ _ fun y => slot _]
      exact ⟨_, rfl⟩
  obtain ⟨z', e⟩ := fold n le_rfl
  refine ⟨z', ?_⟩
  rw [coordinate, res_st_bind]
  erw [e]
  exact all le_rfl z'

/-! ## Start -/

theorem ev_start {y : Place} (fs : List Given) (ds : List (Delivery P)) (h : y = 0 ∨ w.s.kind = .nonces) :
    ev w.o (start w.h w.l ⟨w.s.party y, w.s, fs, ds⟩) = some (y, 0) := by
  have find : (List.finRange 3).find? (fun x => decide (w.s.party x = w.s.party y)) = some y := by
    simp only [(party_injective w.valid.1).eq_iff]; clear * -; revert y; decide
  unfold start
  dsimp only
  rw [ev_bind, ev_need _ w.valid, Option.bind_some, ev_bind, find, ev_some', Option.bind_some, if_pos h]
  rfl

/-- An evaluator of a session for attempts on nonce 0 from attempt 0 starts on one fact, the rounding of nonce 0. -/
theorem ev_start_fact {y : Place} (hy : y ≠ 0) (hk : w.s.kind = .attempts) {hi : ℕ}
    (hs : ∀ ν, w.s.S.items ν = if ν = 0 then some (0, hi) else none) (g : Vec 5 (ZMod 8)) (f : Given) (hf : f.1 = .rounded 0 g)
    (hh : ev w.o (holds w.h w.s w.l y f) = some ()) (ds : List (Delivery P)) :
    ev w.o (start w.h w.l ⟨w.s.party y, w.s, [f], ds⟩) = some (y, fun ν => if ν = 0 then g else 0) := by
  have find : (List.finRange 3).find? (fun x => decide (w.s.party x = w.s.party y)) = some y := by
    simp only [(party_injective w.valid.1).eq_iff]; clear * -; revert y; decide
  have given (ν) : givenG [f] ν = if ν = 0 then some g else none := by
    simp only [givenG, List.findSome?_cons, hf, eq_comm (a := ν)]
    split_ifs <;> rfl
  unfold start
  dsimp only
  rw [ev_bind, ev_need _ w.valid, Option.bind_some, ev_bind, find, ev_some', Option.bind_some, if_neg (by simp [hy, hk]), ev_bind]
  rw [List.forM, ev_bind, hh, Option.bind_some, List.forM, ev_pure, Option.bind_some, ev_bind, ev_need, Option.bind_some, ev_pure]
  · simp only [given]
    refine congrArg (fun x => some (y, x)) (funext fun ν => ?_)
    split_ifs <;> rfl
  · intro ν
    simp only [hs, given]
    refine ⟨fun r hr => ?_, fun _ ⟨ν', h1, h2⟩ => ?_⟩
    · split_ifs at hr ⊢
      · cases hr; exact ⟨rfl, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
      · cases hr
    · split_ifs at h2 with h3
      · exact absurd (h3 ▸ h1) (Fin.not_lt_zero _)
      · cases h2
end Scene
end Stateless.Steps.Honest
