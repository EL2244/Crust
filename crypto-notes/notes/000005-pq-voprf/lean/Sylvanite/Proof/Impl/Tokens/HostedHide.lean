import Sylvanite.Proof.Impl.Tokens.Hosted
import Sylvanite.Proof.Impl.Tokens.WholeHide
/-! `front` commutes with the choice of a side. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Engine
open Final hiding Bytes
open Sylvanite.Tok Sylvanite.Tok.Engine Final.Model machine
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R} (slack : ℕ) (code : U8)
  (mac : Bytes → Bytes → Comp Q R Bytes) (short : Bytes → Comp Q R (Option Bytes)) (k : Kind)

open Classical in
noncomputable def frontH : ∀ q : TimedH, Host × List (Bool × U64) →
    M.Adv HQ (HQ.Ans Leak) (q.Ans Leak × Host × List (Bool × U64))
  | (.new c₀ c₁ j, _), (s, p) =>
    match admitted code k c₀, admitted code k c₁ with
    | some z₀, some z₁ => if c₁ = { c₀ with cells := c₁.cells } then
        (fun ok => (ok, if ok then ({ s with objs := s.objs ++ [⟨j / 3, none, 0, false⟩] }, p ++ [(c₀.sealed, 0#u64)]) else (s, p))) <$>
          call (RG := HQ.Ans Leak) (.new z₀ z₁ j)
      else pure (false, s, p)
    | _, _ => pure (false, s, p)
  | (.start n op x y now, _), (s, p) =>
    match s.objs[n]? with
    | some o => if s.latest o.user ≤ now.val + slack then
        (fun a => (a, if a.isSome then (s.saw n o.user a now.val false, p.modify n (·.1, now)) else (s, p))) <$>
          call (RG := HQ.Ans Leak) (.start n op x y now)
      else pure (none, s, p)
    | none => pure (none, s, p)
  | (.step n ev fault, now), (s, p) =>
    match s.objs[n]?, p[n]? with
    | some ⟨j, some a, t, d⟩, some x => if ¬ ended a ∧ Timely slack (s.latest j) t now.val d a then do
        let r ← call (RG := HQ.Ans Leak) (.step n (← alone (hon (offer mac short x.1 ev a))) fault)
        if Stale x.2 now ∧ r.2.any (timed (d || asks a)) then
          (fun _ => (([], some (.Fail .Network)), s.saw n j (some (.Fail .Network)) now.val (d || asks a), p)) <$>
            call (RG := HQ.Ans Leak) (.start n 1#u8 (.new _) (.new _) x.2)
        else pure (([], r.2), if r.2.isSome then s.saw n j r.2 now.val (d || asks a) else s, p)
      else pure (([], none), s, p)
    | _, _ => pure (([], none), s, p)

theorem completed_eq {cfg c} (h : admitted code k cfg = some c) : completed cfg = c := by
  unfold admitted at h; unfold completed
  rcases e : (val (kind.kind cfg.kind.value)).join with _ | x <;> rw [e] at h
  · cases h
  · simp only [Option.bind_some] at h
    split at h
    · exact Option.some.inj h
    · cases h

theorem admitted_both {s c₀ c₁} (e : c₁ = { c₀ with cells := c₁.cells }) (a : Admitted s (completed c₀) (completed c₁)) :
    (admitted code k c₀).isSome = (admitted code k c₁).isSome := by
  have k' : c₁.kind = c₀.kind := by rw [e]
  obtain ⟨a₀, a₁, -⟩ := a
  unfold admitted; unfold completed at a₀ a₁
  rw [k'] at a₁ ⊢
  rcases h : (val (kind.kind c₀.kind.value)).join with _ | x
  · simp only [Option.bind_none]
  · simp only [h, Option.elim_some] at a₀ a₁
    simp only [Option.bind_some, a₀, a₁, true_and]
    split <;> rfl

theorem front_side (b) (q : TimedH) (s : Host × List (Bool × U64)) (c : List (Bytes × Bytes)) :
    Bis (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2 = o'.2 ∧ o.2 = o'.1.2)
      (wrap (front (M := M) (Leak := Leak) slack code mac short k) (timedSide b q c) s)
      (wrap (side b) (frontH slack code mac short k q s) c) := by
  obtain ⟨s, p⟩ := s
  obtain ⟨⟨c₀, c₁, j⟩ | ⟨n, op, x, y, now⟩ | ⟨n, ev, f⟩, t⟩ := q
  · simp only [timedSide, frontH]
    by_cases a : c₁ = { c₀ with cells := c₁.cells } ∧ Admitted c (completed c₀) (completed c₁)
    · have both := admitted_both code k a.1 a.2
      have sl : c₁.sealed = c₀.sealed := by rw [a.1]
      simp only [if_pos a, wrap_map, wrap_call, front]
      rcases e₀ : admitted code k c₀ with _ | z₀ <;> rcases e₁ : admitted code k c₁ with _ | z₁ <;>
        simp only [e₀, e₁, Option.isSome_none, Option.isSome_some, reduceCtorEq] at both
      · cases b <;> simp only [if_true, Bool.false_eq_true, if_false, e₀, e₁] <;> exact .pure ⟨rfl, rfl, rfl⟩
      · have ad := a.2
        rw [completed_eq code k e₀, completed_eq code k e₁] at ad ⊢
        simp only [if_pos a.1, wrap_map, wrap_call, side, if_pos ad, Functor.map_map]
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false, e₀, e₁, sl, Option.elim_some, Functor.map_map] <;>
          exact .query _ fun r => .pure ⟨rfl, rfl, rfl⟩
    · simp only [if_neg a]
      split
      · rename_i e₀ e₁
        split
        · rw [completed_eq code k e₀, completed_eq code k e₁] at a
          simp only [wrap_map, wrap_call, side, if_neg fun h => a ⟨‹_›, h⟩]
          exact .pure ⟨rfl, rfl, rfl⟩
        · exact .pure ⟨rfl, rfl, rfl⟩
      · exact .pure ⟨rfl, rfl, rfl⟩
  · simp only [timedSide, frontH]
    by_cases a : op ≠ 0#u8
    · simp only [if_pos a, wrap_map, wrap_call, front]
      rcases s.objs[n]? with _ | o
      · exact .pure ⟨rfl, rfl, rfl⟩
      · dsimp only
        split
        · simp only [wrap_map, wrap_call, side, if_pos a, Functor.map_map]
          exact .query _ fun r => .pure ⟨rfl, rfl, rfl⟩
        · exact .pure ⟨rfl, rfl, rfl⟩
    · simp only [if_neg a]
      rcases s.objs[n]? with _ | o
      · exact .pure ⟨rfl, rfl, rfl⟩
      · dsimp only
        split
        · simp only [wrap_map, wrap_call, side, if_neg a]
          exact .pure ⟨rfl, rfl, rfl⟩
        · exact .pure ⟨rfl, rfl, rfl⟩
  · simp only [timedSide, frontH, wrap_map, wrap_call, front]
    rcases e : s.objs[n]? with _ | ⟨j, _ | a, u, d⟩ <;> rcases p[n]? with _ | x <;>
      try exact .pure ⟨rfl, rfl, rfl⟩
    have ad : 1#u8 ≠ 0#u8 := by decide
    dsimp only
    split
    swap; · exact .pure ⟨rfl, rfl, rfl⟩
    simp only [wrap_bind, wrap_alone, wrap_call, side, map_bind, bind_map_left]
    refine .same _ fun e => .same _ fun r => ?_
    split
    · simp only [wrap_map, wrap_call, side, if_pos ad, Functor.map_map, abandon]
      exact .query _ fun _ => .pure ⟨rfl, rfl, rfl⟩
    · exact .pure ⟨rfl, rfl, rfl⟩

noncomputable def frontedH (A : M.Adv TimedH (TimedH.Ans Leak) α) : M.Adv HQ (HQ.Ans Leak) α :=
  Prod.fst <$> wrap (frontH slack code mac short k) A ({}, [])

theorem fronted_side (b) (A : M.Adv TimedH (TimedH.Ans Leak) α) :
    fronted slack code mac short k (Prod.fst <$> wrap (timedSide b) A []) =
      onSide b (frontedH slack code mac short k A) := by
  have := Bis.wrap_fst
    (k := fun q (s : _ × _) => (fun o => (o.1.1, o.1.2, o.2)) <$>
      wrap (front (M := M) (Leak := Leak) slack code mac short k) (timedSide b q s.1) s.2)
    (k' := fun q (s : _ × _) => (fun o => (o.1.1, o.1.2, o.2)) <$>
      wrap (side b) (frontH slack code mac short k q s.1) s.2)
    (fun x y => x.1 = y.2 ∧ x.2 = y.1) (by
      rintro q ⟨c, s⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
      exact (front_side slack code mac short k b q s c).map fun _ _ e => e) A
    (s := ([], ({}, []))) (t := (({}, []), [])) ⟨rfl, rfl⟩
  simp only [fronted, frontedH, onSide, wrap_map, wrap_wrap, Functor.map_map]
  exact this

theorem cost_frontH {w : (M.E ⊕ Q) ⊕ HQ → ℕ} {a c : ℕ} (h : ∀ q, w (.inr q) ≤ a * q.steps)
    (ho : ∀ sl ev x, (alone (hon (offer mac short sl ev x)) : M.Adv HQ (HQ.Ans Leak) _).Cost w c) (q : TimedH) (s) :
    (frontH (M := M) (Leak := Leak) slack code mac short k q s).Cost w ((c + a) * q.1.steps) := by
  have ask : ∀ q, (call (M := M) (RG := HQ.Ans Leak) q).Cost w (a * q.steps) := fun q => (Comp.Cost.ask ..).mono (h q)
  obtain ⟨s, p⟩ := s
  obtain ⟨⟨c₀, c₁, j⟩ | ⟨n, op, x, y, now⟩ | ⟨n, ev, fault⟩, clock⟩ := q <;> simp only [frontH]
  · repeat' split
    exacts [((ask _).map _).mono (by simp [HQ.steps]), .pure .., .pure ..]
  · repeat' split
    exacts [((ask _).map _).mono (by simp [HQ.steps]), .pure .., .pure ..]
  · split
    swap; · exact .pure ..
    split
    swap; · exact .pure ..
    refine ((ho ..).bind fun e => ((ask _).mono (m := a) (by simp [HQ.steps])).bind (m := 0) fun r => ?_).mono
      (by simp [HQ.steps])
    split
    exacts [((ask _).map _).mono (by simp [HQ.steps]), .pure ..]

variable {mac short} {A : M.Adv TimedH (TimedH.Ans Leak) α} {n m d : ℕ}

theorem frontedH_bound (hm : ∀ k m, (mac k m).QBound d) (hs : ∀ pk, (short pk).QBound d) (h : Final.Model.Hashes A n)
    (h' : Calls A (·.1.steps) m) : Final.Model.Hashes (frontedH slack code mac short k A) (n + d * m) ∧
      Calls (frontedH slack code mac short k A) HQ.steps m :=
  ⟨(Hashes.wrap (fun q s => cost_frontH (a := 0) slack code mac short k (by simp)
      (fun _ _ _ => Hashes.hon (offer_bound hm hs ..)) q s) h (h'.smul d) _).map _,
    (Calls.wrap (fun q s => (cost_frontH (a := 1) (c := 0) slack code mac short k (by simp)
      (fun _ _ _ => Calls.alone ..) q s).mono (by simp)) h' _).map _⟩

end Sylvanite.Impl.Tok.Engine
