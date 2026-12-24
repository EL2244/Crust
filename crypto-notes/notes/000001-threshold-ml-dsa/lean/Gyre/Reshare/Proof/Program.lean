import Gyre.Reshare.Proof.Defs
import Gyre.Engine.Proof.After
import Gyre.Engine.Proof.Natural
import Gyre.Engine.Proof.Kinds
import Gyre.Engine.Proof.Sound
/-! # The program of a task: maps, degrees, and the run of a resharing -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header walk together
  programIn batch notesBefore spend readyIn prepareAll keyRest forget)
variable {p : Setup} {S S' : Type} {Γ : Suite}

/-- The name of one committee's game that carries the same key. -/
def Name.plain (n : Name p) : Engine.Name p := ⟨fun _ => none, [], n.key.1, n.key.2⟩
/-- The program of a resharing on the vector that it sends. -/
def moveRest (v : List S) : Plan S := .echo (.lock (.echo (.tell v .stop)))
section Ring
variable [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] (H : Bytes → Out) (E : Rho → Mat)
def gifts (new : Committee p) (s1 : Vec 5 S) (τ : ℕ → S) : List S := (List.finRange p.N).flatMap (gift new s1 τ)
theorem program_keygen (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) (c : Committee p) :
    program Γ H E n s1 τ (.keygen c) = programIn Γ H E n s1 τ (.keygen : Engine.Task p) := rfl
theorem program_sign (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) (name : Name p) (w B : ℕ) :
    program Γ H E n s1 τ (.sign name w B) = programIn Γ H E n s1 τ (.sign name.plain w B) := rfl
theorem program_reshare (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) (old : Name p) (new : Committee p) :
    program Γ H E n s1 τ (.reshare old new) = if 1280 * new.f ≤ n then moveRest (gifts new s1 τ) else .stop := rfl
/-- A program is one of a single committee, that of a resharing, or empty. -/
theorem program_cases (n : ℕ) (k : Kind p) :
    (∃ t : Engine.Task p, ∀ (S : Type) [CommRing S] [Algebra Fq S] (s1 : Vec 5 S) (τ : ℕ → S),
      program Γ H E n s1 τ k = programIn Γ H E n s1 τ t) ∨
    (∃ old new, k = .reshare old new ∧ 1280 * new.f ≤ n ∧ ∀ (S : Type) [CommRing S] [Algebra Fq S] (s1 : Vec 5 S) (τ : ℕ → S),
      program Γ H E n s1 τ k = moveRest (gifts new s1 τ)) ∨
    ∀ (S : Type) [CommRing S] [Algebra Fq S] (s1 : Vec 5 S) (τ : ℕ → S), program Γ H E n s1 τ k = .stop := by
  cases k with
  | keygen c => exact .inl ⟨.keygen, fun _ _ _ _ _ => rfl⟩
  | sign name w B => exact .inl ⟨.sign name.plain w B, fun _ _ _ _ _ => rfl⟩
  | reshare old new =>
    by_cases h : 1280 * new.f ≤ n
    · exact .inr (.inl ⟨old, new, rfl, h, fun _ _ _ _ _ => by rw [program_reshare, if_pos h]⟩)
    · exact .inr (.inr fun _ _ _ _ _ => by rw [program_reshare, if_neg h])
theorem gift_map (φ : S →ₐ[Fq] S') (new : Committee p) (s1 : Vec 5 S) (τ : ℕ → S) (j : Party p) :
    gift new (φ ∘ s1) (φ ∘ τ) j = (gift new s1 τ j).map φ := by
  simp only [gift, List.map_ofFn]
  congr 1; funext i
  simp [map_sum]
theorem gifts_map (φ : S →ₐ[Fq] S') (new : Committee p) (s1 : Vec 5 S) (τ : ℕ → S) :
    gifts new (φ ∘ s1) (φ ∘ τ) = (gifts new s1 τ).map φ := by
  have key : ∀ (f : Party p → List S) (g : Party p → List S'), (∀ j, g j = (f j).map φ) → ∀ l : List (Party p),
      l.flatMap g = (l.flatMap f).map φ := fun f g h l => by rw [List.map_flatMap, funext h]
  exact key _ _ (gift_map φ new s1 τ) _
theorem length_gift (new : Committee p) (s1 : Vec 5 S) (τ : ℕ → S) (j : Party p) : (gift new s1 τ j).length = 1280 :=
  List.length_ofFn
theorem program_map (φ : S →ₐ[Fq] S') (G : Γ.Good) (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) (k : Kind p) :
    program Γ H E n (φ ∘ s1) (φ ∘ τ) k = (program Γ H E n s1 τ k).map φ := by
  cases k with
  | keygen c => exact Engine.programIn_map φ G H E n s1 τ (.keygen : Engine.Task p)
  | sign name w B => exact Engine.programIn_map φ G H E n s1 τ (.sign name.plain w B)
  | reshare old new =>
    simp only [program_reshare]; split_ifs
    · rw [gifts_map]; rfl
    · rfl
end Ring

theorem flatMap_slice {β : Type} (f : β → List Fq) (hf : ∀ x, (f x).length = 1280) (l : List β) (i : ℕ) (x : β)
    (h : l[i]? = some x) : ((l.flatMap f).drop (1280 * i)).take 1280 = f x := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [hf]
    | succ i =>
      rw [List.flatMap_cons, show 1280 * (i + 1) = (f a).length + 1280 * i by rw [hf]; ring, List.drop_length_add_append]
      exact ih i (by simpa using h)
theorem slice_gifts (new : Committee p) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (j : Party p) : slice (gifts new s1 τ) j = gift new s1 τ j :=
  flatMap_slice _ (length_gift new s1 τ) _ _ _ (by simp)

/-- The run of a resharing. -/
theorem moveRest_run (v : List S) (V : View p) :
    (V = [] ∧ (moveRest v).run V = (moveRest v, false)) ∨
    (V = [.echoed] ∧ (moveRest v).run V = (.echo (.tell v .stop), true)) ∨
    (V = [.echoed, .echoed] ∧ (moveRest v).run V = (.tell v .stop, true)) ∨
    (V ≠ [] ∧ V ≠ [.echoed] ∧ V ≠ [.echoed, .echoed] ∧ (moveRest v).run V = (.stop, decide (V.head? = some .echoed))) := by
  match V with
  | [] => exact .inl ⟨rfl, rfl⟩
  | [e] => cases e <;> simp [moveRest, Plan.run, Plan.after]
  | [e, e'] => cases e <;> cases e' <;> simp [moveRest, Plan.run, Plan.after]
  | e :: e' :: e'' :: V =>
    refine .inr (.inr (.inr ⟨by simp, by simp, by simp, ?_⟩))
    rw [Plan.run_cons, Plan.run_cons, Plan.run_cons]
    cases e <;> cases e' <;> cases e'' <;> simp [moveRest, Plan.after, Plan.stop_run]
theorem moveRest_true (v : List Fq) (V : View p) : (moveRest v).True V := by
  have stop : ∀ V : View p, (Plan.stop : Plan Fq).True V := by
    intro V; induction V with
    | nil => trivial
    | cons e V ih => exact ⟨by simp, by rw [Plan.stop_after]; exact ih⟩
  match V with
  | [] => trivial
  | [e] => cases e <;> simp [moveRest, Plan.True]
  | [e, e'] => cases e <;> cases e' <;> simp [moveRest, Plan.True, Plan.after]
  | e :: e' :: e'' :: V => cases e <;> cases e' <;> cases e'' <;> simp [moveRest, Plan.True, Plan.after, stop]
theorem moveRest_locksAt (v : List S) (V : View p) : (moveRest v).LocksAt V ↔ V = [.echoed] := by
  constructor
  · rintro ⟨h1, h2⟩
    match V with
    | [] => simp [Plan.run] at h1
    | [e] => cases e <;> simp [moveRest, Plan.run, Plan.after] at h1 ⊢
    | e :: e' :: V =>
      exfalso
      rcases moveRest_run v (e :: e' :: V) with h | h | h | h
      · simp at h
      · simp at h
      · obtain ⟨hV, -⟩ := h
        simp only [List.cons.injEq] at hV
        obtain ⟨rfl, rfl, rfl⟩ := hV
        simp [moveRest, Plan.run, Plan.after] at h2
      · rw [h.2.2.2] at h1
        have he : e = .echoed := by simpa using h1
        subst he
        have := Plan.locked_mono (moveRest v) (V := [.echoed]) (W := (Event.echoed :: e' :: V).dropLast) (by simp) rfl
        rw [this] at h2; cases h2
  · rintro rfl; exact ⟨rfl, rfl⟩

variable (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)
include G in
theorem program_low {f : ℕ} (n : ℕ) (k : Kind p) (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (hs : ∀ i, (s1 i).natDegree ≤ f)
    (hτ : ∀ x, (τ x).natDegree ≤ f) : (program Γ H E n s1 τ k).Low f := by
  cases k with
  | keygen c => exact Engine.low_programIn G H E n (.keygen : Engine.Task p) s1 τ hs hτ
  | sign name w B => exact Engine.low_programIn G H E n (.sign name.plain w B) s1 τ hs hτ
  | reshare old new =>
    simp only [program_reshare]; split_ifs
    · refine ⟨fun x hx => ?_, trivial⟩
      obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact (natDegree_add_le _ _).trans (max_le (hs i)
        (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_smul_le _ _).trans (hτ _)))
    · trivial
include G in
theorem skeleton_eq [CommRing S] [Algebra Fq S] (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p))
    (s1 : Vec 5 S) (τ : ℕ → S) (V : View p) :
    let c := (program Γ H E (size sid D) s1 τ sid.1.kind).run V
    skeleton Γ H E sid (.dealt D h :: V) = (c.1.map fun _ => ⟨⟩, c.2) :=
  (congrArg (·.run V) (program_map H E (forget S) G (size sid D) s1 τ sid.1.kind)).trans (Plan.run_map _ _ _)
include G in
theorem skeleton_sharing (ω : Coins p) (sid : Sid p) (V : View p) :
    skeleton Γ H E sid V = ((sharing Γ H E ω sid V).1.map fun _ => ⟨⟩, (sharing Γ H E ω sid V).2) := by
  match V with
  | .dealt D h :: V => exact skeleton_eq G H E sid D h _ _ V
  | [] | .sums _ :: _ | .coin _ :: _ | .echoed :: _ | .shown _ :: _ | .told :: _ | .message _ :: _ => rfl
include G in
theorem skeleton_node (ω : Coins p) (s : State p) (sid : Sid p) (j : Party p) (V : View p) :
    skeleton Γ H E sid V = ((node Γ H E ω s sid j V).1.map fun _ => ⟨⟩, (node Γ H E ω s sid j V).2) := by
  match V with
  | .dealt D h :: V => exact skeleton_eq G H E sid D h _ _ V
  | [] | .sums _ :: _ | .coin _ :: _ | .echoed :: _ | .shown _ :: _ | .told :: _ | .message _ :: _ => rfl
include G in
theorem skeleton_clear (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (s1 : Vec 5 Fq)
    (V : View p) : skeleton Γ H E sid (.dealt D h :: V) =
      (((clear Γ H E ω sid D h s1).run V).1.map fun _ => ⟨⟩, ((clear Γ H E ω sid D h s1).run V).2) :=
  skeleton_eq G H E sid D h _ _ V
include G in
theorem program_eval (n : ℕ) (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (k : Kind p) (x : Fq) :
    program Γ H E n (fun i => (s1 i).eval x) (fun y => (τ y).eval x) k = (program Γ H E n s1 τ k).map (eval x) := by
  have := program_map H E (aeval x : Fq[X] →ₐ[Fq] Fq) G n s1 τ k
  simp only [coe_aeval_eq_eval] at this
  exact this
include G in
theorem run_eval (n : ℕ) (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (k : Kind p) (x : Fq) (V : View p) :
    (program Γ H E n (fun i => (s1 i).eval x) (fun y => (τ y).eval x) k).run V =
      (((program Γ H E n s1 τ k).run V).1.map (eval x), ((program Γ H E n s1 τ k).run V).2) :=
  (congrArg (·.run V) (program_eval G H E n s1 τ k x)).trans (Plan.run_map _ _ _)
include G in
theorem clear_run (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (V : View p) :
    (clear Γ H E ω sid D h fun i => (sid.1.name.elim 0 (keyPoly Γ H E ω) i).eval 0).run V =
      ((sharing Γ H E ω sid (.dealt D h :: V)).1.map (eval 0), (sharing Γ H E ω sid (.dealt D h :: V)).2) :=
  run_eval G H E _ _ (tapePoly ω sid D h) sid.1.kind 0 V

/-! ## Bad challenges -/
variable (Γ)
theorem exists_badCoin (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) :
    ∃ bad : View p → Finset (Ext Fq), (∀ V, #(bad V) ≤ 16 ^ 6) ∧ ∀ s1 V, (clear Γ H E ω sid D h s1).LocksAt V →
      (clear Γ H E ω sid D h s1).Sized V → (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) →
      (∀ V₀ o, V = V₀ ++ [.shown o] → o = ((clear Γ H E ω sid D h s1).run V₀).1.front.2.1) →
      (clear Γ H E ω sid D h s1).True V := by
  suffices hs : Engine.Sound.Safe p True (fun s1 => clear Γ H E ω sid D h s1) ∨ ∀ s1 V, (clear Γ H E ω sid D h s1).True V by
    rcases hs with ⟨-, bad, hc, hb⟩ | hs
    · exact ⟨bad, hc, fun k V h1 h2 h3 h4 => (hb k V ⟨h1, h2, h3, h4⟩).2⟩
    · exact ⟨fun _ => ∅, by simp, fun k V _ _ _ _ => hs k V⟩
  obtain ⟨⟨kind, r⟩, M⟩ := sid
  cases kind with
  | keygen c =>
    left
    simp only [clear, program]
    split_ifs
    · exact (Engine.Sound.safe_bySums _ (fun (_ : Vec 5 Fq) (k : Option (Material Fq)) => k.elim .stop fun k => .echo <|
        Engine.byShows (fun x => .store x.1 x.2 k.s1) (keyFinish E k)) _ []).mono fun _ => trivial
    · exact Engine.Sound.safe_stop _
  | sign name w B =>
    left
    simp only [clear, program]
    split_ifs
    · unfold Engine.sign
      exact (Engine.Sound.safe_bySums _ _ _ []).mono fun _ => trivial
    · exact Engine.Sound.safe_stop _
  | reshare old new =>
    simp only [clear, program_reshare]
    split_ifs
    · exact .inr fun _ V => moveRest_true _ V
    · exact .inl (Engine.Sound.safe_stop _)
theorem badCoin_card (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (V : View p) :
    #(badCoin Γ H E ω sid D h V) ≤ 16 ^ 6 := (epsilon_spec (exists_badCoin Γ H E ω sid D h)).1 V
theorem badCoin_spec (ω : Coins p) (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (s1 : Vec 5 Fq)
    (V : View p) (hlock : (clear Γ H E ω sid D h s1).LocksAt V) (hsize : (clear Γ H E ω sid D h s1).Sized V)
    (hluck : ∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ badCoin Γ H E ω sid D h V₀)
    (hends : ∀ V₀ o, V = V₀ ++ [.shown o] → o = ((clear Γ H E ω sid D h s1).run V₀).1.front.2.1) :
    (clear Γ H E ω sid D h s1).True V := (epsilon_spec (exists_badCoin Γ H E ω sid D h)).2 s1 V hlock hsize hluck hends
end Gyre.Reshare
