import SpongeKem.CastWalk
/-! Programs that go step by step together. -/
namespace E2E.AO
open MM Classical Skel Skel.Dist Skel.Prog E2E

/-- rq relates queries, g carries answers back, R relates results. -/
inductive Sim {Q A Q' A' α α' : Type} (rq : Q → Q' → Prop) (g : A' → A) (R : α → α' → Prop) : Prog Q A α → Prog Q' A' α' → Prop
  | ret {x y} : R x y → Sim rq g R (.ret x) (.ret y)
  | ask {q q' k k'} : rq q q' → (∀ a, Sim rq g R (k (g a)) (k' a)) → Sim rq g R (.ask q k) (.ask q' k')
  | coin {β β' : Type} {d : Dist β} {d' : Dist β'} (φ : β → β') {k k'} : (∀ t, d'.E t = d.E fun b => t (φ b)) →
      (∀ b, Sim rq g R (k b) (k' (φ b))) → Sim rq g R (.coin d k) (.coin d' k')
variable {Q A Q' A' α α' β β' : Type} {rq : Q → Q' → Prop} {g : A' → A} {R : α → α' → Prop} {S : β → β' → Prop}
theorem Sim.same {d : Dist β} {k k'} (h : ∀ b, Sim rq g R (k b) (k' b)) : Sim rq g R (.coin d k) (.coin d k') := .coin id (fun _ => rfl) h
theorem Sim.fail : Sim rq g R Prog.fail Prog.fail := .same fun b => nomatch b
theorem Sim.bind {T T'} (h : Sim rq g S T T') {k k'} (hk : ∀ x y, S x y → Sim rq g R (k x) (k' y)) : Sim rq g R (T.bind k) (T'.bind k') := by
  induction h with
  | ret r => exact hk _ _ r
  | ask r _ ih => exact .ask r ih
  | coin φ e _ ih => exact .coin φ e ih
theorem Sim.map {T T'} (h : Sim rq g S T T') {u v} (e : ∀ x y, S x y → R (u x) (v y)) : Sim rq g R (T.map u) (T'.map v) :=
  h.bind fun x y r => .ret (e x y r)
theorem Sim.ite {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {a b a' b'} (e : c' ↔ c) (h : c → Sim rq g R a a') (h' : ¬ c → Sim rq g R b b') :
    Sim rq g R (@ite _ c i a b) (@ite _ c' i' a' b') := by
  by_cases x : c
  · rw [if_pos x, if_pos (e.2 x)]; exact h x
  · rw [if_neg x, if_neg fun y => x (e.1 y)]; exact h' x
/-- Both sides under wrappers that go together. -/
theorem Sim.via {C B C' B' τ τ' : Type} {rc : C → C' → Prop} {b : B' → B} {I : τ → τ' → Prop} {f : τ → C → Prog Q A (B × τ)}
    {f' : τ' → C' → Prog Q' A' (B' × τ')} (hf : ∀ t t' c c', I t t' → rc c c' → Sim rq g (fun r r' => r.1 = b r'.1 ∧ I r.2 r'.2) (f t c) (f' t' c'))
    {T T'} (h : Sim rc b R T T') : ∀ {t t'}, I t t' → Sim rq g (fun r r' => R r.1 r'.1 ∧ I r.2 r'.2) (T.via f t) (T'.via f' t') := by
  induction h with
  | ret r => exact fun i => .ret ⟨r, i⟩
  | ask r _ ih => exact fun i => (hf _ _ _ _ i r).bind fun x y e => e.1 ▸ ih y.1 e.2
  | coin φ e _ ih => exact fun i => .coin φ e fun x => ih x i

section
variable {X X' V V' : Type} {c : X → X'} (hc : ∀ x y, c x = c y → x = y)
/-- A table with new keys and values. -/
def tT (c : X → X') (v : V → V') (τ : Table X V) : Table X' V' := τ.map fun e => (c e.1, v e.2)
include hc
theorem look_tT {i : DecidableEq X} {i' : DecidableEq X'} (v : V → V') (τ : Table X V) (x : X) :
    @look _ _ i' (tT c v τ) (c x) = (@look _ _ i τ x).map v := by
  induction τ with
  | nil => rfl
  | cons e τ ih =>
    show (if c e.1 = c x then _ else look (tT c v τ) (c x)) = Option.map v (if e.1 = x then _ else _)
    by_cases h : e.1 = x
    · rw [if_pos h, if_pos (congrArg c h)]; rfl
    · rw [if_neg h, if_neg fun y => h (hc _ _ y), ih]
theorem Sim.lazy {i : DecidableEq X} {i' : DecidableEq X'} (u : List V) (τ : Table X V) (x : X) {k k'}
    (h : ∀ v τ, Sim rq g R (k (v, τ)) (k' (v, tT c id τ))) :
    Sim rq g R (.coin (@lazy _ _ i u τ x) k) (.coin (@lazy _ _ i' u (tT c id τ) (c x)) k') := by
  refine .coin (fun r => (r.1, tT c id r.2)) (fun t => ?_) fun r => h r.1 r.2
  unfold Skel.lazy
  rw [look_tT hc (i := i)]
  cases look τ x with
  | some y => simp only [Option.map_some, E_pure, id]
  | none => simp only [Option.map_none, E_map]; rfl
theorem mem_map_inj {l : List X} {x : X} : c x ∈ l.map c ↔ x ∈ l :=
  ⟨fun m => let ⟨_, a, e⟩ := List.mem_map.1 m; hc _ _ e ▸ a, List.mem_map_of_mem⟩
theorem map_inj : ∀ l l' : List X, l.map c = l'.map c → l = l' := fun _ _ => (List.map_inj_right hc).1
end
end E2E.AO
