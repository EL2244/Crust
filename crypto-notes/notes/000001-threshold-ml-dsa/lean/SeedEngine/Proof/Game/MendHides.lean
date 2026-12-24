import SeedEngine.Proof.Game.MendHidesJudge
/-! Lasting values and private values are hidden, from the form of the functionality in section 2 of `proofs/seed-engine.md`. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting

namespace Hide
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {pass pv : Prop}

/-- Both sides of the functionality in the form of `proofs/seed-engine.md`. -/
def host (X : G.Profile) (M : G.Program → G.Matching) (τ : G.Dg → G.Replies) :
    (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func)
  | .inl c => forgetting X M c
  | .inr c => drawing M τ c

theorem law_drawn (τ : G.Dg → G.Replies) {α : Type} (A : Prog G.Both (Both.Ans G) α) : (drawn X M τ).law A =
    (func X M).start.bind fun s => (lawWith G.oracle.answer (Prod.fst <$> A.serve (host X M τ) s.1) s.2).map Prod.fst := by
  refine congrArg (func X M).start.bind (funext fun s => ext_mean fun φ => ?_)
  rw [mean_map, mean_map, mean_lawWith_map, mean_lawWith_serve]
  rfl

theorem rel_start {s} (h : s ∈ (func X M).start.support) : Rel X M pass pv s.1 s.1 := by
  obtain ⟨t, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun⟩, rfl, rfl, rfl, rfl, rfl, fun _ _ => .inl ⟨rfl, rfl⟩,
    fun _ _ _ => .inl ⟨rfl, rfl⟩, fun _ _ => .inl ⟨rfl, nofun⟩, fun _ => ⟨Iff.rfl, fun _ _ => ⟨rfl, zero_mem _, fun _ => rfl⟩⟩, nofun,
    fun _ => rfl⟩

variable (within : G.corrupt ⊆ G.plus.1) (hG : ∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X)
  (hS : pass → ∀ x y, X.parse x = some y → Ends pv y.prog (M y.prog))
include within hG hS

theorem step (τ : G.Dg → G.Replies) (c : G.Both) (hr : ∀ i n, c = .inl (.result i n) → ¬ pass)
    (hj : ∀ i n o, c = .inr (.judge i n (some o)) → pass) {s s'} (h : Rel X M pass pv s s') :
    Twin (Next X M pass pv) (host X M τ c s) (host X M τ c s') := by
  rcases c with c | c
  · cases c with
    | store k l v y => exact .ret ⟨rfl, h.stored (h.store.put Iff.rfl fun _ _ => rfl) fun e => by rw [h.kept e]⟩
    | draw i => exact step_draw h i
    | start i x priv => exact step_start h i x fun _ _ => .inl rfl
    | give i n y => exact step_give h i n y
    | result i n => exact step_result h (hr i n rfl) i n
    | peek i n late => exact step_peek hG h i n late
  · cases c with
    | hash z => exact step_hash h z
    | fix k => exact step_fix h k
    | points => exact step_points h
    | go i n => exact step_go h i n
    | name rid e => exact step_name h rid e
    | «show» rid places => exact step_show hG τ h rid places
    | enter i n e offset => exact step_enter hG h i n e offset
    | spoil rid => exact step_spoil h rid
    | judge i n o =>
      refine step_judge hG hS within τ h i n o fun k => ?_
      obtain ⟨o, rfl⟩ := Option.isSome_iff_exists.1 k
      exact hj i n o rfl

/-- Two layers that hand calls on, and whose answers to further calls keep the relation, give one distribution. -/
theorem hides (form : PaperForm) {α C : Type} {R : C → Type} {A : Prog (G.Both ⊕ C) (Two (Both.Ans G) R) α}
    {o : G.Both ⊕ C → Bool} (hA : A.Calls o 0) (hr : ∀ i n, o (.inl (.inl (.result i n))) = false → ¬ pass)
    (hj : ∀ i n a, o (.inl (.inr (.judge i n (some a)))) = false → pass)
    {f : Bool → (c : G.Both ⊕ C) → Prog G.Both (Both.Ans G) (Two (Both.Ans G) R c)} (hands : ∀ b c, f b (.inl c) = call c)
    (more : ∀ τ c s s', Rel X M pass pv s s' →
      Twin (Next X M pass pv) ((f false (.inr c)).serve (host X M τ) s) ((f true (.inr c)).serve (host X M τ) s')) :
    (func X M).law (A.via (f false)) = (func X M).law (A.via (f true)) := by
  rw [form G within X M hG, form G within X M hG]
  refine congrArg _ (funext fun τ => ?_)
  rw [law_drawn, law_drawn]
  refine bind_congr_support _ fun s hs => ?_
  rw [serve_via, serve_via, ((Twin.serve (T := Rel X M pass pv) (fun c u u' z h => ?_) hA (rel_start hs)).map (T' := Eq)
    fun _ _ => id).eq]
  rcases c with c | c
  · rw [hands, hands, serve_call, serve_call]
    exact step within hG hS τ c (fun i n e => hr i n (e ▸ z)) (fun i n a e => hj i n a (e ▸ z)) h
  · exact more τ c u u' h

omit within hG hS

theorem offered (τ : G.Dg → G.Replies) (o : G.Offer) (s s') (h : Rel X M pass False s s') : Twin (Next X M pass False)
    ((choosing false (.inr o)).serve (host X M τ) s) ((choosing true (.inr o)).serve (host X M τ) s') := by
  rw [choosing, choosing]
  split_ifs with f
  · exact .ret ⟨rfl, h.stored (h.store.put (iff_of_true (f.1 false) (f.1 true)) f.2) nofun⟩
  · exact .ret ⟨rfl, h⟩

theorem chosen (τ : G.Dg → G.Replies) (c : G.Choice) (s s') (h : Rel X M pass True s s') : Twin (Next X M pass True)
    ((picking X false (.inr c)).serve (host X M τ) s) ((picking X true (.inr c)).serve (host X M τ) s') := by
  rw [picking, picking]
  split_ifs with f
  · rw [serve_call, serve_call]
    exact step_start h c.i c.x fun y e => .inr ⟨trivial, (f.2 y e).1, f.1, (f.2 y e).2⟩
  · exact .ret ⟨rfl, h⟩
end Hide

theorem hidesBefore_of (h : PaperForm) : HidesBefore := fun _ _ within _ _ hG _ _ hA =>
  Hide.hides (pass := False) within hG nofun h hA (fun _ _ _ => id) nofun (fun _ _ => rfl) Hide.offered

theorem hides_of (h : PaperForm) : Hides := fun _ _ within _ _ hG _ _ hA =>
  Hide.hides (pass := True) within (fun x y e => (hG x y e).1) (fun _ x y e => Hide.ends_of_shields (hG x y e).2) h hA nofun
    (fun _ _ _ _ => trivial) (fun _ _ => rfl) Hide.offered

theorem hidesPrivate_of (h : PaperForm) : HidesPrivate := fun _ _ within _ _ hG _ _ hA => hA.elim
  (fun hA => Hide.hides (pass := False) within hG nofun h hA (fun _ _ _ => id) nofun (fun _ _ => rfl) Hide.chosen)
  fun hA => Hide.hides (pass := True) within hG (fun _ x y e => Hide.ends_of_guards (hG x y e) (hA.2 x y e)) h hA.1 nofun
    (fun _ _ _ _ => trivial) (fun _ _ => rfl) Hide.chosen

end SeedEngine.Proof.Game
