import Glaze.Game.Proof.Keys.NamesDefs
/-! # Names: from the moves of the channel code to the whole run -/
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game (B32)
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Ora₆ Ora₆.Ans Peers VeilInput Veil Widest Caller Notes Upper layer layered veil)

theorem Wp.all {Q α σ ι : Type} {R : Q → Type} {S : (x : Q) → σ → R x → σ → Prop} {p : Prog Q R α} {s : σ} {H : ι → Prop} {E : ι → α → σ → Prop}
    (h : ∀ b, H b → Wp S p s (E b)) : Wp S p s fun a s => ∀ b, H b → E b a s := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun c hc => ih c fun b hb => h b hb c hc
  | ask x k ih => exact fun r s' c => ih r fun b hb => h b hb r s' c

variable {G : Setup} {α β : Type} {F : Face G} {Φ : Suite G} (s : Crs G) (ρ : Rules G) (Inv : Desk G → Base Φ → Notice G → Prop)
/-- Valid points stay valid, and runs that passed stay so. -/
def Stays (u u' : Base Φ) : Prop := (∀ y, Ok s u.2 y → Ok s u'.2 y) ∧ ∀ c y, Done u.1 c y → Done u'.1 c y
/-- A run that passes had not passed before. -/
def Passed (v : List (Fin G.n × Digest G)) (P P' : Parties G) : (x : Move F Φ) → x.Reply → Prop
  | .pass c .., some _ => c ∉ P.passed ∧ ∀ y ∈ v[c]?, Done P' c (last y.2)
  | _, _ => True
/-- What one move does. -/
def moved (x : Move F Φ) (t : Desk G × Base Φ) (r : x.Reply) (t' : Desk G × Base Φ) : Prop :=
  ∀ b, Inv t.1 t.2 b ∧ (∀ j k, x = .start j k → k.to = none) → Inv t'.1 t'.2 (note x r b) ∧ (∀ y, Ok s t.2.2 y → Ok s t'.2.2 y) ∧
    (∀ c y, Done t.2.1 c y → Done t'.2.1 c y) ∧ Passed b.1 t.2.1 t'.2.1 x r
def asked : (x : Move F Φ ⊕ Small Φ) → Desk G × Base Φ → Asking F Φ x → Desk G × Base Φ → Prop
  | .inl x, t, r, t' => moved s Inv x t r t'
  | .inr _, t, _, t' => ∀ b, Inv t.1 t.2 b → Inv t'.1 t'.2 b ∧ Stays s t.2 t'.2
/-- The same beside calls that change nothing below. -/
def beside {Y τ : Type} {V : Y → Type} : (x : (Move F Φ ⊕ Small Φ) ⊕ Y) → τ × Desk G × Base Φ → Two (Asking F Φ) V x → τ × Desk G × Base Φ → Prop
  | .inl x, t, r, t' => asked s Inv x t.2 r t'.2
  | .inr _, t, _, t' => t'.2 = t.2
variable {s ρ Inv} (Ψ : Wider Φ)
theorem padding_wp {τ : Type} (x : Move F Φ ⊕ Small Φ) (b : Book Φ) (t : τ × Desk G × Base Φ) :
    Wp (beside s Inv) (paddingParts Ψ x b) t fun r t' => asked s Inv x t.2 r.1 t'.2 := by
  rcases x with x | y
  swap; · exact fun _ _ h => h
  let S : (y : Move F Φ ⊕ Handle G × PadInput G) → τ × Desk G × Base Φ → Two Move.Reply (fun _ => Pad) y → τ × Desk G × Base Φ → Prop
    | .inl y, t, r, t' => moved s Inv y t.2 r t'.2
    | .inr _, t, _, t' => t'.2 = t.2
  refine Wp.via (S := S) (by rintro (_ | _) _ <;> exact fun _ _ h => h) ?_
  cases x with
  | reply c r held sum tags =>
    simp only [padding]
    split
    · split
      · next i k ns x _ _ _ =>
        refine Wp.bind (Wp.map ((Wp.mapM (fun t' => t'.2 = t.2) (fun j t' e => Wp.map ?_) _ t rfl).mono fun _ t' e => ?_))
        · split
          exacts [e, fun _ _ h => h.trans e]
        · exact fun m _ (h : moved s Inv (.reply c r _ sum tags) t'.2 _ _) b i => by
            cases m <;> exact (e ▸ h) b ⟨i.1, fun _ _ h => nomatch h⟩
      · exact fun _ _ h => h
    · exact fun _ _ h => h
  | _ => exact fun _ _ h => h
variable (w : Wired s ρ F Inv)
include w
theorem lower_wp (x : Move F Φ ⊕ Small Φ) (v : Between Φ) (u : Base Φ) :
    Wp (lowly s ρ) (lower s Ψ x v) u fun r u' => asked s Inv x (v.2.2, u) r.1 (r.2.2.2, u') := by
  refine Wp.map (Wp.serve (S := moved s Inv) (E := fun (r : (Asking F Φ x × Book Φ) × (Peers G × PadInput G → Option Pad)) t => asked s Inv x (v.2.2, u) r.1.1 t)
    (fun x D u => Wp.all fun b h => (w.move x D u b h.1 h.2).mono fun ⟨r, D'⟩ u' h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩) ?_)
  · cases x
    case pass => cases r; exacts [trivial, h.2.2.2]
    all_goals trivial
  refine Wp.via (S := asked s Inv) ?_ (Wp.serve (S := beside s Inv) (E := fun (r : Asking F Φ x × Book Φ) t => asked s Inv x (v.2.2, u) r.1 t.2) ?_
    (Wp.via (S := beside s Inv) (by rintro (_ | _) _ <;> exact fun _ _ h => h) (padding_wp Ψ x v.1 _)))
  · rintro (m | ⟨p | m, i⟩) t
    · exact fun _ _ h => h
    all_goals exact fun _ _ h b i => let y := h b ⟨i, fun _ _ h => nomatch h⟩; ⟨y.1, y.2.1, y.2.2.1⟩
  · rintro (y | y) T t
    · exact fun _ _ h => h
    · simp only [keeps]
      split
      exacts [rfl, fun _ _ => rfl]
omit w
variable [Fintype F.W] [Nonempty F.W]
theorem Wp.named {p : Code F Φ β} {u : Base Φ} {E : β → Base Φ → Prop} (h : Wp (lowly s ρ) p u E) (N : Last G → Option F.W) :
    Wp (named s ρ) (p.via fun y => .ask (.inl y) .ret : Opened F Φ β) (u, N) fun a t => E a t.1 ∧ t.2 = N := by
  induction p generalizing u with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun c hc => ih c (h c hc)
  | ask x k ih => rintro r ⟨u', _⟩ ⟨c, rfl⟩; exact ih r (h r u' c)
/-- The state below the layer. -/
abbrev Below (F : Face G) (Φ : Suite G) := (Tabs F Φ × Between Φ) × Base Φ × (Last G → Option F.W)
variable (s Inv) in
def upper : (x : (Move F Φ ⊕ Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G) → Below F Φ →
    Two (Asking F Φ) (Two (Ora₆.Ans F Φ) fun _ => Veil) x → Below F Φ → Prop
  | .inl x, t, r, t' => asked s Inv x (t.1.2.2.2, t.2.1) r (t'.1.2.2.2, t'.2.1) ∧ t'.2.2 = t.2.2
  | .inr (.inl (.name y)), t, r, t' => t'.1.2.2.2 = t.1.2.2.2 ∧ t'.2.1 = t.2.1 ∧ (r, t'.2.2) ∈ (value (Common.unif F.W) t.2.2 y).support
  | .inr _, t, _, t' => t'.1.2.2.2 = t.1.2.2.2 ∧ t'.2 = t.2
include w in
theorem top_wp (x) (v : Tabs F Φ × Between Φ) (t : Base Φ × (Last G → Option F.W)) :
    Wp (named s ρ) (top s Ψ x v) t fun r t' => upper s Inv x (v, t) r.1 (r.2, t') := by
  rcases x with x | (_ | _ | _ | _ | y) | z
  · exact Wp.map ((lower_wp Ψ w x v.2 t.1).named t.2)
  case inr.inl.name => exact fun _ _ h => ⟨rfl, h⟩
  all_goals
    simp only [top]
    cases v.1 _
    exacts [fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
variable (s Inv) in
/-- Each name was read at the last digest of a run that passed, and a name that came twice stands at two valid points. -/
def Noted (b : Notes F) (t : Below F Φ) : Prop := Inv t.1.2.2.2 t.2.1 (b.views, b.nonces) ∧
  (∀ id ∈ b.names, ∃ c y, Done t.2.1.1 c y ∧ t.2.2 y = some id) ∧
  (b.twice → ∃ y y' id, y ≠ y' ∧ Ok s t.2.1.2 y ∧ Ok s t.2.1.2 y' ∧ t.2.2 y = some id ∧ t.2.2 y' = some id)
omit [Fintype F.W] [Nonempty F.W] in
theorem Noted.next {b b' : Notes F} {t t' : Below F Φ} (h : Noted s Inv b t) (i : Inv t'.1.2.2.2 t'.2.1 (b'.views, b'.nonces))
    (k : Stays s t.2.1 t'.2.1) (g : ∀ y v, t.2.2 y = some v → t'.2.2 y = some v) (e : b'.names = b.names) (e' : b'.twice = b.twice) :
    Noted s Inv b' t' :=
  ⟨i, fun id m => let ⟨c, y, d, n⟩ := h.2.1 id (e ▸ m); ⟨c, y, k.2 c y d, g _ _ n⟩,
    fun m => let ⟨y, y', id, ne, o, o', n, n'⟩ := h.2.2 (e' ▸ m); ⟨y, y', id, ne, k.1 y o, k.1 y' o', g _ _ n, g _ _ n'⟩⟩
variable {b : Notes F} {t : Below F Φ}
theorem name_wp (h : Noted s Inv b t) (y : Last G) : Wp (upper s Inv) (Glaze.Game.OnKeys.ora (Φ := Φ) (F := F) (.name y)) t fun r t' =>
    Noted s Inv b t' ∧ t'.2.2 y = some r := fun r t' ⟨e, e', m⟩ => by
  have v := value_mem m
  refine ⟨h.next (e ▸ e' ▸ h.1) (e' ▸ ⟨fun _ => id, fun _ _ => id⟩) (fun z a c => ?_) rfl rfl, v.1⟩
  by_cases q : z = y
  · subst q; exact v.1.trans (congrArg some (v.2.2 a c))
  · exact (v.2.1 z q).trans c
theorem ora_wp (h : Noted s Inv b t) (z : Ora₆ G) : Wp (upper s Inv) (Glaze.Game.OnKeys.ora (Φ := Φ) (F := F) z) t fun _ => Noted s Inv b := by
  cases z with
  | name y => exact (name_wp h y).mono fun _ _ h => h.1
  | _ => exact fun r t' ⟨e, e'⟩ => h.next (e ▸ e' ▸ h.1) (e' ▸ ⟨fun _ => id, fun _ _ => id⟩) (e' ▸ fun _ _ => id) rfl rfl
theorem pass_wp (h : Noted s Inv b t) (x : Move F Φ) (hx : ∀ j k, x = .start j k → k.to = none) :
    Wp (upper s Inv) (Glaze.Game.OnKeys.pass x) t fun r t' => (t'.2.2 = t.2.2 ∧ Stays s t.2.1 t'.2.1) ∧
      Noted s Inv { b with views := (note x r (b.views, b.nonces)).1, nonces := (note x r (b.views, b.nonces)).2 } t' ∧
      Passed b.views t.2.1.1 t'.2.1.1 x r := fun r t' ⟨m, e⟩ =>
  let y := m _ ⟨h.1, hx⟩
  ⟨⟨e, y.2.1, y.2.2.1⟩, h.next y.1 ⟨y.2.1, y.2.2.1⟩ (e ▸ fun _ _ => id) rfl rfl, y.2.2.2⟩
variable {Ψ} (Ξ : Widest Ψ) (p : Fin G.n → Fin G.n → B32)
theorem veil_wp (h : Noted s Inv b t) (i d) : Wp (upper s Inv) (veil Ξ p i d) t fun _ => Noted s Inv b := by
  refine Wp.map (Wp.mapM (Noted s Inv b) (fun j t h => Wp.map ?_) _ t h)
  split
  · exact Wp.map (ora_wp h _)
  · exact fun r t' ⟨e, e'⟩ => h.next (e ▸ e' ▸ h.1) (e' ▸ ⟨fun _ => id, fun _ _ => id⟩) (e' ▸ fun _ _ => id) rfl rfl
include w in
theorem layer_wp (x) (b : Notes F) (t : Below F Φ) (h : Noted s Inv b t) : Wp (upper s Inv) (layer Ξ p x b) t fun r => Noted s Inv r.2 := by
  rcases x with (x | y) | z
  rotate_left
  · exact fun r t' ⟨m, e⟩ => h.next (m _ h.1).1 (m _ h.1).2 (e ▸ fun _ _ => id) rfl rfl
  · exact Wp.map (ora_wp h z)
  cases x with
  | key => exact h
  | base x => exact Wp.map ((pass_wp h (.base x) fun _ _ h => nomatch h).mono fun _ _ h => h.2.1)
  | G x => exact Wp.map ((pass_wp h (.G x) fun _ _ h => nomatch h).mono fun _ _ h => h.2.1)
  | begin c ns => exact Wp.map ((pass_wp h (.begin c ns) fun _ _ h => nomatch h).mono fun r _ h => by cases r <;> exact h.2.1)
  | start j k =>
    simp only [layer]
    split
    · next e =>
      refine Wp.bind ((Wp.mapM (Noted s Inv b) (fun c t h => ?_) _ t h).mono fun _ t h => ?_)
      · refine Wp.bind ((ora_wp h (.pair (p j c))).mono fun k' _ h => ?_)
        exact (pass_wp h (.key _ j c k') fun _ _ h => nomatch h).mono fun _ _ h => h.2.1
      refine Wp.map ((pass_wp h _ ?_).mono fun r _ h => by cases r <;> exact h.2.1)
      rintro _ _ ⟨⟩
      simp only [Task.to, e]
    · exact h
  | reply c r held sum tags =>
    simp only [layer]
    split
    · next i d e =>
      refine Wp.bind ((pass_wp h (.reply c r held sum tags) fun _ _ h => nomatch h).mono ?_)
      rintro (_ | m) t' ⟨-, h, -⟩
      · exact h
      simp only [note, e, Option.elim_some] at h
      exact Wp.bind ((veil_wp Ξ p h _ _).mono fun _ _ h => h)
    · exact h
  | pass c v tags =>
    simp only [layer]
    split
    · next i d e =>
      refine Wp.bind ((name_wp h _).mono fun id t ⟨h, n⟩ => Wp.map ((pass_wp h (.pass c id tags) fun _ _ h => nomatch h).mono ?_))
      rintro (_ | m) t' ⟨⟨e', k⟩, h', c'⟩
      · exact h'
      obtain ⟨c', done⟩ := c'
      have done := done _ e
      refine ⟨h'.1, fun id' m => ?_, fun m => m.elim h'.2.2 fun m => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        exacts [⟨c, _, done, e' ▸ n⟩, h'.2.1 _ m]
      · obtain ⟨c₀, y, d₀, n₀⟩ := h.2.1 id m
        have d₁ := k.2 _ _ d₀
        exact ⟨y, last d, id, fun q => c' (w.apart _ _ _ _ _ _ h'.1 d₁ (q.symm ▸ (done : Done _ c (last d))) ▸ d₀.1), w.ok _ _ _ _ _ h'.1 d₁, w.ok _ _ _ _ _ h'.1 done,
          e' ▸ n₀, e' ▸ n⟩
    · exact h
set_option maxRecDepth 8000 in
theorem holds_of (h : Wires) : Holds := fun G α F Φ _ _ Ψ Ξ p A ρ s i T N hG hρ => by
  obtain ⟨Inv, w⟩ := h G F Φ ρ s hG hρ
  refine (Wp.serve (S := upper s Inv) (E := fun a t => a.2 → Glaze.Game.OnKeys.Clash Φ.plan (step Φ) (·.1) (·.2.1) (fits Φ s) ρ.nb t.2.1.2 t.2.2)
    (top_wp Ψ w) (Wp.map ((Wp.serve_inv (Noted s Inv) (layer_wp w Ξ p) _ ⟨w.init _, fun _ (h : _ ∈ []) => absurd h List.not_mem_nil, False.elim⟩).mono fun r t h m => ?_))).mono fun _ _ h => h
  obtain ⟨y, y', id, ne, o, o', n, n'⟩ := h.2.2 m
  exact ⟨w.few _ _ _ h.1, y, y', ne, o, o', n ▸ nofun, n.trans n'.symm⟩
end MoulinUnaided.EngineWire.PoolNames
