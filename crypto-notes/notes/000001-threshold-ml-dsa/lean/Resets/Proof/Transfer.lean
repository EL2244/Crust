import Common.Threshold
/-! # Winning conditions across two logs

Two logs of two schemes that agree on who is corrupt and on what was noted, where each command of the second was given
in the first. A forgery that the first log does not excuse is not excused by the second. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}

structure Base (w : Log S) (w' : Log S') : Prop where
  card : ∀ i, S'.card w'.pub i = S.card w.pub i
  given : ∀ h, S.given w.pub h → S'.given w'.pub h
  echo : S'.echo = S.echo
  corrupt : ∀ i, w'.Corrupt i ↔ w.Corrupt i
  started : ∀ i r t, w'.Started i r t → ∃ k, w.Started i k t
structure Match (w : Log S) (w' : Log S') : Prop extends Base w w' where
  both : ∀ i t y, (∃ r, w'.Started i r t ∧ w'.Noted i r y) ↔ ∃ k, w.Started i k t ∧ w.Noted i k y
  noted : ∀ i y, (∃ r, w'.Noted i r y) ↔ ∃ k, w.Noted i k y
namespace Base
variable {w : Log S} {w' : Log S'} (m : Base w w') (f : Committee τ → ℕ)
include m
theorem party {c} {P P' : τ.Id → Prop} (e : ∀ i, P' i → P i) (a : w'.Party c P') : w.Party c P :=
  let ⟨i, h1, h2⟩ := a; ⟨i, (m.card i).symm.trans h1, e i h2⟩
theorem party' {c} {P P' : τ.Id → Prop} (e : ∀ i, P i → P' i) (a : w.Party c P) : w'.Party c P' :=
  let ⟨i, h1, h2⟩ := a; ⟨i, (m.card i).trans h1, e i h2⟩
theorem honest (h c) : (Model.static f : Model S').Honest w' h c ↔ (Model.static f : Model S).Honest w h c :=
  and_congr ⟨m.party fun _ x => x, m.party' fun _ x => x⟩ (not_congr
    ⟨m.party fun i x => ⟨(m.corrupt i).1 x.1, fun y => y.1⟩, m.party' fun i x => ⟨(m.corrupt i).2 x.1, fun y => y.1⟩⟩)
theorem enough {h} {P P' : τ.Card → Prop} (e : ∀ c, P' c → P c) (a : (Model.static f : Model S').Enough w' h P') :
    (Model.static f : Model S).Enough w h P :=
  le_trans a (card_le_card fun c hc => by
    rw [mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.imp (e c) fun n x => n ((m.honest f h c).2 x)⟩)
theorem fit {h} (a : (Model.static f : Model S).Fit w h) : (Model.static f : Model S').Fit w' h := by
  unfold Model.Fit at a ⊢
  simp only [m.honest f]; exact a
theorem agreed {b h new} (a : (Model.static f : Model S').Agreed w' b h new) :
    (Model.static f : Model S).Agreed w b h new := by
  obtain ⟨aux, a⟩ := a
  refine ⟨aux, ?_⟩
  have e : ∀ c, (w'.Party c fun i => ∃ run, w'.Started i run (.reshare h new aux)) →
      w.Party c fun i => ∃ run, w.Started i run (.reshare h new aux) :=
    fun c => m.party fun i ⟨r, x⟩ => m.started i r _ x
  cases b
  · exact let ⟨c, hc, x⟩ := a; ⟨c, hc, e c x⟩
  · exact m.enough f e a
theorem reach {b h₀ h} (a : (Model.static f : Model S').Reach w' b h₀ h) : (Model.static f : Model S).Reach w b h₀ h := by
  induction a with
  | first => exact .first
  | next _ x ih => exact .next ih (m.agreed f x)
theorem approved {c r} (a : w'.Approved c r) : w.Approved c r := m.party (fun i ⟨k, x⟩ => m.started i k _ x) a
end Base
namespace Match
variable {w : Log S} {w' : Log S'} (m : Match w w') (f : Committee τ → ℕ)
include m
theorem born {h} (a : w.Born h) : w'.Born h := a.imp (m.given h) fun ⟨c, hc, x⟩ => ⟨c, hc, m.party'
  (fun i ⟨r, aux, y⟩ => let ⟨r', z⟩ := (m.both i _ _).2 ⟨r, y⟩; ⟨r', aux, z⟩) x⟩
theorem line {b h₀ h} (a : (Model.static f : Model S').Line w' b h₀ h) : (Model.static f : Model S).Line w b h₀ h := by
  induction a with
  | first => exact .first
  | next _ x hc y ih => exact .next ih (m.agreed f x) hc (m.party
      (fun i ⟨r, aux, y⟩ => let ⟨r', z⟩ := (m.both i _ _).1 ⟨r, y⟩; ⟨r', aux, z⟩) y)
theorem protects {b h₀} (a : (Model.static f : Model S).Protects w b h₀) : (Model.static f : Model S').Protects w' b h₀ :=
  ⟨m.born a.1, fun h x => m.fit f (a.2 h (m.reach f x))⟩
theorem released (y c r) : w'.Released y c r ↔ w.Released y c r :=
  ⟨m.party fun i => (m.both i _ _).1, m.party' fun i => (m.both i _ _).2⟩
theorem answered (c r) : w'.Answered c r ↔ w.Answered c r := exists_congr fun y => m.released y c r
theorem echoed (c r) : w'.Echoed c r ↔ w.Echoed c r := by
  unfold Log.Echoed; rw [m.echo]
  exact forall₂_congr fun x _ => ⟨m.party fun i => (m.noted i _).1, m.party' fun i => (m.noted i _).2⟩
theorem trivial {did did' : τ.Card → Request τ → Prop} (e : ∀ c r, did' c r → did c r) {b h μ} (l : Fin 5)
    (a : (Model.static f : Model S').Trivial w' did' b h μ l) : (Model.static f : Model S).Trivial w did b h μ l := by
  fin_cases l
  · obtain ⟨r, x, c, hc, y⟩ := a; exact ⟨r, x, c, hc, e c r y⟩
  · exact m.enough f (fun c ⟨r, x, y⟩ => ⟨r, x, e c r y⟩) a
  · obtain ⟨r, x, y⟩ := a; exact ⟨r, x, m.enough f (fun c => e c r) y⟩
  · obtain ⟨r, x, y, z, u⟩ := a
    exact ⟨r, x, m.enough f (fun c => e c r) y,
      fun c hc n v => e c r (z c hc ((m.honest f h c).2 n) ((m.echoed c r).2 v)),
      fun hb c n v => (u hb c ((m.honest f h c).2 n) ((m.answered c r).2 v)).imp_right fun k t => (m.echoed c r).1 (k t)⟩
  · obtain ⟨r, x, y, z, u⟩ := a
    exact ⟨r, x, m.enough f (fun c => e c r) y, fun c hc n => e c r (z c hc ((m.honest f h c).2 n)),
      fun hb c n v => (u hb c ((m.honest f h c).2 n) ((m.answered c r).2 v)).imp_right fun k t => (m.echoed c r).1 (k t)⟩
theorem new {did did' : τ.Card → Request τ → Prop} (e : ∀ c r, did' c r → did c r) {b l g}
    (a : (Model.static f : Model S).New w did b l g) : (Model.static f : Model S').New w' did' b l g :=
  fun h x y => a h (m.line f x) (m.trivial f e l y)
end Match
/-- The first log notes releases, at least those of the second, and tokens of the second. The second notes no key. -/
structure Loose (w : Log S) (w' : Log S') : Prop extends Base w w' where
  released : ∀ i t y, (∃ r, w'.Started i r t ∧ w'.Noted i r (.release y)) → ∃ k, w.Started i k t ∧ w.Noted i k (.release y)
  quiet : ∀ i r y, w.Noted i r y → (∃ m, y = .release m) ∨ (∃ x, y = .token x) ∧ ∃ k, w'.Noted i k y
  keyless : ∀ i r k, ¬ w'.Noted i r (.key k)
namespace Loose
variable {w : Log S} {w' : Log S'} (m : Loose w w') (f : Committee τ → ℕ)
include m
theorem protects {b h₀} (a : (Model.static f : Model S).Protects w b h₀) : (Model.static f : Model S').Protects w' b h₀ :=
  ⟨.inl (m.given _ (a.1.resolve_right fun ⟨_, _, i, _, r, _, _, y⟩ => by
    obtain ⟨_, e⟩ | ⟨⟨_, e⟩, -⟩ := m.quiet i r _ y <;> cases e)),
    fun h x => m.fit f (a.2 h (m.reach f x))⟩
theorem release {y c r} (a : w'.Released y c r) : w.Released y c r := m.party (fun i => m.released i _ y) a
theorem new {did did' : τ.Card → Request τ → Prop} (e : ∀ c r, did' c r → did c r) {b : Bool} {l : Fin 5} {g}
    (hl : b = false ∨ l ≤ 2) (a : (Model.static f : Model S).New w did b l g) : (Model.static f : Model S').New w' did' b l g := by
  intro h x y
  obtain rfl : h = g.origin := by
    cases x with
    | first => rfl
    | next _ _ _ z => obtain ⟨i, -, r, _, -, z⟩ := z; exact (m.keyless i r _ z).elim
  refine a _ .first ?_
  fin_cases l
  · obtain ⟨r, x, c, hc, y⟩ := y; exact ⟨r, x, c, hc, e c r y⟩
  · exact m.enough f (fun c ⟨r, x, y⟩ => ⟨r, x, e c r y⟩) y
  · obtain ⟨r, x, y⟩ := y; exact ⟨r, x, m.enough f (fun c => e c r) y⟩
  · obtain rfl := hl.resolve_right (by decide)
    obtain ⟨r, x, y, z, -⟩ := y
    exact ⟨r, x, m.enough f (fun c => e c r) y, fun c hc n v => e c r (z c hc ((m.honest f _ c).2 n) fun t ht =>
      m.party' (fun i ⟨k, u⟩ => ((m.quiet i k _ u).resolve_left fun ⟨_, u⟩ => by cases u).2) (v t (m.echo ▸ ht))),
      fun hb => by cases hb⟩
  · obtain rfl := hl.resolve_right (by decide)
    obtain ⟨r, x, y, z, -⟩ := y
    exact ⟨r, x, m.enough f (fun c => e c r) y, fun c hc n => e c r (z c hc ((m.honest f _ c).2 n)), fun hb => by cases hb⟩
end Loose
end Resets
