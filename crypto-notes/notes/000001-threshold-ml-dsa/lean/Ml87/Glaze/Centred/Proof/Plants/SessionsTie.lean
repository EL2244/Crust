import Ml87.Glaze.Centred.Proof.Plants.SessionsSide
import Ml87.Glaze.Centred.Proof.Plants.SessionsSteps
import Ml87.Glaze.Centred.Game.Proof.Generated.PickView
-- A copy of `Glaze.Centred.Proof.Plants.SessionsTie` at the constants of ML-DSA-87.
/-! # What ties the stored keys to the keys in the game -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Keyed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : ℕ → Pair → Prop} {X : Fin R → Full Γ}

/-- The state of the next level, which stores no key and holds the coins `c`. -/
def shade (m : Mach π D R) (c : Dig → Ideal Γ) : Mach π D R := { m with register := { m.register with coins := c }, stored := fun _ _ => none }
theorem after_shade (m : Mach π D R) (c) (y : Inner π Γ) (a : y.Ans) : (shade m c).after C y a = shade (m.after C y a) c := by
  rcases y with y | y | ⟨_, x⟩ | ⟨i, run, x⟩ | _ | _
  · rfl
  · cases y <;> rfl
  · cases x <;> rfl
  · cases x with
    | ora y => cases y <;> rfl
    | meet r s => simp only [Mach.after]; split <;> rfl
    | _ => rfl
  · rfl
  · rfl
/-- The state of a party at the start of the game. -/
def fresh (x : Drawn Γ.ρ) (t : Common.Vec 8 Fq) (i : Party Γ.ρ) : (scheme₇ D).State :=
  (signing D).load ((dealt (x.1, t) x.2.1 x.2.2 i, fun _ => none), 0, fun _ => none)
/-- The `t` of a key in the game. -/
def tAt (g : Configs D R) (k : Fin R) : Option (Common.Vec 8 Fq) := (g k).map (·.log.pub.1.2)
variable (C) in
def Match (m : Mach π D R) (kid : Dig) (x : Drawn Γ.ρ) (w : Config (scheme₇ D)) : Prop :=
  w.log.pub.1.1 = x.1 ∧ w.log.events = m.logs kid ++ corrupts C ∧ w.shared = m.register.coins kid ∧ ∀ i ∉ C, ∃ d,
    w.state i = reset d (if (i, kid) ∈ m.kept then (m.stored i kid).getD (fresh x 0 i) else fresh x w.log.pub.1.2 i)
variable (C test X) in
structure Tie (m : Mach π D R) (c : Dig → Ideal Γ) (g : Configs D R) (T : Table π Γ R₀) : Prop where
  coins : ∀ kid, m.keyed kid = none → c kid = m.register.coins kid
  idle : ∀ kid ∉ m.named, m.register.coins kid = {}
  plain : ∀ kid, Plain (m.logs kid)
  free : ∀ k, g k ≠ none → ∃ sid, m.number sid = some k ∧ m.echo sid ≠ none
  seed : ∀ sid s k, m.seed sid = some s → m.number sid = some k → s.2 = (X k).1.1
  clear : ∀ sid i k, (sid, i) ∈ m.passed → m.number sid = some k → Clear Γ.Δ test (X k).1.2.1 i
  tied : ∀ kid k, m.keyed kid = some k → (∀ kid', m.keyed kid' = some k → kid' = kid) ∧ ∃ w, g k = some w ∧ Match C m kid (X k).1 w
  link : ∀ sid e k s u t, m.echo sid = some e → m.number sid = some k → m.seed sid = some s → outcome (X k).1.1.2 (m.ops C sid) = some (u, t) →
    ∃ lst kid, T (.pub (.list sid e.1)) = some lst ∧ T (.pub (.id ⟨sid, lst, s.1, (X k).1.1.1, u, t⟩)) = some kid ∧ m.keyed kid = some k ∧ tAt g k = some t
  kept : ∀ i kid, (i, kid) ∈ m.kept → m.stored i kid ≠ none ∧ ∃ x k, m.record kid = some x ∧ m.number x.sid = some k ∧ m.keyed kid = some k ∧ tAt g k = some x.t
variable {m m' : Mach π D R} {c : Dig → Ideal Γ} {g : Configs D R} {T T' : Table π Γ R₀} {b : Notes π Γ.ρ} {i : Party Γ.ρ}
namespace Tie
theorem same (h : Tie C test X m c g T) (k : Keeps T T') (e₁ : m'.keyed = m.keyed := by rfl) (e₂ : m'.register.coins = m.register.coins := by rfl)
    (e₃ : m.named ⊆ m'.named := by exact fun _ a => a) (e₄ : m'.logs = m.logs := by rfl) (e₅ : m'.number = m.number := by rfl) (e₆ : m'.echo = m.echo := by rfl)
    (e₇ : m'.seed = m.seed := by rfl) (e₈ : m'.passed = m.passed := by rfl) (e₉ : m'.parts = m.parts := by rfl) (f₁ : m'.kept = m.kept := by rfl)
    (f₂ : m'.stored = m.stored := by rfl) (f₃ : ∀ i kid, (i, kid) ∈ m.kept → m'.record kid = m.record kid := by exact fun _ _ _ => rfl) : Tie C test X m' c g T' where
  coins := by rw [e₁, e₂]; exact h.coins
  idle kid a := by rw [e₂]; exact h.idle kid fun b => a (e₃ b)
  plain := by rw [e₄]; exact h.plain
  free := by rw [e₅, e₆]; exact h.free
  seed := by rw [e₅, e₇]; exact h.seed
  clear := by rw [e₅, e₈]; exact h.clear
  tied := by simp only [Match, e₁, e₂, e₄, f₁, f₂]; exact h.tied
  link sid e r s u t := by
    rw [e₁, e₅, e₆, e₇, show m'.ops C sid = m.ops C sid by unfold Mach.ops; rw [e₆, e₉]]
    intro a₁ a₂ a₃ a₄
    obtain ⟨lst, kid, b₁, b₂, b₃⟩ := h.link sid e r s u t a₁ a₂ a₃ a₄
    exact ⟨lst, kid, k _ rfl _ b₁, k _ rfl _ b₂, b₃⟩
  kept i kid a := by rw [f₁] at a; rw [e₁, e₅, f₂, f₃ i kid a]; exact h.kept i kid a
/-- A name gets its number. -/
theorem numbered (h : Tie C test X m c g T) (y : Tidy C m b) {sid} (new : m.number sid = none) (k n coins o) :
    Tie C test X { m with opened := o, count := n, number := update m.number sid (some k), coins := coins } c g T := by
  have old {sid' k'} (a : m.number sid' = some k') : update m.number sid (some k) sid' = some k' :=
    (update_of_ne (by rintro rfl; exact nomatch new.symm.trans a) ..).trans a
  have back {sid'} (a : m.seed sid' ≠ none) : update m.number sid (some k) sid' = m.number sid' := update_of_ne (by rintro rfl; exact y.seed _ a new) ..
  exact { h with
    free := fun k' a => let ⟨s, p, q⟩ := h.free k' a; ⟨s, old p, q⟩
    seed := fun s v k' a p => h.seed s v k' a ((back (by rw [a]; nofun)).symm.trans p)
    clear := fun s l k' a p => h.clear s l k' a ((back (y.drawn _ _ (y.passed a)).1).symm.trans p)
    link := fun s e k' v u t a p q => h.link s e k' v u t a ((back (by rw [q]; nofun)).symm.trans p) q
    kept := fun l kid a => let ⟨p, x, k', q, r, s⟩ := h.kept l kid a; ⟨p, x, k', q, old r, s⟩ }
/-- A party draws and learns its verdict. -/
theorem drew (h : Tie C test X m c g T) (hi : i ∉ C) {sid k} (num : m.number sid = some k) {s} (old : ∀ s' ∈ m.seed sid, s' = s) (a : s.2 = (X k).1.1) (y : Tidy C m b) (dr) :
    Tie C test X { m with seed := update m.seed sid (some s), drawn := dr, passed := {y | y ∈ m.passed ∨ Clear Γ.Δ test (X k).1.2.1 i ∧ y = (sid, i)} } c g T :=
  { h with
    seed := fun s' v k' p q => by
      by_cases e : s' = sid
      · subst e; cases num.symm.trans q; cases (update_self ..).symm.trans p; exact a
      · exact h.seed s' v k' ((update_of_ne e ..).symm.trans p) q
    clear := fun s' l k' p q => by
      obtain p | ⟨p, ⟨⟩⟩ := p
      exacts [h.clear s' l k' p q, by cases num.symm.trans q; exact p]
    link := fun s' e k' v u t p q r => by
      by_cases f : s' = sid
      · subst f; cases (update_self ..).symm.trans r
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (y.drawn _ _ (y.passed (y.made _ (((y.echo _).2 (by rw [show m.echo s' = _ from p]; nofun)).2 i hi)))).1
        exact h.link s' e k' _ u t p q (hv.trans (congrArg _ (old v hv)))
      · exact h.link s' e k' v u t p q ((update_of_ne f ..).symm.trans r) }
/-- A move under the key `kid`. -/
theorem moved (h : Tie C test X m c g T) {kid k w w'} (key : m.keyed kid = some k) (old : g k = some w) (nm : kid ∈ m.named) {B S L}
    (off : ∀ y ≠ kid, B y = m.register.coins y ∧ L y = m.logs y ∧ ∀ l, S l y = m.stored l y) (dom : ∀ l, m.stored l kid ≠ none → S l kid ≠ none)
    (plain : Plain (L kid)) (pub : w'.log.pub = w.log.pub)
    (fit : Match C { m with register := { m.register with coins := B }, stored := S, logs := L } kid (X k).1 w') :
    Tie C test X { m with register := { m.register with coins := B }, stored := S, logs := L } c (update g k (some w')) T := by
  have t (k') : tAt (update g k (some w')) k' = tAt g k' := by
    unfold tAt; by_cases e : k' = k
    · subst e; rw [update_self, old, Option.map_some, Option.map_some, pub]
    · rw [update_of_ne e]
  exact { h with
    coins := fun y e => (h.coins y e).trans (off y (by rintro rfl; exact nomatch key.symm.trans e)).1.symm
    idle := fun y e => (off y (by rintro rfl; exact e nm)).1.trans (h.idle y e)
    plain := fun y => by by_cases e : y = kid; exacts [e ▸ plain, by simpa only [(off y e).2.1] using h.plain y]
    free := fun k' e => h.free k' (by by_cases f : k' = k; exacts [by rw [f, old]; nofun, by rwa [update_of_ne f] at e])
    tied := fun y k' e => ⟨(h.tied y k' e).1, by
      by_cases f : y = kid
      · subst f; cases key.symm.trans e; exact ⟨w', update_self .., fit⟩
      · obtain ⟨v, p, q⟩ := (h.tied y k' e).2
        refine ⟨v, (update_of_ne (by rintro rfl; exact f ((h.tied kid _ key).1 y e)) ..).trans p, ?_⟩
        simpa only [Match, (off y f).1, (off y f).2.1, (off y f).2.2] using q⟩
    link := fun s e k' v u t' p q r o => by simpa only [t] using h.link s e k' v u t' p q r o
    kept := fun l y a => ⟨by by_cases f : y = kid; exacts [f ▸ dom l (f ▸ (h.kept l y a).1), by simpa only [(off y f).2.2] using (h.kept l y a).1],
      by simpa only [t] using (h.kept l y a).2⟩ }
/-- Coins under a name that is no key of the game. -/
theorem own (h : Tie C test X m c g T) {kid} (key : m.keyed kid = none) (v : Ideal Γ) :
    Tie C test X { m with register := { m.register with coins := update m.register.coins kid v }, named := insert kid m.named } (update c kid v) g T :=
  { h with
    coins := fun y e => by by_cases f : y = kid; exacts [by simp only [f, update_self], by simpa only [update_of_ne f] using h.coins y e]
    idle := fun y e => (update_of_ne (fun f => e (.inl f)) ..).trans (h.idle y fun a => e (.inr a))
    tied := fun y k e => ⟨(h.tied y k e).1, by
      simpa only [Match, update_of_ne (show y ≠ kid by rintro rfl; exact nomatch key.symm.trans e)] using (h.tied y k e).2⟩ }
theorem unused (h : Tie C test X m c g T) (y : Tidy C m b) {sid k} (new : m.echo sid = none) (num : m.number sid = some k) : g k = none := by_contra fun f =>
  let ⟨s, p, q⟩ := h.free k f; q ((y.number _ _ num).2.2 s p ▸ new)
/-- The first opening on a name. -/
theorem opened (h : Tie C test X m c g T) (y : Tidy C m b) {sid k} (new : m.echo sid = none) (num : m.number sid = some k) (e p w) {K A N}
    (mono : ∀ a k', m.keyed a = some k' → K a = some k') (sub : m.named ⊆ N)
    (back : ∀ a k', K a = some k' → m.keyed a = some k' ∨ k' = k ∧ Match C m a (X k).1 w ∧ ∀ a', K a' = some k → a' = a)
    (lk : ∀ s u t, m.seed sid = some s → outcome (X k).1.1.2 (Mach.ops C { m with echo := update m.echo sid (some e), parts := update m.parts sid (some p) } sid) = some (u, t) →
      ∃ lst kid, T (.pub (.list sid e.1)) = some lst ∧ T (.pub (.id ⟨sid, lst, s.1, (X k).1.1.1, u, t⟩)) = some kid ∧ K kid = some k ∧ w.log.pub.1.2 = t) :
    Tie C test X { m with echo := update m.echo sid (some e), parts := update m.parts sid (some p), keyed := K, asked := A, named := N } c (update g k (some w)) T := by
  have ne {k' v} (a : g k' = some v) : k' ≠ k := by rintro rfl; exact nomatch a.symm.trans (h.unused y new num)
  have t {k' v} (a : tAt g k' = some v) : tAt (update g k (some w)) k' = some v := by
    obtain ⟨_, a', -⟩ := Option.map_eq_some_iff.1 a; rwa [tAt, update_of_ne (ne a')]
  exact { h with
    coins := fun a f => h.coins a (by_contra fun q => let ⟨_, q⟩ := Option.ne_none_iff_exists'.1 q; nomatch (mono _ _ q).symm.trans f)
    idle := fun a f => h.idle a fun q => f (sub q)
    free := fun k' f => by
      by_cases q : k' = k
      · exact ⟨sid, q ▸ num, by simp⟩
      · obtain ⟨s, a, a'⟩ := h.free k' (by rwa [update_of_ne q] at f)
        exact ⟨s, a, by simpa only [update_of_ne (show s ≠ sid by rintro rfl; exact a' new)] using a'⟩
    tied := fun a k' f => by
      obtain q | ⟨rfl, q, one⟩ := back a k' f
      · obtain ⟨one, v, r, s⟩ := h.tied a k' q
        exact ⟨fun a' f' => (back a' k' f').elim (one a') fun o => (ne r o.1).elim, v, (update_of_ne (ne r) ..).trans r, s⟩
      · exact ⟨one, w, update_self .., q⟩
    link := fun s e' k' v u t' a₁ a₂ a₃ a₄ => by
      by_cases q : s = sid
      · subst q; cases num.symm.trans a₂; cases (update_self ..).symm.trans a₁
        obtain ⟨lst, kid, b₁, b₂, b₃, b₄⟩ := lk v u t' a₃ a₄
        exact ⟨lst, kid, b₁, b₂, b₃, by rw [tAt, update_self, Option.map_some, b₄]⟩
      · obtain ⟨lst, kid, b₁, b₂, b₃, b₄⟩ := h.link s e' k' v u t' ((update_of_ne q ..).symm.trans a₁) a₂ a₃ (by
          unfold Mach.ops at a₄ ⊢; simpa only [update_of_ne q] using a₄)
        exact ⟨lst, kid, b₁, b₂, mono _ _ b₃, t b₄⟩
    kept := fun l a f => let ⟨q, x, k', b₁, b₂, b₃, b₄⟩ := h.kept l a f; ⟨q, x, k', b₁, b₂, mono _ _ b₃, t b₄⟩ }
/-- A name of a key that is not in use fits the start of the game. -/
theorem start (h : Tie C test X m c g T) (y : Tidy C m b) (hi : i ∉ C) {kid} (un : kid ∉ m.named) (x : Drawn Γ.ρ) (v) : let z := (signing D).begun x v
    Match C m kid x ⟨⟨z.1, corrupts C⟩, z.2.1, z.2.2⟩ := by
  have no (l) : (l, kid) ∉ m.kept := fun a => let ⟨_, r, _⟩ := y.kept l kid a; un (y.record _ _ r).1
  have logs : m.logs kid = [] := by_contra fun f => let ⟨l, a⟩ := y.logs kid f; no i ((y.loaded l kid a).2 i hi)
  refine ⟨rfl, by rw [logs]; rfl, (h.idle kid un).symm, fun l _ => ⟨(x.2.1.heldBy l).estimate ∅ + v, ?_⟩⟩
  rw [if_neg (no l)]
  simp only [Keyed.begun, begun₃, begun, dealt, Pick.heldBy_shift]; rfl
/-- A store on the first list. -/
theorem stored (h : Tie C test X m c g T) (y : Tidy C m b) (hi : i ∉ C) {r : Run π Γ.ρ} {lst kid u t k} (num : m.number r.sid = some k) (mine : m.Mine i r)
    (once : (r.sid, i) ∉ m.filed) (rec : ∀ x ∈ m.record kid, x = ⟨r.sid, lst, r.salt, r.a.1, u, t⟩) (gen : m.Genuine C r)
    (out : outcome r.a.2 (m.ops C r.sid) = some (u, t)) (a₁ : T (.pub (.list r.sid r.coms)) = some lst) (a₂ : T (.pub (.id ⟨r.sid, lst, r.salt, r.a.1, u, t⟩)) = some kid)
    {s} (hs : ∀ d, reset d s = reset d (fresh (X k).1 t i)) (filed asked) :
    Tie C test X { m with
      stored := update m.stored i (update (m.stored i) kid (some s)), filed := filed, record := update m.record kid (some ⟨r.sid, lst, r.salt, r.a.1, u, t⟩)
      kept := {y | y ∈ m.kept ∨ m.Genuine C r ∧ y = (i, kid)}, asked := asked, named := insert kid m.named } c g T := by
  obtain ⟨⟨e, he, ec⟩, -⟩ := id gen
  have sd := h.seed _ _ _ mine.2 num
  obtain ⟨_, _, b₁, b₂, key, tk⟩ := h.link _ e k _ u t he num mine.2 (sd ▸ out)
  cases (ec ▸ b₁).symm.trans a₁; cases (sd ▸ b₂ :).symm.trans a₂
  have no : (i, kid) ∉ m.kept := fun a => let ⟨x, r, f⟩ := y.kept i kid a; once (by rw [rec x r] at f; exact f)
  have off {l a} (ne : (l, a) ≠ (i, kid)) : update m.stored i (update (m.stored i) kid (some s)) l a = m.stored l a := by
    by_cases q : l = i
    · subst q; rw [update_self, update_of_ne fun q => ne (by rw [q])]
    · rw [update_of_ne q]
  exact { h with
    idle := fun a f => h.idle a fun q => f (.inr q)
    tied := fun a k' f => by
      obtain ⟨one, w, r, p₁, p₂, p₃, p₄⟩ := h.tied a k' f
      refine ⟨one, w, r, p₁, p₂, p₃, fun l hl => ?_⟩
      obtain ⟨d, q⟩ := p₄ l hl
      by_cases o : (l, a) = (i, kid)
      · cases o; cases key.symm.trans f
        refine ⟨d, ?_⟩
        rw [if_neg no, show w.log.pub.1.2 = t by simpa [tAt, r] using tk] at q
        simp only [q, Set.mem_setOf_eq, gen, and_self, or_true, if_true, update_self, Option.getD_some, hs]
      · exact ⟨d, by simpa only [Set.mem_setOf_eq, o, and_false, or_false, off o] using q⟩
    kept := fun l a f => by
      by_cases o : (l, a) = (i, kid)
      · cases o; exact ⟨by simp, _, k, update_self .., num, key, tk⟩
      · obtain ⟨q, x, k', p₁, p₂⟩ := h.kept l a (f.resolve_right fun q => o q.2)
        refine ⟨by simpa only [off o] using q, x, k', ?_, p₂⟩
        by_cases o' : a = kid
        · subst o'; rw [rec x p₁]; exact update_self ..
        · exact (update_of_ne o' ..).trans p₁ }
end Tie

end Glaze.Game.Generated.Plants.Keyed
