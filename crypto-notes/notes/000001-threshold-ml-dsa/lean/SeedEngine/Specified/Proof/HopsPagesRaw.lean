import SeedEngine.Specified.Proof.HopsCore
import SeedEngine.Proof.PagesWorld
/-! The hash of the specification over the plain hash, with the keys of first coins drawn at the start. -/
noncomputable section
namespace SeedEngine.Specified.Proof.HopsPage
open Finset Function Classical Common Setting Streaming
open SeedEngine.Proof.Pages (filled filled_update filled_some redraw Pt)
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {G : Setting} [G.Chosen] {Y : Hashing G} {α : Type}

variable (Y) in
/-- The keys of a first coin. -/
abbrev Keys := Fin Y.first.keys → G.Dg
variable (Y) in
/-- The answers for salts so far. -/
abbrev Salts := Y.Fresh × Y.Beside → Option G.Dg

/-- The calls of the specification over the plain hash, with keys of first coins in d and pages in τ. -/
def flat (d : Pt G → Keys Y) (τ : Y.Book) : (z : Y.Raw) → Salts Y → Prog G.Hash (Hash.Ans G) (Y.Ans z × Salts Y)
  | .inl x, s => (·, s) <$> call (Hash.name x)
  | .inr (.chain r g e), s => (fun a : G.Dg × G.Coins × G.Tail => ((a.1, a.2.2), s)) <$> call (Hash.chain r g e)
  | .inr (.first rid o), s => pure (d (rid, o), s)
  | .inr (.second rid o), s => (fun a : G.Expansion × G.Tail => (a.2, s)) <$> call (Hash.coin rid true o)
  | .inr (.link g j i h b), s => (·, s) <$> call (Hash.link g j i h b)
  | .inr (.page κ p), s => pure (τ (κ, p), s)
  | .inr (.salt b z), s => Keyed.fetch (fun _ => unif G.Dg) (b, z) s

/-- The table of the hash of the specification. -/
def merge (T : Tab (Hash.Ans G)) (Tf : Pt G → Option (Keys Y)) (Ts : Salts Y) : Tab Y.Ans
  | .inl x => T (.name x)
  | .inr (.chain r g e) => (T (.chain r g e)).map fun a : G.Dg × G.Coins × G.Tail => (a.1, a.2.2)
  | .inr (.first rid o) => Tf (rid, o)
  | .inr (.second rid o) => (T (.coin rid true o)).map fun a : G.Expansion × G.Tail => a.2
  | .inr (.link g j i h b) => T (.link g j i h b)
  | .inr (.page ..) => none
  | .inr (.salt b z) => Ts (b, z)

theorem unif_same {β : Type} (i i' : Fintype β) [Nonempty β] : @unif β i _ = @unif β i' _ := by rw [Subsingleton.elim i i']

theorem law_chain : (unif (G.Dg × G.Tail) : PMF _) = (unif (G.Dg × G.Coins × G.Tail)).map fun a => (a.1, a.2.2) :=
  ext_mean fun φ => by simp only [mean_map, mean_unif_prod, mean_const]

theorem law_second : (unif G.Tail : PMF _) = (unif (G.Expansion × G.Tail)).map fun a => a.2 :=
  ext_mean fun φ => by simp only [mean_map, mean_unif_prod, mean_const]

theorem raw_flat (τ : Y.Book) (p : Y.Code α) (T : Tab (Hash.Ans G)) (Tf : Pt G → Option (Keys Y)) (Ts : Salts Y) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro Y.law) (p.via (hopsPaged τ)) (merge T Tf Ts)) (fun r => φ r.1) =
      mean (unif (Pt G → Keys Y)) fun d =>
        mean (lawWith (ro (Hash.law G)) (p.serve (flat (filled Tf d) τ) Ts) T) fun r => φ r.1.1 := by
  induction p using Prog.induction_do generalizing T Tf Ts with
  | hp a => simp only [via_pure, serve_pure, mean_lawWith_pure, mean_const]
  | hs β l k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
    exact mean_comm _ _ _
  | hc z k ih =>
    have typed (z' : G.Hash) (f : Hash.Ans G z' → Y.Ans z) (e₀ : hopsPaged τ z = call (R := Y.Ans) z)
        (e₁ : ∀ d, flat d τ z Ts = (fun a => (f a, Ts)) <$> call z') (e₂ : merge T Tf Ts z = (T z').map f)
        (e₃ : Y.law z = (Hash.law G z').map f)
        (e₄ : ∀ v, merge (update T z' (some v)) Tf Ts = update (merge T Tf Ts) z (some (f v))) :
        mean (lawWith (ro Y.law) ((call (R := Y.Ans) z >>= k).via (hopsPaged τ)) (merge T Tf Ts)) (fun r => φ r.1) =
          mean (unif (Pt G → Keys Y)) fun d =>
            mean (lawWith (ro (Hash.law G)) ((call (R := Y.Ans) z >>= k).serve (flat (filled Tf d) τ) Ts) T) fun r => φ r.1.1 := by
      simp only [via_bind, via_call, e₀, serve_seq, serve_call, e₁, bind_map_left, mean_lawWith_call_seq]
      rw [mean_comm (unif _)]
      cases e : T z' with
      | some v => rw [ro_some _ (e₂.trans (by rw [e]; rfl)), ro_some _ e, mean_pure, mean_pure, ih]
      | none =>
        rw [ro_none _ (e₂.trans (by rw [e]; rfl)), ro_none _ e, mean_map, mean_map, e₃, mean_map]
        exact mean_congr _ fun v _ => by rw [← e₄, ih]
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩
    · refine typed (.name x) id rfl (fun _ => rfl) (Option.map_id_apply ..).symm (PMF.map_id _).symm fun v => funext fun z' => ?_
      rcases z' with x' | ⟨r, g, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩ <;> try simp [merge]
      by_cases c : x' = x
      · subst c; simp
      · simp [c]
    · refine typed (.chain r g e) _ rfl (fun _ => rfl) rfl ((unif_same _ _).trans law_chain) fun v => funext fun z' => ?_
      rcases z' with x' | ⟨r', g', e'⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩ <;> try simp [merge]
      by_cases c : r' = r ∧ g' = g ∧ e' = e
      · obtain ⟨rfl, rfl, rfl⟩ := c; simp
      · rw [update_of_ne (by simpa using c), update_of_ne (by simpa using c)]
    · simp only [via_bind, via_call, hopsPaged, serve_seq, serve_call, flat, pure_bind, mean_lawWith_call_seq]
      cases e : Tf (rid, o) with
      | some v =>
        rw [ro_some Y.law (show merge T Tf Ts (.inr (.first rid o)) = some v from e), mean_pure, ih]
        simp only [filled_some e]
      | none =>
        rw [ro_none Y.law (show merge T Tf Ts (.inr (.first rid o)) = none from e), mean_map, redraw (rid, o)]
        refine (congrArg (mean · _) (unif_same _ _)).trans (mean_congr _ fun v _ => ?_)
        have : update (merge T Tf Ts) (.inr (.first rid o)) (some v) = merge T (update Tf (rid, o) (some v)) Ts := funext fun z' => by
          rcases z' with x' | ⟨r', g', e'⟩ | ⟨rid', o'⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩ <;> try simp [merge]
          by_cases c : rid' = rid ∧ o' = o
          · obtain ⟨rfl, rfl⟩ := c; simp
          · rw [update_of_ne (by simpa using c), update_of_ne (by simpa using c)]
        rw [this, ih]
        simp only [filled_update e, filled_some (update_self (rid, o) _ Tf)]
    · refine typed (.coin rid true o) _ rfl (fun _ => rfl) rfl ((unif_same _ _).trans law_second) fun v => funext fun z' => ?_
      rcases z' with x' | ⟨r', g', e'⟩ | ⟨rid', o'⟩ | ⟨rid', o'⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩ <;> try simp [merge]
      by_cases c : rid' = rid ∧ o' = o
      · obtain ⟨rfl, rfl⟩ := c; simp
      · rw [update_of_ne (by simpa using c), update_of_ne (by simpa using c)]
    · refine typed (.link g j i h b) id rfl (fun _ => rfl) (Option.map_id_apply ..).symm
        ((unif_same _ _).trans (PMF.map_id _).symm) fun v => funext fun z' => ?_
      rcases z' with x' | ⟨r', g', e'⟩ | ⟨rid', o'⟩ | ⟨rid', o'⟩ | ⟨g', j', i', h', b'⟩ | ⟨κ, n⟩ | ⟨b, y⟩ <;> try simp [merge]
      by_cases c : g' = g ∧ j' = j ∧ i' = i ∧ h' = h ∧ b' = b
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := c; simp
      · rw [update_of_ne (by simpa using c), update_of_ne (by simpa using c)]
    · simp only [via_bind, via_call, hopsPaged, serve_seq, serve_call, flat, pure_bind, ih]
    · simp only [via_bind, via_call, hopsPaged, serve_seq, serve_call, flat, Keyed.fetch, mean_lawWith_call_seq]
      cases e : Ts (b, y) with
      | some v =>
        rw [ro_some Y.law (show merge T Tf Ts (.inr (.salt b y)) = some v from e), mean_pure, ih]
        simp only [pure_bind]
      | none =>
        rw [ro_none Y.law (show merge T Tf Ts (.inr (.salt b y)) = none from e), mean_map]
        simp only [bind_map_left, mean_lawWith_sample_seq]
        rw [mean_comm (unif (Pt G → Keys Y))]
        refine (congrArg (mean · _) (unif_same _ _)).trans (mean_congr _ fun v _ => ?_)
        have : update (merge T Tf Ts) (.inr (.salt b y)) (some v) = merge T Tf (update Ts (b, y) (some v)) := funext fun z' => by
          rcases z' with x' | ⟨r', g', e'⟩ | ⟨rid', o'⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b', y'⟩ <;> try simp [merge]
          by_cases c : b' = b ∧ y' = y
          · obtain ⟨rfl, rfl⟩ := c; simp
          · rw [update_of_ne (by simpa using c), update_of_ne (by simpa using c)]
        rw [this, ih]

/-- From empty tables. -/
theorem mean_raw (τ : Y.Book) (p : Y.Code α) (φ : α → ℝ≥0∞) :
    mean (Y.oracle.law (p.via (hopsPaged τ))) φ = mean (unif (Pt G → Keys Y)) fun d =>
      mean (lawWith (ro (Hash.law G)) (p.serve (flat d τ) fun _ => none) fun _ => none) fun r => φ r.1.1 := by
  have e : merge (fun _ => none) (fun _ => none) (fun _ => none) = (fun _ => none : Tab Y.Ans) := funext fun z => by
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩ <;> rfl
  have := raw_flat τ p (fun _ => none) (fun _ => none) (fun _ => none) φ
  rw [e] at this
  rw [Env.mean_law]
  exact (mean_pure ..).trans this

end SeedEngine.Specified.Proof.HopsPage
