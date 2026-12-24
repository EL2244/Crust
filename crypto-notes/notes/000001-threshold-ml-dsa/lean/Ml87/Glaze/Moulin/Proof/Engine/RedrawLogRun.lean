import Ml87.Glaze.Moulin.Proof.Engine.RedrawDefs
import Ml87.Glaze.Moulin.Proof.Engine.RedrawLogMove
-- A copy of `Moulin.Proof.Engine.RedrawLogRun`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {i : ℕ} {u : Secrets} {w w' : World G}
  {μ : Mode F}

def runAfter (μ : Mode F) (a : Run G) : Halt G (Option (Kept G)) → Run G
  | .inr (m, k) => { a with wait := some (m.echo, k), first := if a.dg.2 = [] then m.body.ring else a.first }
  | .inl (some κ) => if μ.stops a κ then { a with wait := none } else { a with wait := none, kept := κ }
  | .inl none => { a with wait := none }
def tagsAfter (μ : Mode F) (a : Run G) : Halt G (Option (Kept G)) → List (Tag G)
  | .inr (m, _) => (m.echo.filter (a.party ∈ ·.senders a.dg.1)).toList.map (⟨a.party, ·, a.dg, m.dealing, m.coin⟩)
  | .inl (some κ) => if μ.stops a κ then [] else [⟨a.party, .final, a.dg, 0, none⟩]
  | .inl none => []
theorem after_eq (w : World G) (c : ℕ) (a : Run G) (y : Halt G (Option (Kept G))) :
    (w.after μ c a y).2 = { w with runs := w.runs.set c (runAfter μ a y), tags := tagsAfter μ a y ++ w.tags } := by
  unfold World.after; rcases y with (_ | κ) | ⟨m, k⟩
  · rfl
  · simp only [runAfter, tagsAfter]; split <;> rfl
  · rfl
theorem runAfter_same (a : Run G) (y : Halt G (Option (Kept G))) : (runAfter μ a y).party = a.party ∧
    (runAfter μ a y).dg = a.dg ∧ (runAfter μ a y).x = a.x ∧ (runAfter μ a y).rest = a.rest ∧
    (runAfter μ a y).given = a.given ∧ (a.dg.2 ≠ [] → (runAfter μ a y).first = a.first) := by
  rcases y with (_ | κ) | ⟨m, k⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · simp only [runAfter]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => if_neg h⟩

theorem upto_cons (d : Digest G) (r : Common G) {n : ℕ} (hn : n ≤ d.2.length) : upto (d.1, r :: d.2) n = upto d n := by
  unfold upto
  have : (r :: d.2).length - n = (d.2.length - n) + 1 := by simp; omega
  simp only [this, List.drop_succ_cons]
theorem upto_self (d : Digest G) : upto d d.2.length = d := by simp [upto]
theorem upto_ne_nil (d : Digest G) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ d.2.length) : (upto d n).2 ≠ [] := by
  intro h; have := congrArg List.length h; simp [upto] at this; omega

theorem Posted.mono {a : Run G} {hs : Hist G} {m : Sent G} (h : Posted w a hs m) (hl : hs.length ≤ a.dg.2.length)
    (ht : ∀ e d j τ, d.2 ≠ [] → w.tag e d j = some τ → w'.tag e d j = some τ) : Posted w' a hs m := by
  refine ⟨h.1, h.2.1, fun e he hj => ht _ _ _ _ (upto_ne_nil _ ?_ hl) (h.2.2 e he hj)⟩
  rcases Nat.eq_zero_or_pos hs.length with h0 | h0
  · rw [List.length_eq_zero_iff] at h0; rw [h.1.1 h0] at he; cases he
  · exact h0
theorem Posted.grow {a b : Run G} {r : Common G} {hs : Hist G} {m : Sent G} (h : Posted w a hs m)
    (hl : hs.length ≤ a.dg.2.length) (hseat : b.party = a.party) (hdg : b.dg = (a.dg.1, r :: a.dg.2))
    (hf : hs = [] → b.first = a.first) : Posted w b hs m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [hdg, hseat]; exact h1, fun h0 => by rw [h2 h0, hf h0], fun e he hj => ?_⟩
  rw [hdg, upto_cons _ _ hl, hseat]
  exact h3 e he (by rw [hdg, hseat] at hj; exact hj)
theorem Logged.mono {c : ℕ} {a : Run G} {hs : Hist G} (h : Logged ρ s i u w c a hs)
    (ht : ∀ e d j τ, d.2 ≠ [] → w.tag e d j = some τ → w'.tag e d j = some τ)
    (hf : ∀ d g, w.fours.lookup d = some g → w'.fours.lookup d = some g) : Logged ρ s i u w' c a hs where
  length := h.length
  past n m r hn := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.past n m r hn
    have hl : n < hs.length := (List.getElem?_eq_some_iff.1 hn).1
    refine ⟨h1.mono ?_ ht, h2, h3, h4, fun he => hf _ _ (h5 he)⟩
    rw [List.length_take, ← h.length]; omega
  wait e k hw := by
    obtain ⟨m, hm, hp, ho⟩ := h.wait e k hw
    exact ⟨m, hm, hp.mono h.length.le ht, ho⟩
  kept := h.kept
  sound := h.sound
theorem Logged.drop {c : ℕ} {a : Run G} {hs : Hist G} (h : Logged ρ s i u w c a hs) :
    Logged ρ s i u w c { a with wait := none } hs where
  length := h.length
  past := h.past
  wait _ _ hw := by cases hw
  kept := h.kept
  sound := h.sound
theorem fourth_self {d g w₁} (h : w.Fourth d g w₁) : w₁.fours.lookup d.near = some g := by
  rcases h with ⟨h1, rfl⟩ | ⟨-, rfl⟩
  · exact h1
  · show ((d.near, g) :: w.fours).lookup d.near = some g; simp [List.lookup]
theorem tag_after_self (w : World G) (c : ℕ) (a : Run G) (m : Sent G) (k : Got G → PartyProg G (Option (Kept G))) {e : Echo}
    (he : e ∈ m.echo) (hj : a.party ∈ e.senders a.dg.1) :
    (w.after μ c a (.inr (m, k))).2.tag e a.dg a.party = some ⟨a.party, e, a.dg, m.dealing, m.coin⟩ := by
  rw [after_eq, World.tag]
  simp only [tagsAfter]
  rw [Option.mem_def] at he
  simp [he, Option.filter, hj]

variable {π : Trapdoor G}
theorem logged_reply {b : Bool} {c : ℕ} {a : Run G} {hs : Hist G} {e k r held off g w₁ w₂}
    {y : Halt G (Option (Kept G))} (hl : Logged ρ s i u w c a hs) (hk : a.kept = none) (hw : a.wait = some (e, k))
    (hf : if e = some .four then w.Fourth a.dg g w₁ else g = 0 ∧ w₁ = w)
    (hy : Next (k (w₁.got (mode (F := F) ρ s π i u b) a e r held off g)).run y)
    (h₂ : w₂ = (w₁.after (mode (F := F) ρ s π i u b) c (w₁.heard (mode (F := F) ρ s π i u b) a e r off) y).2)
    (ht : ∀ e d j τ, d.2 ≠ [] → w.tag e d j = some τ → w₂.tag e d j = some τ)
    (hf₂ : ∀ d g, w.fours.lookup d = some g → w₂.fours.lookup d = some g) :
    ∃ hs', Logged ρ s i u w₂ c (runAfter (mode (F := F) ρ s π i u b) (w₁.heard (mode (F := F) ρ s π i u b) a e r off) y) hs' := by
  set μ := mode (F := F) ρ s π i u b
  set hd := w₁.heard μ a e r off with hhd
  set got := w₁.got μ a e r held off g with hgot
  obtain ⟨m, rfl, hpm, hob⟩ := hl.wait e k hw
  have hlen := hl.length
  have hob' := (hob got).next hy
  have hfour : m.echo = some .four → w₂.fours.lookup a.dg.near = some g := fun h4 => by
    rw [if_pos h4] at hf; rw [h₂, after_fours]; exact fourth_self hf
  have hpast : ∀ a₂ : Run G, a₂.party = a.party → a₂.dg = hd.dg → a₂.first = a.first → a₂.rest = hd.rest →
      a₂.given = hd.given → ∀ n m₀ r₀, (hs ++ [(m, got)])[n]? = some (m₀, r₀) →
      Posted w₂ a₂ ((hs ++ [(m, got)]).take n) m₀ ∧ (∃ y ∈ a₂.dg.2.reverse[n]?, r₀.body = y.body) ∧ r₀.rest = a₂.rest ∧
        (m₀.echo = some .one → r₀.given = a₂.given) ∧ (m₀.echo = some .four → w₂.fours.lookup (upto a₂.dg n).near = some r₀.g) := by
    intro a₂ hseat hdg hfirst hrest hgiven n m₀ r₀ hn
    have hdg' : a₂.dg = (a.dg.1, r :: a.dg.2) := hdg
    rw [List.getElem?_append] at hn
    split at hn
    · rename_i hn'
      obtain ⟨h1, h2, h3, h4, h5⟩ := hl.past n m₀ r₀ hn
      have hne : a.dg.2 ≠ [] := by intro h0; rw [h0] at hlen; simp [hlen] at hn'
      rw [List.take_append_of_le_length hn'.le]
      refine ⟨(h1.mono (by rw [List.length_take]; omega) ht).grow (by rw [List.length_take]; omega) hseat hdg'
          fun _ => hfirst, ?_, ?_, ?_, ?_⟩
      · rw [hdg', List.reverse_cons, List.getElem?_append_left (by simp; omega)]; exact h2
      · rw [h3, hrest, hhd]; simp [World.heard, hne]
      · intro h1'
        have hn1 : n = 1 := by
          have := (h1.1.2.1).1 h1'; rwa [List.length_take, min_eq_left hn'.le] at this
        have hne1 : m.echo ≠ some .one := fun h' => by have := (hpm.1.2.1).1 h'; omega
        rw [h4 h1', hgiven, hhd]; simp [World.heard, hne1]
      · intro h4'; rw [hdg', upto_cons _ _ (by omega)]; exact hf₂ _ _ (h5 h4')
    · rename_i hn'
      have hn2 : n = hs.length := by
        have := (List.getElem?_eq_some_iff.1 hn).1; simp at this; omega
      subst hn2; simp at hn; obtain ⟨rfl, rfl⟩ := hn
      rw [List.take_left]
      refine ⟨(hpm.mono hlen.le ht).grow hlen.le hseat hdg' fun _ => hfirst, ?_, hrest.symm, fun _ => hgiven.symm, ?_⟩
      · rw [hdg', List.reverse_cons, hlen]; exact ⟨r, by simp, rfl⟩
      · intro h4'; rw [hdg', upto_cons a.dg r hlen.le, hlen, upto_self]; exact hfour h4'
  have hT : ∀ hs₀ o, Holds (scene ρ s a.dg.1) a.party (looseOf i u c a) (freshOf i u c a) hs₀ o →
      Holds (scene ρ s hd.dg.1) hd.party (looseOf i u c hd) (freshOf i u c hd) hs₀ o := fun _ _ h => h
  rcases y with (_ | κ) | ⟨m', k'⟩
  · refine ⟨hs ++ [(m, got)], ⟨by simp [hlen]; rfl, hpast _ rfl rfl rfl rfl rfl, (fun _ _ h => by cases h), ?_, ?_⟩⟩
    · show Holds _ _ _ _ _ a.kept; rw [hk]; intro κ h; cases h
    · intro _ κ h; change κ ∈ a.kept at h; rw [hk] at h; cases h
  · simp only [runAfter]
    split
    · refine ⟨hs ++ [(m, got)], ⟨by simp [hlen]; rfl, hpast _ rfl rfl rfl rfl rfl, (fun _ _ h => by cases h), ?_, ?_⟩⟩
      · show Holds _ _ _ _ _ a.kept; rw [hk]; intro κ h; cases h
      · intro _ κ h; change κ ∈ a.kept at h; rw [hk] at h; cases h
    · rename_i hst
      refine ⟨hs ++ [(m, got)], ⟨by simp [hlen]; rfl, hpast _ rfl rfl rfl rfl rfl, (fun _ _ h => by cases h), hT _ _ hob', ?_⟩⟩
      intro hlead κ' hκ'
      cases hκ'
      by_contra hs'
      exact hst ⟨hlead, hs'⟩
  · obtain ⟨hS, hK⟩ := hob'
    have hne : hd.dg.2 ≠ [] := List.cons_ne_nil _ _
    refine ⟨hs ++ [(m, got)], ⟨by simp [hlen]; rfl, hpast _ rfl rfl ((runAfter_same _ _).2.2.2.2.2 hne) rfl rfl, ?_, ?_, ?_⟩⟩
    · rintro e' k'' hw'
      rw [show (runAfter μ hd (.inr (m', k'))).wait = some (m'.echo, k') from rfl] at hw'
      cases hw'
      refine ⟨m', rfl, ⟨hS, fun h0 => by simp at h0, fun e'' he'' hj => ?_⟩, fun r' => hK r'⟩
      · have hl' : (hs ++ [(m, got)]).length = hd.dg.2.length := by simp [hlen]; rfl
        rw [hl', show (runAfter μ hd (.inr (m', k'))).dg = hd.dg from rfl,
          show (runAfter μ hd (.inr (m', k'))).party = hd.party from rfl, upto_self, h₂]
        exact tag_after_self _ _ _ _ _ he'' hj
    · show Holds _ _ _ _ _ a.kept; rw [hk]; intro κ h; cases h
    · intro _ κ h; change κ ∈ a.kept at h; rw [hk] at h; cases h
end Moulin.Engine.Redraw
