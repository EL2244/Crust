import Ml87.Glaze.Moulin.Proof.Engine.RedrawLog
import Ml87.Glaze.Moulin.Proof.Engine.RedrawPairBase
import Moulin.Proof.First.Alg.Poly
-- A copy of `Moulin.Proof.Engine.RedrawPairRunHeard`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}

variable {w w' : World G} {c : ℕ} {a a' : Run G} {e : Option Echo} {r : Common G}
theorem wait_facts (h : Reach ρ s (mode (F := F) ρ s π i u false) w) (ha : w.runs[c]? = some a) {k}
    (hw : a.wait = some (e, k)) : (e = some .one ↔ a.dg.2.length = 1) ∧ ∀ got,
      (∀ m k', Next (k got).run (.inr (m, k')) → m.echo = some .one → a.dg.2 = []) ∧
      ∀ κ, Next (k got).run (.inl (some κ)) → a.dg.2 ≠ [] ∧
        (c = i → a.Leads → ∀ v, κ.σ (.inl v) = u.1 v - cell (a.parts ρ s (.ph v.1)) v.2) := by
  obtain ⟨hs, L⟩ := logged h ha
  obtain ⟨m, rfl, hp, ob⟩ := L.wait e k hw
  refine ⟨L.length ▸ hp.1.2.1, fun got => ⟨fun m' k' n e1 => ?_, fun κ n => ?_⟩⟩
  · have := ((ob got).next n).1.2.1.1 e1
    rw [List.length_append, L.length] at this
    exact List.length_eq_zero_iff.1 (by simpa using this)
  · obtain ⟨y₁, h1, y₂, h2, -, -, -, fr⟩ := ((ob got).next n κ rfl).1
    have two := (List.getElem?_eq_some_iff.1 (Option.mem_def.1 h2)).1
    simp only [List.length_append, List.length_singleton] at two
    refine ⟨List.ne_nil_of_length_pos (by rw [← L.length]; omega), fun e l v => ?_⟩
    rw [Option.mem_def, List.getElem?_append_left (by omega)] at h1
    obtain ⟨p, ⟨y, hy, body⟩, rest, -⟩ := L.past 0 y₁.1 y₁.2 h1
    rw [fr u.1 (by simp [freshOf, e, l]), body, rest, p.2.1 (by simp), Run.parts, Run.sums, List.getLast?_eq_head?_reverse,
      List.head?_eq_getElem?, Option.mem_def.1 hy]
    rfl
theorem under_cons {t : Task G} {d : List (Common G)} (hd : d ≠ []) : Under i (t, r :: d) ↔ Under i (t, d) := by
  simp only [Under, List.getLast?_cons_of_ne_nil hd]
theorem under_heard (hw : w.Sane ρ) (ha : w.runs[c]? = some a) (hr : w.Admits c a e r) (hl : a.Leads) :
    Under i (a.dg.1, r :: a.dg.2) ↔ c = i := by
  have hl : (honest a.dg.1.old).head? = some a.party := hl
  obtain ⟨y, hy, n⟩ : ∃ y, (r :: a.dg.2).getLast? = some y ∧ y.nonces a.party = .inl c := by
    by_cases hd : a.dg.2 = []
    · exact ⟨r, by simp [hd], (hr.1 hd).1⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hd)
      exact ⟨y, by rw [List.getLast?_cons_of_ne_nil hd, hy], (hw.nonce c a ha y hy).1⟩
  simp [Under, hy, hl, n]
theorem Linked.seals (hl : Linked ρ i u u' w w') {d : Digest G} (ht : w.NearTagged .one d) (j : Party G) :
    ∑ n ∈ d.1.old \ G.C, (w'.nearTag .one d n).elim 0 (·.dealing j) =
      ∑ n ∈ d.1.old \ G.C, (w.nearTag .one d n).elim 0 (·.dealing j) + if Under i d then shift ρ u u' d.1 (some j) else 0 := by
  have one (n) (hn : n ∈ d.1.old \ G.C) : (w'.nearTag .one d n).elim 0 (·.dealing j) = (w.nearTag .one d n).elim 0 (·.dealing j) +
      if (honest d.1.old).head? = some n ∧ Under i d then shift ρ u u' d.1 (some j) else 0 := by
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (ht n (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hn).1, (mem_sdiff.1 hn).2⟩))
    obtain ⟨-, rfl, e1, e2⟩ := World.nearTag_some hτ
    simp only [hl.nearTag, hτ, Option.map_some, Option.elim_some, retag, e1, true_and, Digest.fst_of_near e2, under_of_near e2]
    split
    · rfl
    · exact (add_zero _).symm
  rw [sum_congr rfl one, sum_add_distrib]
  congr 1
  by_cases hu : Under i d
  · obtain ⟨_, _, h, hh, _⟩ := id hu
    rw [if_pos hu, sum_eq_single_of_mem h (Base.head_honest hh).1 fun n _ hn => if_neg fun t => hn (Option.some.inj (t.1.symm.trans hh)),
      if_pos ⟨hh, hu⟩]
  · simp [hu]
variable {b b' : Bool} {off : Dealt} (hl : Linked ρ i u u' w w') (t : Rel ρ i u u' c a a') (hr : w.Admits c a e r)
include hl t hr
theorem heard_eq : w'.heard (mode (F := F) ρ s π i u' b') a' e r off =
    { w.heard (mode (F := F) ρ s π i u b) a e r off with
      given := if e = some .one then (w.heard (mode (F := F) ρ s π i u b) a e r off).given +
        if Under i a.dg then shift ρ u u' a.dg.1 (some a.party) else 0 else a'.given, wait := a'.wait, kept := a'.kept } := by
  have rd : World.read π w' a' r = World.read π w a r := hl.read r t
  simp only [World.heard, hybrid, rd]
  rw [t.same]
  by_cases e1 : e = some .one
  · simp only [if_pos e1, hl.seals (hr.2 _ e1).near, add_assoc]
  · simp only [if_neg e1]
theorem got_eq (held g) : w'.got (mode (F := F) ρ s π i u' b') a' e r held off g =
    { w.got (mode (F := F) ρ s π i u b) a e r held off g with
      given := (w'.heard (mode (F := F) ρ s π i u' b') a' e r off).given } := by
  simp only [World.got, hl.coin, t.dg]
  rw [heard_eq (b := b) hl t hr]
end Moulin.Engine.Redraw
