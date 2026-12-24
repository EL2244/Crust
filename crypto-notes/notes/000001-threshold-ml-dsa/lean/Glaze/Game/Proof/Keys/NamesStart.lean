import Glaze.Game.Proof.Keys.NamesInv
/-! # Names: a start, a pass and the short moves keep the invariant -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last)
open Glaze.Game (OnKeys.Shaped)
variable {G : Setup} {F : Face G} {Φ : Suite G} {s : Crs G} {ρ : Rules G}

theorem Done.keep {P P' : Parties G} {c y} (h : Done P c y) (p : ∀ c ∈ P.passed, c ∈ P'.passed) (r : ∀ (c : ℕ) a, P.runs[c]? = some a → P'.runs[c]? = some a) :
    Done P' c y := let ⟨m, a, e, k⟩ := h; ⟨p c m, a, r c a e, k⟩
theorem moves_base (_ : G.Ok) (x) : Moves (F := F) (Φ := Φ) s ρ (.base x) := fun _ _ _ I =>
  Wp.map ((wp_op (all_base x)).mono fun _ ⟨_, _⟩ ⟨e, e'⟩ => by
    cases e; cases e'; exact ⟨I, fun _ => id, fun _ _ => id, trivial⟩)
theorem moves_key (_ : G.Ok) (n i j k) : Moves (F := F) (Φ := Φ) s ρ (.key n i j k) := fun _ _ _ I _ _ e => by
  cases e; exact ⟨I, fun _ => id, fun _ _ => id, trivial⟩
theorem moves_G (hG : G.Ok) (x) : Moves (F := F) (Φ := Φ) s ρ (.G x) := fun _ _ _ I =>
  Wp.map (wp_toss.mono fun _ ⟨_, _⟩ ⟨e, m⟩ => by
    cases e
    have c := calm_hash (ex := fun _ => False) (cm := fun _ => False) I.pending m
    exact ⟨I.calm hG c fun _ _ _ _ _ _ => id, fun _ => c.valid, fun _ _ => id, trivial⟩)
theorem moves_pass (_ : G.Ok) (c v tags) : Moves (F := F) (Φ := Φ) s ρ (.pass c v tags) := fun D u b I => by
  have stay : After' s ρ (.pass c v tags : Move F Φ) u b (none, D) u := ⟨I, fun _ => id, fun _ _ => id, trivial⟩
  refine Wp.bind (wp_look.mono ?_)
  rintro _ u ⟨rfl, rfl⟩
  split
  swap; · exact stay
  split
  swap; · exact stay
  refine Wp.bind ((wp_tested ..).mono ?_)
  rintro ok _ rfl
  split
  swap; · exact stay
  refine Wp.map ((wp_op (all_pass c v)).mono ?_)
  rintro r ⟨P, z⟩ ⟨rfl, e, ⟨rfl, p⟩ | ⟨h, p, new, a, ea, lead, k⟩⟩
  · exact ⟨e ▸ I, fun _ => id, fun _ _ h => h.keep (p ▸ fun _ => id) (e ▸ fun _ _ => id), trivial⟩
  · rcases r with _ | r
    · cases h
    refine ⟨e ▸ I, fun _ => id, fun _ _ h => h.keep (p ▸ fun _ => List.mem_cons_of_mem _) (e ▸ fun _ _ => id), new, fun y hy => ?_⟩
    obtain ⟨d, ed, q⟩ := (I.runs c a ea).view
    cases ed.symm.trans hy
    exact ⟨p ▸ List.mem_cons_self, a, e ▸ ea, lead, k, congrArg last (q lead (.inr k))⟩
theorem moves_start (hS : OnKeys.Shaped) (_ : G.Ok) (hρ : ρ.Ok) (j t) (ht : t.to = none) : Moves (F := F) (Φ := Φ) s ρ (.start j t) := fun D u b I => by
  have stay : After' s ρ (.start j t : Move F Φ) u b (false, D) u := ⟨I, fun _ => id, fun _ _ => id, trivial⟩
  refine Wp.bind (wp_look.mono ?_)
  rintro _ u ⟨rfl, rfl⟩
  split
  swap; · exact stay
  split
  swap; · exact stay
  refine Wp.bind ((wp_op (all_start hS hρ j _ ht)).mono ?_)
  rintro r ⟨P, z⟩ ⟨rfl, p, ⟨rfl, e⟩ | ⟨h, ok, -, cap, a, n, k, e, pa, dg, kept, wait, n3, nf, shape⟩⟩
  · exact ⟨e ▸ I, fun _ => id, fun _ _ h => h.keep (p ▸ fun _ => id) (e ▸ fun _ _ => id), trivial⟩
  rcases r with _ | r
  · cases h
  have old {β : Type} {l : List β} {x : β} (c : ℕ) (y) (h : l[c]? = some y) : (l ++ [x])[c]? = some y := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  refine ⟨?_, fun _ => id, fun _ _ h => h.keep (p ▸ fun _ => id) (e ▸ old), trivial⟩
  dsimp only at e
  rw [e]
  refine ⟨fun c a' e' => ?_, by simp [note, I.len], by simpa using cap, fun c h => I.fresh c (by simp at h; omega), I.pending,
    fun t ns x i v => let ⟨c, a, h⟩ := I.vowed t ns x i v; ⟨c, a, old _ _ h.1, h.2⟩⟩
  rcases lt_or_ge c u.1.runs.length with lt | ge
  · rw [List.getElem?_append_left lt] at e'
    let R := I.runs c a' e'
    exact ⟨R.ok, R.batch, R.named, R.nonce, let ⟨d, h⟩ := R.view; ⟨d, old _ _ h.1, h.2⟩, R.stand⟩
  · have f := I.fresh c ge
    obtain ⟨rfl, rfl⟩ : c = u.1.runs.length ∧ a = a' := by
      have := (List.getElem?_eq_some_iff.1 e').1
      obtain rfl : c = u.1.runs.length := by simp at this; omega
      simpa using e'
    refine ⟨dg ▸ ok, dg ▸ ht, fun h => absurd (dg ▸ rfl) h, fun ns h => absurd (f.symm.trans h) nofun, ⟨(t, []), ?_, fun _ _ => dg.symm⟩,
      fun _ => .early n k wait kept n3 nf (dg ▸ shape) fun ns h => absurd (f.symm.trans h) nofun⟩
    simp [note, ← I.len, pa]

end MoulinUnaided.EngineWire.PoolNames
