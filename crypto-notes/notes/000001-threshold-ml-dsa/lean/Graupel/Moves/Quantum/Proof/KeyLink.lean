import Graupel.Moves.Quantum.Proof.KeyLinkTied
/-! # The naming for pair keys of runs meets the laws -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Link
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {u : ℕ} {F : Prims E L kem.CT} (g : (z : Cell L kem) → z.Ans) {s : State (naming L kem u)}
  {x : Door L kem} {κ : Pairs L kem}

/-- The value of a half in the tables. -/
def base (h : Label L kem.CT) : PrfIn kem.CT → Key | .pair a b t lo hi => g (.inl (cell h (.pair a b t lo hi))) | _ => 0
theorem place_pair (I) (h : Label L kem.CT) (a b t lo hi) : place I h (.pair a b t lo hi) = ⟨cell h (.pair a b t lo hi), id⟩ := by
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rfl
theorem read (γ c a b k p q t lo hi) : freely 4 g s (γ, some (.capsule c a b), k, .pair p q t lo hi) =
    half' (base g) s.f γ (.capsule c a b) (.pair p q t lo hi) := by
  have w (i) (o : 3 ≤ i) : within i (some (.capsule c a b : Label L kem.CT)) = some (.capsule c a b) := by simp [within, Steady.Shut, o]
  simp only [freely, reader, Named.written, w 3 le_rfl, Option.bind_some, place_pair, half']
  cases γ.W (cell (.capsule c a b) (.pair p q t lo hi))
  · have : point 4 ranked s (some (.capsule c a b), k, .pair p q t lo hi) = ⟨.inl (cell (.capsule c a b) (.pair p q t lo hi)), id⟩ := by
      rw [point, w 4 (by omega)]; rfl
    rw [this]; rfl
  · rfl
theorem same (γ γ' : Ghost L kem (Handle u)) (r k p q t lo hi) (e : ∀ h, γ'.W (cell h (.pair p q t lo hi)) = γ.W (cell h (.pair p q t lo hi))) :
    freely 4 g s (γ', r, k, .pair p q t lo hi) = freely 4 g s (γ, r, k, .pair p q t lo hi) := by
  simp only [freely, reader, Named.written, place_pair, e]
theorem duo_tag {CT : Type} {x y : PrfIn CT} {S} (o : duo x = some S) (t : tagOf y = tagOf x) : duo y = some S := by
  rw [Single.eq (by cases x <;> trivial) t, o]
theorem min_max (a b : Number) : ({(min a b).party, (max a b).party} : Finset Party) = {a.party, b.party} := by
  rcases le_total a b with p | p <;> simp [p, pair_comm]
/-- A read under a pair key of a run names the parties at its ends. -/
theorem made_duo {v : Vault L kem} {a c r k ρ} (m : ρ ∈ firsts F v a c) (o : Steady.Shaped a c) (e : ρ.1 = .made r k) :
    ρ.2.1 = (v.ring a).made r k ∧ duo ρ.2.2 = some {a.2, k.party} := by
  have coin {me} : coinAt (kem := kem) a me ≠ .made r k := by unfold coinAt; split <;> nofun
  rcases c with _ | _ | _ | ⟨r', me, k', tid, got⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [firsts, reads] at m
  case link =>
    cases z : (v.ring a).sent r' k' <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> cases e
  case keep =>
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    cases e
    have : (newNo j).party = j := Fin.ext (by simp [newNo, Number.party])
    refine ⟨rfl, congrArg some ?_⟩
    rw [this]; rcases le_total a.2 j with p | p <;> simp [p, pair_comm]
  case draw | send => cases List.mem_singleton.1 m; exact absurd e coin
  case point => cases List.mem_singleton.1 m; cases e; exact ⟨rfl, congrArg some ((min_max ..).trans (o ▸ rfl))⟩
  all_goals cases List.mem_singleton.1 m; cases e <;> exact ⟨rfl, congrArg some o⟩
theorem fits (b : Tied (base g) s.f s.v s.l s.ρ.joins s.γ) (o : s.ρ.Lets x) : ¬ s.Misfit F 4 x := by
  rintro (⟨h, k, y, m, hid, p, q, no⟩ | ⟨_, _, _, _, _, _, _, -, p, -⟩)
  swap; · exact p (by simp [Steady.Shut])
  rcases x with ⟨a, ek, c⟩ | _ | _ | _ | _ <;> simp only [raws, List.mem_map, List.mem_singleton, List.not_mem_nil] at m
  swap; · exact (shown_spec (Prod.mk.inj m).1.symm).1 hid
  obtain ⟨ρ, m, e'⟩ := m
  obtain ⟨e, ⟨⟩⟩ := Prod.mk.inj e'
  have lab : s.v.label a ρ.1 = some h := by
    by_cases z : ∃ h' ∈ s.v.label a ρ.1, s.v.Hidden h'
    · obtain ⟨h', z, z'⟩ := z; exact z.trans ((aim_shut z z').symm.trans e)
    · rw [aim_open fun h' i j => z ⟨h', i, j⟩] at e; exact absurd hid (shown_spec e).1
  obtain ⟨r, k, z⟩ : ∃ r k, ρ.1 = .made r k := by
    rcases w : ρ.1 with _ | j | _ | _ | _ <;> rw [w] at lab
    · cases lab; exact absurd (by simp [Steady.Shut]) q
    · simp only [Vault.label, Option.some.injEq] at lab
      subst lab; revert p q
      split <;> cases s.v.origin a <;> simp [Steady.Shut]
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 lab; exact absurd (by simp [Steady.Shut]) q
    · obtain ⟨_, _, rfl, -⟩ := got_spec lab; exact absurd (by simp [Steady.Shut]) q
    · exact ⟨_, _, rfl⟩
  obtain ⟨w, w'⟩ := made_duo m (o.2.1 _ _ _ rfl) z
  obtain ⟨η, i, j, e'⟩ := b.slot a r k h (by rwa [z] at lab) hid
  exact no ⟨η, i.trans w.symm, fun y t => (duo_tag w' t).trans (congrArg some j.symm), e'⟩
theorem next (b : Tied (base g) s.f s.v s.l s.ρ.joins s.γ) (a : Base 4 κ s) (o : s.ρ.Lets x) (c : ¬ (pass F 4 (freely 4 g s) x s).2.Stop 4) :
    let s' := (pass F 4 (freely 4 g s) x s).2; Tied (base g) s'.f s'.v s'.l s'.ρ.joins s'.γ := by
  obtain ⟨⟨Q, a⟩, t⟩ := a
  replace c : ¬ Spoilt 4 _ := fun z => c (.inr (pass_l F 4 _ x s ▸ z))
  intro s'
  rw [show s'.l = _ from pass_l ..]
  have j (a b) : (s.ρ.next x).joins a b ≤ s.ρ.joins a b := Nat.sub_le ..
  have idle (n : ∀ a ek r me k tid got, x = .key a ek (.link r me k tid got) → (s.v.ring a).sent r k = none) : planted (freely 4 g s) x s = s.γ :=
    dif_neg fun ⟨_, _, _, _, _, _, _, _, _, _, z, w, _⟩ => by cases w.symm.trans (n _ _ _ _ _ _ _ z)
  by_cases p : ∃ a ek r me fresh k tid d, x = .key a ek (.send r me fresh k tid d)
  · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := p
    rw [show s'.γ = s.γ from idle nofun]
    exact b.send a j c
  by_cases q : ∃ a ek r me k tid got y, x = .key a ek (.link r me k tid got) ∧ (s.v.ring a).sent r k = some y
  · obtain ⟨d, ek, r, me, k, tid, got, y, rfl, i⟩ := q
    refine Tied.link (G := fun γ ρ => freely 4 g s (γ, ρ)) (read g) (same g) b a t i (o.2.1 _ _ _ rfl) j ?_ rfl ?_ c
    · have := o.2.2.1 me.party k.party
      change (s.ρ.next _).joins _ _ < _
      simp only [Turns.next, Steady.Door.joins, and_self, decide_true, Bool.toNat_true] at this ⊢
      omega
    · simp only [planted, probe, probed, i]; rfl
  have n a ek r me k tid got (z : x = .key a ek (.link r me k tid got)) : (s.v.ring a).sent r k = none :=
    Option.eq_none_iff_forall_ne_some.2 fun y w => q ⟨_, _, _, _, _, _, _, y, z, w⟩
  rw [show s'.γ = s.γ from idle n]
  exact b.still j (fun _ _ _ _ _ _ _ _ z => p ⟨_, _, _, _, _, _, _, _, z⟩) n fun _ z => (a.blank (by subst z; exact o.1.1)).1
/-- **Step 4 has a naming.** -/
theorem named : Exists' 4 fun _ u => 4 * u := fun E L kem F u => ⟨naming L kem u,
  { few := fun x => (few (duo x)).trans (by rw [Fintype.card_fin, ← mul_assoc]; rfl)
    stays := fun _ _ _ _ _ _ => stays
    fit₀ := fun _ _ _ m => by cases m
    fit := fun _ _ _ _ _ _ _ _ a _ => fit a
    blind := fun _ _ _ _ _ _ => blind
    start := fun _ _ _ _ _ n => absurd rfl n
    drawn := .inr written
    covers := fun g κ e f m n => ⟨fun s => Tied (base g) s.f s.v s.l s.ρ.joins s.γ,
      ⟨fun _ _ _ n => absurd rfl n, nofun, fun _ _ => by simp [begin, naming, Turns.first], fun _ _ n => absurd rfl n, nofun, nofun,
        fun _ _ _ _ _ _ _ _ n => absurd rfl n⟩,
      fun _ _ b a _ o => ⟨fits g b o, next g b a o⟩⟩ }⟩
end Graupel.Reshare.Moves.Named.Link
