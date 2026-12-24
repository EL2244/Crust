import Graupel.Moves.Proof.SumSteps
/-! # Across resharing under adaptive corruption: the state over the simulator stays tied to the layer and the ideal signer -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Proof.Up.Sums (heldOf opened)
open Graupel.Proof.Hops.Core (muOf)
variable {Y Y' : Type} {L : Line}

theorem put_kept {t : Tries L Y} {φ : Name → Y'} {τ h} (e : t.kept τ = some h) : (t.put φ).kept τ = some (h.put (φ τ)) :=
  congrArg (Option.map _) e
theorem of_put {t : Tries L Y} {φ : Name → Y'} {τ h'} (e : (t.put φ).kept τ = some h') : ∃ h, t.kept τ = some h ∧ h.put (φ τ) = h' :=
  Option.map_eq_some_iff.1 e
theorem put_after (g E T) (t : Tries L Y) (φ : Name → Y') (x α w y y') :
    (t.put φ).after g E T x α w y' = (t.after g E T x α w y).put (update φ x.τ y') := by
  refine congrArg (fun k => ({ (t.put φ).after g E T x α w y' with kept := k } : Tries L Y')) (funext fun τ => ?_)
  by_cases e : τ = x.τ
  · subst e; simp only [Tries.after, update_self, Option.map_map]; rfl
  · simp only [Tries.after, update_of_ne e]; rfl
variable {κ : Up.Keys engine} {t : Tries L (Vec 5 Fq)} {φ K fr m u s} {E : Evaluator} {T : Table}
/-- Before any attempt is opened, the states are tied. -/
theorem Tied.start (r : Deal.Record L) : Tied κ { Tries.start with deal := r } φ (fun _ => none) [] (fun _ => none) .start .start :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => nofun, fun _ _ => rfl, fun _ _ _ => nofun, fun _ => .inl ⟨rfl, rfl⟩,
    fun _ _ a => (notMem_empty _ a).elim, rfl, List.Subset.refl _⟩
variable (c : Tied κ t φ K fr m u s)
include c
theorem Tied.after (sound : Sound E T t) {g x α} (a : Ready E T x t α) (pk : κ.k.pk = κ.table.pk) (T0 : T = .above κ.table)
    (d w v) (y r : Common.Pair) :
    let o : Sign.Open := ⟨x.τ, x.no, Attempt.position x.τ.2, some x.m, d, w, v, x.uo + Common.image T.A r, x.sh, ⟨0, by decide⟩⟩
    let k := heldOf g κ.k o (engine.generate (engine.key κ.x) α) y; let u' := opened g u κ.k.pk o k
    Tied κ (t.after g E T x α (Common.image T.A y + Common.image T.A r) (modq y.1 + modq r.1))
      (update φ x.τ (k.map (·.2.1.v), modq r.1)) K fr m u'
      { s with record := ⟨update s.record.mu x.τ (u'.mus.headD []), s.record.freed⟩ } := by
  intro o k u'
  subst T0
  have old {τ h} (e : t.kept τ = some h) : τ ≠ x.τ := fun q => a.2.2.1 (q ▸ (sound.kept τ h e).2.2.1)
  have mu : u'.mus = muOf (Up.hashOf g) (Table.above κ.table).pk x.m :: t.mus := by
    simp only [u', opened, o, Option.elim, c.mus, pk]; rfl
  refine ⟨c.blocks, congrArg (_ :: ·) c.used, mu, fun τ b => ?_, fun τ h b => ?_, c.unsealed, fun τ h keys b b' => ?_,
    fun z => (c.strings z).imp_right fun ⟨τ, H, sd, h, a1, a2, a3, a4, a5, a6, a7⟩ =>
      ⟨τ, H, sd, h, a1, a2, a3, a4, a5, (update_of_ne (old a6) ..).trans a6, a7⟩,
    fun τ j b => (c.shown τ j b).imp fun h e => ⟨(update_of_ne (old e.1) ..).trans e.1, e.2⟩, c.locked, c.freed⟩
  · have e : τ ≠ x.τ := fun q => b (q ▸ update_self ..)
    exact (update_of_ne e ..).trans (c.new τ fun q => b ((update_of_ne e ..).trans q))
  · by_cases e : τ = x.τ
    swap
    · simp only [update_of_ne e, u', opened, o]
      exact c.held τ h ((update_of_ne e ..).symm.trans b)
    subst e
    simp only [Tries.after, update_self, Moment.pick] at b
    obtain ⟨p, d₀, rfl⟩ := Option.map_eq_some_iff.1 b
    clear b
    rw [add_assoc, add_comm (Common.image _ r)] at d₀
    rcases Up.Sums.held_cases (κ := κ) (g := g) pk ⟨x.τ, x.no, Attempt.position x.τ.2, x.S, 0, some x.m, x.uo + Common.image
      (Table.above κ.table).A r, x.sh⟩ α d w v y with ⟨e, -⟩ | ⟨p', j, e, e'⟩
    · exact nomatch e.symm.trans d₀
    obtain rfl := Option.some.inj (e.symm.trans d₀)
    have e'' : k = _ := e'
    refine ⟨j, modq y.1 + modq (scale p'.2 κ.k.s.1), ?_, ?_, ?_, ?_⟩
    · simp only [u', opened, o, update_self, e'']; rfl
    · simp only [update_self, e'']; rfl
    · simp only [update_self]; exact add_right_comm ..
    · simp only [update_self, mu, List.headD_cons]
  · by_cases e : τ = x.τ
    · subst e; exact nomatch (sound.shut _ a.2.2.1).symm.trans b'
    · exact c.sealed τ h keys ((update_of_ne e ..).symm.trans b) b'
theorem Tied.sealing (sound : Sound E T t) {τ x keys h} (a : Seals T t τ x keys h) (sd : Party → Key) :
    Tied κ (t.sealing T τ x keys h) φ
      (fun z => if z.j ∈ t.honest h.x ∧ z = h.string keys z.j then some (sd z.j) else K z) fr
      (fun z => if z.j ∈ t.honest h.x ∧ z = h.string keys z.j then some τ else m z) u
      { s with sealed := update s.sealed τ (some (t.honest h.x, sd)) } := by
  refine ⟨c.blocks, c.used, c.mus, c.new, c.held, fun τ' b => ?_, fun τ' h' keys' b b' => ?_, fun z => ?_, c.shown, c.locked, c.freed⟩
  · have e : τ' ≠ τ := fun q => by subst q; simp [Tries.sealing] at b
    exact (update_of_ne e ..).trans (c.unsealed τ' ((update_of_ne e ..).symm.trans b))
  · by_cases e : τ' = τ
    · subst e
      obtain rfl := Option.some.inj (a.1.symm.trans b)
      simp only [Tries.sealing, update_self] at b'
      obtain rfl := Option.some.inj b'
      exact ⟨_, sd, update_self .., Subset.rfl, fun j hj => if_pos ⟨hj, rfl⟩⟩
    · have b'' := (update_of_ne e ..).symm.trans b'
      obtain ⟨H, sd', a1, a2, a3⟩ := c.sealed τ' h' keys' b b''
      exact ⟨H, sd', (update_of_ne e ..).trans a1, a2, fun j hj => (if_neg fun d => a.2.2 (h.string keys) (by simp) _ d.1
        (d.2 ▸ (sound.kept τ' h' b).2.2.2 keys' b'' j hj)).trans (a3 j hj)⟩
  · split_ifs with d
    · exact .inr ⟨τ, _, sd, h, rfl, rfl, congrArg Place.u d.2, update_self .., d.1, a.1, Subset.rfl, congrArg Place.c d.2⟩
    · exact (c.strings z).imp_right fun ⟨τ', H, sd', h', a1, a2, a3, a4, a5⟩ => ⟨τ', H, sd', h', a1, a2, a3,
        (update_of_ne (fun q : τ' = τ => by subst q; exact nomatch a4.symm.trans (c.unsealed _ a.2.1)) ..).trans a4, a5⟩
/-- The record of resharing may change, if no corrupted party is forgotten. -/
theorem Tied.record {r : Deal.Record L} (sub : ∀ c, t.deal.fallen c ⊆ r.fallen c) : Tied κ { t with deal := r } φ K fr m u s := by
  have less (x : Moment L) : Tries.honest { t with deal := r } x ⊆ t.honest x := sdiff_subset_sdiff Subset.rfl (sub _)
  refine ⟨c.blocks, c.used, c.mus, c.new, c.held, c.unsealed, fun τ h keys b b' => ?_,
    fun z => (c.strings z).imp_right fun ⟨τ, H, sd, h, a1, a2, a3, a4, a5, a6, a7, a8⟩ =>
      ⟨τ, H, sd, h, a1, a2, a3, a4, a5, a6, (less _).trans a7, a8⟩,
    fun τ j b => (c.shown τ j b).imp fun h e => ⟨e.1, sub _ e.2⟩, c.locked, c.freed⟩
  obtain ⟨H, sd, a1, a2, a3⟩ := c.sealed τ h keys b b'
  exact ⟨H, sd, a1, (less _).trans a2, fun j hj => a3 j (less _ hj)⟩
end Graupel.Reshare.Moves.Sums
