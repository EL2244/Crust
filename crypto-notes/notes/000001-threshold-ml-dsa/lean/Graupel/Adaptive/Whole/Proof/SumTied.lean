import Graupel.Adaptive.Whole.Proof.SumFresh
import Graupel.Adaptive.Whole.Proof.SumSigner
/-! # Graupel under adaptive corruption: the state over the simulator, tied to the layer toSign and the ideal signer -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up.Sums (heldOf opened)
open Graupel.Proof.Hops.Core (muOf)
variable {Y Y' : Type}

def Kept.put (h : Kept Y) (y : Y') : Kept Y' := ⟨h.x, h.mu, h.α, h.name, h.c, y⟩
/-- The same state with the values φ in place of the code's values. -/
def Tries.put (t : Tries Y) (φ : Name → Y') : Tries Y' := { t with kept := fun τ => (t.kept τ).map (·.put (φ τ)) }
theorem put_kept {t : Tries Y} {φ : Name → Y'} {τ h} (e : t.kept τ = some h) : (t.put φ).kept τ = some (h.put (φ τ)) :=
  congrArg (Option.map _) e
theorem of_put {t : Tries Y} {φ : Name → Y'} {τ h'} (e : (t.put φ).kept τ = some h') : ∃ h, t.kept τ = some h ∧ h.put (φ τ) = h' :=
  Option.map_eq_some_iff.1 e
theorem put_after (g E T) (t : Tries Y) (φ : Name → Y') (x α w y y') :
    (t.put φ).after g E T x α w y' = (t.after g E T x α w y).put (update φ x.τ y') := by
  refine congrArg (fun k => ({ (t.put φ).after g E T x α w y' with kept := k } : Tries Y')) (funext fun τ => ?_)
  by_cases e : τ = x.τ
  · subst e; simp only [Tries.after, update_self, Option.map_map]; rfl
  · simp only [Tries.after, update_of_ne e]; rfl
/-- What the layer keeps of an attempt. -/
abbrev Own := Option (Fin P4) × Vec 5 Fq
variable (κ : Up.Keys engine)
/-- The state t over the simulator, with its strings K and its list fr, against the layer's values φ, shares and points m,
and the signer's attempts u and strings s. -/
structure Tied (t : Tries (Vec 5 Fq)) (φ : Name → Own) (K : Place → Option Key) (fr : List Bytes) (share : Party → Option RQ)
    (m : Place → Option Name) (u : Sign.Tries engine.Block) (s : Signer.Strings) : Prop where
  blocks : u.blocks = t.blocks.map (engine.generate (engine.key κ.x))
  used : u.used = t.used
  mus : u.mus = t.mus
  new : ∀ τ, ¬ t.opened τ → u.stage τ = .new
  held : ∀ τ h, t.kept τ = some h → ∃ j z, u.stage τ = .ready h.name { pickOf κ h with pick := j } z ∧
    (φ τ).1 = some (pickOf κ h).v ∧ h.y + modq (scale h.c κ.k.s.1) = z + (φ τ).2 ∧ s.record.mu τ = h.mu
  share : ∀ j, share j = none ↔ j ∉ t.fallen
  unsealed : ∀ τ, t.sealed τ = none → s.sealed τ = none
  sealed : ∀ τ h keys, t.kept τ = some h → t.sealed τ = some keys → ∃ H sd, s.sealed τ = some (H, sd) ∧ t.honest h.x.S ⊆ H ∧
    ∀ j ∈ t.honest h.x.S, K (h.string keys j) = some (sd j)
  strings : ∀ z, (K z = none ∧ m z = none) ∨ ∃ τ H sd h, K z = some (sd z.j) ∧ m z = some τ ∧ z.u = .unlock ∧
    s.sealed τ = some (H, sd) ∧ z.j ∈ H ∧ t.kept τ = some h ∧ t.honest h.x.S ⊆ H
  shown : ∀ τ, s.shown τ ⊆ t.fallen
  locked : s.locked = t.locked
  freed : s.record.freed ⊆ fr
variable {κ} {t t' : Tries (Vec 5 Fq)} {φ K fr share m u s} {E : Evaluator} {T : Table} {n : ℕ}
theorem Tied.start : Tied κ .start φ (fun _ => none) [] (fun _ => none) (fun _ => none) .start .start :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => nofun, fun _ => by simp [Tries.start], fun _ _ => rfl, fun _ _ _ => nofun,
    fun _ => .inl ⟨rfl, rfl⟩, fun _ => Subset.rfl, rfl, List.Subset.refl _⟩
variable (c : Tied κ t φ K fr share m u s)
include c
theorem Tied.after (sound : Sound E T n t) {g x α} (a : Ready E T n x t α) (pk : κ.k.pk = κ.table.pk) (T0 : T = .above κ.table)
    (d w v) (y r : Common.Pair) : let o : Sign.Open := ⟨x.τ, x.no, Attempt.position x.τ.2, some x.m, d, w, v, x.uo + Common.image T.A r, x.sh, ⟨0, by decide⟩⟩
    let k := heldOf g κ.k o (engine.generate (engine.key κ.x) α) y; let u' := opened g u κ.k.pk o k
    Tied κ (t.after g E T x α (Common.image T.A y + Common.image T.A r) (modq y.1 + modq r.1))
      (update φ x.τ (k.map (·.2.1.v), modq r.1)) K fr share m u'
      { s with record := ⟨update s.record.mu x.τ (u'.mus.headD []), s.record.freed⟩ } := by
  intro o k u'
  subst T0
  have old {τ h} (e : t.kept τ = some h) : τ ≠ x.τ := fun q => a.2.2.1 (q ▸ (sound.kept τ h e).2.2.1)
  have mu : u'.mus = muOf (Up.hashOf g) (Table.above κ.table).pk x.m :: t.mus := by
    simp only [u', opened, o, Option.elim, c.mus, pk]; rfl
  refine ⟨c.blocks, congrArg (_ :: ·) c.used, mu, fun τ b => ?_, fun τ h b => ?_, c.share, c.unsealed, fun τ h keys b b' => ?_,
    fun z => (c.strings z).imp_right fun ⟨τ, H, sd, h, a1, a2, a3, a4, a5, a6, a7⟩ =>
      ⟨τ, H, sd, h, a1, a2, a3, a4, a5, (update_of_ne (old a6) ..).trans a6, a7⟩, c.shown, c.locked, c.freed⟩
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
theorem Tied.sealing (sound : Sound E T n t) {τ x keys h} (a : Seals T t τ x keys h) (sd : Party → Key) :
    Tied κ (t.sealing T τ x keys h) φ
      (fun z => if z.j ∈ t.honest h.x.S ∧ z = h.string keys z.j then some (sd z.j) else K z) fr share
      (fun z => if z.j ∈ t.honest h.x.S ∧ z = h.string keys z.j then some τ else m z) u
      { s with sealed := update s.sealed τ (some (t.honest h.x.S, sd)) } := by
  refine ⟨c.blocks, c.used, c.mus, c.new, c.held, c.share, fun τ' b => ?_, fun τ' h' keys' b b' => ?_, fun z => ?_, c.shown, c.locked, c.freed⟩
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
    · exact .inr ⟨τ, _, sd, h, rfl, rfl, congrArg Place.u d.2, update_self .., d.1, a.1, Subset.rfl⟩
    · exact (c.strings z).imp_right fun ⟨τ', H, sd', h', a1, a2, a3, a4, a5⟩ => ⟨τ', H, sd', h', a1, a2, a3,
        (update_of_ne (fun q : τ' = τ => by subst q; exact nomatch a4.symm.trans (c.unsealed _ a.2.1)) ..).trans a4, a5⟩
theorem Tied.fall (i : Party) (v : RQ) :
    Tied κ { t with fallen := insert i t.fallen } φ K fr (update share i (some v)) m u s := by
  have sub (S) : S \ insert i t.fallen ⊆ t.honest S := sdiff_subset_sdiff Subset.rfl (subset_insert ..)
  refine ⟨c.blocks, c.used, c.mus, c.new, c.held, fun j => ?_, c.unsealed, fun τ h keys b b' => ?_,
    fun z => (c.strings z).imp_right fun ⟨τ, H, sd, h, a1, a2, a3, a4, a5, a6, a7⟩ =>
      ⟨τ, H, sd, h, a1, a2, a3, a4, a5, a6, (sub _).trans a7⟩, fun τ => (c.shown τ).trans (subset_insert ..), c.locked, c.freed⟩
  · by_cases e : j = i
    · simp [e]
    · simp [e, c.share]
  · obtain ⟨H, sd, a1, a2, a3⟩ := c.sealed τ h keys b b'
    exact ⟨H, sd, a1, (sub _).trans a2, fun j hj => a3 j (sub _ hj)⟩
end Graupel.Falls.Sums
