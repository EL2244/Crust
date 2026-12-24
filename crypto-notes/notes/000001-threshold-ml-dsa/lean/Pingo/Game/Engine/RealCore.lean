import Pingo.Game.Engine.RealHost
import Pingo.Game.Engine.Steps
import Pingo.Game.Engine.Local
/-! The invariant between the protocol with its engine and the real world, and the steps that do not touch the engine. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
open Pingo.Engine.Proof (Tb)
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}

/-- The table of the oracles of `whole` is made of the tables of the environment and of the engine's world. -/
structure Tabs (t : Tab κ.Ans) (tab : Table Γ) (o : Tb (κ.setting C)) : Prop where
  free : ∀ z, Free z → t (.inl z) = tab z
  name : ∀ x, t (.inl (poolAt x)) = o (.name x)
  chain : ∀ r g e, t (.inr (r, g, e)) = o (.chain r g e)

theorem unif_inst {β : Type} (a b : Fintype β) (c d : Nonempty β) : @unif β a c = @unif β b d := by cases Subsingleton.elim a b; rfl
variable {t : Tab κ.Ans} {tab : Table Γ} {o : Tb (κ.setting C)}
theorem Tabs.ro_free (h : Tabs t tab o) {z : Ora Γ} (hz : Free z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs r.2 r'.2 o) 1 0 (ro (lawsAll κ) (.inl z) t) (ro (laws Γ) z tab) :=
  cmono (ro_points (lawsAll κ) (laws Γ) (.inl z) z (.refl z.Ans) (PMF.map_id _) (Option.map_id'.trans (h.free z hz)))
    fun r r' ⟨a, b, c, d⟩ => ⟨a, fun y hy => if e : y = z then by subst e; exact Option.map_id'.symm.trans b else
      (c (.inl y) fun k => e (Sum.inl.inj k)).trans ((h.free y hy).trans (d y e).symm),
    fun x => (c (.inl (poolAt x)) fun e => hz x (Sum.inl.inj e).symm).trans (h.name x), fun r g e => (c (.inr (r, g, e)) nofun).trans (h.chain r g e)⟩
theorem Tabs.ro_name (h : Tabs t tab o) (x) : Coupled (fun r r' => r.1 = r'.1 ∧ Tabs r.2 tab r'.2) 1 0
    (ro (lawsAll κ) (.inl (poolAt x)) t) (ro (Hash.law (κ.setting C)) (.name x) o) :=
  cmono (ro_points (lawsAll κ) (Hash.law (κ.setting C)) (.inl (poolAt x)) (.name x) (.refl Dig) (PMF.map_id _)
    (Option.map_id'.trans (h.name x))) fun r r' ⟨a, b, c, d⟩ => ⟨a, fun y hy => (c (.inl y) fun e => hy x (Sum.inl.inj e)).trans (h.free y hy),
    fun y => if e : y = x then by subst e; exact Option.map_id'.symm.trans b else
      (c (.inl (poolAt y)) fun k => e (by cases x; cases y; cases k; rfl)).trans ((h.name y).trans (d (.name y) fun k => e (by cases k; rfl)).symm),
    fun r g e => (c (.inr (r, g, e)) nofun).trans ((h.chain r g e).trans (d (.chain r g e) nofun).symm)⟩
theorem Tabs.ro_chain (h : Tabs t tab o) (r g e) : Coupled (fun r r' => r.1 = r'.1 ∧ Tabs r.2 tab r'.2) 1 0
    (ro (lawsAll κ) (.inr (r, g, e)) t) (ro (Hash.law (κ.setting C)) (.chain r g e) o) := by
  refine cmono (ro_points (lawsAll κ) (Hash.law (κ.setting C)) (.inr (r, g, e)) (.chain r g e) (.refl (Dig × κ.bare.Coins))
    ((PMF.map_id (lawsAll κ (.inr (r, g, e)))).trans (unif_inst _ _ _ inferInstance)) (Option.map_id'.trans (h.chain r g e))) ?_
  rintro u u' ⟨a, b, c, d⟩
  refine ⟨a, fun y hy => (c (.inl y) nofun).trans (h.free y hy),
    fun x => (c (.inl (poolAt x)) nofun).trans ((h.name x).trans (d (.name x) nofun).symm), fun r' g' e' => ?_⟩
  by_cases k : (r', g', e') = (r, g, e)
  · cases k; exact Option.map_id'.symm.trans b
  · exact (c (.inr (r', g', e')) fun z => k (Sum.inr.inj z)).trans ((h.chain r' g' e').trans
      (d (.chain r' g' e') fun z => k (by cases z; rfl)).symm)

/-- The state behind the environment in the real world. -/
abbrev Back (κ : Arith Γ) (C : Finset (Party Γ)) := Watch (κ.setting C) × (κ.setting C).Real × Tb (κ.setting C)
variable {T : Tapes Γ} {S : κ.Pages} {hid : (κ.setting C).Table}
/-- The streams of the real world are those of the mixed tapes and pages. -/
structure Streams (T : Tapes Γ) (S : κ.Pages) (hid : (κ.setting C).Table) (r : (κ.setting C).Real) : Prop where
  hid : r.hid = hid
  known : r.known = some (κ.table C S (bitsAt κ T))
/-- The tapes and pages of `whole`. -/
def mixed (T : Tapes Γ) (S : κ.Pages) (hid : (κ.setting C).Table) : Tapes Γ × κ.Pages := (mixT (κ := κ) C T hid.bits, mixS C S hid)
theorem Streams.table {r : (κ.setting C).Real} (h : Streams T S hid r) :
    r.table = κ.table C (mixed T S hid).2 (bitsAt κ (mixed T S hid).1) := by
  rw [Real.table, h.hid, h.known]; exact (table_mix S hid).symm

/-- A program of quiet calls runs alike in both games, and leaves the engine's world as it is. -/
theorem quiet_real {α : Type} {p : Code Γ α} {pid : Option Dig} {Z : α → Prop} (hp : Within (Quiet pid) Z p) {b : Back κ C}
    (hs : Streams T S hid b.2.1) (hq : ∀ q, pid = some q → b.2.1.runs.Passed q) (i out) (ht : Tabs t tab b.2.2) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Z r.1 ∧ r'.2 = b ∧ Tabs r.2 r'.1.2 b.2.2) 1 0
      (lawWith (loc i (mixed T S hid)) (p.via (inward out)) t) (lawWith (watched rhost) (p.serve (inner T i out) tab) b) := by
  rw [lawWith_via, lawWith_serve, ← PMF.map_id (lawWith _ p t)]
  refine cmap (run_within (Inv := fun t u => u.2 = b ∧ Tabs t u.1 b.2.2) hp ?_ ⟨rfl, ht⟩) fun r r' h => ⟨h.1, h.2.1, h.2.2⟩
  rintro x hx t ⟨tab, b'⟩ ⟨e, ht⟩
  obtain rfl : b = b' := e.symm
  have pure : ∀ a : Two Ora.Ans Ask.Ans x, lawWith (loc i (mixed T S hid)) (inward out x) t = .pure (a, t) →
      lawWith (watched rhost) (inner T i out x tab) b = .pure ((a, tab), b) → Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.2 = b ∧
        Tabs r.2 r'.2.1 b.2.2) 1 0 (lawWith (loc i (mixed T S hid)) (inward out x) t) (under (watched rhost) (inner T i out) x (tab, b)) :=
    fun a e e' => by rw [under, e, e', PMF.pure_map]; exact .pure ⟨rfl, rfl, ht⟩
  rcases x with z | x
  · simp only [inward, under, inner, lawWith_call, lawWith_sample, loc, PMF.map_comp]
    rw [← PMF.map_id (ro _ _ t)]
    exact cmap (ht.ro_free hx) fun r r' h => ⟨h.1, rfl, h.2⟩
  cases x with
  | read A c =>
    have mem : (∃ l ∈ some i, l ∈ A) ↔ i ∈ A := by simp
    refine pure (if i ∈ A then (mixed T S hid).1 A c else default)
      ((lawWith_call _ _ _).trans (by simp only [loc, Read.answer, mem])) ?_
    have other := mixT_other (κ := κ) (C := C) (T := T) (B := hid.bits) (A := A) (c := c)
    cases c with
    | bit p b' k j l =>
      obtain ⟨w, r, o⟩ := b
      simp only [inner]
      split_ifs
      · simp only [asks, lawWith_map, lawWith_call, watched, rhost_bits (hq p (hx _ _ _ _ _ rfl)), PMF.pure_map, Option.getD_some,
          hs.table, Watch.note]
        exact congrArg (fun a => PMF.pure ((a, tab), w, r, o)) (cellOf_mix ..)
      · rfl
    | _ => simp only [inner, lawWith_pure, mixed]; rw [other nofun]
  | _ => exact hx.elim

/-- How the state of a run in the engine's world follows the stage and the view. -/
def Track (runs : (κ.setting C).Runs) (i : Party Γ) (ν : Salt) (L : Layout Γ) (j : Place Γ) (v : κ.own.View) : Stage Γ → Prop
  | .named x => x = ν ∧ runs i ν = .drawn
  | .started pid => runs i ν = .live (κ.lay L) j (recast C v) ∧ v.pid = pid
  | z => ∀ p, held z = some p → runs.Passed p
/-- The invariant, apart from the log. -/
structure Core (T : Tapes Γ) (S : κ.Pages) (hid : (κ.setting C).Table) (st : Party Γ → Signer κ) (t : Tab κ.Ans) (s : Front κ)
    (b : Back κ C) : Prop where
  state : ∀ i, (st i).state = s.state i
  streams : Streams T S hid b.2.1
  tabs : Tabs t s.tab b.2.2
  run : ∀ i n L j z, (s.state i).desk.pool n = some ⟨L, j, z⟩ →
    L.S j = i ∧ (i, s.nonce i n) ∈ b.1.drawn ∧ Track b.2.1.runs i (s.nonce i n) L j ((st i).view n) z
  apart : ∀ i n m, n ≠ m → (s.state i).desk.pool n ≠ none → (s.state i).desk.pool m ≠ none → s.nonce i n ≠ s.nonce i m
  fresh : ∀ i ν, (i, ν) ∉ b.1.drawn → b.2.1.runs i ν = .unused

theorem Track.keep {r r' : (κ.setting C).Runs} {i ν L j v z} (h : Track r i ν L j v z) (e : r' i ν = r i ν)
    (p : ∀ q, r.Passed q → r'.Passed q) : Track r' i ν L j v z := by
  cases z <;> simp only [Track, e] at h ⊢ <;> first | exact h | exact fun q k => p q (h q k)

variable {st : Party Γ → Signer κ} {s s' : Front κ} {b b' : Back κ C} {t' : Tab κ.Ans}
/-- The invariant after a step of party `i` in run `n`. -/
theorem Core.step (h : Core T S hid st t s b) {i n} {x : Signer κ} {ν₀} (hν : s'.nonce i n = ν₀) (state : s'.state = update s.state i x.state)
    (nonce : ∀ l m, ¬ (l = i ∧ m = n) → s'.nonce l m = s.nonce l m) (streams : Streams T S hid b'.2.1) (tabs : Tabs t' s'.tab b'.2.2)
    (others : ∀ m, m ≠ n → x.state.desk.pool m = (s.state i).desk.pool m ∧ x.view m = (st i).view m)
    (drawn : b.1.drawn ⊆ b'.1.drawn) (runs : ∀ l ν, ¬ (l = i ∧ ν = ν₀) → b'.2.1.runs l ν = b.2.1.runs l ν)
    (passed : ∀ p, b.2.1.runs.Passed p → b'.2.1.runs.Passed p)
    (apart : ∀ m, m ≠ n → (s.state i).desk.pool m ≠ none → b'.2.1.runs i (s.nonce i m) = b.2.1.runs i (s.nonce i m) ∧
      (x.state.desk.pool n ≠ none → s.nonce i m ≠ ν₀))
    (track : ∀ L j z, x.state.desk.pool n = some ⟨L, j, z⟩ →
      L.S j = i ∧ (i, ν₀) ∈ b'.1.drawn ∧ Track b'.2.1.runs i (ν₀) L j (x.view n) z)
    (fresh : (i, ν₀) ∉ b'.1.drawn → b'.2.1.runs i (ν₀) = .unused) :
    Core T S hid (update st i x) t' s' b' := by
  subst hν
  have pool : ∀ l m, ¬ (l = i ∧ m = n) → (s'.state l).desk.pool m = (s.state l).desk.pool m ∧
      (update st i x l).view m = (st l).view m := fun l m e => by
    by_cases k : l = i
    · subst k; rw [state, update_self, update_self]; exact others m fun k => e ⟨rfl, k⟩
    · rw [state, update_of_ne k, update_of_ne k]; exact ⟨rfl, rfl⟩
  have own : (s'.state i).desk.pool n = x.state.desk.pool n := by rw [state, update_self]
  refine ⟨fun l => ?_, streams, tabs, fun l m L j z e => ?_, fun l m m' ne a a' => ?_, fun l ν e => ?_⟩
  · rw [state]; by_cases k : l = i
    · subst k; rw [update_self, update_self]
    · rw [update_of_ne k, update_of_ne k, h.state]
  · by_cases k : l = i ∧ m = n
    · obtain ⟨rfl, rfl⟩ := k; rw [update_self]; exact track L j z (own ▸ e)
    · rw [(pool l m k).1] at e
      obtain ⟨a1, a2, a3⟩ := h.run l m L j z e
      rw [nonce l m k, (pool l m k).2]
      refine ⟨a1, drawn a2, a3.keep ?_ passed⟩
      by_cases c : l = i
      · subst c; exact (apart m (fun c => k ⟨rfl, c⟩) (by simp [e])).1
      · exact runs _ _ fun z => c z.1
  · by_cases k : l = i ∧ m = n
    · obtain ⟨rfl, rfl⟩ := k
      have k' : ¬ (l = l ∧ m' = m) := fun z => ne z.2.symm
      rw [nonce l m' k']; exact ((apart m' ne.symm ((pool l m' k').1 ▸ a')).2 (own ▸ a)).symm
    · by_cases k' : l = i ∧ m' = n
      · obtain ⟨rfl, rfl⟩ := k'
        rw [nonce l m k]; exact (apart m ne ((pool l m k).1 ▸ a)).2 (own ▸ a')
      · rw [nonce l m k, nonce l m' k']; exact h.apart l m m' ne ((pool l m k).1 ▸ a) ((pool l m' k').1 ▸ a')
  · by_cases k : l = i ∧ ν = s'.nonce i n
    · obtain ⟨rfl, rfl⟩ := k; exact fresh e
    · rw [runs l ν k]; exact h.fresh l ν fun z => e (drawn z)
end Pingo.Game.Engine
