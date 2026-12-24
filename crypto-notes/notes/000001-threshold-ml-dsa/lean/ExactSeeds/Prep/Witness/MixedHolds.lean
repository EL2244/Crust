import ExactSeeds.Prep.Witness.MixedPicker
import ExactSeeds.Proof.RoundsViewsOutput
/-! # Witness: each mix of new and carried parts parses, passes the test of addresses, and gives output -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Mixed
open Classical Finset Design
open Batch hiding Counts
open Common hiding shown
open SeedEngine.Witness (Digest)
open scoped ENNReal BigOperators

variable (κ : Key) (salt : Fin 9 → Digest) (new gates : ℕ) (l : List ((Digest × ℕ) × Digest))
theorem no_reads {x : Mix} {s c} (h : c.1.val < x.new ∨ x.size ≤ c.1.val ∨ 768 ≤ c.2.val) : (program (order κ x)).reads s c = none :=
  if_neg fun a => by have := (carries_iff κ c).1 a.2; omega
/-- **What the profile holds.** An input parses exactly if it names at most 32 attempts and gates, indices under 32, and each carried part
once. Its program then makes the named numbers of kept parts and gates and a fresh part for each attempt. The first attempts take the
new kept parts and read no carried wire. Each other attempt reads its kept part at the name and index that the input gives, from the
last digest that it gives. -/
theorem profile_holds : let X := profile κ
    (X.parse (salt, new, gates, l) ≠ none ↔
      new + l.length ≤ 32 ∧ gates ≤ 32 ∧ (∀ c ∈ l, c.1.2 < 32) ∧ (l.map Prod.fst).Nodup) ∧
    ∀ z, X.parse (salt, new, gates, l) = some z → z.salt = salt ∧ ∃ y, (picker κ).get z.prog = some y ∧
      (y.r.attempts.length = new + l.length ∧ y.r.kept = new ∧ y.r.fresh = new + l.length ∧ y.r.gates = gates) ∧
      (∀ a < new, y.r.attempts[a]? = some ((0, a), (0, a)) ∧ ∀ s c, c.1.val = a → z.prog.reads s c = none) ∧
      ∀ j (hj : j < l.length) (c : Fin 49161 × Fin 1280) (t : Fin 768), c.1.val = new + j → c.2.val = t → ∃ a i,
        z.prog.reads .large c = some a ∧ a.rid = l[j].1.1 ∧ a.tag = .part false i t ∧ i.val = l[j].1.2 ∧
        z.source .large c = (l[j].2, a.tag) := by
  have size : (Input.mix (salt, new, gates, l)).size = new + l.length := congrArg (new + ·) (List.length_map _)
  refine ⟨?_, fun z e => ?_⟩
  · simp only [profile, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not, Mix.Valid, size]
    simp [Input.mix]
  obtain ⟨h, rfl⟩ := parsed e
  refine ⟨rfl, _, get_order κ h, ⟨(Mix.length_eq _).trans size, rfl, size, rfl⟩, fun a ha => ⟨?_, fun s c e => no_reads κ (.inl (e ▸ ha))⟩,
    fun j hj c t e e' => ?_⟩
  · have lt : a < (Input.mix (salt, new, gates, l)).size := ha.trans_le (Nat.le_add_right ..)
    have := Mix.attempt lt
    rw [List.getD_eq_getElem _ _ ((Mix.length_eq _).symm ▸ lt), Mix.part, if_pos (show a < (Input.mix (salt, new, gates, l)).new from ha)] at this
    exact this ▸ List.getElem?_eq_getElem _
  · have hc : Carries (order κ (Input.mix (salt, new, gates, l))) c :=
      (carries_iff κ c).2 ⟨by omega, show ¬ c.1.val < new by omega, e' ▸ t.2⟩
    have at' : c.1.val - new = j := by omega
    have held : (Input.mix (salt, new, gates, l)).held c.1 = l[j].1 := by
      simp [Mix.held, Input.mix, at', hj]
    have lt : l[j].1.2 < 49161 := (h.2.2.1 _ (List.mem_map_of_mem (List.getElem_mem hj))).trans (by decide)
    have tt : (⟨c.2 % 768, Nat.mod_lt _ (by decide)⟩ : Fin 768) = t := Fin.ext (by have := t.2; simp only; omega)
    refine ⟨_, line l[j].1.2, reads_eq κ h hc, congrArg Prod.fst held, by rw [held, tt], line_val lt, Prod.ext ?_ ?_⟩
    · simp [Input.mix, at', hj]
    · simp only [address_eq κ h hc, Option.map_some, Option.getD_some]

variable (name : Digest → Digest) (earlier : Digest → Mix)
/-- The addresses that a party holds, if the batch with the last digest `g` has the name `name g` and the mix `earlier g`. -/
def addresses : Digest → (s : Ring) → Out 49161 → Option (design κ).setting.Address := fun g s o =>
  ((program (order κ (earlier g))).out s o).bind fun u => u.tag.map fun a => ⟨name g, a, u.wire.slot, u.knows⟩
/-- **A mix passes the test of addresses,** at each holder, if each carried part is a new kept part of the batch that the input names.
The test does not say that the part is free. That rule lies outside the engine. -/
theorem carried_fits (made : ∀ c ∈ l, c.1.1 = name c.2 ∧ c.1.2 < (earlier c.2).new) {z}
    (e : (profile κ).parse (salt, new, gates, l) = some z) (i : Fin 9) (t : (design κ).setting.Store) :
    z.Fits i (some (salt i)) () (addresses κ name earlier) t := by
  obtain ⟨-, y, -, -, -, reads⟩ := (profile_holds κ salt new gates l).2 z e
  obtain ⟨h, hz⟩ := parsed e
  have prog : z.prog = program (order κ (Input.mix (salt, new, gates, l))) := hz ▸ rfl
  have form (s) (c : Fin 49161 × Fin 1280) (a : (z.prog.reads s c).isSome) :
      s = .large ∧ ∃ j, j < l.length ∧ c.1.val = new + j ∧ c.2.val < 768 := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 a
    rw [prog] at e
    obtain ⟨⟨hs, hc⟩, -⟩ := Option.ite_none_right_eq_some.1 e
    have := (carries_iff κ c).1 hc
    simp only [Mix.size, Input.mix, List.length_map] at this
    exact ⟨hs, c.1 - new, by omega, by omega, this.2.2⟩
  refine ⟨prog ▸ mem_univ _, hz ▸ rfl, prog ▸ trivial, fun _ l => l.elim, fun s c a ha => ?_, fun s c c' a a' same => ?_⟩
  · obtain ⟨rfl, j, hj, e₁, e₂⟩ := form s c (ha ▸ rfl)
    obtain ⟨a', k, r, rid, tag, hk, src⟩ := reads j hj c ⟨_, e₂⟩ e₁ rfl
    obtain rfl := Option.some.inj (ha.symm.trans r)
    have rest : a.slot = (0 : Fin 1) ∧ a.knows = ∅ := by
      rw [prog] at ha
      obtain rfl := Option.some.inj (ha.symm.trans (reads_eq κ h (Option.ite_none_right_eq_some.1 ha).1.2))
      exact ⟨rfl, rfl⟩
    obtain ⟨m₁, m₂⟩ := made _ (List.getElem_mem hj)
    rw [src, tag]
    refine (congrArg (Option.bind · _) (congrArg (Option.map _) (if_pos (show k.val < _ from hk ▸ m₂)))).trans (congrArg some ?_)
    obtain ⟨_, _, _, _⟩ := a
    obtain ⟨rfl, rfl⟩ := rest
    cases tag
    cases rid.trans m₁
    exact congrArg (fun s => (⟨_, _, s, ∅⟩ : (design κ).setting.Address)) (Subsingleton.elim (α := Fin 1) _ _)
  · obtain ⟨rfl, j, hj, e₁, e₂⟩ := form s c a
    obtain ⟨-, j', hj', e₁', e₂'⟩ := form _ c' a'
    obtain ⟨b, k, -, -, tag, hk, src⟩ := reads j hj c ⟨_, e₂⟩ e₁ rfl
    obtain ⟨b', k', -, -, tag', hk', src'⟩ := reads j' hj' c' ⟨_, e₂'⟩ e₁' rfl
    rw [src, src', tag, tag'] at same
    obtain ⟨g, p⟩ := Prod.mk.inj same
    obtain ⟨-, rfl, r⟩ := Out.part.inj p
    have r : c.2.val = c'.2.val := congrArg (Fin.val (n := 768)) r
    have : (l.map Prod.fst)[j]'(by simpa) = (l.map Prod.fst)[j']'(by simpa) := by
      simp only [List.getElem_map]
      exact Prod.ext (by rw [(made _ (List.getElem_mem hj)).1, (made _ (List.getElem_mem hj')).1, g]) (hk.symm.trans hk')
    have := (List.Nodup.getElem_inj_iff h.2.2.2).1 this
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext r)
/-- **A part that was not made is refused.** No holder takes a request that carries an index beyond the new kept parts of its batch. -/
theorem unmade_refused {c} (mem : c ∈ l) (far : (earlier c.2).new ≤ c.1.2) {z} (e : (profile κ).parse (salt, new, gates, l) = some z)
    (i ν t) : ¬ z.Fits i ν () (addresses κ name earlier) t := fun fits => by
  obtain ⟨valid, -, y, -, -, -, reads⟩ := And.imp (·.1 (e ▸ nofun)) (· z e) (profile_holds κ salt new gates l)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨a, k, r, -, tag, hk, src⟩ := reads j hj (line (new + j), 0) 0 (line_val (by omega)) rfl
  have := Proof.carriedMade _ _ (order κ (earlier l[j].2)) z i ν () _ t .large _ a fits r fun o b e => by
    rw [src] at e
    obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨u, hu, ha⟩
  rw [tag] at this
  exact far.not_gt (hk ▸ this)
/-- **A batch of the size that the costs of the design assume.** Ten new kept parts, 22 kept parts from three earlier batches with distinct names, and
six or seven gates parse, and pass the test of addresses if each earlier batch made eight kept parts or more. `carried_fits` covers parts
from more batches. -/
theorem mixed_fits (g : Fin 3 → Digest) (apart : Function.Injective (name ∘ g)) (many : ∀ k, 8 ≤ (earlier (g k)).new)
    (six : gates = 6 ∨ gates = 7) : let l := (List.range 22).map fun j => ((name (g (Fin.ofNat 3 j)), j / 3), g (Fin.ofNat 3 j))
    ∃ z, (profile κ).parse (salt, 10, gates, l) = some z ∧ ∀ i t, z.Fits i (some (salt i)) () (addresses κ name earlier) t := by
  intro l
  have mem (c) (hc : c ∈ l) : c.1.1 = name c.2 ∧ c.1.2 < 8 ∧ 8 ≤ (earlier c.2).new := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have := List.mem_range.1 hj
    exact ⟨rfl, show j / 3 < 8 by omega, many _⟩
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 ((profile_holds κ salt 10 gates l).1.2
    ⟨by simp [l], by omega, fun c hc => (mem c hc).2.1.trans (by decide), by
      rw [List.map_map]
      refine List.nodup_range.map fun a b e => ?_
      have := congrArg Fin.val (apart (Prod.mk.inj e).1)
      have := (Prod.mk.inj e).2
      simp only [Fin.val_ofNat] at *
      omega⟩)
  exact ⟨z, e, carried_fits κ salt 10 gates l name earlier (fun c hc => ⟨(mem c hc).1, (mem c hc).2.1.trans_le (mem c hc).2.2⟩) e⟩

theorem gives {x : Mix} (h : x.Valid) : let G := (design κ).batch
    (openings G x.request).toOuterMeasure {o | ¬ ∀ P, ∀ i < made x.request P, o.Gives G 0 x.request P i} ≤ 7 / 2 ^ 70 := by
  intro G
  have le := Mix.made_le h
  have sound : G.Sound := ExactSeeds.Witness.onCodes_sound 4 (by decide : 2 ≤ 3) (by decide) ..
  have names : Names 0 x.request 32 := fun k p hp e => by
    have := h.1
    cases k
    case gate => cases hp
    all_goals
      obtain ⟨_, ha, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hp)
      obtain ⟨a, hb, rfl⟩ := List.mem_map.1 ha
      have := List.mem_range.1 hb
    · simp only [Mix.part] at e ⊢
      split_ifs at e ⊢ with c
      exact lt_min (by omega) c
    · exact lt_min (show a < 32 by omega) this
  have := (ExactSeeds.Proof.roundsOutput 9 G ⟨κ.A, 0, x.request, 0, fun _ _ => none, 0⟩ 32 sound names ⟨?_, fun u => ?_⟩).1
  · exact le_trans (MeasureTheory.measure_mono (t := {o : Opened | ¬ o.UpTo G 0 x.request 32})
      fun o ho up => ho fun P i hi => up P i (lt_min (hi.trans_le (le P)) hi)) this
  · refine .inr ⟨(1151, 456), by simp, ?_⟩
    have k : x.request.kept ≤ 32 ∧ x.request.fresh ≤ 32 := ⟨le .kept, le .fresh⟩
    change 1151 * (768 * x.request.kept + 512 * min 32 x.request.fresh) + 1000 * 456 ≤ 1000 * if x.request.kept ≤ 32 ∧ x.request.fresh ≤ 32
      then (1151 * (768 * x.request.kept + 512 * x.request.fresh) + 999) / 1000 + 456 else 2 ^ 16
    rw [if_pos k, min_eq_right k.2]
    omega
  · refine .inr ⟨(1112, 50), by simp, ?_⟩
    change 1112 * ((ExactSeeds.Witness.layouts u.1).slots * min 32 (made x.request u.1)) + 1000 * 50 ≤
      1000 * ((1112 * ((ExactSeeds.Witness.layouts u.1).slots * made x.request u.1) + 999) / 1000 + 50)
    rw [min_eq_right (le _)]
    omega
/-- **The counts of lines suffice.** Under uniform openings, all new parts and all attempts of each request of the profile give output but
for a chance of `7 · 2⁻⁷⁰`. -/
theorem profile_gives {i z} (e : (profile κ).parse i = some z) : let G := (design κ).batch; let r := (picker κ).reading.req z.prog
    (openings G r).toOuterMeasure {o | ¬ ∀ P, ∀ i < made r P, o.Gives G 0 r P i} ≤ 7 / 2 ^ 70 := by
  obtain ⟨h, rfl⟩ := parsed e
  intro G r
  rw [show r = (Input.mix i).request from congrArg (Option.elim · _ Order.r) (get_order κ h)]
  exact gives κ h
end ExactSeeds.Prep.Witness.Mixed
