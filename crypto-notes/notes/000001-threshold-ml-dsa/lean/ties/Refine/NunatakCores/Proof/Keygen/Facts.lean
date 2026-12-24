import Refine.NunatakCores.Proof.Keygen.Whole
import Refine.NunatakCores.Proof.Fields
/-! # What the plan of a key generation holds -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family Program Region)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build hiding slotOf

/-- w is a wire of the caller that no place takes as its mask. -/
def Own (P : Plan) (w : ℕ) : Prop := w < P.own_wires.val ∧ ∀ s ∈ P.steps.val, s.mask.map (·.val) ≠ some w ∧ s.also.val = []
def Source (P : Plan) (w : ℕ) (family : Family) (known : ℕ) : Prop := Own P w ∧ (node P w).ready.val = 0 ∧ (node P w).known.val = known ∧
  ∃ G a, (node P w).op = .Drawn G a ∧ (region P G.val).stream = .Source ∧ (region P G.val).family = family
def KeptAt (P : Plan) (w r : ℕ) : Prop := Own P w ∧ (node P w).op = .Shown ∧ (node P w).ready.val = r ∧ (node P w).known.val = 0
def GivenAt (P : Plan) (w r : ℕ) : Prop := (node P w).op = .Given ∧ (node P w).ready.val = r ∧ (node P w).known.val = 0
def OpenAt (P : Plan) (u : ℕ) (ring : Ring) (count r : ℕ) : Prop := IsShown P u ring count ∧ ∃ i < P.steps.val.length,
  (step P i).kind = .Open ∧ (step P i).mask = none ∧ (step P i).public.map (·.val) = some u ∧ (step P i).round.val = r
structure Facts (p : Profile) (t : Terms) (P : Plan) (N : Names) : Prop where
  terms : P.terms = t ∧ Valid t
  parties : preparers P = 2 ^ p.n.val - 1 ∧ P.parties.outsiders.val = 0
  link : P.link = none
  a : IsWire P N.a.val .Residue 5640 ∧ Source P N.a.val .All 0
  squares : IsWire P N.squares.val .Residue 5640 ∧ KeptAt P N.squares.val 1
  cubes : OpenAt P N.cubes.val .Residue 5640 2
  tags : N.tags.length = p.n.val ∧ ∀ v ∈ N.tags.zipIdx,
    (IsWire P v.1.1.val .F 256 ∧ Source P v.1.1.val (.Known (word v.2) (set 0)) (2 ^ v.2)) ∧ v.1.2.length = p.slots.val ∧
    ∀ w ∈ v.1.2.zipIdx, IsWire P w.1.val .K (words p (w.2 + 1) - words p w.2) ∧ Source P w.1.val (.Known (word v.2) (set 0)) (2 ^ v.2)
  scaled : IsWire P N.scaled.val .F 256 ∧ GivenAt P N.scaled.val 2
  sigmas : N.sigmas.length = p.n.val ∧ ∀ w ∈ N.sigmas, IsWire P w.val .F 256 ∧ KeptAt P w.val 3
  rho : OpenAt P N.rho.val .Bit 256 3
  side : IsWire P N.side.val .Residue 1536 ∧ GivenAt P N.side.val 3
  t : OpenAt P N.t.val .Residue 1536 4

theorem placed_map {β : Type} (φ : Region → β) (hφ : ∀ G s, φ { G with start := s } = φ G) (l : List Region) : (placed l).map φ = l.map φ := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l G ih => rw [placed, List.foldl_concat, ← placed, List.map_append, List.map_append, ih, List.map_singleton, hφ]; rfl

/-- What the plan keeps of a program with no ties and no loose places. -/
structure Lasts (c : Program) (P : Plan) : Prop where
  fixed : P.terms = c.plan.terms ∧ P.parties = c.plan.parties ∧ P.link = none
  node : ∀ w, Has c w → w < P.nodes.val.length ∧ Batch.node P w = Batch.node c.plan w ∧ Own P w
  region : ∀ r < c.plan.regions.val.length, (Batch.region P r).stream = (Batch.region c.plan r).stream ∧
    (Batch.region P r).family = (Batch.region c.plan r).family
  steps : c.plan.steps.val <+: P.steps.val
  shown : ∀ u < c.plan.publics.val.length, u < P.publics.val.length ∧ Batch.shown P u = Batch.shown c.plan u
theorem stays {p t c k P} (g : St p t c k) (e : Build.finish c = some P) : Lasts c P := by
  have s := staged g.built
  unfold Build.finish at e
  split at e
  swap
  · cases e
  obtain rfl := Option.some.inj e
  unfold closed
  generalize checked (weigh (linked (Build.opening c))) = d at *
  have x := s.kept.ext
  refine ⟨⟨x.fixed.1, x.fixed.2, ?_⟩, fun w hw => ⟨hw.1.trans_le x.nodes.1, ?_, s.own ▸ hw.1,
    fun y hy => ⟨?_, (s.inv.1.steps y hy).2.2.2.1⟩⟩, fun r hr => ?_, x.lists.1,
    fun u hu => x.shown hu⟩
  · have := s.link
    rw [if_pos g.untied.1] at this
    exact Option.map_eq_none_iff.1 this
  · exact prefix_get s.kept.nodes hw.1
  · obtain ⟨l, hl⟩ := x.lists.1
    have hy : y ∈ d.plan.steps.val := hy
    rw [← hl] at hy
    rcases List.mem_append.1 hy with a | a
    · cases hm : y.mask with
      | none => simp
      | some m => exact hm ▸ hw.2 y a ((g.steps y a).2 (by simp [hm]))
    · have := (s.kept.later y (by rw [← hl, List.drop_left]; exact a)).1
      intro hm
      obtain ⟨m, h1, h2⟩ := Option.map_eq_some_iff.1 hm
      have := this m (by simp [h1])
      have := hw.1
      omega
  · have l := s.inv.1.regions_le
    have lp : (placed d.plan.regions.val).length = d.plan.regions.val.length := by
      simpa using congrArg List.length (placed_map (fun _ => ()) (fun _ _ => rfl) d.plan.regions.val)
    have hr' := hr.trans_le x.regions.1
    have get {β : Type} (φ : Region → β) (hφ : ∀ G s, φ { G with start := s } = φ G) :
        φ (Batch.region (settle d).plan r) = φ (Batch.region d.plan r) := by
      have := congrArg (·[r]?) (placed_map φ hφ d.plan.regions.val)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hr', List.getElem?_eq_getElem (lp ▸ hr'), Option.map_some,
        Option.some.injEq] at this
      show φ (vec (placed d.plan.regions.val)).val[r]! = φ d.plan.regions.val[r]!
      rw [vec_val (by omega), getElem!_pos _ r (lp ▸ hr'), getElem!_pos _ r hr', this]
    exact ⟨(get (·.stream) fun _ _ => rfl).trans (x.regions.2 r hr).1, (get (·.family) fun _ _ => rfl).trans (x.regions.2 r hr).2⟩

section
variable {c : Program} {P : Plan} (s : Lasts c P) {w : Wire} {ring : Ring} {n r k z : ℕ}
include s
theorem Lasts.isWire (h : Is c w ring n r k z) : IsWire P w.val ring n := by
  obtain ⟨a, b, -⟩ := s.node _ h.has
  exact ⟨a, b ▸ h.ring, b ▸ h.count⟩
theorem Lasts.source {family} (h : Is c w ring n 0 k z) (o : Sourced c w family) : IsWire P w.val ring n ∧ Source P w.val family k := by
  obtain ⟨-, b, d⟩ := s.node _ h.has
  obtain ⟨-, G, i, x, y, u, v⟩ := o
  exact ⟨s.isWire h, d, b ▸ h.ready, b ▸ h.known, G, i, b ▸ x, (s.region _ y).1.trans u, (s.region _ y).2.trans v⟩
theorem Lasts.kept (h : Is c w ring n r 0 z ∧ OpIs c w .Shown) : IsWire P w.val ring n ∧ KeptAt P w.val r := by
  obtain ⟨-, b, d⟩ := s.node _ h.1.has
  exact ⟨s.isWire h.1, d, b ▸ h.2.2, b ▸ h.1.ready, b ▸ h.1.known⟩
theorem Lasts.given (h : Is c w ring n r 0 z ∧ OpIs c w .Given) : IsWire P w.val ring n ∧ GivenAt P w.val r := by
  obtain ⟨-, b, -⟩ := s.node _ h.1.has
  exact ⟨s.isWire h.1, b ▸ h.2.2, b ▸ h.1.ready, b ▸ h.1.known⟩
theorem Lasts.open {u : Public} (h : Opens c u ring n r) : OpenAt P u.val ring n r := by
  obtain ⟨⟨a, b, d⟩, y, hy, e1, e2, e3, e4⟩ := h
  obtain ⟨f, g⟩ := s.shown _ a
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (s.steps.subset hy)
  rw [Batch.Proof.step_eq hi] at e1 e2 e3 e4
  exact ⟨⟨f, g ▸ b, g ▸ d⟩, i, hi, e1, e2, by rw [e3]; rfl, e4⟩
end

theorem facts {p : Profile} {t : Terms} {P : Plan} (h : Row p) (hs : Serves t p) (e : Build.finish (built p t).2 = some P) :
    Facts p t P (built p t).1 := by
  have w := whole h hs
  rw [built_eq] at e ⊢
  obtain ⟨k, -, g⟩ := w.last
  have s := stays g e
  have ps : P.parties = parties p := s.fixed.2.1.trans g.fixed.2
  exact ⟨⟨s.fixed.1.trans g.fixed.1, Row.valid h hs⟩, ⟨by rw [preparers, ps]; exact all_val h, by rw [ps]; exact zero_val⟩, s.fixed.2.2,
    s.source w.a.1 w.a.2, s.kept w.squares, s.open w.cubes, ⟨w.w6.2.1, fun v hv => let x := w.tags v hv
      ⟨s.source x.1.1 x.1.2, x.2.1, fun y hy => s.source (x.2.2 y hy).1 (x.2.2 y hy).2⟩⟩, s.given w.scaled,
    ⟨w.sigmas.1, fun y hy => s.kept (w.sigmas.2 y hy)⟩, s.open w.rho, s.given w.side, s.open w.t⟩

theorem St.passes {p t c k} (g : St p t c k) (hl : c.plan.lines.val ≠ []) : (Build.finish c).isSome := by
  have hn := g.built.lt
  obtain ⟨i1, -, -, -, -, -, -, -, e1, -⟩ := linked_spec g.built
  have pl := g.built.allPlain g.plain
  have w1 : weighedOf (Build.opening c) ≤ 4 := by
    refine max_le (max_le (by omega) (most_le fun x hx => ?_)) (most_le fun x hx => ?_)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact (g.steps s (List.mem_of_mem_filter hs)).1
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, ring, n, r, a, b⟩ := g.lines L hL
      exact (show readyOf c L.form = r from a.ready).le.trans (by omega)
  have tight : ∀ s ∈ c.plan.steps.val, ∀ v, s.kind ≠ .Loose v := fun s hs v e => by
    obtain ⟨i, hi, rfl⟩ := mem_get hs
    have k := ((g.built.core g.ok).steps i hi (vec (List.replicate 4 (vec []))) (vec [])
      (by rw [vec_val (by simp)]; exact (g.steps _ hs).1) fun n r => by
        have := pl.steps _ hs
        rw [show c.plan.steps.val[i]!.ring = .L n from r] at this
        simp [PlainRing] at this).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [step, e] at k
    exact absurd ((g.steps _ hs).2 k.2.2.2.1) (by rw [show c.plan.steps.val[i]!.out = none from k.2.2.2.2.1]; simp)
  unfold Build.finish closed
  rw [e1 g.untied.1] at i1 ⊢
  generalize k * 2 ^ 15 = n at hn i1
  have wv : (weigh (Build.opening c)).plan.weighed.val = weighedOf (Build.opening c) := word_val (by omega)
  have ok2 : (weigh (Build.opening c)).refused = false :=
    (need_refused ..).2 ⟨g.ok, fun L a => ⟨g.built.reshaped g.ok L a, fun k e => absurd ⟨k, e⟩ (not_binary (pl.lines L a))⟩⟩
  have lv := levelsOf_le (weigh (Build.opening c))
  have x := checked_spec (c := weigh (Build.opening c)) (n := n + 2 ^ 20 + 200) ((weigh_inv i1).mono (by omega) (by omega)) (by omega) (by omega)
  have cv := covered x (List.length_pos_iff.2 hl) pl.lines
  generalize checked (weigh (Build.opening c)) = d at *
  refine (congrArg Option.isSome (if_pos ⟨g.ok, by simp [g.untied.1, g.untied.2], (need_refused ..).2 ⟨x.passes ok2, .inr ?_, cv⟩,
    serves_once g.built g.ok g.plain, .inl ⟨g.plain, .inr tight⟩⟩)).trans rfl
  refine max_lt (by rw [x.grown.same.2.2.2.2.2.1]; omega) (lt_of_le_of_lt (most_le (n := 250) fun y hy => ?_) (by norm_num))
  obtain ⟨s, a, rfl⟩ := List.mem_map.1 hy
  rcases x.steps s a with a | ⟨-, a, -⟩
  · exact (g.steps s a).1.trans (by norm_num)
  · omega
theorem passes {p : Profile} {t : Terms} (h : Row p) (hs : Serves t p) : (Build.finish (built p t).2).isSome := by
  have w := whole h hs
  obtain ⟨k, -, g⟩ := w.last
  rw [built_eq]
  exact g.passes w.lines

end Refine.NunatakCores.Keygen
