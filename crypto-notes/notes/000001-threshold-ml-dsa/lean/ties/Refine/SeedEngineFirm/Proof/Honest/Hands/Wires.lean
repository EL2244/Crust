import Refine.SeedEngineFirm.Proof.Honest.Hands.Told
import Refine.SeedEngineFirm.Proof.Honest.Hands.Words
import Refine.SeedEngineFirm.Proof.Sheet.Run.Linear
import Refine.SeedEngineFirm.Proof.Sheet.Run.Carry
/-! # The points and words of holders -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
open Run (Online Staged Carries Kind)
variable {ι R : Type} [CommRing R] {A : ℕ} {B : Plan} {x : ℕ → Mem} {word : ℕ → ℕ → ℕ → Vec} {w c : ℕ}

/-- The memories x and the words of the holders in A on the plan B of their mirrors. -/
structure Cast (A : ℕ) (B : Plan) (x : ℕ → Mem) (word : ℕ → ℕ → ℕ → Vec) : Prop where
  plan : Online B
  store : ∀ l ∈ members A, ∃ st, Stands B st (x l)
  same : ∀ l ∈ members A, ∀ i ∈ members A, (x l).publics = (x i).publics ∧ ∀ w, ((x l).points w).There ↔ ((x i).points w).There
  fit : ∀ w < B.nodes.val.length, Lie B.terms (node B w).ring (node B w).count.val A fun l => (x l).points w
  words : ∀ r ≤ rounds B, ∀ n < (asks B r).length, Lie B.terms (askRing (asks B r)[n]!) (asks B r)[n]!.count.val A (word · r n) ∧
    ∀ l, (word l r n).Has (askRing (asks B r)[n]!) (asks B r)[n]!.count.val
  wide : ∀ L ∈ B.lines.val, ∀ n, L.ring = .Z n → n.val = 17
/-- The values that fit at the points z. -/
abbrev At (B : Plan) (A : ℕ) (z : ℕ → R) := curve z B.terms.f.val A

namespace Cast
variable (K : Cast A B x word) (hw : w < B.nodes.val.length)
include K hw
theorem vec {l} (hl : l ∈ members A) : ∃ d, IsVec (deg B) (deg B) (node B w).ring (node B w).count.val d ((x l).points w) :=
  let ⟨_, s⟩ := K.store l hl; ⟨_, s.point hw⟩
theorem has {l} (hl : l ∈ members A) (t : ((x l).points w).There) (hz : ∀ n, (node B w).ring ≠ .Z n) :
    ((x l).points w).Has (node B w).ring (node B w).count.val := ((K.vec hw hl).choose_spec.has t (.inr hz)).2
theorem each {z : ℕ → R} {val : Vec → List R} (none : val .none = []) (lie : SeedEngineFirm.OnCurve z B.terms.f.val c A fun l => val ((x l).points w))
    (len : ∀ l ∈ members A, ((x l).points w).There → (val ((x l).points w)).length = c) : Each (At B A z) fun l : In A => val ((x l).points w) := by
  by_cases t : ∀ l ∈ members A, ((x l).points w).There
  · exact each_on lie fun l hl => len l hl (t l hl)
  · have : ∀ l : In A, (x l).points w = .none := fun l => by_contra fun c => t fun i hi => ((K.same l l.2 i hi).2 w).1 c
    simpa only [this, none] using Each.nil
theorem ks (r : (node B w).ring = .Bit ∨ (node B w).ring = .K) : Each (At B A (pointE (deg B))) fun l : In A => ((x l).points w).ks := by
  rcases r with r | r <;> exact K.each hw rfl (r ▸ K.fit w hw :) fun l hl t => (r ▸ K.has hw hl t (by simp [r]) :).2
theorem qs (r : (node B w).ring = .Residue) : Each (At B A pointQ) fun l : In A => ((x l).points w).qs :=
  K.each hw rfl (r ▸ K.fit w hw :) fun l hl t => (r ▸ K.has hw hl t (by simp [r]) :).2
theorem fs (r : (node B w).ring = .F) : Each (At B A (inF <| pointQ ·)) fun l : In A => ((x l).points w).fs :=
  K.each hw rfl (r ▸ K.fit w hw :) fun l hl t => (r ▸ K.has hw hl t (by simp [r]) :).2
theorem ss (r : (node B w).ring = .Short) : Each (At B A pointS) fun l : In A => ((x l).points w).ss :=
  K.each hw rfl (r ▸ K.fit w hw :) fun l hl t => (r ▸ K.has hw hl t (by simp [r]) :).2
theorem ts (r : (node B w).ring = .P26) : Each (At B A (inP <| pointS ·)) fun l : In A => ((x l).points w).ts :=
  K.each hw rfl (r ▸ K.fit w hw :) fun l hl t => (r ▸ K.has hw hl t (by simp [r]) :).2
theorem long {n k} (r : (node B w).ring = .Z n) {l} (hl : l ∈ members A) (t : ((x l).points w).There) :
    (((x l).points w).ls k).length = (node B w).count.val := by
  obtain ⟨d, v⟩ := K.vec hw hl
  obtain ⟨_, _, -, e, -⟩ := (r ▸ v).z t
  simp [e, Vec.ls, pointsZ]
theorem ls {n} (r : (node B w).ring = .Z n ∨ (node B w).ring = .L n) (e : n.val = 17) :
    Each (At B A (pointZ (deg B) 17)) fun l : In A => ((x l).points w).ls 17 := by
  rw [← e]
  rcases r with r | r
  · exact K.each hw rfl (r ▸ K.fit w hw :) fun l hl => K.long hw r hl
  · exact K.each hw rfl (r ▸ K.fit w hw :) fun l hl t => (r ▸ K.has hw hl t (by simp [r]) :).2
theorem lifted {n} (r : (node B w).ring = .Z n) (e : n.val = 17) {l} (hl : l ∈ members A) : lifted (deg B) 17 ((x l).points w) = ((x l).points w).ls 17 := by
  by_cases t : ((x l).points w).There
  swap; · rw [not_not.1 t]; rfl
  obtain ⟨d, v⟩ := K.vec hw hl
  obtain ⟨a, h, -, q, ⟨-, le, -⟩, -⟩ := (r ▸ v).z t
  have dm : Degree (deg B) := (degree_of K.plan.laid.terms).1
  rw [q, show (Vec.two h _).ls 17 = List.map (readAt (genL 17)) _ from rfl, map_pointsZ dm (by omega) (e ▸ le)]
  simp only [SeedEngineFirm.lifted, pointsZ, List.map_map]
  refine List.map_congr_left fun i _ => along_congr _ fun k hk => ?_
  rw [coordsZ_along dm (by omega) _ hk, cast_mod_pow (two_pow_L (e ▸ le))]
end Cast

/-! ## Vectors on lanes -/
/-- The vectors of bits, of residues, or of residues modulo p. -/
structure Lanes (m : ℕ) (ring : Ring) (R : Type) [CommRing R] where
  (wrap : List R → Vec) (val : Vec → List R) (ρ : Batch.Weights → R) (lay : ℕ → List R → List R)
  back : ∀ a, val (wrap a) = a
  add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b)
  neg : ∀ a, (wrap a).neg = wrap (a.map (- ·))
  scale : ∀ a u, (wrap a).scale u = wrap (a.map (ρ u * ·))
  zero : ∀ c, Vec.zero ring c = wrap (List.replicate c 0)
  has : ∀ {v c}, Vec.Has ring c v → v = wrap (val v) ∧ (val v).length = c
  comb : ∀ c (I : Finset ℕ) u y, combine ring c I u y = wrap ((List.range c).map fun i => ∑ j ∈ I, ρ (u j) * (val (y j)).getD i 0)
  joined : ∀ L, joined ring L = wrap (L.flatMap val)
  laid : ∀ c a, laid m ring c (wrap a) = wrap (lay c a)
  each : ∀ {ι : Type} {M : (ι → R) → Prop} {y} c, Lin M → Each M y → Each M fun l => lay c (y l)
  len : ∀ a : List R, (lay (wordCount m ring a.length) a).length = wordCount m ring a.length
  lane : LaneRing ring
def bits (m : ℕ) : Lanes m .Bit K := ⟨.k, Vec.ks, (·.k), fun c a => (List.range c).map fun i => ∑ b ∈ Finset.range m, zeta m ^ b * a.getD (b * c + i) 0,
  fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, id, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
  fun _ L h => each_join h L .., fun _ => by simp, .inl rfl⟩
def residues (m : ℕ) : Lanes m .Residue Fq := ⟨.q, Vec.qs, (·.q), fun _ a => a, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
  fun _ => rfl, id, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ => rfl, .inr (.inl rfl)⟩
def shorts (m : ℕ) : Lanes m .Short Fs := ⟨.ten, Vec.ss, (·.s), fun _ a => a, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
  fun _ => rfl, id, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun _ => rfl, .inr (.inr rfl)⟩
variable {m : ℕ} {ring : Ring} {W : Lanes m ring R} {M : (ι → R) → Prop} {u v : ι → Vec}
/-- The vectors have c lanes, which lie in M. -/
def Fam (W : Lanes m ring R) (M : (ι → R) → Prop) (c : ℕ) (v : ι → Vec) : Prop := ∃ y, Each M y ∧ ∀ l, v l = W.wrap (y l) ∧ (y l).length = c
theorem Fam.of (h : Each M fun l => W.val (v l)) (has : ∀ l, (v l).Has ring c) : Fam W M c v := ⟨_, h, fun l => W.has (has l)⟩
theorem Fam.each (h : Fam W M c v) : (Each M fun l => W.val (v l)) ∧ ∀ l, (W.val (v l)).length = c := by
  obtain ⟨y, a, e⟩ := h
  simpa only [fun l => (e l).1, W.back] using And.intro a fun l => (e l).2
theorem Fam.add (h : Fam W M c u) (L : Lin M) (h' : Fam W M c v) : Fam W M c fun l => (u l).add (v l) :=
  let ⟨_, a, e⟩ := h; let ⟨_, a', e'⟩ := h'
  ⟨_, a.zipWith a' (f := (· + ·)) fun _ _ => L.add, fun l => ⟨by simp only [(e l).1, (e' l).1, W.add], by simp [(e l).2, (e' l).2]⟩⟩
theorem Fam.neg (h : Fam W M c u) (L : Lin M) : Fam W M c fun l => (u l).neg :=
  let ⟨_, a, e⟩ := h; ⟨_, a.map (f := fun _ => (- ·)) fun _ => L.neg, fun l => ⟨by simp only [(e l).1, W.neg], by simp [(e l).2]⟩⟩
theorem Fam.scale (h : Fam W M c u) (L : Lin M) (k : Batch.Weights) : Fam W M c fun l => (u l).scale k :=
  let ⟨_, a, e⟩ := h; ⟨_, a.map (f := fun _ => (W.ρ k * ·)) fun _ => L.mul _, fun l => ⟨by simp only [(e l).1, W.scale], by simp [(e l).2]⟩⟩
theorem Fam.laid (h : Fam W M c u) (L : Lin M) : Fam W M (wordCount m ring c) fun l => laid m ring (wordCount m ring c) (u l) :=
  let ⟨_, a, e⟩ := h; ⟨_, W.each _ L a, fun l => ⟨by simp only [(e l).1, W.laid], (e l).2 ▸ W.len _⟩⟩
theorem Fam.zero (L : Lin M) : Fam W M c fun _ => .zero ring c :=
  ⟨_, by simpa using Each.map_const (S := M) (f := fun _ _ => 0) (List.range c) fun _ _ => L.zero, fun _ => ⟨W.zero c, by simp⟩⟩

/-- The linear part of the term of a vector on lanes. -/
theorem linear_fam (hB : Online B) {x : ι → Mem} (L : Lin M) {l : Load} (k : Kind B l) (hr : l.ring = ring) (W : Lanes (deg B) ring R)
    (hw : ∀ a ∈ l.places B, ∀ w ∈ (step B a.1).form.toList.flatMap reads ++ nats (step B a.1).mask.toList ++ nats (step B a.1).parts.val, ∀ c,
      IsWire B w ring c → Fam W M c fun i => (x i).points w) (j views check) (msg : ι → _) (word : ι → _) :
    Fam W M l.count fun i => Scene.linear ⟨B, x i, j, views, msg i, word i, check⟩ l := by
  have part (a) (ha : a ∈ l.places B) : Fam W M (step B a.1).count.val fun i => masked (x i).points { step B a.1 with dot := none, inner := none } .none := by
    obtain ⟨lt, r⟩ := k.places.2 a ha
    have r := r.trans hr
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, mask, -, -, form, -⟩ := (hB.place lt).rules
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 ((hB.place lt).formed.resolve_left (by rcases W.lane with e | e | e <;> simp [IsWholeRing, r, e]))
    have st := Check.Proof.no_star (form f hf).1 (by rcases W.lane with e | e | e <;> simp [r, e]) (by rcases W.lane with e | e | e <;> simp [r, e])
      (by rcases W.lane with e | e | e <;> simp [r, e])
    have y : Fam W M (step B a.1).count.val fun i => f.linear.elim (.zero ring (step B a.1).count.val) fun b => (x i).points b.val := by
      cases e : f.linear with
      | none => exact .zero L
      | some b => exact hw a ha _ (by simp [hf, reads, formWires, e]) _ (r ▸ (form f hf).1.2.2 _ (by simp [formWires, e]))
    simp only [masked, hf, Option.elim_some, pointsAt, Option.elim_none, evaluate, (hB.ruled lt).2.plain f hf, st, List.foldl_nil, r]
    cases e : (step B a.1).mask with
    | none => exact y
    | some b => exact y.add L ((hw a ha _ (by simp [e, nats]) _ (r ▸ (mask b e).1)).neg L)
  have flat (c : Scene) : deg c.flat = deg c.P ∧ c.flat.terms = c.P.terms ∧ node c.flat = node c.P := ⟨rfl, rfl, rfl⟩
  rcases k with ⟨s, most, k, -⟩ | ⟨q, k, e, -, -, n, -⟩ | ⟨q, k, e, -, -, n, -⟩
  · simp only [Load.places, k.carry] at part
    simp only [Scene.linear, termOf, k.carry, Run.flat_step, hr, W.comb, W.joined, flat, W.laid, W.back]
    refine ⟨_, Each.map_const _ fun i _ => L.sum _ fun a _ => L.mul _ ((W.each _ L ?_).getD L.zero i), fun _ => ⟨rfl, by simp⟩⟩
    simp only [List.flatMap_map]
    exact Each.flatMap_const _ fun e he => (part e (List.mem_of_mem_filter he)).each.1
  · have a := part _ (k.places ▸ List.mem_singleton_self _)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, parts, -⟩ := (hB.place k.place.1).rules
    simp only [Scene.linear, termOf, e, Run.flat_step, hr, n, flat]
    refine (Each.const _).foldl (T := Fam W M _) ?_ ((a.laid L).scale L _)
    rintro v _ hv ⟨b, hb, rfl⟩
    exact hv.add L (((hw _ (k.places ▸ List.mem_singleton_self _) _ (List.mem_append_right _ (List.mem_map_of_mem hb)) _
      (hr ▸ k.ring ▸ (parts.2 b hb).2.2.2.2.1)).laid L).scale L _)
  · simp only [Scene.linear, e, Run.flat_step, n]
    exact part _ (k.places ▸ List.mem_singleton_self _)

end Refine.SeedEngineFirm.Honest.Hold
