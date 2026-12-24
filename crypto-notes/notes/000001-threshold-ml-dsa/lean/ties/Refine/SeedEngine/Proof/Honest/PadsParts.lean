import Refine.SeedEngine.Proof.Honest.Sending
import Refine.SeedEngine.Proof.Parts.CellMath
import Refine.SeedEngine.Proof.Bundle.Read
/-! # The shape of parts and of their bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Pads
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan}

theorem fills_of_has {m planes c : ℕ} {ring : Ring} {v : Vec} (hr : PlainRing ring) (ne : ring ≠ .Bit) (h : v.Has ring c) :
    v.Fills m planes ring c := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact absurd rfl ne
  all_goals obtain ⟨e, l⟩ := h; rw [e]; simp [Vec.Fills, l]
theorem low_fills {m c : ℕ} {v : Vec} (h : v.Has .Bit c) : (v.low m).Fills m 1 .Bit c := by
  refine ⟨by simpa using h.2, .inr ⟨rfl, fun y hy => ?_⟩⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
  cases pr m z
  · exact ⟨0, by norm_num, by simp [inE]⟩
  · exact ⟨1, by norm_num, by simp [inE]⟩
theorem evaluate_has {x : ℕ → Vec} {ring : Ring} {c : ℕ} {f : Form} (hs : f.star = none) (h : ∀ w ∈ formWires f, (x w).Has ring c) :
    (evaluate x ring c f).Has ring c := by
  rw [Terms.evaluate_plain hs]
  have fold (l : List (Wire × Wire)) (z : Vec) (hz : z.Has ring c) (all : ∀ p ∈ l, (x p.1.val).Has ring c ∧ (x p.2.val).Has ring c) :
      (l.foldl (fun sum p => sum.add ((x p.1.val).mul (x p.2.val))) z).Has ring c := by
    induction l generalizing z with
    | nil => exact hz
    | cons p l ih => exact ih _ (hz.add ((all p (by simp)).1.mul (all p (by simp)).2)) fun y hy => all y (by simp [hy])
  refine fold _ _ ?_ fun p hp => ⟨h _ ?_, h _ ?_⟩
  · cases e : f.linear with
    | none => exact Vec.has_zero ring c
    | some a => exact h _ (by simp [formWires, e])
  all_goals simp only [formWires, List.mem_append, List.mem_flatMap]; exact .inl ⟨p, hp, by simp⟩

theorem part_fills (h : OnFields P) {x : Party} (e : x.plan = P) (T : Typed P x.mem) {p : ℕ} (hp : p < P.steps.val.length) (hm : p ∈ x.mine)
    (ow : x.Owed p) (need : ∀ f ∈ (step P p).form, ∀ w ∈ formWires f, (x.mem.points w).There) :
    (x.part p).Fills (deg P) 1 (step P p).ring (step P p).count.val := by
  subst e
  obtain ⟨hr, -, -, -, -, -, -, -, -, -, -, -, hmask, hout, -, hform, -, -, ok⟩ := h.stepsF p hp
  have ow := ow.2 hm
  have pts {w} (W : IsWire x.plan w (step x.plan p).ring (step x.plan p).count.val) (t : (x.mem.points w).There) :
      (x.mem.points w).Has (step x.plan p).ring (step x.plan p).count.val := by
    have := (T.points w W.1 t).has.2
    rwa [W.2.1, W.2.2] at this
  have vals {w} (W : IsWire x.plan w (step x.plan p).ring (step x.plan p).count.val) (t : (x.mem.values w).There) :
      (x.mem.values w).Fills (deg x.plan) 1 (step x.plan p).ring (step x.plan p).count.val := by
    have := T.values w W.1 t
    rwa [W.2.1, W.2.2] at this
  have termOk (a : (∀ a ∈ (step x.plan p).mask, (x.mem.points a.val).There) ∧ ((step x.plan p).form = none → (x.mem.handed p).There)) :
      (term x.plan x.mem.points (step x.plan p) (x.mem.handed p) x.me).Fills (deg x.plan) 1 (step x.plan p).ring (step x.plan p).count.val := by
    have y : ((step x.plan p).form.elim (x.mem.handed p) (evaluate x.mem.points (step x.plan p).ring (step x.plan p).count.val)).Has
        (step x.plan p).ring (step x.plan p).count.val := by
      cases e : (step x.plan p).form with
      | none => exact (T.handed p hp (a.2 e)).has.2
      | some f => exact evaluate_has (hform f e).1.1 fun w hw => pts ((hform f e).1.2.2 w hw) (need f e w hw)
    have z : (masked x.mem.points (step x.plan p) (x.mem.handed p)).Has (step x.plan p).ring (step x.plan p).count.val := by
      unfold masked
      simp only [show ∀ y, pointsAt y (step x.plan p) = _ from fun y => funext (h.pointsAt hp y)]
      cases e : (step x.plan p).mask with
      | none => exact y
      | some b => exact y.add (pts (hmask b e).1 (a.1 b e)).neg
    unfold term
    dsimp only
    split
    · rename_i c
      rw [c] at z ⊢
      exact low_fills (z.scale _)
    · rw [Terms.first_plain hr]; exact fills_of_has hr ‹_› (z.scale _)
  unfold Party.part
  dsimp only
  cases e : (step x.plan p).kind with
  | Input j =>
    simp only [e] at ok ow
    obtain ⟨a, o, u, ea, eo, -⟩ := ok.2.2.2
    simp only [ea, eo, Option.elim_some]
    exact (vals (hout o eo) (ow o (by simp [eo]))).sub h.degree (.inl rfl) (vals (hmask a ea).1 (ow a (by simp [ea])))
  | Note j => simp only [e] at ok ow; exact T.handed p hp (ow.2 ok.2.2.1)
  | Sum => simp only [e] at ok ow; exact T.handed p hp (ow.2 ok.2.1)
  | Cut c => simp only [e] at ok ow; exact T.handed p hp (ow.2 ok.2.1)
  | Kept => simp only [e] at ow; rw [(h.bare hp).2.2.1]; exact termOk ow
  | Open => simp only [e] at ow; rw [(h.bare hp).2.2.1]; exact termOk ow
  | Loose t => simp only [e] at ow; rw [(h.bare hp).2.2.1]; exact termOk ow

theorem written_whole {s : Step} (hk : ∀ c, s.kind ≠ .Cut c) (v : Vec) : Party.written P s v = encode (deg P) s.ring v := by
  unfold Party.written
  split
  · exact absurd ‹_› (hk _)
  · rfl

theorem cells_lt {c : Cut} {d : List ℕ} (hg : 0 < c.group.val) (hb : c.bits.val ≤ 13) (hd : ∀ a ∈ d, a < q) : ∀ a ∈ cells c d, a < 2 ^ c.bits.val := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 ha
  split
  · positivity
  · rename_i n
    refine Parts.cell_lt ?_ hb
    have h1 := hd _ (List.getElem_mem hi)
    have h2 : d[i] ≠ q - 1 := fun e => n ⟨i % c.group.val, Nat.mod_lt _ hg, by rw [Nat.div_add_mod, getElem!_pos d i hi, e]⟩
    omega

/-- The bytes of a cut part have their length and are read back. -/
theorem written_cut (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) {c : Cut} (hk : (step P p).kind = .Cut c) {v : Vec}
    (hv : v.Fills (deg P) 1 (step P p).ring (step P p).count.val) :
    (Party.written P (step P p) v).length = size (step P p) ∧ (cellsOf (step P p) c (Party.written P (step P p) v)).isSome := by
  have ok := (h.stepsF p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [hk] at ok
  obtain ⟨hr, -, -, hg, -, -, -, hb, -⟩ := ok
  have len : (v.qs.map ZMod.val).length = (step P p).count.val := by
    have := hv.has.2
    rw [hr] at this
    simpa using this.2
  have lt : ∀ a ∈ v.qs.map ZMod.val, a < q := fun a ha => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha
    exact ZMod.val_lt z
  generalize hd : v.qs.map ZMod.val = d at len lt
  have l1 : (voids c d).length = (step P p).count.val / c.group.val := by simp [voids, len]
  have l2 : (cells c d).length = (step P p).count.val := by simp [cells, len]
  have l3 : (pack 1 (voids c d)).length = listBytes (step P p) c := by simp [listBytes, l1]
  have e : Party.written P (step P p) v = pack 1 (voids c d) ++ pack c.bits.val (cells c d) := by simp only [Party.written, hk, hd]
  have u1 := Codes.unpack_pack (w := 1) (l := voids c d) fun a ha => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 ha
    split <;> norm_num
  have u2 := Codes.unpack_pack (cells_lt hg hb lt)
  rw [l2] at u2
  rw [l1, unpack] at u1
  refine ⟨by simp [e, size, hk, l1, l2], ?_⟩
  rw [e, cellsOf, List.take_left' l3, List.drop_left' l3, u2, unpackBits]
  split at u1
  · rename_i a
    rw [if_pos (by simpa using a)]
    rfl
  · cases u1

theorem written_length (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) {v : Vec}
    (hv : v.Fills (deg P) 1 (step P p).ring (step P p).count.val) : (Party.written P (step P p) v).length = size (step P p) := by
  by_cases c : ∃ c, (step P p).kind = .Cut c
  · obtain ⟨c, hk⟩ := c
    exact (written_cut h hp hk hv).1
  · have hk : ∀ c, (step P p).kind ≠ .Cut c := fun k e => c ⟨k, e⟩
    rw [written_whole hk, hv.encode_length, size]
    split
    · exact absurd ‹_› (hk _)
    · rfl

/-- The bundles have their length, and their residues are read back whatever follows. -/
theorem bundles_fit (k : keys.Keys) (P : Plan) (x : Mem) (r : ℕ) (g rest : Bytes) : (bundles k P x r g).length = bundledFirst P r ∧
    (residuePoints P r (bundles k P x r g ++ rest)).isSome := by
  have bits : (planeBytes (deg P) ((List.range (bundle P r .Bit)).map (bitPoint k P x r g))).length =
      deg P * bundle P r .Bit / 8 := planeBytes_length Framed.eight_dvd _ (by simp)
  refine ⟨by simp [bundles, bundledFirst, bits, pack, ringBytes, Nat.add_assoc], ?_⟩
  have u := Codes.unpackQ_pack (l := (List.range (bundle P r .Residue)).map fun i => (residuePoint k P x r g i).val) fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact ZMod.val_lt _
  rw [residuePoints, piece, bundles, List.append_assoc, List.append_assoc, List.drop_left' bits, List.take_left' (by simp [ringBytes])]
  simp only [List.length_map, List.length_range] at u
  rw [u]
  rfl

end Refine.SeedEngine.Batch.Proof.Pads
