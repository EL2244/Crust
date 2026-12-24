import Refine.Frazil.Proof.Round.Opens
import Refine.Frazil.Proof.Round.Goes
/-! # The Step of an honest signer -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Refine.SeedEngine hiding Fp unpackP pointP
open Refine.Frazil.Proof.Lists (pure_some pure_ok must_ok must_error drawn_some drawn_ok throw_some)
open Common (Bytes Vec)
open seed_engine (Abort)
open Refine.SeedEngine.Large (P Fp unpackP pointP)

theorem inTurn_const {α β : Type} (f : Opened → Try (Opened × Bytes)) (o : Opened) {l : List α} {l' : List β} (h : l.length = l'.length) :
    o.inTurn (fun o _ => f o) l = o.inTurn (fun o _ => f o) l' := by
  rw [← inTurn_map (fun o (_ : Unit) => f o) (fun _ => ()) o l, ← inTurn_map (fun o (_ : Unit) => f o) (fun _ => ()) o l', List.map_const', List.map_const', h]
theorem keepers_state {s o w l y} (e : Opened.keepers s o w l = some (.ok y)) : y.1 = { o with chain := y.1.chain } ∧
    (s.share.me.val ∉ (rising o.signers).take (late s.share.group.profile + 1) → y.1 = o) := by
  simp only [Opened.keepers, Lists.bind_ok, pure_ok] at e
  obtain ⟨_, -, rfl⟩ := e
  dsimp only
  split
  · exact ⟨rfl, fun c => absurd ‹_› c⟩
  · exact ⟨rfl, fun _ => rfl⟩

namespace Scene
variable (x : Scene) (f : Live) (o : Opened) (m : Store) (j : ℕ)
/-- The list after Pick, the positions that get a body, and the parts of the answer. -/
def picked : Opened := { o with
  shown := x.shown, picks := f.picks.map (·.taken), d := f.d, steps := o.steps + 1
  own := if f.opened = 0 ∧ 0 < f.bodies x.p then 0 else o.own
  numbers := o.numbers ++ ((f.picks.drop f.named).zipIdx f.named).map fun c => x.own m j c.2 c.1 }
def due : List (Chosen × ℕ) := span f.picks f.opened (f.bodies x.p)
def head : Bytes := if f.opened = 0 ∧ 0 < f.bodies x.p then (x.picked f o m j).coinKeys (x.s j) else []
def front : Try (Opened × Bytes) := match (x.due f).map (x.wait m j) with
  | w :: l => if Three x.p then (x.picked f o m j).keepers (x.s j) w (w :: l) else pure (x.picked f o m j, [])
  | [] => pure (x.picked f o m j, [])
def back : Option Bytes := if Three x.p then (x.picked f o m j).masks (x.s j) f.named f.asked else some []
def left : Store := if Three x.p then o.marked m f.named f.asked else m

variable {x f} {b : Board} {reply : Bytes} {o : ℕ → Opened} {m : ℕ → Store} (h : x.Awaits b f reply o m)
include h
theorem Awaits.sizes : f.opened ≤ f.named ∧ f.named + f.asked ≤ x.positions.length ∧ x.positions.length ≤ 16 ∧ (¬ Three x.p → f.opened = f.named) ∧
    f.picks.length = f.named + f.asked ∧ f.opened + f.bodies x.p ≤ f.named + f.asked ∧ (Three x.p → f.opened + f.bodies x.p = f.named) ∧
    (¬ Three x.p → f.bodies x.p = f.asked) := by
  obtain ⟨⟨a, b, c, d⟩, e, -⟩ := h.ready.2.2
  rw [h.view.2.1] at b c
  unfold Live.bodies
  refine ⟨a, b, c, d, e, ?_, fun t => ?_, fun t => if_neg t⟩
  · split <;> omega
  · rw [if_pos t]; omega
theorem Awaits.picked {i : ℕ} {y} (hy : y ∈ f.picks[i]?) : x.Picked i y := by
  have := (List.getElem?_eq_some_iff.1 hy).1
  have s := h.sizes
  exact (picked_iff h.ready.1 ⟨h.view.2.1, h.view.2.2.1, h.view.2.2.2.1⟩ (by omega)).1 (h.picks i y hy)
theorem Awaits.own {j : ℕ} (hj : j ∈ members x.S) : (x.s j).share.group = x.g ∧ (x.s j).share.me.val = j ∧ (o j).signers = x.S := by
  obtain ⟨d, t, -⟩ := h.digest
  exact ⟨(t.own j hj).1, (t.own j hj).2.1, (t.own j hj).2.2.1⟩
theorem Awaits.mid : x.Mid f.d f.picks f.opened fun j => x.picked f (o j) (m j) j := by
  obtain ⟨d, t, -⟩ := h.digest
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := h.sizes
  refine ⟨⟨t.row, t.keys, t.signers, fun j hj => ⟨(t.own j hj).1, (t.own j hj).2.1, (t.own j hj).2.2.1, rfl⟩, t.plain, t.alone⟩,
    fun j hj => ⟨(h.lists j hj).1, rfl, (h.lists j hj).2.2.2.2.2.2.1⟩, fun k y hy => ?_⟩
  have hk := (List.getElem?_eq_some_iff.1 hy).1
  by_cases c : k < f.named
  · refine (h.numbers k c y hy).congr (fun j hj => ?_) rfl
    have := (h.lists j hj).2.2.2.2.2.1
    simp only [Scene.picked, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (this ▸ c)]
  · refine (((h.ready.1.items k (by omega)).1).number y).congr (fun j hj => ?_) rfl
    have := (h.lists j hj).2.2.2.2.2.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    simp only [Scene.picked, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (show (o j).numbers.length ≤ f.named + k by omega), this, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_zipIdx, List.getElem?_drop, Option.mem_def.1 hy, Option.map_some, Option.getD_some]
theorem Awaits.told {j : ℕ} (hj : j ∈ members x.S) :
    Lists.toldOf (o j) f.asked reply = pure ((span f.picks f.opened (f.named - f.opened)).map fun c => x.number c.2 c.1) := by
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := h.sizes
  obtain ⟨l1, -, -, -, l5, -, l7, l8, -⟩ := h.lists j hj
  have len : (o j).picks.length = f.named := by rw [l5, List.length_map, List.length_take]; omega
  have r := h.reply
  have v := h.view.2.2.2.2
  rw [Lists.toldOf, len, l7, l1]
  split at l8 <;> rename_i c
  · rw [if_pos c] at r
    rw [if_neg (by rw [r, shown_length]; omega), if_pos l8, c]
    simp [span]
  · rw [if_neg c] at r
    rw [if_neg (by omega), if_neg l8.1, r, show (f.picks.take f.named).zipIdx.drop f.opened = span f.picks f.opened (f.named - f.opened) from
      List.ext_getElem (by simp [span]; omega) fun k h1 h2 => by simp [span]]
    have := unpackP_pack (l := (span f.picks f.opened (f.named - f.opened)).map fun c => x.number c.2 c.1) fun a ha => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      exact (number_lt _ _).trans_le (m₀_le _).2
    rw [List.length_map, span_length (by omega)] at this
    rw [this, must_some]
theorem Awaits.waiting (c : Three x.p) {j : ℕ} (hj : j ∈ members x.S) :
    (x.picked f (o j) (m j) j).waiting x.aes (x.s j) (m j) ((x.due f).map fun c => x.number c.2 c.1) = some ((x.due f).map (x.wait (m j) j)) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := h.sizes
  obtain ⟨l1, -, l3⟩ := h.mid.lists j hj
  have e : ((x.due f).map fun c => x.number c.2 c.1).zipIdx = (x.due f).map fun c => (x.number c.2 c.1, c.2 - f.opened) :=
    List.ext_getElem (by simp) fun k h1 h2 => by simp [due, span]
  rw [Opened.waiting, e]
  refine mapM_of_map _ _ _ fun y hy => ?_
  obtain ⟨a1, a2, -⟩ := mem_span hy
  obtain ⟨a, k, st, μ, -, -, -, -, -, h6⟩ := (h.ready.1.items y.2 (by omega)).1
  rw [if_pos c] at h6
  obtain ⟨t, H, e', q⟩ := foundKit (h6.2.2.1 j hj).2.2
  obtain ⟨_, team, -⟩ := h.digest
  simp only [l3, Nat.add_sub_cancel' a1, (at_eq _ l1 (show y.2 < _ by omega)).2, e', Option.map_some, wait, Option.getD_some, q,
    seedKeys_none (team.alone j hj)]

theorem Awaits.step_eq {j : ℕ} (hj : j ∈ members x.S) : (o j).step x.aes (x.s j) (m j) f.asked reply = (do
    let a ← x.front f (o j) (m j) j
    let r ← a.1.inTurn (x.body (m j) j) (x.due f)
    let z ← drawn (x.back f (o j) (m j) j)
    pure (x.head f (o j) (m j) j ++ (a.2 ++ (r.2 ++ z)), r.1, x.left f (o j) (m j))) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := h.sizes
  obtain ⟨l1, l2, l3, -, l5, -, l7, l8, -⟩ := h.lists j hj
  obtain ⟨g1, -, -⟩ := h.own hj
  obtain ⟨d, t, ed⟩ := h.digest
  have len : (o j).picks.length = f.named := by rw [l5, List.length_map, List.length_take]; omega
  have shown : (if (o j).steps = 0 then reply else (o j).shown) = x.shown := by
    have r := h.reply
    split at l8 <;> rename_i c
    · rw [if_pos l8, r, if_pos c]
    · rw [if_neg l8.1, l8.2]
  have picks := pick_all hj g1 (t.alone j hj) (fun i hi => (h.ready.1.items i hi).1) (f.picks.drop f.named) f.named { o j with shown := x.shown }
    (by rw [List.length_drop]; omega) (fun c hc => h.picked (by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      simp)) ⟨l1, l2, l3, rfl⟩
  rw [show (f.picks.drop f.named).length = f.asked by rw [List.length_drop]; omega] at picks
  have empty : ((o j).accept = []) = (f.opened = 0) := by rw [← l7, List.length_eq_zero_iff]
  let o₁ : Opened := { o j with
      shown := x.shown, picks := (o j).picks ++ (f.picks.drop f.named).map (·.taken)
      numbers := (o j).numbers ++ ((f.picks.drop f.named).zipIdx f.named).map fun c => x.own (m j) j c.2 c.1
      d := stepDigest (o j).d f.asked ((f.picks.drop f.named).flatMap (challengeBytes ·.pick)) reply, steps := (o j).steps + 1 }
  have same : o₁ = { x.picked f (o j) (m j) j with own := (o j).own } := by
    simp only [o₁]
    rw [Scene.picked, l5, ← List.map_append, List.take_append_drop, (t.own j hj).2.2.2, ← ed]
  have state : (if f.opened = 0 ∧ 0 < f.bodies x.p then o₁.tagged (x.s j) else o₁) = x.picked f (o j) (m j) j := by
    rw [same]
    split <;> rename_i c
    · simp only [Opened.tagged, if_neg (t.bare hj).guarded, Scene.picked, if_pos c]
    · simp only [Scene.picked, if_neg c]
  have keys : o₁.coinKeys (x.s j) = (x.picked f (o j) (m j) j).coinKeys (x.s j) := by rw [same]; rfl
  rw [Lists.step_eq, h.told hj, pure_bind]
  simp only [Lists.afterTold, shown, len, g1, l7, empty]
  rw [picks]
  show (pure _ >>= _ : Try _) = _
  rw [pure_bind, show (if Three x.g.profile then f.named - f.opened else f.asked) = f.bodies x.p from rfl]
  simp only [o₁] at state keys
  simp only [state, keys]
  by_cases c : Three x.p
  · have bodies : f.bodies x.p = f.named - f.opened := if_pos c
    have body : x.body (m j) j = fun o y => o.bodyThree (x.s j) (m j) (x.wait (m j) j y) := by funext o y; exact if_pos c
    simp only [if_pos c, Opened.release, ← bodies, show span f.picks f.opened (f.bodies x.p) = x.due f from rfl, h.waiting c hj, must_some, pure_bind,
      front, back, left, head, body, ← inTurn_map]
    rcases (x.due f).map (x.wait (m j) j) with _ | ⟨w, l⟩
    · simp [inTurn_nil]
    · simp [c]
  · have body : x.body (m j) j = fun o _ => o.bodyTwo (x.s j) (m j) := by funext o y; exact if_neg c
    have front : x.front f (o j) (m j) j = pure (x.picked f (o j) (m j) j, []) := by
      unfold Scene.front; split
      · rw [if_neg c]
      · rfl
    simp only [if_neg c, front, back, left, head, body, pure_bind, s8 c, List.nil_append]
    rw [inTurn_const _ _ (l' := x.due f) (by rw [due, span_length (by omega), List.length_range, s8 c])]
    refine bind_congr fun r => ?_
    show _ = (pure [] >>= _ : Try _)
    simp
end Scene

end Refine.Frazil.Honest
