import Refine.GlazeLevers.Statement.Joins
import Refine.GlazeLevers.Proof.Desk
import Refine.GlazeSamples.Proof.Joins
/-! # A signer reads what the coordinator writes -/
noncomputable section
namespace Refine.GlazeLevers.Desk.Meet
open Rust Classical
open Common (Bytes)
open Glaze (F Four two four Parse)
open GlazeJoined (Setting cut head packF unpackF verified)
open GlazeJoined.Pool (framed)
open MoulinUnaided.Wire (Field Gather Parties calls len pack packMod readMod Fits)
open GlazeLasting (need need_then due)
open GlazeLasting.Store (flat_len)
open GlazeLasting.Desk.Meet (head_length packF_length packs cut_flat mapM_all)
open GlazeSamples (Block frame)
open GlazeSamples.Desk (Sent)
open GlazeSamples.Desk.Meet (framed_frames)
open Pool (Ask)

theorem takes : Takes := by
  intro a h g s j u x ms n eg es hj owes fit lx some' lm short sq k
  obtain ⟨s', e⟩ := Option.isSome_iff_exists.1 some'
  obtain ⟨g', eg'⟩ := take_ok owes fit
  have lu := fit.1
  have : h.taken a j (u ++ x ++ ms.flatMap frame) = .ok { h with
      sums := some s', gather := some g', frames := ms.zipIdx.foldl (fun b (m, k) => b.modify (if k < j then k else k + 1) (·.set j m)) h.frames } := by
    simp only [Hub.taken, eg, es, due, Option.elim, MoulinUnaided.Wire.ok_bind, need_then, ← lu, ← lx, ← List.length_append]
    rw [if_pos ⟨hj, owes⟩, List.take_left, List.drop_left, List.append_assoc, List.take_left, if_pos ⟨by simp, fit⟩, show a.set.length - 1 = ms.length from lm.symm,
      framed_frames ms short, List.drop_left, e]
    simp only [Hub.gathered, eg']; rfl
  simp only [k, Hub.take, this]
  refine ⟨trivial, e.symm, fun r hr i hi => ((GlazeSamples.Hub.kept j n hj ms (by omega) _ sq).2 r hr i hi).trans (if_congr ?_ rfl rfl)⟩
  exact ⟨fun z => ⟨z.1, z.2.1⟩, fun z => ⟨z.1, z.2, by have := z.2; split <;> omega⟩⟩
theorem adds : Adds := by
  intro a h g j bits v c eg es ch hj owes nf lv lb ec
  obtain ⟨g', eg'⟩ := take_ok (y := []) owes (by rw [nf]; exact ⟨rfl, by simp [MoulinUnaided.Wire.cut]⟩)
  have : h.taken a j (bits ++ packMod v) = .ok { h with carries := c, gather := some g', values := List.zipWith (· + ·) h.values v } := by
    simp only [Hub.taken, eg, es, due, Option.elim, MoulinUnaided.Wire.ok_bind, GlazeLasting.need_then, ch, ne_eq, not_true, if_false, ← lb]
    rw [if_pos ⟨hj, owes⟩, List.take_left, List.drop_left, if_pos ⟨by rw [List.length_append, MoulinUnaided.Wire.packed_length, MoulinUnaided.Wire.bitsOf_P, lv, mul_comm], lv ▸ MoulinUnaided.Wire.fits_pack _⟩, ec,
      MoulinUnaided.Wire.read_pack MoulinUnaided.Wire.count_P]
    simp only [Hub.gathered, eg']; rfl
  exact ⟨g', eg', by simp only [Hub.take, this]⟩
theorem rank_length (v : List ℕ) {n s r} (bits) (hv : v.length = 256 * n) (hr : r < s) : (byRank v s bits)[r]!.length = 32 * (ranked n s r).length * bits := by
  have e : v.length / 256 = n := by omega
  rw [byRank, Glaze.range_get _ hr, e]
  have : ((ranked n s r).flatMap fun e => (v.drop (256 * e)).take 256).length = 256 * (ranked n s r).length := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun e m => by have := List.mem_range.1 (List.mem_filter.1 m).1; simp; omega]
    simp [mul_comm]
  simp only [pack, List.length_ofFn, this, mul_assoc]; omega
theorem may_leave {a : Ask} {h : Hub} {word ys} (e : (h.replies a word).1 = .ok ys) : if word then h.TakesWord a else ¬ h.Idle := by
  by_contra z
  rw [Hub.replies, if_pos z] at e; cases e
section
variable [glaze_lasting_levers.Ext] {a : Ask} {h : Hub} {word ys} {ρ : Pool.Run}
/-- What leaves: the reply on the channel, what rides for all, the word, and what rides for the place. -/
theorem left (L : Leaves a h word ys ρ) : ∃ g ∈ h.gather, g.owing = [] ∧ let x := Hub.beside a { h with gather := none, ch := h.ch.absorb calls (g.landed []) }
    let tail := if a.stage h.round = .chain ∧ h.chain.Waits then le 1 word.toNat else []
    (h.close calls a).2 = { x.2.2 with closed := some ((List.range a.set.length).map (g.reply [] calls · ++ x.1), x.2.1) } ∧ x.2.2.round = h.round ∧ x.2.2.chain = h.chain ∧
    (if word then a.stage h.round = .chain ∧ h.chain.Waits else ¬ h.Idle) ∧ (x.2.1.length = a.set.length → ys[ρ.place]! = g.reply [] calls ρ.place ++ x.1 ++ tail ++ x.2.1[ρ.place]!) := by
  obtain ⟨⟨p, H⟩, ok, out, rfl, -, -, -, hj⟩ := L
  unfold Hub.close at ok out ⊢
  cases eg : h.gather with
  | none => rw [eg] at ok; cases ok
  | some g =>
    obtain ⟨-, f2, -⟩ := H.gather.2 g eg
    have pl : g.parties.places .all = List.range ρ.ask.set.length := by rw [f2, H.channel.2.1]; simp [Parties.places]
    simp only [eg] at ok out ⊢
    split at ok
    · cases ok
    rename_i all
    simp only [if_neg all, pl] at out ⊢
    generalize ex : Hub.beside _ _ = x at out ⊢
    have same : x.2.2.round = h.round ∧ x.2.2.chain = h.chain := by rw [← ex]; unfold Hub.beside; dsimp only; split <;> [skip; split <;> [skip; split]] <;> exact ⟨rfl, rfl⟩
    refine ⟨g, rfl, not_not.1 all, ?_⟩
    rw [ex]
    have may := may_leave out
    rw [Hub.replies, if_neg (not_not.2 may)] at out
    simp only [Hub.TakesWord, Hub.Idle, same.1, same.2, Option.isSome_some, true_and] at may out
    refine ⟨rfl, same.1, same.2, may, fun l => ?_⟩
    cases out
    have hj : ρ.place < ρ.ask.set.length := hj
    split <;> simp [hj, l]
theorem on_channel (L : Leaves a h word ys ρ) {g} (eg : h.gather = some g) (all : g.owing = []) (none' : ∀ f ∈ g.fields, (∀ i, g.own [] ρ.place i f = []) ∧ f.own g.parties ρ.place = []) :
    ρ.onChannel = (g.reply [] calls ρ.place).length := by
  obtain ⟨⟨p, H⟩, -, -, rfl, er, -, ep, hj⟩ := L
  obtain ⟨f1, f2, -⟩ := H.gather.2 g eg
  obtain ⟨G, -, k⟩ := GlazeLasting.Pool.rel_some (eg ▸ H.gather.1)
  have old : ¬ g.parties.IsNew ρ.place := by rw [f2, H.channel.2.1]; exact Ask.old hj
  have c1 : ∀ x ∈ g.fields.zipIdx, Fits (x.1.common g.parties) (g.common [] x.2 x.1) := fun x hx => by
    have := List.mem_zipIdx hx; rw [this.2.2]; exact (k.whole all).common_fits (hands _ g f1) (by omega)
  have a1 : g.fields.flatMap (·.common g.parties) = g.fields.zipIdx.flatMap fun x => x.1.common g.parties := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 g.fields, List.flatMap_map]
  simp only [Pool.Run.onChannel, er, ep, ← f2, ← f1]
  rw [Gather.reply, if_pos old, List.flatMap_eq_nil_iff.2 fun f m => (none' f m).2, List.flatMap_eq_nil_iff.2 fun x m => (none' _ (List.fst_mem_of_mem_zipIdx m)).1 _,
    a1, ← (MoulinUnaided.Wire.fits_flatMap c1).1, List.append_nil]
  rfl
theorem uploads : Uploads := by
  intro a h word ys ρ s L es short y z n m x
  obtain ⟨g, eg, all, e1, -, -, -, e5⟩ := left L
  have on := on_channel L eg all
  obtain ⟨⟨p, H⟩, -, -, rfl, -, -, -, hj⟩ := L
  have one := (H.sums.2 (by simp [es])).2
  obtain ⟨S, -, hs⟩ := GlazeLasting.Pool.rel_some (es ▸ H.sums.1)
  have ls : s.sums.length = 256 * ρ.ask.plan.samples := hs.2.2.1.2.2.1
  have last := hs.1.2.2.1
  have f1 := (H.gather.2 g eg).1
  replace on := on (by rw [f1, one, Ask.fields_one]; simp [Plan.fields, GlazeLasting.Plan.field, MoulinUnaided.Wire.plain, MoulinUnaided.Wire.commitments, Gather.own, Field.own])
  have l1 : x.1.length = n := by
    simp only [x, n, Plan.closeSums, Plan.summed, pack, List.length_append, List.length_ofFn, List.length_map, List.length_take, List.length_drop, ls,
      min_eq_left (Nat.mul_le_mul_left 256 last), ← Nat.mul_sub, mul_assoc]; omega
  have l2 : x.2[ρ.place]!.length = m := rank_length _ _ (by simp [ls, last]) hj
  have lx : x.2.length = ρ.size := by simp [x, Plan.closeSums, byRank]
  have up : ρ.ask.stage h.round ≠ .chain := by rw [Ask.stage_upload.2 one]; nofun
  simp only [Hub.beside, es, up, false_and, if_false, List.append_nil, List.length_mapIdx] at e1 e5
  have lt : ρ.place < h.frames.length := H.frames.2.1 ▸ hj
  have row := List.getElem_mem lt
  have ey : y = g.reply [] calls ρ.place ++ (x.1 ++ (x.2[ρ.place]! ++ ((List.range ρ.size).erase ρ.place).flatMap fun i => frame (h.frames[ρ.place]!)[i]!)) := by
    rw [show y = _ from e5 lx, getElem!_pos _ _ (by rw [List.length_mapIdx]; exact hj.trans_eq lx.symm), List.getElem_mapIdx, erased,
      show h.frames[ρ.place]!.length = ρ.size by rw [getElem!_pos h.frames _ lt]; exact (H.frames.2.2 _ row).1, getElem!_pos x.2 _ (lx ▸ hj), List.append_assoc]; rfl
  have ez : z = x.1 ++ (x.2[ρ.place]! ++ ((List.range ρ.size).erase ρ.place).flatMap fun i => frame (h.frames[ρ.place]!)[i]!) := by simp only [z]; rw [on, ey, List.drop_left]
  refine ⟨by rw [on, ey]; simp, by rw [ez]; simp only [List.length_append]; omega, by rw [ez, List.take_left' l1], by rw [ez, List.drop_left' l1, List.take_left' l2], ?_,
    g, eg, by rw [on, ey, List.take_left], by rw [e1, ez, List.take_left' l1]; rfl⟩
  have := framed_frames (((List.range ρ.size).erase ρ.place).map fun i => (h.frames[ρ.place]!)[i]!) (List.forall_mem_map.2 fun i hi => by
    have : i < h.frames[ρ.place].length := by rw [(H.frames.2.2 _ row).1]; exact List.mem_range.1 (List.mem_of_mem_erase hi)
    rw [getElem!_pos h.frames _ lt, getElem!_pos _ i this]; exact short _ row _ (List.getElem_mem this))
  rwa [List.length_map, List.length_erase_of_mem (List.mem_range.2 hj), List.length_range, List.flatMap_map, ← List.drop_left' (l₂ := List.flatMap ..) l2,
    ← List.drop_left' (l₂ := _ ++ List.flatMap ..) l1, ← ez, List.drop_drop] at this
theorem chains : Chains := by
  intro a h word ys ρ L ch y c n m k k'
  obtain ⟨g, eg, all, e1, e2, e3, may, e5⟩ := left L
  have on := on_channel L eg all
  obtain ⟨⟨p, H⟩, -, out, rfl, -, -, -, hj⟩ := L
  obtain ⟨f1, f2, -, lv⟩ := H.gather.2 g eg
  have late := Ask.stage_chain.1 ch; have mul := Ask.multiply_le (a := ρ.ask); have cr := H.chain.2.2.1
  rw [Ask.fields_chain late] at f1
  have nil (j) (hj : j < ρ.ask.set.length) : g.reply [] calls j = [] := by
    rw [Gather.reply, if_pos (by rw [f2, H.channel.2.1]; exact Ask.old hj)]; simp [Gather.landed, f1]
  have s0 : h.sums = none := by by_contra z; have := (H.sums.2 z).2; omega
  generalize ex : Hub.beside _ _ = x at e1 e2 e3 e5
  have parts : x.1 = packMod x.2.2.values ∧ x.2.2.values.length = c.values ρ.ask.L ∧ x.2.1.length = ρ.ask.set.length ∧
      x.2.1[ρ.place]!.length = if c.round = 0 then ρ.ask.plan.carries ρ.size ρ.place else 0 := by
    rw [← ex]
    simp only [Hub.beside, s0, ch, ne_eq, not_true, if_false]
    cases ec : h.carries with
    | none =>
      have z : c.round ≠ 0 := fun z => H.carries.2.2 ⟨by simp [show h.gather = _ from eg], by simp only [c] at z; omega⟩ ec
      exact ⟨rfl, lv ch, by simp, by rw [if_neg z, getElem!_pos _ _ (by rw [List.length_replicate]; exact hj)]; simp⟩
    | some u =>
      obtain ⟨C, -, hc⟩ := GlazeLasting.Pool.rel_some (ec ▸ H.carries.1)
      have z : c.round = 0 := by have := (H.carries.2.1 (by simp [ec])).2; simp only [c]; omega
      exact ⟨rfl, by simpa [Hub.carried] using lv ch, by simp [closeCarries, byRank], by rw [if_pos z]; exact rank_length _ _ (by simpa using hc.2.2.1.2.2.1) hj⟩
  obtain ⟨p1, p2, p3, p4⟩ := parts
  have l1 : x.1.length = n := by rw [p1, MoulinUnaided.Wire.packed_length, MoulinUnaided.Wire.bitsOf_P, p2, mul_comm]
  generalize et : (if ρ.ask.stage h.round = .chain ∧ h.chain.Waits then le 1 word.toNat else []) = tail at e5
  have lt : n + tail.length = m := by rw [← et]; by_cases w : c.Waits <;> simp [m, w, ch, c, le]
  have ey : y = x.1 ++ (tail ++ x.2.1[ρ.place]!) := by rw [show y = _ from e5 p3, nil _ hj, List.nil_append, List.append_assoc]
  have front : y.take m = x.1 ++ tail := by rw [ey, ← List.append_assoc, List.take_left' (by rw [List.length_append, l1, lt])]
  have at' (w : c.Waits) : y[n]! = if word then 1 else 0 := by
    rw [ey, ← et, if_pos ⟨ch, w⟩, ← l1, List.getElem!_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; cases word <;> rfl
  have few := H.request.fits.size
  refine ⟨by rw [on (by simp [f1]), nil _ hj]; rfl, by rw [ey]; simp only [List.length_append]; omega, by rw [ey, List.take_left' l1, p1, ← p2]; exact MoulinUnaided.Wire.fits_pack _,
    by rw [ey, List.take_left' l1, p1, MoulinUnaided.Wire.read_pack MoulinUnaided.Wire.count_P]; simp only [k, e1], ⟨fun w => ?_, fun z => ?_⟩, ?_, ?_⟩
  · rw [if_pos w] at may; exact ⟨may.2, by rw [at' may.2, if_pos w]⟩
  · by_contra w; rw [at' z.1, if_neg w] at z; exact absurd z.2 (by decide)
  · by_cases w : c.Waits
    · cases word
      · exact .inr (.inr ⟨at' w, fun z => may ⟨z, w⟩⟩)
      · exact .inr (.inl rfl)
    · exact .inl w
  · have f0 : (if ρ.ask.stage h.round = .chain ∧ h.chain.Waits then ((List.range ρ.ask.set.length).map (g.reply [] calls · ++ x.1)).map (· ++ le 1 word.toNat)
        else (List.range ρ.ask.set.length).map (g.reply [] calls · ++ x.1))[0]! = x.1 ++ tail := by
      rw [← et]; split <;> simp [show 0 < ρ.ask.set.length by omega, nil 0 (by omega)]
    simp only [k', k, e1, front] at out ⊢
    rw [Hub.replies, if_neg (not_not.2 (may_leave out))]
    simp only [e2, e3, ch, if_true, true_and] at f0 ⊢
    simp only [f0]
    split <;> exact ⟨rfl, rfl⟩
theorem carries : Carries := by
  intro a h word ys ρ L ch y c n m u hu
  obtain ⟨g, eg, all, e1, e2, e3, may, e5⟩ := left L
  have on := on_channel L eg all
  obtain ⟨⟨p, H⟩, -, out, rfl, -, -, -, hj⟩ := L
  obtain ⟨f1, f2, -, lv⟩ := H.gather.2 g eg
  have late := Ask.stage_chain.1 ch; have mul := Ask.multiply_le (a := ρ.ask); have cr := H.chain.2.2.1
  rw [Ask.fields_chain late] at f1
  have nil (j) (hj : j < ρ.ask.set.length) : g.reply [] calls j = [] := by
    rw [Gather.reply, if_pos (by rw [f2, H.channel.2.1]; exact Ask.old hj)]; simp [Gather.landed, f1]
  have s0 : h.sums = none := by by_contra z; have := (H.sums.2 z).2; omega
  generalize ex : Hub.beside _ _ = x at e1 e2 e3 e5
  have px : x.2.1 = (closeCarries ρ.ask.set.length u.sums).2 ∧ x.2.2.values = h.carried ρ.ask (closeCarries ρ.ask.set.length u.sums).1 := by
    rw [← ex]; simp only [Hub.beside, s0, ch, ne_eq, not_true, if_false, show h.carries = some u from hu]; exact ⟨trivial, rfl⟩
  have parts : x.1 = packMod x.2.2.values ∧ x.2.2.values.length = c.values ρ.ask.L ∧ x.2.1.length = ρ.ask.set.length ∧
      x.2.1[ρ.place]!.length = if c.round = 0 then ρ.ask.plan.carries ρ.size ρ.place else 0 := by
    rw [← ex]
    simp only [Hub.beside, s0, ch, ne_eq, not_true, if_false]
    cases ec : h.carries with
    | none =>
      have z : c.round ≠ 0 := fun z => H.carries.2.2 ⟨by simp [show h.gather = _ from eg], by simp only [c] at z; omega⟩ ec
      exact ⟨rfl, lv ch, by simp, by rw [if_neg z, getElem!_pos _ _ (by rw [List.length_replicate]; exact hj)]; simp⟩
    | some u =>
      obtain ⟨C, -, hc⟩ := GlazeLasting.Pool.rel_some (ec ▸ H.carries.1)
      have z : c.round = 0 := by have := (H.carries.2.1 (by simp [ec])).2; simp only [c]; omega
      exact ⟨rfl, by simpa [Hub.carried] using lv ch, by simp [closeCarries, byRank], by rw [if_pos z]; exact rank_length _ _ (by simpa using hc.2.2.1.2.2.1) hj⟩
  obtain ⟨p1, p2, p3, p4⟩ := parts
  have l1 : x.1.length = n := by rw [p1, MoulinUnaided.Wire.packed_length, MoulinUnaided.Wire.bitsOf_P, p2, mul_comm]
  generalize et : (if ρ.ask.stage h.round = .chain ∧ h.chain.Waits then le 1 word.toNat else []) = tail at e5
  have lt : n + tail.length = m := by rw [← et]; by_cases w : c.Waits <;> simp [m, w, ch, c, le]
  have ey : y = x.1 ++ (tail ++ x.2.1[ρ.place]!) := by rw [show y = _ from e5 p3, nil _ hj, List.nil_append, List.append_assoc]
  refine ⟨?_, by rw [e1]; exact px.2⟩
  rw [ey, ← List.append_assoc, List.drop_left' (by rw [List.length_append, l1, lt]), px.1]; rfl
theorem keeps : Keeps := by
  refine ⟨fun a h ch => by simp [Hub.opened, ch], fun a h word ys ρ L ch c => ?_⟩
  obtain ⟨g, eg, all, e1, -⟩ := left L
  obtain ⟨⟨p, H⟩, -⟩ := L
  have late := Ask.stage_chain.1 ch; have mul := Ask.multiply_le (a := a)
  have s0 : h.sums = none := by by_contra z; have := (H.sums.2 z).2; omega
  rw [e1]; simp only [Hub.beside, s0, ch, ne_eq, not_true, if_false, c]
end
theorem heads : Heads := fun p b rest h1 h2 h3 => by
  have l : (p.run.sid.take 8).length = 8 := by simp; omega
  simp only [Sign.Pool.block, need_then]
  rw [if_pos (by rw [List.length_append, head_length b h1]; omega), head, List.append_assoc, List.drop_left' l, List.take_left' l, List.take_left' (le_length 4 b),
    number_le, Nat.mod_eq_of_lt (by omega), if_pos ⟨rfl, h2⟩]; rfl
theorem weighs : Weighs := by
  intro Γ p B m xs c t h1 h2 h3 h4 h5
  have l22 (x : Sent) : (packF (List.ofFn x.link)).length = 22 := by rw [packF_length]; simp
  have lw x (h : x ∈ xs) : (packF x.shares).length = (44 * p.count + 7) / 8 := by rw [packF_length, (h5 x h).1]
  have a x : (Sent.bytes x).take 22 = packF (List.ofFn x.link) := by simp only [Sent.bytes, List.append_assoc]; exact List.take_left' (l22 x)
  have d x : (Sent.bytes x).drop 22 = packF x.shares ++ (x.listed ++ x.handed.flatMap frame) := by
    simp only [Sent.bytes, List.append_assoc]; rw [List.drop_left' (l22 x), packs]
  have e x (h : x ∈ xs) : (Sent.bytes x).drop (22 + (44 * p.count + 7) / 8) = x.listed ++ x.handed.flatMap frame := by
    rw [← List.drop_drop, d, List.drop_left' (lw x h)]
  have u (x : Sent) : unpackF 4 (packF (List.ofFn x.link)) = some (List.ofFn x.link) := by simpa using GlazeJoined.Rules.unpackF_packF (List.ofFn x.link)
  set S := (List.range p.count).map fun i => (xs.map (·.shares[i]!)).sum with hS
  have lS : S.length = p.count := by simp [hS]
  have l1 : (xs.flatMap fun x => packF (List.ofFn x.link)).length = 22 * t := flat_len _ _ fun x _ => l22 x
  refine ⟨(xs.flatMap fun x => packF (List.ofFn x.link)) ++ packF S, ?_, ?_, ?_⟩
  · simp only [GlazeSamples.Block.weighRequest]
    rw [show guard _ = some () from if_pos ⟨by simp [h2, t], List.forall_mem_map.2 fun x h => by
        simp only [Sent.bytes, List.length_append, l22, packs, lw x h, (h5 x h).2.1]; omega⟩,
      show guard _ = some () from if_pos (List.forall_mem_map.2 fun x _ => by rw [a, u]; rfl),
      mapM_all _ _ (·.shares) xs fun x h => by rw [d, List.take_left' (lw x h), ← (h5 x h).1, GlazeJoined.Rules.unpackF_packF],
      mapM_all _ _ (fun x => (x.listed, x.handed)) xs fun x h => by
        rw [← List.drop_drop (j := 22 + _), e x h, List.drop_left' (h5 x h).2.1, List.take_left' (h5 x h).2.1, ← (h5 x h).2.2.1, framed_frames _ (h5 x h).2.2.2]; rfl]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.flatMap_map, List.map_map, a, List.append_assoc]
    rfl
  · simp only [List.length_append, l1, packF_length, lS, Sign.Pool.sumsBytes]
  · have c' := cut_flat (fun x : Sent => packF (List.ofFn x.link)) xs (fun x _ => l22 x) []
    rw [List.append_nil] at c'
    simp only [Sign.Pool.readSums]
    rw [List.take_left' l1, List.drop_left' l1, h3, c', mapM_all _ _ (·.link) xs fun x _ => by
      rw [u]; exact congrArg some (funext fun j => by fin_cases j <;> rfl), ← packs]
    show need _ _ >>= _ = _
    rw [need_then, if_pos (lS ▸ MoulinUnaided.Wire.fits_pack S), need_then, if_pos h4, MoulinUnaided.Wire.read_pack (fun n => by rw [MoulinUnaided.Wire.bitsOf_P]; omega)]; rfl
theorem slices : Slices := fun Γ p j i hj hT hi e => by
  rw [verified, getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range'] at e
  rw [Sign.Pool.later, Glaze.range_get _ hi, e, Nat.add_assoc, Nat.mod_add_mod, show j + p.run.size - (1 + 1 * i) + (1 + i) = j + p.run.size by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]
theorem _root_.Refine.GlazeLevers.Desk.joins : Joins :=
  ⟨takes, adds, ⟨uploads, chains, carries, keeps⟩, heads, GlazeSamples.Desk.Meet.proves, weighs, GlazeSamples.Desk.Meet.answers, slices⟩
end Refine.GlazeLevers.Desk.Meet
