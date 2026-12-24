import Refine.PingoHelped.Proof.Honest.Base
import Refine.Pingo.Proof.Plays.Chunks
/-! # The padded sum opens -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

namespace Ho
theorem tens (n : ℕ) : ((List.replicate (n * 1536) 10).sum + 7) / 8 = n * 1920 := by simp; omega
theorem digit {n : ℕ} {x : List ℕ} (l : x.length = n) (h : ∀ i < n, x[i]! < 1024) (i : ℕ) (hi : i < n) :
    number (putBits (.replicate n 10) x) / 2 ^ (10 * i) % 1024 = x[i]! := by
  have := (getBits_iff (.replicate n 10) _ x).2 ⟨by simp [l], fun j hj => by
    have hj : j < n := by simpa using hj
    rw [getElem!_pos (List.replicate n 10) j (by simpa using hj), List.getElem_replicate]; exact h j hj, rfl⟩
  unfold getBits at this
  split at this
  swap
  · cases this
  have e := congrArg (·[i]!) (Option.some.inj this)
  simp only [List.length_replicate] at e
  rw [range_get _ _ _ hi, getElem!_pos (List.replicate n 10) i (by simpa using hi), List.getElem_replicate,
    show ((List.replicate n 10).take i).sum = 10 * i by simp [List.take_replicate, Nat.min_eq_left hi.le, mul_comm]] at e
  exact e
theorem any_bits (n : ℕ) (b : Bytes) (h : b.length = n * 1920) : ∃ w, getBits (.replicate (b.length / 1920 * 1536) 10) b = some w := by
  rw [h, Nat.mul_div_cancel _ (by norm_num)]
  unfold getBits
  refine ⟨_, if_pos ⟨by rw [tens, h], ?_⟩⟩
  have := number_lt b
  rw [h, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul] at this
  simpa [show 8 * (n * 1920) = n * 1536 * 10 by ring] using this
/-- With the right sd, open gives the cells less the pads. -/
theorem opened_ok (K : Signer Γ) (pid b cms padded) (sd : Slot Γ → Bytes) {w} (hw : getBits (.replicate (padded.length / 1920 * 1536) 10) padded = some w)
    (hc : ∀ a : Slot Γ, commitment (input pid [b, K.party (K.seat b a)]) (sd a) = (cms.drop (64 * a)).take 64) :
    opened pid b (K.parties b) cms padded (ofFn sd) = .ok ((range (padded.length / 1920 * 1536)).map fun x =>
      (((w[x]! : ℕ) - ∑ a : Slot Γ, (cellPad (input pid [b, K.party (K.seat b a)]) (sd a) x : ℕ) : ZMod 1024)).val) := by
  unfold opened
  simp only [hw, formed, Option.elim, Signer.parties, List.length_ofFn]
  refine (if_pos fun a ha => by rw [ofFn_get _ ⟨a, ha⟩, ofFn_get _ ⟨a, ha⟩, hc]).trans ?_
  congr 2
  funext x
  rw [Finset.sum_range]
  simp only [ofFn_get]
theorem nil_run {β : Type} {p : P β} {v} (h : Eats p [] v) : (p []).run = some (.ok (v, [])) := h []
end Ho
open Ho

theorem commitsOpen : CommitsOpen := by
  intro Γ C O D b x fresh seed leaves t K at' cells hr hb full h
  let nm (a : Slot Γ) := input D.pid [b, K.party (K.seat b a)]
  let sd (a : Slot Γ) := read ((at' a).draws D.pid b 5 (fresh a)) 0 48
  let sealed (a : Slot Γ) := (cells a).mapIdx fun i c => (cellPad (nm a) (sd a) i + c) % 1024
  let r (a : Slot Γ) := commitment (nm a) (sd a) ++ putBits (.replicate (K.size * 1536) 10) (sealed a)
  have lc (a) : (commitment (nm a) (sd a)).length = 64 := by simp [commitment, digest, Mldsa.read]
  have ls (a) : (sealed a).length = K.size * 1536 := by rw [List.length_mapIdx, (h a).2.2.2]
  have gs (a i) (hi : i < K.size * 1536) : (sealed a)[i]! = (cellPad (nm a) (sd a) i + (cells a)[i]!) % 1024 := by
    rw [getElem!_pos _ i (by rw [ls]; exact hi), List.getElem_mapIdx, getElem!_pos (cells a) i]
  let sums := (range (K.size * 1536)).map fun i => ((ofFn r).map fun r => number (r.drop 64) / 2 ^ (10 * i) % 1024).sum % 1024
  have cms (a : Slot Γ) : (((ofFn r).flatMap (·.take 64)).drop (64 * a)).take 64 = commitment (nm a) (sd a) := by
    rw [List.flatMap_def, Pl.chunk 64 _ (fun z hz => by
      obtain ⟨_, hy, rfl⟩ := List.mem_map.1 hz
      obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hy
      rw [List.take_left' (lc a), lc]) a (by simp), List.getElem_map, List.getElem_ofFn, List.take_left' (lc a)]
  refine ⟨r, sd, fun a => commitment (nm a) (sd a), ⟨D.pid, b, (ofFn r).flatMap (·.take 64), putBits (.replicate (K.size * 1536) 10) sums⟩,
    fun a => ⟨List.length_ofFn, cms a, ?_⟩, ?_, ?_⟩
  · obtain ⟨hp, part, tr, -⟩ := h a
    obtain ⟨_, part⟩ := Option.isSome_iff_exists.1 part
    obtain ⟨fixed, e1, tr⟩ := Option.bind_eq_some_iff.1 tr
    obtain ⟨z, e2, tr⟩ := Option.bind_eq_some_iff.1 tr
    have et : z.1 = t a := Option.some.inj tr
    rw [Signer.commit, run_bind, run_done, if_pos rfl, hp]
    simp only [Option.bind_eq_bind, Option.bind_some]
    refine nil_run ?_
    refine (Eats.orElse part).bind0 ((Eats.orElse (slot_seat C hr b a)).bind0 ((Eats.ends e1).bind0 ((Eats.ends e2).bind0 ?_)))
    simp only [r, ← ls a, sealed, cells, ← et]
    exact .pure _
  · unfold Signer.committed
    rw [if_neg (not_not.2 ⟨hb, full⟩), if_neg (not_not.2 ⟨List.length_ofFn, fun z hz => by
      obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hz
      rw [List.length_append, lc, putBits_length, tens]⟩)]
  · have lp : (putBits (.replicate (K.size * 1536) 10) sums).length / 1920 * 1536 = K.size * 1536 := by
      rw [putBits_length, tens, Nat.mul_div_cancel _ (by norm_num)]
    have low (i) (hi : i < K.size * 1536) : sums[i]! < 1024 := by rw [range_get _ _ _ hi]; exact Nat.mod_lt _ (by norm_num)
    rw [opened_ok K _ _ _ _ sd (w := sums) (by
      rw [lp]
      exact (getBits_iff ..).2 ⟨by simp [sums], fun j hj => by
        have hj : j < K.size * 1536 := by simpa using hj
        rw [getElem!_pos (List.replicate _ 10) j (by simpa using hj), List.getElem_replicate]; exact low j hj, rfl⟩) fun a => (cms a).symm, lp]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have one (a) : number ((r a).drop 64) / 2 ^ (10 * i) % 1024 = (cellPad (nm a) (sd a) i + (cells a)[i]!) % 1024 := by
      rw [List.drop_left' (lc a), digit (ls a) (fun j hj => by rw [gs a j hj]; exact Nat.mod_lt _ (by norm_num)) i hi, gs a i hi]
    rw [range_get _ _ _ hi, List.map_ofFn, List.sum_ofFn, ← ZMod.val_natCast 1024 (∑ a, (cells a)[i]!)]
    congr 1
    simp only [Function.comp, one, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]
    exact add_sub_cancel_left ..

/-- Each refusal of p is Own. -/
def OwnOnly {β : Type} (p : P β) : Prop := ∀ s e, (p s).run = some (.error e) → e = .Own
theorem OwnOnly.bind {β δ : Type} {p : P β} {f : β → P δ} (h : OwnOnly p) (g : ∀ a, OwnOnly (f a)) : OwnOnly (p >>= f) := fun s e q => by
  rw [run_bind] at q
  obtain ⟨y, e1, q⟩ := Option.bind_eq_some_iff.1 q
  rcases y with _ | y
  · cases q; exact h _ _ e1
  · exact g _ _ _ q
theorem OwnOnly.pure {β : Type} (a : β) : OwnOnly (pure a) := fun _ _ q => by cases q
theorem OwnOnly.fold {β ι : Type} (f : β → ι → P β) (h : ∀ b i, OwnOnly (f b i)) (l : List ι) (b : β) : OwnOnly (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact .pure _
  | cons i l ih => rw [List.foldlM_cons]; exact (h b i).bind ih

theorem unpads : Unpads := by
  intro Γ C O D s sd x a leaves tries fresh K b hr own es lp h
  obtain ⟨w, hw⟩ := any_bits _ _ lp
  have ok := opened_ok K D.pid b _ _ sd hw fun a => (h a).2
  refine ⟨⟨own, by rw [es, List.length_ofFn], by rw [Signer.cellsOf, es, ok]; rfl⟩, fun hp part e q => ?_⟩
  obtain ⟨_, part⟩ := Option.isSome_iff_exists.1 part
  have eat : Eats (many Γ.row.active (take 48)) (ofFn sd).flatten (ofFn sd) := by
    have := Eats.mapM (f := fun _ => take 48) (range Γ.row.active) ((ofFn sd)[·]!) ((ofFn sd)[·]!) fun i hi =>
      .take (by rw [ofFn_get sd ⟨i, List.mem_range.1 hi⟩]; exact (h _).1)
    have e : (range Γ.row.active).map ((ofFn sd)[·]!) = ofFn sd := List.ext_getElem (by simp) fun i _ _ => by
      rw [List.getElem_map, List.getElem_range, getElem!_pos]
    rwa [List.flatMap_def, e] at this
  have eat := eat []
  rw [List.append_nil] at eat
  rw [Signer.score, run_bind, run_orElse, show (C.at (K.seat b a)).part ((C.at (K.seat b a)).turn b) = some _ from part] at q
  simp only [Option.elim, Option.bind_eq_bind, Option.bind_some] at q
  rw [run_bind, es, eat] at q
  simp only [Option.bind_eq_bind, Option.bind_some] at q
  rw [run_bind, run_done, if_pos rfl] at q
  simp only [Option.bind_eq_bind, Option.bind_some] at q
  rw [hp, show opened D.pid b (ofFn fun s => (C.at (K.seat b a)).party ((C.at (K.seat b a)).seat b s)) _ _ _ = _ from ok, slot_seat C hr] at q
  refine (OwnOnly.bind (fun _ _ q => by cases q) fun _ => .bind (fun _ _ q => by cases q) fun _ => .bind (.fold _ (fun _ _ => ?_) _ _) fun _ => .pure _) _ _ q
  split
  · exact .pure _
  · refine .bind (fun _ _ q => ?_) fun n => .bind (fun _ _ q => ?_) fun _ => .pure _
    · rw [run_ends] at q
      obtain ⟨_, -, q⟩ := Option.map_eq_some_iff.1 q
      cases q
    · rw [run_orElse] at q
      cases e : n.1 <;> rw [e] at q <;> cases q
      rfl

end Refine.PingoHelped
