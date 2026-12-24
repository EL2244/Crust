import Refine.GlazeLasting.Proof.Setup.Sends
import Refine.GlazeLasting.Proof.Setup.Desk
/-! # The lengths of whole replies -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire

theorem own_length {g : Gather} {handed} (h : g.Whole) (hh : Hands g handed) (j : ℕ) {i} (hi : i < g.fields.length) :
    (g.own handed j i g.fields[i]).length = len (g.fields[i].own g.parties j) := by
  have fits := fun k => h.fits (k := k) hi
  have fine := h.fields _ (List.getElem_mem hi)
  have hand := hh _ (List.getElem_mem hi)
  generalize g.fields[i] = f at *
  by_cases hs : f.Sums
  · unfold Gather.own Field.own
    unfold Field.Sums at hs
    cases e : f.route with
    | products opened held =>
      have l := hand opened held e
      obtain ⟨d, n, -⟩ := fine.2.2.2.2 opened held e
      have lh : handed.length = held.length + 1 := by simpa using congrArg List.length l
      dsimp only
      by_cases c : j < held.length
      · have := List.getElem_of_eq l (i := j + 1) (by simp; omega)
        rw [if_pos (by omega), if_pos (by rw [d]; simpa [Parties.places, ← n] using c), List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ c, packMod_length]
        simp only [List.getElem_map, List.getElem_cons_succ] at this
        simp [this, len, Form.len, Form.mod, bitsOf_P]
      · rw [if_neg (by omega), if_neg (by rw [d]; simpa [Parties.places, ← n] using c)]; rfl
    | summed => dsimp only; split <;> rfl
    | _ => simp_all
  rw [Gather.own_eq hs, Field.own]
  split
  swap
  · rfl
  next m =>
  have each (k) (hk : k ∈ g.parties.others f.src j) : (g.part i f j k).length = f.each g.parties k := by
    obtain ⟨ne, hk⟩ := Wire.mem_others.1 hk
    have := (fits k hk).1
    rw [sent_len hs hk] at this
    have lt := List.idxOf_lt_length_of_mem (show j ∈ g.parties.others f.dst k from Wire.mem_others.2 ⟨ne.symm, m⟩)
    have := Nat.mul_le_mul_left (f.each g.parties k) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at this
    simp only [Gather.part, List.length_take, List.length_drop]; omega
  rw [List.length_flatMap, List.map_congr_left each]
  unfold Field.each Field.Sums at *
  cases e : f.route with
  | handed =>
    have : f.newEntry = f.entry := fine.2.2.2.1 (by simp [Field.Lists, e])
    simp [Field.entryOf, this, len, List.map_flatten, List.sum_flatten]
  | listed => simp
  | echo => simp [len, Form.len, Form.bytes, mul_comm]; omega
  | _ => simp_all
theorem lengths {α : Type} (l : List α) (F : α → ℕ → Common.Bytes) (G : α → List Form) (h : ∀ i (hi : i < l.length), (F l[i] i).length = len (G l[i])) :
    (l.zipIdx.flatMap fun (f, i) => F f i).length = len (l.flatMap G) := by
  rw [List.length_flatMap, len_flatMap]
  exact congrArg _ (List.ext_getElem (by simp) fun i h1 _ => by simpa using h i (by simpa using h1))

theorem closes : Closes := by
  intro _ w64 _ E ε ω I En σ L B c d x sg hd F e h hh
  have w := wide_of w64
  have ⟨_, _, hN, _, _, h4, h32⟩ := hd.shape
  obtain ⟨-, b⟩ | ⟨G, g, -, eg, hG, gp, gf⟩ := rel_cases hd.gather
  · simp [Desk.close, b] at e
  have ep : g.parties = ⟨false, d.ask.indices, 0⟩ := gp.trans hd.channel.2.2.1
  have all : g.owing = [] := by unfold Desk.close at e; simp only [eg] at e; exact (need_ok' e).1
  obtain ⟨s, -, hs⟩ := spec_imp_exists (gather_products w hG)
  obtain ⟨hands, -⟩ := prep_hand_out w B (g := g) (m := c.shape.parties) hd.layout (by simp [sg, Ask.indices, hN]) (by omega) (by omega) hs
    (by simp [ep, Ask.indices, hN]) (by rw [gf, hN]; exact sole B sg _)
  rw [hN] at hands
  have whole : g.Whole := ⟨hG.fine, hG.fields.fine, fun j y q => (hG.came j y q).2, all⟩
  have came (i) (hi : i < d.ask.N) : g.came i ≠ none := fun q => by
    have ne := src_ne B sg d.round
    have (s : Side) (h : s ≠ .new) : i ∈ g.parties.places s := by rw [ep]; cases s <;> simp_all [Parties.places, Ask.indices]
    have m : i ∈ g.parties.places (senders g.fields) := by
      rw [gf]
      generalize d.ask.fields En d.round = l at ne
      cases l with
      | nil => exact this _ nofun
      | cons f l => rw [senders]; split; exacts [this _ (ne f (.head _)), this _ nofun]
    have : i ∈ g.owing := List.mem_filter.2 ⟨m, by simpa using q⟩
    simp [all] at this
  intro fs
  rw [(replies ε ω calls En).2.2 d g x F eg came e h hh, Gather.reply, if_pos (by rw [ep]; simpa [Parties.IsNew, Ask.indices] using hh), List.length_append,
    lengths _ (fun f i => g.own _ h i f) (·.own g.parties h) fun i hi => own_length whole hands h hi, Gather.landed, ← List.flatMap_def,
    lengths _ (fun f i => g.common _ i f) (·.common g.parties) fun i hi => (whole.common_fits hands hi).1, gf, gp]

end Refine.GlazeLasting.Setup
