import Gyre.Late.Proof.Keep
import Gyre.Late.Proof.Sum
/-! # The invariant reads the blank state alone -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {κ : Kinds p}

theorem blank_procs (s : State κ) : s.blank.procs = s.procs.map Proc.blank := rfl
theorem blank_log (s : State κ) : s.blank.log = s.log := rfl
theorem blank_get (s : State κ) (n : ℕ) : s.blank.procs[n]? = (s.procs[n]?).map Proc.blank := by simp [State.blank]
theorem mem_blank {s : State κ} {y : Proc κ} : y ∈ s.blank.procs ↔ ∃ x ∈ s.procs, x.blank = y := by simp [State.blank]
theorem member_blank (s : State κ) (sid : κ.Digest) (i : Party p) :
    s.blank.member sid i = (s.member sid i).map fun y => (y.1.blank, y.2) := by
  unfold State.member
  rw [blank_procs, List.zipIdx_map, List.find?_map]
  rfl
theorem stored_blank (s : State κ) (i : Party p) (a : κ.Digest) :
    s.blank.stored i a = (s.stored i a).map fun k => { k with s1 := 0 } := by
  unfold State.stored; simp only [State.blank]; rw [List.find?_map]; rfl
theorem key_blank (s : State κ) (x : Proc κ) : (s.blank.key x).1 = (s.key x).1 ∧ (s.blank.key x).2.1 = (s.key x).2.1 := by
  unfold State.key
  cases x.job with
  | keygen c => simp
  | sign c a w B => simp only [stored_blank]; cases s.stored x.party a <;> simp
theorem named_blank (s : State κ) (x : Proc κ) : s.blank.named x = s.named x := by
  unfold State.named; cases hj : x.job <;> simp [key_blank]
theorem Proc.blank_party (x : Proc κ) : x.blank.party = x.party := rfl
theorem blank_disk {s : State κ} {k : Share κ} : k ∈ s.blank.disk ↔ ∃ k' ∈ s.disk, { k' with s1 := 0 } = k := by simp [State.blank]
theorem blanks : Blanks := by
  intro p κ ν s hI
  have hmem : ∀ {x : Proc κ}, x ∈ s.blank.procs → ∃ y ∈ s.procs, y.blank = x := fun h => mem_blank.1 h
  have hmem' : ∀ {y : Proc κ}, y ∈ s.procs → y.blank ∈ s.blank.procs := fun h => mem_blank.2 ⟨_, h, rfl⟩
  constructor
  · exact hI.data
  · exact hI.reads
  · intro n x hx
    rw [blank_get, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a, b, c, d⟩ := hI.honest n y hy
    exact ⟨a, b, fun c' a' w B e => by rw [stored_blank, Option.isSome_map]; exact c c' a' w B e, d⟩
  · intro x hx sid M hb
    obtain ⟨y, hy, rfl⟩ := hmem hx
    obtain ⟨obj, l, k, hk, a, γ, h1, h2⟩ := hI.joined y hy sid M hb
    exact ⟨obj, by rw [named_blank]; exact l, k, hk, a, γ, h1, h2⟩
  · intro job M obj key sid hl
    obtain ⟨⟨x, hx, a, b, c⟩, d, e, f, g⟩ := hI.lists job M obj key sid hl
    refine ⟨⟨x.blank, hmem' hx, a, b, c⟩, d, e, fun i hi m hm => ?_, g⟩
    obtain ⟨y, hy, y1, y2, y3⟩ := f i hi m hm
    exact ⟨y.blank, hmem' hy, y1, y2, y3⟩
  · intro x hx b hb
    obtain ⟨y, hy, rfl⟩ := hmem hx
    exact hI.listed y hy b hb
  · intro x hx b hb V hV
    obtain ⟨y, hy, rfl⟩ := hmem hx
    obtain ⟨c, d, e, h, u, f, g⟩ := hI.tested y hy b hb V hV
    refine ⟨c, d, e, h, u, f, fun i => ?_⟩
    have gi := g i
    split at gi
    · rename_i hi
      rw [if_pos hi]
      obtain ⟨m, k, hk, r⟩ := gi
      refine ⟨m, k, hk, ?_⟩
      split at r
      · rename_i hC
        rw [if_pos hC]
        obtain ⟨w, key, a, γ, u', r1, r2, r3, r4, r5, r6, r7⟩ := r
        have pe : y.blank.points i = y.points i := by simp [Proc.blank, hC]
        exact ⟨w, key, a, γ, u', r1, r2, r3, r4, r5, pe.trans r6, by rw [pe]; exact r7⟩
      · rename_i hC
        rw [if_neg hC]
        obtain ⟨y', hy', e'⟩ := r
        exact ⟨(y'.1.blank, y'.2), by rw [member_blank, hy']; rfl, e'⟩
    · rename_i hi; rw [if_neg hi]; exact gi
  · intro sid D h u d hd
    obtain ⟨x, hx, a, V, hV, b, c⟩ := hI.firsts sid D h u d hd
    exact ⟨x.blank, hmem' hx, a, V, hV, b, c⟩
  · exact hI.aux
  · intro x hx W hW rest r hr
    obtain ⟨y, hy, rfl⟩ := hmem hx
    exact hI.coins y hy W hW rest r hr
  · intro x hx c rest hc
    obtain ⟨y, hy, rfl⟩ := hmem hx
    exact hI.said y hy c rest hc
  · intro k hk
    obtain ⟨k', hk', rfl⟩ := blank_disk.1 hk
    obtain ⟨x, hx, a, b, c, W, hW, rest, V, e, f, d⟩ := hI.disk k' hk'
    exact ⟨x.blank, hmem' hx, a, b, c, W, hW, rest, V, e, f, d⟩
  · intro sid V rho t d hd
    obtain ⟨k, hk, a, b⟩ := hI.names sid V rho t d hd
    exact ⟨{ k with s1 := 0 }, blank_disk.2 ⟨k, hk, rfl⟩, a, b⟩
  · intro job sid V k hk
    obtain ⟨x, hx, a, b, W, hW, rest, c, d⟩ := hI.first job sid V k hk
    exact ⟨x.blank, hmem' hx, a, b, W, hW, rest, c, d⟩
  · intro j sid h
    rw [member_blank, Option.isSome_map]; exact hI.disclosed j sid h
end Gyre.Late
