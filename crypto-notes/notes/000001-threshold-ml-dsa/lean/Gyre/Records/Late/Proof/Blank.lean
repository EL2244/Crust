import Gyre.Records.Late.Proof.Keep
import Gyre.Records.Late.Proof.Sum
/-! # The invariant reads the blank state alone -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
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
theorem share_line_blank (s : State κ) (i : Party p) (a : Option κ.Digest) :
    (a.bind (s.blank.stored i)).map (·.line) = (a.bind (s.stored i)).map (·.line) := by
  cases a with
  | none => rfl
  | some a => simp only [Option.bind_some, stored_blank, Option.map_map]; rfl
theorem gift_blank (s : State κ) (i : Party p) (sid V : κ.Digest) : s.blank.gift i sid V = (s.gift i sid V).map fun _ => [] := by
  unfold State.gift; simp only [State.blank]; rw [List.find?_map, Option.map_map, Option.map_map]; rfl
theorem Proc.blank_party (x : Proc κ) : x.blank.party = x.party := rfl
theorem blank_disk {s : State κ} {k : Share κ} : k ∈ s.blank.disk ↔ ∃ k' ∈ s.disk, { k' with s1 := 0 } = k := by simp [State.blank]
theorem blank_gifts {s : State κ} {y} : y ∈ s.blank.gifts ↔ ∃ y' ∈ s.gifts, (y'.1, []) = y := by simp only [State.blank, List.mem_map]
theorem Inv.blank {ν : Fin p.procs → κ.Digest} {s : State κ} (hI : Inv ν s) : Inv ν s.blank := by
  have hmem : ∀ {x : Proc κ}, x ∈ s.blank.procs → ∃ y ∈ s.procs, y.blank = x := fun h => mem_blank.1 h
  have hmem' : ∀ {y : Proc κ}, y ∈ s.procs → y.blank ∈ s.blank.procs := fun h => mem_blank.2 ⟨_, h, rfl⟩
  constructor
  · exact hI.data
  · exact hI.reads
  · intro n x hx
    rw [blank_get, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a, b, c, d⟩ := hI.honest n y hy
    exact ⟨a, b, by rw [share_line_blank]; exact c, d⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hmem hx
    exact hI.sound y hy
  · intro x hx sid M hb
    obtain ⟨y, hy, rfl⟩ := hmem hx
    obtain ⟨obj, l, k, hk, a, γ, h1, h2⟩ := hI.joined y hy sid M hb
    exact ⟨obj, l, k, hk, a, γ, h1, h2⟩
  · intro job M obj key sid hl
    obtain ⟨⟨x, hx, a, b, c⟩, d, e, e', f, g⟩ := hI.lists job M obj key sid hl
    refine ⟨⟨x.blank, hmem' hx, a, b, c⟩, d, e, e', fun i hi m hm => ?_, g⟩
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
        obtain ⟨w, key, a, γ, u', r1, r2, r3, r4, r5, r6, r0, r7⟩ := r
        have pe : y.blank.points i = y.points i := by simp [Proc.blank, hC]
        exact ⟨w, key, a, γ, u', r1, r2, r3, r4, r5, pe.trans r6, r0, by rw [pe]; exact r7⟩
      · rename_i hC
        rw [if_neg hC]
        obtain ⟨y', hy', e'⟩ := r
        exact ⟨(y'.1.blank, y'.2), by rw [member_blank, hy']; rfl, e'⟩
    · rename_i hi; rw [if_neg hi]; exact gi
  · intro sid c' m D h u d hd
    obtain ⟨x, hx, a, V, hV, b, c⟩ := hI.firsts sid c' m D h u d hd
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
    obtain ⟨a, b, c⟩ := hI.disk k' hk'
    refine ⟨a, b, ?_⟩
    dsimp only
    split at c
    · obtain ⟨d, x, hx, e⟩ := c
      exact ⟨d, x.blank, hmem' hx, e⟩
    · obtain ⟨d, x, hx, e₁, e₂, e₃, e₄, e₅⟩ := c
      exact ⟨d, x.blank, hmem' hx, e₁, e₂, e₃, by rw [gift_blank, Option.isSome_map]; exact e₄, e₅⟩
  · intro sid V rho t d hd
    obtain ⟨k, hk, a, b⟩ := hI.names sid V rho t d hd
    exact ⟨{ k with s1 := 0 }, blank_disk.2 ⟨k, hk, rfl⟩, a, b⟩
  · intro k hk
    obtain ⟨x, hx, a⟩ := hI.first k hk
    exact ⟨x.blank, hmem' hx, a⟩
  · intro y hy
    obtain ⟨y', hy', rfl⟩ := blank_gifts.1 hy
    obtain ⟨x, hx, a⟩ := hI.gifts y' hy'
    exact ⟨x.blank, hmem' hx, a⟩
  · intro i sid h
    obtain ⟨j, x, hx, e⟩ := hI.disclosed i sid h
    exact ⟨j, (x.1.blank, x.2), by rw [member_blank, hx]; rfl, e⟩
theorem blanks : Blanks := fun _ _ _ _ hI => hI.blank
end Gyre.Records.Late
