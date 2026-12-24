import Refine.MoulinMajorityFull.Proof.PartyRefStart
import Refine.MoulinMajorityFull.Proof.PartyRuns
import Refine.MoulinMajorityFull.Proof.PartySoundCarried
open Common _root_.Rust MoulinMajority
open moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Classical
namespace SoundStarts

theorem task_exists (hw : System.Platform.numBits = 64) {dd : Bytes} {tk : Asked} (h : taskIn dd = some tk) :
    ∃ tt : task.Task, Parts.TaskIs dd tt ∧ asked tt = tk := by
  have hlen : dd.length ≤ Usize.max := by
    obtain ⟨hf, e⟩ := taskIn_eq_some.1 h
    have := Asked.short hf; have := SoundCarried.usize_max_big hw; rw [← e]; omega
  let s : Slice U8 := alloc.vec.Vec.deref (alloc.vec.Vec.from (unbytes dd) (by simpa [unbytes] using hlen))
  have hs : bytes s.val = dd := by simp [s, alloc.vec.Vec.deref, alloc.vec.Vec.from_val]
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (task_read_spec s)
  rw [hs, h] at ho
  obtain ⟨tt, rfl, htt⟩ := Option.map_eq_some_iff.1 ho
  exact ⟨tt, ⟨s, hs, eo⟩, htt⟩

theorem run_eq (X : MoulinMajority.Rust.Ext) {dq : DutyQ batch.Ready signing.Signing} {d : runs.Duty} (h : Parts.DutyIs X dq d)
    (l : Line) : Parts.run X dq l = Parts.mapRun (@host.ChainDone.runOn X d) l := by
  have ex : ∃ d', Parts.DutyIs X dq d' := ⟨d, h⟩
  unfold Parts.run
  rw [dif_pos ex, Ref.dutyIs_functional ex.choose_spec h]

variable {D B : Type}
theorem admit_parts {rd : AdmitReads} {X : Tables} {q : PartyQ D B ApprovalsQ} {tk : Asked} {new : Bool} {place : ℕ}
    {need : NeedQ} (h : q.admit rd X tk new = some (place, need, true)) :
    q.needOf X tk new = some need ∧ ∃ x, q.partyFits X tk need = some x ∧ placeIn tk new x.2.1 = some place ∧
      framed tk x.1 = true ∧ q.passes rd X tk new x.1 x.2.2 = true := by
  unfold PartyQ.admit at h
  obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨pl, hpl, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next hf =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, hp⟩ := h
    exact ⟨hn, x, hx, hpl, hf, hp⟩
  · cases h

theorem passes_committee {rd : AdmitReads} {X : Tables} {q : PartyQ D B ApprovalsQ} {tk : Asked} {new : Bool} {r : Bytes}
    {fits : Bool} (h : q.passes rd X tk new r fits = true) : tk.committee = X.hashed "cohort" [r] ∧ fits = true := by
  unfold PartyQ.passes at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.1.1.1.1⟩
theorem needOf_key {X : Tables} {q : PartyQ D B ApprovalsQ} {tk : Asked} {new : Bool} {r : Bytes}
    (h : q.needOf X tk new = some (.key r)) : r = q.committee ∧ tk.kind.val = 1 ∧ new = false := by
  unfold PartyQ.needOf at h
  split at h
  · cases h; exact ⟨rfl, by assumption, rfl⟩
  all_goals simp [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h

theorem sized_of {G : Setup} {X : Tables} {ws : Wires G} (hws : ∀ x ∈ ws.committees, x.2.2 = X.hashed "cohort" [x.2.1])
    (hrecs : ∀ e ∈ ws.stored, e.2.1.length = 64) : Sized ws :=
  ⟨fun x hx => by rw [hws x hx]; simp [Tables.hashed], hrecs⟩

theorem laid_mine {G : Setup} {X : Tables} {ws : Wires G} {r : Bytes} {ρ : ℕ}
    (hws : ∀ x ∈ ws.committees, x.2.2 = X.hashed "cohort" [x.2.1] ∧ Laid G x.1 x.2.1)
    (hapart : ∀ x ∈ ws.committees, ∀ x' ∈ ws.committees, x.2.2 = x'.2.2 → x = x') (hmine : ∃ x ∈ ws.committees, x.2.1 = r)
    (hhome : homeIn ws (X.hashed "cohort" [r]) = some ρ) : Laid G ρ r := by
  obtain ⟨x, hx, rfl⟩ := hmine
  obtain ⟨x', hf, rfl⟩ := Option.map_eq_some_iff.1 hhome
  have hx' : x' ∈ ws.committees := List.mem_of_find?_eq_some hf
  have e : x'.2.2 = X.hashed "cohort" [x.2.1] := by simpa using List.find?_some hf
  have := hapart x hx x' hx' ((hws x hx).1.trans e.symm)
  subst this
  exact (hws x hx).2

theorem place_lt {G : Setup} (hG : G.Ok) {t : MoulinMajority.Task G} {place : ℕ} {j : Party G} (hpl : (t.partyList ++ t.receiverList)[place]? = some j)
    (hold : t.parties ⊆ G.members t.committee) : place < 2 ^ 64 := by
  have h1 := (List.getElem?_eq_some_iff.1 hpl).1
  have ho : t.partyList.length ≤ 128 := by
    rw [Task.partyList, Finset.length_sort]
    exact (Finset.card_le_card hold).trans (Linking.Keep.card_on hG _)
  have hn : t.receiverList.length ≤ 128 := by
    rw [Task.receiverList, Finset.length_sort]
    cases t with
    | keygen ρ => simp [Task.receivers]
    | batch S key n => simp [Task.receivers]
    | reshare S key ρ => exact Linking.Keep.card_on hG ρ
  rw [List.length_append] at h1
  omega

theorem partyOf_pos {d key : Bytes} {s : ℕ} (h : partyOf d key = some s) : 1 ≤ s := by
  unfold partyOf at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
  omega

theorem committeeN_of_head {v : key_share.Committee} {f n : ℕ} (h : CommitteeHead v f n) : committeeSize (bytes v.val) = n := by
  obtain ⟨a, b, ha, hb, -, -, hbn⟩ := h
  unfold committeeSize
  rw [List.getD_eq_getElem?_getD]
  simp only [bytes, List.getElem?_map, hb, Option.map_some, Option.getD_some, Rust.byte_val, hbn]

theorem strict_range {f : ℕ → ℕ} {n : ℕ} (hmono : ∀ a b, a < b → b < n → f a < f b) (hlo : ∀ k < n, 1 ≤ f k)
    (hhi : ∀ k < n, f k ≤ n) : ∀ k < n, f k = k + 1 := by
  have low : ∀ k < n, k + 1 ≤ f k := by
    intro k
    induction k with
    | zero => intro hk; exact hlo 0 hk
    | succ k ih => intro hk; have := ih (by omega); have := hmono k (k + 1) (by omega) hk; omega
  have up : ∀ m k, k + m + 1 = n → f k ≤ k + 1 := by
    intro m
    induction m with
    | zero => intro k hk; have := hhi k (by omega); omega
    | succ m ih => intro k hk; have := ih (k + 1) (by omega); have := hmono k (k + 1) (by omega) (by omega); omega
  intro k hk
  have := low k hk
  have := up (n - k - 1) k (by omega)
  omega

theorem points_seq {G : Setup} (hG : G.Ok) (hgap : Gapless G) (ρ : ℕ) :
    ∀ k (h : k < ((G.members ρ).sort (· ≤ ·)).length), G.point ((G.members ρ).sort (· ≤ ·))[k] = k + 1 := by
  set L := (G.members ρ).sort (· ≤ ·) with hL
  have hmem : ∀ k (h : k < L.length), L[k] ∈ G.members ρ := fun k h => (Finset.mem_sort _).1 (List.getElem_mem h)
  have hlen : L.length = (G.members ρ).card := Finset.length_sort _
  let f : ℕ → ℕ := fun k => if h : k < L.length then G.point L[k] else 0
  have hf : ∀ k (h : k < L.length), f k = G.point L[k] := fun k h => by simp [f, h]
  have key := strict_range (f := f) (n := L.length)
    (fun a b hab hb => by
      rw [hf a (hab.trans hb), hf b hb]
      have hs := (Finset.sortedLT_sort (G.members ρ)).pairwise
      have : L[a] < L[b] := List.pairwise_iff_getElem.1 hs a b (hab.trans hb) hb hab
      exact (hG.2 ρ).1 (hmem a (hab.trans hb)) (hmem b hb) this)
    (fun k hk => by rw [hf k hk]; exact (hG.1 _).1)
    (fun k hk => by
      rw [hf k hk, hlen]
      have hh : G.committee L[k] = ρ := by have := hmem k hk; simp only [Setup.members] at this; exact (Finset.mem_filter.1 this).2
      have := hgap L[k]; rw [hh] at this; exact this)
  intro k h
  rw [← hf k h]; exact key k h
end SoundStarts
end Refine.MoulinMajorityFull
