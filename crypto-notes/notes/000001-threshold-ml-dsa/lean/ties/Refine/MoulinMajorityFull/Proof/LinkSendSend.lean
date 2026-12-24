import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.FieldFq
import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Refine.MoulinMajorityFull.Proof.QuorumLoops
import Refine.MoulinMajorityFull.Proof.Stream
import Refine.MoulinMajorityFull.Proof.WireField
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G}

theorem mem_take_mono {α : Type} {l : List α} {a b : ℕ} {x : α} (h : a ≤ b) (hx : x ∈ l.take a) : x ∈ l.take b := by
  have e : l.take a = (l.take b).take a := by rw [List.take_take, Nat.min_eq_left h]
  rw [e] at hx
  exact List.mem_of_mem_take hx
theorem rounders_dealers (j : Party G) (h : j ∈ sideParties t .Rounders) : j ∈ t.dealers := by
  simp only [sideParties, rounders_sort] at h
  rw [dealers_eq]
  rw [← take_min_len] at h
  cases t with
  | reshare S k ρ => simp only [dealersEnd, List.take_length]; exact List.mem_of_mem_take h
  | keygen ρ => exact mem_take_mono (by simp [dealersEnd]) h
  | batch S k K => exact mem_take_mono (by simp [dealersEnd]) h
theorem dealers_olds (j : Party G) (h : j ∈ t.dealers) : j ∈ t.partyList := by
  rw [dealers_eq] at h; exact List.mem_of_mem_take h
theorem dealers_of_news (h : t.receiverList ≠ []) : t.dealers = t.partyList := by
  cases t with
  | reshare S k ρ => simp [Task.dealers, Task.partyList, Task.parties]
  | keygen ρ => simp [Task.receiverList, Task.receivers] at h
  | batch S k K => simp [Task.receiverList, Task.receivers] at h

theorem dealers_signers (hb : min t.signers.card (2 * t.f + 1) = min t.parties.card (2 * t.f + 1)) (j : Party G) (h : j ∈ t.dealers) :
    j ∈ holders t true := by
  have o : t.parties.card = t.partyList.length := by simp [Task.partyList]
  rw [dealers_eq] at h
  rw [signers_sort]
  refine mem_take_mono ?_ h
  cases t with
  | reshare S k ρ => exact o.ge
  | keygen ρ => exact (dealersEnd_le _).trans o.ge
  | batch S k K => simp only [dealersEnd]; omega

theorem wider_mem (hk : ∀ j ∈ t.dealers, j ∈ holders t true) {a b : Side} (ha : a ≠ .Coordinator) (hb : b ≠ .Coordinator) (h1 : ¬ (a = .New ∧ b = .Rounders))
    (h2 : ¬ (a = .Rounders ∧ b = .New)) (h3 : (a = .New ∨ b = .New) → t.dealers = t.partyList) (j : Party G) :
    j ∈ sideParties t (widerOf a b) ↔ j ∈ sideParties t a ∨ j ∈ sideParties t b := by
  have rd := rounders_dealers (t := t) j
  have dO := dealers_olds (t := t) j
  have dk := hk j
  have kO : j ∈ holders t true → j ∈ t.partyList := fun h => List.mem_of_mem_take (signers_sort t ▸ h)
  cases a <;> cases b <;> simp_all [widerOf, sideParties] <;> tauto

theorem wider_ne_coordinator {a b : Side} (ha : a ≠ .Coordinator) (hb : b ≠ .Coordinator) : widerOf a b ≠ .Coordinator := by
  cases a <;> cases b <;> simp_all [widerOf]
theorem wider_new {a b : Side} (h : widerOf a b = .New) : a = .New ∧ b = .New := by
  cases a <;> cases b <;> simp_all [widerOf]
theorem wider_rounders {a b : Side} (ha : a ≠ .Coordinator) (hb : b ≠ .Coordinator) (h : widerOf a b = .Rounders) :
    a = .Rounders ∧ b = .Rounders := by
  cases a <;> cases b <;> simp_all [widerOf]
theorem wider_self (a : Side) : widerOf a a = a := by cases a <;> rfl

theorem fold_mem (hk : ∀ j ∈ t.dealers, j ∈ holders t true) (j : Party G) : ∀ (xs : List Side) (acc : Side), acc ≠ .Coordinator → (∀ s ∈ xs, s ≠ .Coordinator) →
    (acc = .New → ∀ s ∈ xs, s ≠ .Rounders) → (acc = .Rounders → ∀ s ∈ xs, s ≠ .New) →
    ((acc = .New ∨ .New ∈ xs) → t.dealers = t.partyList) →
    (j ∈ sideParties t (xs.foldl widerOf acc) ↔ j ∈ sideParties t acc ∨ ∃ s ∈ xs, j ∈ sideParties t s)
  | [], acc, _, _, _, _, _ => by simp
  | s :: xs, acc, ha, hs, h1, h2, h3 => by
    have hs0 : s ≠ .Coordinator := hs s (by simp)
    have hxs : ∀ s ∈ xs, s ≠ .Coordinator := fun s' h => hs s' (by simp [h])
    have k1 : widerOf acc s = .New → ∀ s' ∈ xs, s' ≠ .Rounders := fun e s' h => h1 (wider_new e).1 s' (by simp [h])
    have k2 : widerOf acc s = .Rounders → ∀ s' ∈ xs, s' ≠ .New :=
      fun e s' h => h2 (wider_rounders ha hs0 e).1 s' (by simp [h])
    have k3 : (widerOf acc s = .New ∨ .New ∈ xs) → t.dealers = t.partyList := by
      rintro (e | e)
      · exact h3 (Or.inl (wider_new e).1)
      · exact h3 (Or.inr (by simp [e]))
    have k4 : (acc = .New ∨ s = .New) → t.dealers = t.partyList := by
      rintro (e | e)
      · exact h3 (Or.inl e)
      · exact h3 (Or.inr (by simp [e]))
    rw [List.foldl_cons, fold_mem hk j xs (widerOf acc s) (wider_ne_coordinator ha hs0) hxs k1 k2 k3,
      wider_mem hk ha hs0 (fun ⟨a, b⟩ => h1 a s (by simp) b) (fun ⟨a, b⟩ => h2 a s (by simp) b) k4]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem sends_iff (ht : t.Ok) (hk : ∀ j ∈ t.dealers, j ∈ holders t true) {cs : List wire.Field} {game : List (MoulinMajority.Field G)} {n : ℕ} {kept : Bool}
    (hF : List.Forall₂ (FieldIs t n kept) cs game) (hh : ∃ c ∈ cs, c.from ≠ .Coordinator)
    (hnr : (∃ c ∈ cs, c.from = .New) → ∀ c ∈ cs, c.from ≠ .Rounders) {p : ℕ} (hp : p < (allParties t).length) :
    inSide t (sendersOf cs) p ↔ ∃ f ∈ game, (allParties t)[p] ∈ f.senders t := by
  have hfi : ∀ c ∈ cs, ∃ f, FieldIs t n kept c f := by
    clear hh hnr
    induction hF with
    | nil => simp
    | cons h _ ih => intro c hc; rcases List.mem_cons.1 hc with rfl | hc; exacts [⟨_, h⟩, ih c hc]
  have hsend : (∃ f ∈ game, (allParties t)[p] ∈ f.senders t) ↔ ∃ c ∈ cs, (allParties t)[p] ∈ sideParties t c.from := by
    clear hh hnr hfi
    induction hF with
    | nil => simp
    | cons h _ ih => simp only [List.mem_cons, exists_eq_or_imp]; rw [← h.1, ih]
  set L := (cs.filter (·.from ≠ .Coordinator)).map (·.from) with hLdef
  have memL (s : Side) : s ∈ L ↔ ∃ c ∈ cs, c.from ≠ .Coordinator ∧ c.from = s := by
    simp only [hLdef, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨hc, hh⟩, rfl⟩; exact ⟨c, hc, hh, rfl⟩
    · rintro ⟨c, hc, hh, rfl⟩; exact ⟨c, ⟨hc, hh⟩, rfl⟩
  have hL : (∃ c ∈ cs, (allParties t)[p] ∈ sideParties t c.from) ↔ ∃ s ∈ L, (allParties t)[p] ∈ sideParties t s := by
    constructor
    · rintro ⟨c, hc, hm⟩
      have hh : c.from ≠ .Coordinator := fun e => by rw [e] at hm; simp [sideParties] at hm
      exact ⟨c.from, (memL _).2 ⟨c, hc, hh, rfl⟩, hm⟩
    · rintro ⟨s, hs, hm⟩
      obtain ⟨c, hc, -, rfl⟩ := (memL s).1 hs
      exact ⟨c, hc, hm⟩
  obtain ⟨x, xs, hx⟩ : ∃ x xs, L = x :: xs := by
    obtain ⟨c, hc, hh⟩ := hh
    cases e : L with
    | nil => exact absurd (e ▸ (memL c.from).2 ⟨c, hc, hh, rfl⟩) (by simp)
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hsd : sendersOf cs = xs.foldl widerOf x := by
    unfold sendersOf
    rw [← hLdef, hx, List.headD_cons, List.foldl_cons, wider_self]
  have nohub : ∀ s ∈ L, s ≠ .Coordinator := fun s hs => by obtain ⟨c, -, hh, rfl⟩ := (memL s).1 hs; exact hh
  have newL : .New ∈ L → t.dealers = t.partyList := by
    intro hn
    obtain ⟨c, hc, -, e⟩ := (memL _).1 hn
    obtain ⟨f, hf⟩ := hfi c hc
    refine dealers_of_news fun h0 => ?_
    have : t.receivers = ∅ := Finset.card_eq_zero.1 (by rw [← news_length, h0]; rfl)
    exact hf.2.1 this |>.1 e
  have nr : .New ∈ L → .Rounders ∉ L := by
    intro hn hr
    obtain ⟨c, hc, -, e⟩ := (memL _).1 hn
    obtain ⟨c', hc', -, e'⟩ := (memL _).1 hr
    exact hnr ⟨c, hc, e⟩ c' hc' e'
  rw [inSide_iff ht _ hp, hsend, hL, hsd, fold_mem hk _ xs x (nohub x (by simp [hx])) (fun s hs => nohub s (by simp [hx, hs]))
    (fun e s hs e' => nr (by simp [hx, e]) (by simp [hx, ← e', hs]))
    (fun e s hs e' => nr (by simp [hx, ← e', hs]) (by simp [hx, e]))
    (fun e => newL (by rcases e with e | e <;> simp [hx, e]))]
  simp [hx]

theorem places_senders_iff (ht : t.Ok) {c : Quorum} (hc : QuorumIs c t) (hs : Small t) {cs : List wire.Field}
    {game : List (MoulinMajority.Field G)} {n : ℕ} {kept : Bool} (hF : List.Forall₂ (FieldIs t n kept) cs game)
    (hh : ∃ c ∈ cs, c.from ≠ .Coordinator) (hnr : (∃ c ∈ cs, c.from = .New) → ∀ c ∈ cs, c.from ≠ .Rounders)
    {r : core.ops.range.Range Usize} (hr : c.places (sendersOf cs) = .ok r) {p : ℕ} (hp : p < (allParties t).length) :
    (r.start.val ≤ p ∧ p < r.end.val) ↔ ∃ f ∈ game, (allParties t)[p] ∈ f.senders t := by
  obtain ⟨r', hr', h1, h2⟩ := spec_imp_exists (quorum_places_spec hc hs (sendersOf cs))
  rw [hr] at hr'
  have e : r = r' := by simpa using hr'
  subst e
  rw [h1, h2, ← sends_iff ht (dealers_signers hc.base) hF hh hnr hp]; rfl
end Refine.MoulinMajorityFull
