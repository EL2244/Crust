import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsCalls
import SeedEngine.Specified.Proof.JoinCode
/-! # The answers of the keyed function that the parties under a key ask for -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.CountWhole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SlotRuns.Proof.Hop (quiet_bind bind_quiet)
open SeedEngine.Setting (Call Has asks)
open SeedEngine.Specified (Hashing Streaming Intake taking salted stream clocked)
open SeedEngine.Specified.Proof.Join (taking_ind)
open SeedEngine.Keyed.Proof (calls_via_one)
open Joined.Proof (toNat_le)
open Joined.Proof.KeyCounts (quiet_via)
open Joined.Proof.WholeCounts (Brief isAct isStep readStep reads_asking steps_asking brief_asking quiet_fetch quiet_serve asks_has
  asks_all asking_eq hostOn_other calls_act calls_gathers)
open Joined.Proof.Label (leaves_map leaves_all leaves_mono leaves_serve_result)

section Engine
variable {E : SeedEngine.Setting} [E.Chosen] {Y : Hashing E} {K : Streaming Y} {Q : Type} {R : Q → Type} {o : Q → Bool}
  {hash : (z : Y.Raw) → Prog Q R (Y.Ans z)} {under : E.H → (l : K.short.Label) → Prog Q R (K.short.Ans l)}
omit [E.Chosen] in
theorem stream_calls (hh : ∀ z, (hash z).Calls o 0) {j l n} (hu : (under j l).Calls o n) : (stream K hash under j l).Calls o n :=
  bind_quiet hu fun _ => quiet_via hh _
theorem step_calls {X : E.Profile} {I : Intake E} (hh : ∀ z, (hash z).Calls o 0) {b : E.H → E.Use → Bool}
    (hu : ∀ j u, (under j (.inl u)).Calls o (b j u).toNat) {c s n}
    (ht : (taking X I c s).Calls (Sum.elim (fun _ => false) fun y => b y.1 y.2.2) n) :
    (SeedEngine.Specified.step X I K hash under c s).Calls o n := by
  refine calls_via_one ?_ ht
  rintro (z | ⟨j, P, u⟩)
  exacts [quiet_via hh _, (stream_calls hh (hu j u)).map]
omit [E.Chosen] in
theorem salted_quiet (hh : ∀ z, (hash z).Calls o 0) (i z s) : (salted hash i z s).Calls o 0 := by
  unfold salted
  exact .ite (quiet_bind (Prog.Calls.sample _ _) fun _ => quiet_bind (hh _) fun _ => trivial) trivial
omit [E.Chosen] in
theorem clocked_calls {t i u n} {p : Prog Q R (K.long.Raw u)} (h : Has i u.key → p.Calls o n) : (clocked K t i u p).Calls o n := by
  cases t with
  | none => trivial
  | some t =>
    simp only [clocked]
    split
    · rename_i d; exact (h d.1).map
    · trivial
theorem keeps_calls {L α : Type} {V : L → Type} (ν : (l : L) → PMF (V l)) {p : Prog (Q ⊕ L) (Two R V) α} {n : ℕ}
    (h : p.Calls (Sum.elim o fun _ => false) n) (T) : (p.serve (keeps ν) T).Calls o n := by
  refine (Prog.Calls.serve (k := 1) (fun x T => ?_) h T).mono (Nat.one_mul _).le
  rcases x with x | z
  · exact ((Prog.Calls.call _).mono (Nat.one_mul _).ge).map
  · simp only [keeps]
    split
    exacts [trivial, (Prog.Calls.sample _ _).map]
end Engine

variable {Γ : Profile} {G : Engine Γ}
theorem taking_has (J : Setup Γ G) (I c s) :
    (taking J.X I c s).Calls (Sum.elim (fun _ => false) fun y => ¬ Has y.1 y.2.2.key) 0 :=
  taking_ind J.X I (J := fun _ => True) (M := fun _ p => p.Calls _ 0) (fun _ _ _ _ _ _ => SeedEngine.Keyed.Proof.Ends.triv _) trivial
    (asks_has J c s) fun _ _ _ _ _ s' _ _ => asks_has J _ s'
theorem taking_all (J : Setup Γ G) (I c s) :
    (taking J.X I c s).Calls (Sum.elim (fun _ => false) fun _ => true) (J.stepReads * c.reads.toNat) :=
  (taking_ind J.X I (J := fun _ => True) (M := fun c p => p.Calls Sum.isRight (J.stepReads * c.reads.toNat))
    (fun _ _ _ _ _ _ => SeedEngine.Keyed.Proof.Ends.triv _) trivial (asks_all J c s) fun _ _ _ _ _ s' _ _ => asks_all J _ s').of_le
    (by rintro (_ | _) h <;> exact h)

variable {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid} {Q : Type} {R : Q → Type} {o : Q → Bool}
/-- A mark on calls of `SlotBatch.Statement.Parties`, read on the asks. -/
def onAsk {A : Mat} (w : (S.J A).Calls → Bool) : Under Z A → Bool
  | .ask x => w (.inr x)
  | _ => false
/-- The calls for time. -/
def isClock {A : Mat} : Under Z A → Bool
  | .clock .. => true
  | _ => false
section Tenant
variable {hash : (z : (Z.Y (mat kid)).Raw) → Prog Q R ((Z.Y _).Ans z)}
  {under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)}
theorem supplies_calls (hh : ∀ z, (hash z).Calls o 0) {b : kid.J.E.H → Z.Label (mat kid) → Bool}
    (hu : ∀ j l, (under j l).Calls o (b j l).toNat) {k : kid.J.E.Call → ℕ}
    (ht : ∀ c s, (taking kid.J.X (filling (Z.fill _)) c s).Calls (Sum.elim (fun _ => false) fun y => b y.1 (.inl y.2.2)) (k c))
    (salt c w) : (supplies Z kid hash under salt c w).Calls o (match c with
      | .inl (.inl c) => k c | .inl (.inr _) => 0 | .inr (i, u) => (b (kid.J.holder i) (Z.spot _ u)).toNat) := by
  obtain ⟨s, T⟩ := w
  rcases c with (c | z) | ⟨i, u⟩
  · cases c
    case fix => trivial
    case draw j => cases salt; exacts [trivial, ((salted_quiet hh ..).mono (Nat.zero_le _)).map]
    all_goals exact (step_calls hh (b := fun j u => b j (.inl u)) (fun _ _ => hu ..) (ht ..)).map
  · exact (quiet_fetch ..).map
  · exact (stream_calls hh (hu ..)).map
theorem tenant_quiet (hh : ∀ z, (hash z).Calls o 0) (hu : ∀ j l, (under j l).Calls o 0) (key x w) :
    (tenant Z H C kid hash under key x w).Calls o 0 := by
  have run (salt c w) : (supplies Z kid hash under salt c w).Calls o 0 :=
    (supplies_calls hh (b := fun _ _ => false) hu (k := fun _ => 0)
      (fun _ _ => (Prog.Calls.none _ 0).of_le (by rintro (_ | _) h <;> exact h)) salt c w).mono
      (by rcases c with (_ | _) | ⟨_, _⟩ <;> rfl)
  cases x with
  | hash z => exact (hh z).map
  | oracle z => exact (quiet_fetch ..).map
  | draw i z => exact (quiet_serve (run _) _ _).map
  | ask x => exact (quiet_serve (run _) _ _).map
  | clock i b u =>
    refine .map ?_
    cases (w.1.party i).books[b]?
    exacts [trivial, clocked_calls fun _ => stream_calls hh (hu ..)]
theorem tenant_reads {β : ℕ} (hβ : kid.J.stepReads ≤ β) (hh : ∀ z, (hash z).Calls o 0) (hu : ∀ j l, (under j l).Calls o 1) (key x)
    {w : Lodger kid} (b : Brief w.1) : (tenant Z H C kid hash under key x w).Calls o (β * (onAsk isStep x).toNat +
      2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family) * (onAsk isAct x).toNat + (isClock x).toNat) := by
  have run (salt) (y : kid.J.Calls) : ((asking H C kid key y w.1).serve (supplies Z kid hash under salt) w.2).Calls o
      (β * (isStep y).toNat + 2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family) * (isAct y).toNat) := by
    have := Prog.Calls.serve_sum (o' := o) (univ : Finset Bool) (fun a => if a then readStep kid else Sum.isRight)
      (fun a => if a then β else 1) (h := supplies Z kid hash under salt) (fun c w => (supplies_calls hh (b := fun _ _ => true) hu
        (k := fun c => kid.J.stepReads * c.reads.toNat) (fun _ _ => taking_all ..) salt c w).mono ?_) (p := asking H C kid key y w.1)
      (m := fun a => if a then (isStep y).toNat else
        2 * (G.most * #(univ : Finset (SeedEngine.Sets G.H Γ.f)) + 4 * Γ.N ^ 3 + #G.family) * (isAct y).toNat) ?_ w.2
    · exact this.mono (by simp)
    · rcases c with (c | z) | ⟨i, u⟩
      · simpa [readStep] using Nat.mul_le_mul_right _ hβ
      · exact Nat.zero_le _
      · simp [readStep]
    · rintro (_ | _) -
      exacts [reads_asking (fun _ => rfl) univ (fun _ _ _ _ => mem_univ _) y b, steps_asking y b]
  cases x with
  | hash z => exact ((hh z).mono (Nat.zero_le _)).map
  | oracle z => exact (quiet_fetch ..).map
  | draw i z => exact ((run _ (.inr (.draw i))).mono (Nat.le_add_right ..)).map
  | ask x => exact ((run _ (.inr x)).mono (Nat.le_add_right ..)).map
  | clock i n u =>
    refine .map ?_
    cases (w.1.party i).books[n]?
    exacts [trivial, clocked_calls fun _ => (stream_calls hh (hu ..)).mono (Nat.le_add_left ..)]
theorem has_keyAt (fam : ∀ B ∈ G.family, B.map kid.J.holder.toEmbedding ∈ kid.J.E.family) {books : List kid.J.Book} {i : G.H} {u : G.Sight} {l : Use G} (h : Use.Wanted books i u l) :
    Has (G := kid.J.E) (kid.J.holder i) (Z.keyAt (mat kid) l) := by
  cases l with
  | seed x U => exact fun k => h.1 ((mem_map' kid.J.holder.toEmbedding).1 k)
  | pad r g a => exact ⟨Sym2.mem_map.2 ⟨i, h.1, rfl⟩, fun d => h.2.1 ((Sym2.isDiag_map kid.J.holder.injective).1 d)⟩
  | verdict g v a => exact ⟨Sym2.mem_map.2 ⟨i, h.1, rfl⟩, fun d => h.2.1 ((Sym2.isDiag_map kid.J.holder.injective).1 d)⟩
  | mac g a b =>
    refine ⟨Sym2.mem_map.2 ⟨i, ?_, rfl⟩, fun d => h.2.1 ((Sym2.isDiag_map kid.J.holder.injective).1 d)⟩
    obtain rfl | rfl := h.1 <;> simp
  | cover _ g B => exact ⟨mem_map_of_mem _ h.1, fam B h.2.1⟩
theorem tenant_own (own : ∀ {books : List kid.J.Book} {i u l}, Use.Wanted books i u l →
      Has (G := kid.J.E) (kid.J.holder i) (Z.keyAt (mat kid) l)) (hh : ∀ z, (hash z).Calls o 0)
    (hu : ∀ j l, (under j l).Calls o (decide (¬ Has j ((Z.low _).short.keyOf l))).toNat) (key x) {w : Lodger kid} (b : Brief w.1) :
    (tenant Z H C kid hash under key x w).Calls o 0 := by
  let bad : Needs kid → Bool := Sum.elim (fun _ => false) fun y => ¬ Has (G := kid.J.E) (kid.J.holder y.1) (Z.keyAt _ y.2)
  have other {x : kid.J.Calls} (h : isAct x = false) : (Setup.hostOn (fun c => call (R := Needs.Ans kid) (.inl c)) H C kid.pk key
      (gathers kid) x w.1).Calls bad 0 :=
    hostOn_other h _ ▸ quiet_via (fun c => Prog.Calls.call_zero rfl _) _
  have ask (y : kid.J.Calls) : (asking H C kid key y w.1).Calls bad 0 := by
    obtain ⟨_, _, _, rfl⟩ | e := asking_eq (H := H) (C := C) (key := key) y w.1
    · exact other (x := .inr (.fix _ _ _)) rfl
    rw [e]
    cases h : isAct y
    · exact other h
    · exact calls_act (γ := 0) (read := gathers kid) (o := bad) (fun _ => Prog.Calls.call_zero rfl _)
        (fun st i u _ => (calls_gathers kid bad st i u).mono
        (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ k => absurd (own k.1) (of_decide_eq_true k.2))).le) h b
  have run (salt) (y : kid.J.Calls) : ((asking H C kid key y w.1).serve (supplies Z kid hash under salt) w.2).Calls o 0 :=
    (Prog.Calls.serve (k := 1) (fun c w => (supplies_calls hh hu (k := fun _ => 0) (fun _ _ => taking_has ..) salt c w).mono
      (by rcases c with (_ | _) | ⟨_, _⟩; exacts [Nat.zero_le _, Nat.zero_le _, (Nat.one_mul _).ge])) (ask y) _).mono le_rfl
  cases x with
  | hash z => exact (hh z).map
  | oracle z => exact (quiet_fetch ..).map
  | draw i z => exact (run _ _).map
  | ask x => exact (run _ _).map
  | clock i n u =>
    refine .map ?_
    cases (w.1.party i).books[n]?
    exacts [trivial, clocked_calls fun k => stream_calls hh ((hu ..).mono (le_of_eq (congrArg Bool.toNat (decide_eq_false (not_not.2 k)))))]
theorem tenant_brief (key x) {w : Lodger kid} (b : Brief w.1) : Leaves (fun r => Brief r.2.1) (tenant Z H C kid hash under key x w) := by
  cases x with
  | draw i z => exact leaves_map.2 (leaves_serve_result (brief_asking (.inr (.draw i)) b) _ _)
  | ask x => exact leaves_map.2 (leaves_serve_result (brief_asking (.inr x) b) _ _)
  | _ => exact leaves_map.2 (leaves_all (fun _ => b) _)
end Tenant

variable {under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)}
theorem lifted {L α : Type} {V : L → Type} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) :
    (p.via fun c => call (R := Two R V) (.inl c)).Calls (Sum.elim o fun _ => false) n :=
  calls_via_one (fun _ => Prog.Calls.call _) h
theorem raw_quiet {L : Type} {V : L → Type} (z : L) :
    (call (R := Two R V) (.inr z)).Calls (Sum.elim o fun _ => false) 0 := Prog.Calls.call_zero rfl _
theorem onStore_quiet (hu : ∀ j l, (under j l).Calls o 0) (key x w) : (onStore Z H C kid under key x w).Calls o 0 :=
  (keeps_calls _ (tenant_quiet raw_quiet (fun j l => lifted (hu j l)) ..) _).map
theorem onStore_reads {β : ℕ} (hβ : kid.J.stepReads ≤ β) (hu : ∀ j l, (under j l).Calls o 1) (key x) {w : Store Z kid}
    (b : Brief w.1.1) : (onStore Z H C kid under key x w).Calls o (β * (onAsk isStep x).toNat +
      2 * (G.most * Fintype.card (SeedEngine.Sets G.H Γ.f) + 4 * Γ.N ^ 3 + #G.family) * (onAsk isAct x).toNat + (isClock x).toNat) :=
  (keeps_calls _ (tenant_reads hβ raw_quiet (fun j l => lifted (hu j l)) key x b) _).map
theorem onStore_own (own : ∀ {books : List kid.J.Book} {i u l}, Use.Wanted books i u l →
      Has (G := kid.J.E) (kid.J.holder i) (Z.keyAt (mat kid) l))
    (hu : ∀ j l, (under j l).Calls o (decide (¬ Has j ((Z.low _).short.keyOf l))).toNat) (key x) {w : Store Z kid} (b : Brief w.1.1) :
    (onStore Z H C kid under key x w).Calls o 0 :=
  (keeps_calls _ (tenant_own own raw_quiet (fun j l => lifted (hu j l)) key x b) _).map
theorem onStore_brief (key x) {w : Store Z kid} (b : Brief w.1.1) :
    Leaves (fun r => Brief r.2.1.1) (onStore Z H C kid under key x w) :=
  leaves_map.2 (leaves_serve_result (tenant_brief key x b) _ _)
end ExactSeeds.SlotBatch.Joined.Specified.Proof.CountWhole
