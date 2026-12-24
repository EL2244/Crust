import Refine.Stateless.Proof.RelayStep8
/-! # The reading of a message of step 8, and the model's step 9 -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf ctOf dither signature)
open Refine.Nunatak (H sigBytes bitsAt Accepts)
open nunatak_stateless (Abort)

variable {C : Ctx} {N : Notes} {b : Book}

section Reading
variable (passes : Index → Option Index) (last : Index → Prop)
/-- The entries of a whole message of step 8. -/
inductive Read8 : List Index → Bool → List Entry → Prop
  | nil free : Read8 [] free []
  | skip {ν l free es} : ¬ (free = true ∧ passes ν ≠ none) → Read8 l (free && decide (last ν ∧ passes ν = none)) es →
      Read8 (ν :: l) free es
  | resp {ν a l free es cl} (r : Fin 5) : passes ν = some a → cl.ps = {.inl r} → Read8 l free es →
      Read8 (ν :: l) free (⟨(ν, a), cl, .resp⟩ :: es)
  | final {ν a l es cl} u m : passes ν = some a → cl.ps = respPolys → Read8 l false es →
      Read8 (ν :: l) true (⟨(ν, a), cl, .final u m⟩ :: es)
theorem Read8.empty : ∀ l, Read8 passes last l false []
  | [] => .nil _
  | _ :: l => .skip (by simp) (Read8.empty l)
def Final (e : Entry) : Prop := ∃ u m, e.test = .final u m
/-- The test of the entry reads ψ alone. -/
def RespTest (e : Entry) : Prop := (e.test = .resp ∧ ∃ r, e.claim.ps = {.inl r}) ∨ e.test = .none ∨ Final e
/-- What holds of every reading of a message of step 8. -/
def Reads8 (l : List Index) (free : Bool) (r : Reading) : Prop :=
  (∀ e ∈ r.1, passes e.i.1 = some e.i.2 ∧ RespTest e) ∧ (r.2 = none → Read8 passes last l free r.1) ∧
    ∀ pre e post, r.1 = pre ++ e :: post → Final e → Read8 passes last l free (pre ++ [e])
theorem read8_entries (l : List Index) (free : Bool) (x : Bytes) : Reads8 passes last l free (read8 passes last l free x) := by
  induction l generalizing free x with
  | nil => exact ⟨by simp [read8, close], fun _ => .nil _, by simp [read8, close]⟩
  | cons ν l ih =>
    have halt : ∀ e, Reads8 passes last (ν :: l) free (stop e) := fun e => by simp [Reads8, stop]
    cases x with
    | nil => exact halt _
    | cons kind x =>
      rw [read8]
      by_cases h0 : kind = 0
      · rw [if_pos h0]
        split_ifs with h1
        · exact halt _
        · obtain ⟨i1, i2, i3⟩ := ih (free && decide (last ν ∧ passes ν = none)) x
          exact ⟨i1, fun h => .skip h1 (i2 h), fun pre e post h hf => .skip h1 (i3 pre e post h hf)⟩
      rw [if_neg h0]
      split
      · exact halt _
      · exact halt _
      rename_i y a _ ha
      split_ifs with h1 h2 h3 h4
      · exact halt _
      · split
        · exact halt _
        split_ifs with hp
        · rcases entry_cases (ν, a) [.inl ⟨_, hp⟩] .resp _ (read8 passes last l free) with h | ⟨cl, z, c1, -, h⟩ <;> rw [h]
          · exact halt _
          obtain ⟨i1, i2, i3⟩ := ih free z
          refine ⟨List.forall_mem_cons.mpr ⟨⟨ha, .inl ⟨rfl, _, c1⟩⟩, i1⟩, fun h => .resp _ ha c1 (i2 h), fun pre e post h hf => ?_⟩
          cases pre with
          | nil => obtain ⟨u, m, hf⟩ := hf; rw [← (List.cons.inj h).1] at hf; cases hf
          | cons e' pre => rw [← (List.cons.inj h).1]; exact .resp _ ha c1 (i3 pre e post (List.cons.inj h).2 hf)
        · exact halt _
      · exact halt _
      · rcases entry_cases (ν, a) highs .none y (fun _ => stop .Malformed) with h | ⟨cl, z, c1, -, h⟩ <;> rw [h]
        · exact halt _
        refine ⟨List.forall_mem_cons.mpr ⟨⟨ha, .inr (.inl rfl)⟩, (halt _).1⟩, by simp [stop], fun pre e post h hf => ?_⟩
        cases pre with
        | nil => obtain ⟨u, m, hf⟩ := hf; rw [← (List.cons.inj h).1] at hf; cases hf
        | cons e' pre => simp [stop] at h
      · obtain rfl : free = true := by simpa using (not_or.mp h3).2
        rcases entry_cases (ν, a) highs (.final _ _) y (fun z => read8 passes last l false (z.drop 1760)) with
          h | ⟨cl, z, c1, -, h⟩ <;> rw [h]
        · exact halt _
        obtain ⟨i1, i2, i3⟩ := ih false (z.drop 1760)
        rw [highs_toFinset] at c1
        refine ⟨List.forall_mem_cons.mpr ⟨⟨ha, .inr (.inr ⟨_, _, rfl⟩)⟩, i1⟩, fun h => .final _ _ ha c1 (i2 h),
          fun pre e post h hf => ?_⟩
        cases pre with
        | nil => rw [← (List.cons.inj h).1]; exact .final _ _ ha c1 (.empty _ _ l)
        | cons e' pre => rw [← (List.cons.inj h).1]; exact .final _ _ ha c1 (i3 pre e post (List.cons.inj h).2 hf)
/-- The nonce failed, as the reading shows. -/
def Over (es : List Entry) (ν : Index) : Prop := (∃ e ∈ es, e.i.1 = ν ∧ e.test = .resp) ∨ (last ν ∧ passes ν = none)
variable {passes last} {l : List Index} {free : Bool} {es : List Entry}
theorem Read8.mem (h : Read8 passes last l free es) : ∀ e ∈ es, e.i.1 ∈ l ∧ passes e.i.1 = some e.i.2 ∧
    ((e.test = .resp ∧ ∃ r, e.claim.ps = {.inl r}) ∨ (Final e ∧ e.claim.ps = respPolys)) := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact fun e he => ⟨List.mem_cons_of_mem _ (ih e he).1, (ih e he).2⟩
  | resp r ha hc _ ih => exact List.forall_mem_cons.mpr ⟨⟨List.mem_cons_self .., ha, .inl ⟨rfl, r, hc⟩⟩,
      fun e he => ⟨List.mem_cons_of_mem _ (ih e he).1, (ih e he).2⟩⟩
  | final u m ha hc _ ih => exact List.forall_mem_cons.mpr ⟨⟨List.mem_cons_self .., ha, .inr ⟨⟨u, m, rfl⟩, hc⟩⟩,
      fun e he => ⟨List.mem_cons_of_mem _ (ih e he).1, (ih e he).2⟩⟩
theorem Read8.nodup (h : Read8 passes last l free es) (hl : l.Pairwise (· < ·)) : (es.map (·.i.1)).Nodup := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih hl.of_cons
  | resp _ _ _ h ih | final _ _ _ _ h ih =>
    refine List.nodup_cons.mpr ⟨fun x => ?_, ih hl.of_cons⟩
    obtain ⟨e, he, h1⟩ := List.mem_map.mp x
    exact absurd (List.rel_of_pairwise_cons hl (h.mem e he).1) (by simp [h1])
theorem Over.cons {ν : Index} (e : Entry) : Over passes last es ν → Over passes last (e :: es) ν :=
  Or.imp (fun ⟨x, hx, h⟩ => ⟨x, List.mem_cons_of_mem _ hx, h⟩) id
theorem Read8.lower (h : Read8 passes last l free es) (hl : l.Pairwise (· < ·)) :
    ∀ e ∈ es, Final e → free = true ∧ ∀ ν ∈ l, ν < e.i.1 → Over passes last es ν := by
  induction h with
  | nil => simp
  | skip _ _ ih =>
    intro e he hf
    obtain ⟨h1, h2⟩ := ih hl.of_cons e he hf
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1, List.forall_mem_cons.mpr ⟨fun _ => .inr h1.2, h2⟩⟩
  | resp _ _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨fun ⟨_, _, x⟩ => (by cases x), fun e he hf => ?_⟩
    obtain ⟨h1, h2⟩ := ih hl.of_cons e he hf
    exact ⟨h1, List.forall_mem_cons.mpr ⟨fun _ => .inl ⟨_, List.mem_cons_self .., rfl, rfl⟩, fun ν x y => (h2 ν x y).cons _⟩⟩
  | final _ _ _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨fun _ => ⟨rfl, List.forall_mem_cons.mpr ⟨fun x => absurd x (lt_irrefl _), fun ν x y => ?_⟩⟩,
      fun e he hf => by cases (ih hl.of_cons e he hf).1⟩
    exact absurd y (not_lt.mpr (List.rel_of_pairwise_cons hl x).le)
theorem Read8.due (h : Read8 passes last l free es) (hl : l.Pairwise (· < ·)) {ν a : Index} (hν : ν ∈ l)
    (ha : passes ν = some a) (hf : free = true) (hov : ∀ ν' ∈ l, ν' < ν → Over passes last es ν') : ∃ e ∈ es, e.i = (ν, a) := by
  induction h with
  | nil => cases hν
  | @skip ν₀ l free es h0 h ih =>
    rcases List.mem_cons.mp hν with rfl | hν
    · exact absurd ⟨hf, by simp [ha]⟩ h0
    rcases hov ν₀ (List.mem_cons_self ..) (List.rel_of_pairwise_cons hl hν) with ⟨e, he, h1, -⟩ | h1
    · exact absurd (List.rel_of_pairwise_cons hl (h.mem e he).1) (by simp [h1])
    · exact ih hl.of_cons hν (by simp [hf, h1]) fun ν' x => hov ν' (List.mem_cons_of_mem _ x)
  | @resp ν₀ a₀ l free es cl r h0 _ h ih =>
    rcases List.mem_cons.mp hν with rfl | hν
    · exact ⟨_, List.mem_cons_self .., by rw [Option.some.inj (ha.symm.trans h0)]⟩
    obtain ⟨e, he, h1⟩ := ih hl.of_cons hν hf fun ν' x y => (hov ν' (List.mem_cons_of_mem _ x) y).imp
      (fun ⟨e, he, h1, h2⟩ => (List.mem_cons.mp he).elim
        (fun z => absurd (List.rel_of_pairwise_cons hl x) (by simp [← h1, z])) fun z => ⟨e, z, h1, h2⟩) id
    exact ⟨e, List.mem_cons_of_mem _ he, h1⟩
  | @final ν₀ a₀ l es cl u m h0 _ h ih =>
    rcases List.mem_cons.mp hν with rfl | hν
    · exact ⟨_, List.mem_cons_self .., by rw [Option.some.inj (ha.symm.trans h0)]⟩
    rcases hov ν₀ (List.mem_cons_self ..) (List.rel_of_pairwise_cons hl hν) with ⟨e, he, h1, h2⟩ | h1
    · rcases List.mem_cons.mp he with rfl | he
      · cases h2
      · exact absurd (List.rel_of_pairwise_cons hl (h.mem e he).1) (by simp [h1])
    · rw [h0] at h1; cases h1.2
theorem Read8.same (h : Read8 passes last l free es) (hl : l.Pairwise (· < ·)) {e e' : Entry} (he : e ∈ es) (he' : e' ∈ es)
    (x : e.i.1 = e'.i.1) : e = e' := List.inj_on_of_nodup_map (h.nodup hl) he he' x
theorem Read8.oneFinal (h : Read8 passes last l free es) (hl : l.Pairwise (· < ·)) {e e' : Entry} (he : e ∈ es)
    (he' : e' ∈ es) (hf : Final e) (hf' : Final e') : e = e' := by
  have key : ∀ x ∈ es, ∀ y ∈ es, Final x → Final y → ¬ x.i.1 < y.i.1 := fun x hx y hy ⟨_, _, fx⟩ fy hlt => by
    rcases (h.lower hl y hy fy).2 _ (h.mem x hx).1 hlt with ⟨z, hz, h1, h2⟩ | h1
    · rw [h.same hl hz hx h1, fx] at h2; cases h2
    · rw [(h.mem x hx).2.1] at h1; cases h1.2
  exact h.same hl he he' (le_antisymm (not_lt.mp (key _ he' _ he hf' hf)) (not_lt.mp (key _ he _ he' hf hf')))
end Reading

/-! ## The model's step 9 -/

def release : Test → Option (Vec 5 (ZMod 8) × Vec 5 ℤ)
  | .final u m => some (u, fun k => (m k : ℤ) - 126)
  | _ => none
/-- The message m carries the entries es, with tags that hold. -/
structure Carries (C : Ctx) (m : Finals) (es : List Entry) : Prop where
  of : ∀ e ∈ es, ∃ τ, m e.i = some (⟨e.claim.ps, e.claim.val, τ⟩, release e.test)
  within : ∀ i, (m i).isSome → ∃ e ∈ es, e.i = i
  ok : ∀ i, ∀ x ∈ m i, C.V.ok C.S.E₂ C.S.E₁ i x.1
/-- A release gives a signature. -/
def Signs (L : Setting) (e : Entry) (u : Vec 5 (ZMod 8)) (m : Vec 5 ℕ) : Prop :=
  (∀ k, (8 : ℤ) ∣ ((L.seen e.i e.claim).resp k).val + (L.g e.i.1 k).val -
    ditherSum (update (fun j => dither (L.X e.i.1 j)) L.me u) k) ∧
  (∀ k, useHint ((L.sigAt e.i e.claim u m).h k) ((L.a.2.app (L.sigAt e.i e.claim u m).z -
    scale (L.c e.i) (scaleUp (high L.t))) k) = L.w1 e.i k) ∧ Accepts L.a L.t L.msg (L.sigAt e.i e.claim u m)
theorem tests_final (L : Setting) {e : Entry} {u m} (h : e.test = .final u m) : L.tests e =
    (e.claims L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim)).or (if Signs L e u m then none else some .Verify) := by
  rw [Setting.tests, h]
  exact congrArg _ (if_congr Iff.rfl rfl rfl)
theorem claims_final {e : Entry} {u m} (h : e.test = .final u m) {t c w1 v} :
    e.claims t c w1 v = none ↔ (∀ k, InResponseWindow (v.resp k)) ∧ ∀ k, m k < 252 := by
  simp only [Entry.claims, h]
  split_ifs with h1 h2
  · simpa using fun x => absurd h1 (by simpa using x)
  · simpa using fun _ => h2
  · simpa using ⟨by simpa using h1, by simpa using h2⟩
theorem sig_eq (T : C.Named) (m6 : Claims) (i : Item) (cl : Claim) (τ : Tag) (u : Vec 5 (ZMod 8)) (m : Vec 5 ℕ) :
    sig9 H C.a.2 C.pk C.t C.V C.S m6 i ⟨cl.ps, cl.val, τ⟩ u (fun k => (m k : ℤ) - 126) = C.L₁.sigAt i cl u m := by
  rw [Setting.sigAt, seen_eq T]; rfl
theorem accepts_one {a : Rho × Mat} {t : Vec 6 Fq} {msg : Bytes} {σ : Sig} : Accepts a t msg σ ↔
    LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 (.of a t) msg σ) True = 1 := by
  refine ⟨fun h => by rw [h]; simp, fun h => PMF.ext fun x => ?_⟩
  by_cases hx : x = True
  · rw [hx, h]; simp
  · rw [PMF.pure_apply_of_ne _ _ hx, PMF.apply_eq_zero_iff, (PMF.apply_eq_one_iff _ _).mp h]
    exact hx
theorem findSome_unique {α β : Type} {l : List α} {f : α → Option β} {x : α} {y : β} (hx : x ∈ l) (hy : f x = some y)
    (h : ∀ x' ∈ l, ∀ y', f x' = some y' → y' = y) : l.findSome? f = some y := by
  cases hf : l.findSome? f with
  | none => rw [List.findSome?_eq_none_iff.mp hf x hx] at hy; cases hy
  | some z => obtain ⟨x', hx', hz⟩ := List.exists_of_findSome?_eq_some hf; rw [h x' hx' z hz]

section Nine
variable (T : C.Named) (G : C.Good N b) {m6 : Claims} {passes : Index → Option Index}
  (hp : ∀ ν a, passes ν = some a ↔ UpTo C.S (Pass7 H C.pk C.t C.V C.S m6) (ν, a) ∧ Pass7 H C.pk C.t C.V C.S m6 (ν, a))
  {es : List Entry} (h : Read8 passes (fun ν => (ν, 1023) ∈ C.items) (C.items.map (·.1)).dedup true es)
  (hc : ∀ e ∈ es, e.claims C.L₁.t (C.L₁.c e.i) (C.L₁.w1 e.i) (C.L₁.seen e.i e.claim) = none) {m : Finals} (hm : Carries C m es)
include T G h hc hm
theorem fails9_iff (i : Item) : Fails9 C.V C.S m i ↔ ∃ e ∈ es, e.i = i ∧ e.test = .resp := by
  constructor
  · rintro ⟨x, hx, k, -, hk⟩
    obtain ⟨e, he, rfl⟩ := hm.within i (Option.isSome_of_mem hx)
    obtain ⟨τ, hy⟩ := hm.of e he
    rcases (h.mem e he).2.2 with ⟨ht, -⟩ | ⟨⟨u, w, ht⟩, -⟩
    · exact ⟨e, he, rfl, ht⟩
    · have := ((claims_final ht).mp (hc e he)).1 k
      rw [seen_eq T] at this
      rw [Option.mem_def, hy] at hx
      rw [← Option.some.inj hx] at hk
      exact absurd this hk
  · rintro ⟨e, he, rfl, ht⟩
    obtain ⟨τ, hy⟩ := hm.of e he
    rcases (h.mem e he).2.2 with ⟨-, r, hr⟩ | ⟨⟨u, w, hf⟩, -⟩
    · have := hc e he
      simp only [Entry.claims, ht, must_none, hr, Finset.mem_singleton, exists_eq_left, seen_eq T] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨_, hy, finProdFinEquiv (r, k), by rw [divNat_pair]; simp [hr], by rw [resp_apply]; exact hk⟩
    · rw [ht] at hf; cases hf
include hp
theorem lower9_iff (ν : Index) : LowerFailed C.S (Pass7 H C.pk C.t C.V C.S m6) (Fails9 C.V C.S m) ν ↔
    ∀ ν' ∈ (C.items.map (·.1)).dedup, ν' < ν → Over passes (fun ν => (ν, 1023) ∈ C.items) es ν' := by
  rw [(lays_of_valid G.valid.1).lower']
  refine forall₃_congr fun ν' _ _ => ?_
  cases ha : passes ν' with
  | none =>
    rw [failed_closed fun a x => by rw [(hp _ _).mpr x] at ha; cases ha]
    exact ⟨fun x => .inr ⟨x, ha⟩, fun x => x.elim (fun ⟨e, he, h1, _⟩ => by
      have := (h.mem e he).2.1; rw [h1, ha] at this; cases this) (·.1)⟩
  | some a =>
    rw [failed_open ((hp _ _).mp ha).1 ((hp _ _).mp ha).2, fails9_iff T G h hc hm]
    refine ⟨fun ⟨e, he, h1, h2⟩ => .inl ⟨e, he, by rw [h1], h2⟩, fun x => x.elim (fun ⟨e, he, h1, h2⟩ => ⟨e, he, ?_, h2⟩)
      fun x => by rw [ha] at x; cases x.2⟩
    have := (h.mem e he).2.1
    rw [h1, ha] at this
    exact Prod.ext h1 (Option.some.inj this).symm
theorem takes8 : Takes8 H C.pk C.t C.V C.S m6 m := by
  have Y := lays_of_valid G.valid.1
  refine fun i hu hq => ⟨fun x hx => ⟨hm.ok i x hx, ?_⟩, fun hl => ?_⟩
  · obtain ⟨e, he, rfl⟩ := hm.within i (Option.isSome_of_mem hx)
    obtain ⟨τ, hy⟩ := hm.of e he
    rcases (h.mem e he).2.2 with ⟨ht, -⟩ | ⟨⟨u, w, ht⟩, hr⟩
    · exact .inl ((fails9_iff T G h hc hm _).mpr ⟨e, he, rfl, ht⟩)
    · rw [Option.mem_def, hy] at hx
      rw [← Option.some.inj hx, ht]
      exact .inr ⟨hr, rfl⟩
  · obtain ⟨e, he, h1⟩ := h.due Y.noncesSorted (List.mem_dedup.mpr (List.mem_map_of_mem ((Y.lists _).mp hu.1)))
      ((hp i.1 i.2).mpr ⟨hu, hq⟩) rfl ((lower9_iff T G hp h hc hm _).mp hl)
    obtain ⟨τ, hy⟩ := hm.of e he
    rw [show i = e.i from h1.symm, hy]; rfl
theorem final_due {e : Entry} (he : e ∈ es) (hf : Final e) : UpTo C.S (Pass7 H C.pk C.t C.V C.S m6) e.i ∧
    Pass7 H C.pk C.t C.V C.S m6 e.i ∧ e.claim.ps = respPolys ∧ ¬ Fails9 C.V C.S m e.i ∧
    LowerFailed C.S (Pass7 H C.pk C.t C.V C.S m6) (Fails9 C.V C.S m) e.i.1 := by
  have hs := (lays_of_valid G.valid.1).noncesSorted
  obtain ⟨-, h1, h2⟩ := h.mem e he
  obtain ⟨u, w, ht⟩ := hf
  refine ⟨((hp _ _).mp h1).1, ((hp _ _).mp h1).2, h2.elim (fun x => by rw [ht] at x; cases x.1) (·.2), fun x => ?_,
    (lower9_iff T G hp h hc hm _).mpr (h.lower hs e he ⟨u, w, ht⟩).2⟩
  obtain ⟨e', he', h3, h4⟩ := (fails9_iff T G h hc hm _).mp x
  rw [h.same hs he' he (by rw [h3]), ht] at h4
  cases h4
theorem sound9_iff : Sound9 H C.a.2 C.pk C.t C.V C.S m6 m ↔ ∀ e ∈ es, ∀ u w, e.test = .final u w → Signs C.L₁ e u w := by
  constructor
  · intro hs e he u w ht
    obtain ⟨τ, hy⟩ := hm.of e he
    obtain ⟨h1, h2, h3, -, h5⟩ := final_due T G hp h hc hm he ⟨u, w, ht⟩
    rw [ht] at hy
    obtain ⟨-, -, h6, h7⟩ := hs _ _ _ _ hy h1 h2 (hm.ok _ _ hy) h3 h5
    rw [sig_eq T] at h7
    rw [Signs, seen_eq T]
    exact ⟨h6, h7.1, accepts_one.mpr h7.2⟩
  · intro hs i cl u w hx _ _ _ _ _
    obtain ⟨e, he, rfl⟩ := hm.within i (Option.isSome_of_mem hx)
    obtain ⟨τ, hy⟩ := hm.of e he
    rw [hy] at hx
    obtain ⟨rfl, hr⟩ := Prod.mk.inj (Option.some.inj hx)
    cases ht : e.test <;> rw [ht] at hr <;> cases hr
    obtain ⟨h1, h2⟩ := (claims_final ht).mp (hc e he)
    have := hs e he _ _ ht
    rw [Signs, seen_eq T] at this
    rw [seen_eq T] at h1
    dsimp only
    rw [sig_eq T]
    exact ⟨fun k => by have := h2 k; omega, h1, this.1, this.2.1, accepts_one.mp this.2.2⟩
theorem send9_eq (hs : ∀ e ∈ es, ∀ u w, e.test = .final u w → Signs C.L₁ e u w) :
    (C.items.findSome? (send9 H C.a.2 C.pk C.t C.V C.S m6 m)).map sigBytes =
      es.findSome? fun e => match e.test with | .final u w => some (sigBytes (C.L₁.sigAt e.i e.claim u w)) | _ => none := by
  have Y := lays_of_valid G.valid.1
  have at_final : ∀ e ∈ es, ∀ u w, e.test = .final u w →
      send9 H C.a.2 C.pk C.t C.V C.S m6 m e.i = some (C.L₁.sigAt e.i e.claim u w) := fun e he u w ht => by
    obtain ⟨τ, hy⟩ := hm.of e he
    obtain ⟨h1, h2, h3, h4, h5⟩ := final_due T G hp h hc hm he ⟨u, w, ht⟩
    have := (hs e he u w ht).2.2
    rw [ht] at hy
    rw [← sig_eq T m6 _ _ τ] at this ⊢
    rw [send9, hy]
    exact if_pos ⟨h1, h2, h3, h4, h5, accepts_one.mp this⟩
  have some_final : ∀ i σ, send9 H C.a.2 C.pk C.t C.V C.S m6 m i = some σ → ∃ e ∈ es, e.i = i ∧ Final e := fun i σ hσ => by
    by_cases hi : (m i).isSome
    · obtain ⟨e, he, rfl⟩ := hm.within i hi
      obtain ⟨τ, hy⟩ := hm.of e he
      rcases (h.mem e he).2.2 with ⟨ht, -⟩ | ⟨hf, -⟩
      · rw [ht] at hy; rw [send9, hy] at hσ; cases hσ
      · exact ⟨e, he, rfl, hf⟩
    · rw [send9, Option.not_isSome_iff_eq_none.mp hi] at hσ; cases hσ
  by_cases hf : ∃ e ∈ es, Final e
  · obtain ⟨e, he, u, w, ht⟩ := hf
    rw [findSome_unique ((Y.lists _).mp (final_due T G hp h hc hm he ⟨u, w, ht⟩).1.1) (at_final e he u w ht) fun i _ σ hσ => by
      obtain ⟨e', he', rfl, hf'⟩ := some_final i σ hσ
      rw [h.oneFinal Y.noncesSorted he' he hf' ⟨u, w, ht⟩, at_final e he u w ht] at hσ
      exact (Option.some.inj hσ).symm]
    refine (findSome_unique he (by rw [ht]) fun e' he' y hy => ?_).symm
    cases ht' : e'.test <;> rw [ht'] at hy <;> try cases hy
    obtain rfl := h.oneFinal Y.noncesSorted he' he ⟨_, _, ht'⟩ ⟨u, w, ht⟩
    rw [ht] at ht'
    cases ht'
    rfl
  · rw [List.findSome?_eq_none_iff.mpr fun i _ => Option.eq_none_iff_forall_ne_some.mpr fun σ hσ =>
      let ⟨e, he, _, x⟩ := some_final i σ hσ; hf ⟨e, he, x⟩]
    refine (List.findSome?_eq_none_iff.mpr fun e he => ?_).symm
    cases ht : e.test <;> try rfl
    exact absurd ⟨e, he, _, _, ht⟩ hf
theorem facts9_resp {e : Entry} (he : e ∈ es) (ht : e.test = .resp) :
    (Told.high e.i.1).fact ∈ facts9 H C.pk C.t C.V C.S m6 m :=
  ⟨e.i, by simp [Told.fact], ((hp _ _).mp (h.mem e he).2.1).1, ((hp _ _).mp (h.mem e he).2.1).2,
    (fails9_iff T G h hc hm _).mpr ⟨e, he, rfl, ht⟩⟩
end Nine

end Refine.Stateless.Code
