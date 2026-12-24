import Refine.Stateless.Proof.RelayEight
/-! # Step 8 of the relay -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf ctOf dither signature)
open Refine.Nunatak (H sigBytes bitsAt Accepts)
open nunatak_stateless (Abort)

variable {C : Ctx} {N : Notes} {b : Book}

/-! ## An honest sender's claims -/

/-- The claim that the evaluator of L shows on the polynomials ps. -/
def shownBy (L : Setting) (i : Item) (ps : List Sessions.Poly) : Claim :=
  claimOn ps (L.part L.other i) (ps.map fun p => L.dealt i p + ∑ k, (L.c i k : Fq) • L.U p k).sum
theorem shows_eq (L : Setting) (i : Item) (ps : List Sessions.Poly) : L.shows i ps =
    claimBytes ps (L.part L.other i) (ps.map fun p => L.dealt i p + ∑ k, (L.c i k : Fq) • L.U p k).sum := rfl
theorem shown_val (P : Party) (i : Item) (ps : List Sessions.Poly) :
    (shownBy (C.L P) i ps).val = (claimOf C.V P (C.S.other P) i ps.toFinset).val := claimOn_val ..
theorem seen_true (V : Values) (P W : Party) (i : Item) {ps : Finset Sessions.Poly} {cl : Claim}
    (h : cl.val = (claimOf V P W i ps).val) {r : Sessions.Poly} (hr : r ∈ ps) : seen V W i cl r = V.total i r := by
  rw [seen, h]; simp only [claimOf, if_pos hr, sub_add_cancel]
theorem low6_send6 {V : Values} {S : Session} {i : Item} (h : S.Lists i) : low6 V S (send6 V S) i = (V.total i).low := by
  rw [low6, send6, if_pos h, Option.elim_some]
  exact low_congr fun r => seen_true V _ _ i rfl (by simp [lowPolys])
/-- The entries of the honest E₁'s message on one attempt. -/
def ents7 (C : Ctx) (m : Claims) (i : Item) : List Entry :=
  if UpTo C.S (Pass7 H C.pk C.t C.V C.S m) i then
    if Pass7 H C.pk C.t C.V C.S m i then [⟨i, shownBy C.L₁ i lows, .pass⟩, ⟨i, shownBy C.L₁ i highs, .none⟩] else
    (firstLow (low6 C.V C.S m i)).elim [⟨i, shownBy C.L₁ i lows, .low⟩] fun r => [⟨i, shownBy C.L₁ i [.inr r], .window⟩]
  else []
theorem read7_honest (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (m : Claims) (l pre : List Item) (o : List Index)
    (e : pre ++ l = C.items) (ho : ∀ ν, ν ∈ o ↔ ∃ j ∈ pre, j.1 = ν ∧ Pass7 H C.pk C.t C.V C.S m j) :
    read7 l o (l.flatMap (piece7 C.a C.t C.J C.n C.p (send7 H C.pk C.t C.V C.S m))) = (l.flatMap (ents7 C m), none) := by
  induction l generalizing pre o with
  | nil => simp [read7, close]
  | cons i l ih =>
    have hu := (lays_of_valid G.valid.1).upTo (O := Pass7 H C.pk C.t C.V C.S m) e
    have ih' := fun o => ih (pre ++ [i]) o (by simpa using e)
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← ho] at ih'
    rw [List.flatMap_cons, List.flatMap_cons, ents7]
    by_cases hi : i.1 ∈ o
    · have hn : ¬ UpTo C.S (Pass7 H C.pk C.t C.V C.S m) i := fun x => by
        obtain ⟨j, hj, h1, h2⟩ := (ho _).mp hi; exact hu.mp x j hj h1 h2
      rw [if_neg hn, piece7, send7, if_neg hn, read7_skip hi]
      exact ih' o fun ν => ⟨.inl, fun x => x.elim id fun y => y.1 ▸ hi⟩
    · have hu' := hu.mpr fun j hj h1 h2 => hi ((ho _).mpr ⟨j, hj, h1, h2⟩)
      rw [if_pos hu', piece7_send7 T G h m hu']
      by_cases hp : Pass7 H C.pk C.t C.V C.S m i
      · rw [if_pos hp, if_pos hp, List.cons_append, List.append_assoc, shows_eq, shows_eq, read7_pass hi,
          ih' (i.1 :: o) fun ν => by simp [hp, or_comm, eq_comm]]
        rfl
      · rw [if_neg hp, if_neg hp]
        cases firstLow (low6 C.V C.S m i) with
        | none =>
          rw [Option.elim_none, Option.elim_none, List.cons_append, shows_eq, read7_low hi, ih' o fun ν => by simp [hp]]
          rfl
        | some r =>
          rw [Option.elim_some, Option.elim_some, List.cons_append, List.cons_append, shows_eq, read7_window hi,
            ih' o fun ν => by simp [hp]]
          rfl
theorem filter_flatMap {l : List Item} (hn : l.Nodup) {f : Item → List Entry} (hf : ∀ i, ∀ e ∈ f i, e.i = i) (i : Item) :
    (l.flatMap f).filter (·.i = i) = if i ∈ l then f i else [] := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, List.filter_append, ih hn.2]
    by_cases e : j = i
    · subst e
      rw [List.filter_eq_self.mpr fun x hx => by simpa using hf _ x hx, if_neg hn.1, if_pos (List.mem_cons_self ..),
        List.append_nil]
    · rw [List.filter_eq_nil_iff.mpr fun x hx => by simpa [hf _ x hx] using e]
      simp [Ne.symm e]
theorem ents7_item (m : Claims) (i : Item) : ∀ e ∈ ents7 C m i, e.i = i := by
  unfold ents7
  split_ifs
  · simp
  · cases firstLow (low6 C.V C.S m i) <;> simp
  · simp
theorem on_shown (L : Setting) (i : Item) (ps : List Sessions.Poly) : On (shownBy L i ps) ps.toFinset :=
  ⟨rfl, fun _ hr => if_neg (by simpa using hr)⟩
theorem alike_honest (G : C.Good N b) (m : Claims) :
    Alike (send7 H C.pk C.t C.V C.S m) (claimsOf (C.items.flatMap (ents7 C m))) := by
  intro i
  have hf := filter_flatMap (listed_nodup G.valid.1) (ents7_item (C := C) m) i
  by_cases hu : UpTo C.S (Pass7 H C.pk C.t C.V C.S m) i
  · rw [if_pos ((lists_iff G.valid.1).1 hu.1), ents7, if_pos hu] at hf
    rw [send7, if_pos hu]
    by_cases hp : Pass7 H C.pk C.t C.V C.S m i
    · rw [if_pos hp] at hf
      rw [if_pos hp, claimsOf_pair hf (lows_toFinset ▸ on_shown ..) (highs_toFinset ▸ on_shown ..), shown_val, shown_val,
        other_E₁, lows_toFinset, highs_toFinset]
      refine congrArg some (Prod.ext rfl (funext fun r => ?_))
      cases r <;> simp [claimOf, lowPolys, respPolys]
    · rw [if_neg hp] at hf
      rw [if_neg hp]
      cases hv : firstLow (low6 C.V C.S m i) <;> rw [hv] at hf
      · rw [claimsOf_single hf, Option.map_some, Option.map_some, shown_val, other_E₁, lows_toFinset]
        exact congrArg some (Prod.ext lows_toFinset.symm rfl)
      · rw [claimsOf_single hf, Option.map_some, Option.map_some, shown_val, other_E₁]
        rfl
  · rw [ents7, if_neg hu, ite_self] at hf
    rw [send7, if_neg hu, claimsOf_nil hf]
theorem tests_honest (T : C.Named) {i : Item} : ∀ e ∈ ents7 C (send6 C.V C.S) i, C.L₂.tests e = none := by
  have sees : ∀ ps r, r ∈ ps → C.L₂.seen i (shownBy C.L₁ i ps) r = C.V.total i r := fun ps r hr => by
    rw [seen_eq T]; exact seen_true _ C.S.E₁ _ i (by rw [shown_val, other_E₁]) (List.mem_toFinset.mpr hr)
  have low : (C.L₂.seen i (shownBy C.L₁ i lows)).low = (C.V.total i).low :=
    low_congr fun r => sees _ _ ((mem_lows _).mpr (by simp [lowPolys]))
  unfold ents7
  split_ifs with hu hp
  · rw [Pass7, low6_send6 hu.1] at hp
    simp only [List.forall_mem_cons, Setting.tests, Entry.claims, Option.or_none, must_none, low, List.not_mem_nil]
    exact ⟨hp, by simp⟩
  · rw [Pass7] at hp
    rw [low6_send6 hu.1] at hp ⊢
    cases hv : firstLow (C.V.total i).low with
    | none =>
      simp only [Option.elim_none, List.forall_mem_singleton, Setting.tests, Entry.claims, Option.or_none, must_none, low]
      exact hp
    | some r =>
      simp only [Option.elim_some, List.forall_mem_singleton, Setting.tests, Entry.claims, Option.or_none, must_none]
      obtain ⟨k, hk⟩ := firstLow_some hv
      exact ⟨.inr r, by simp [shownBy, claimOn], k, by rw [sees _ _ (List.mem_singleton_self _)]; rwa [low_apply] at hk⟩
  · simp

/-! ## A corrupt sender's claims -/

theorem found_eq (T : C.Named) (G : C.Good N b) {W : Party} {shown : Claims} {e : Entry} (hi : e.i ∈ C.items)
    {r : Sessions.Poly} (h : (shown e.i).elim 0 (·.val) r = C.V.part C.J e.i r) :
    foundAt (a := C.a) (s := C.s) (J := C.J) (n := C.n) N C.p W shown e r = (C.L W).seen e.i e.claim r := by
  have hc : chalAt C.a C.t C.p e.i = (C.L W).c e.i := by rw [chalAt, G.w1 _ hi]; rfl
  rw [foundAt, Setting.seen, Setting.own, G.g _ hi, add_right_comm, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = C.J
  · rw [if_pos hj, h, hj]; rfl
  · rw [if_neg hj, partOf, hc, ← (T.piecesNamed _ _ j hj).1, ← (T.piecesNamed _ _ j hj).2, ← T.keyNamed j hj]; rfl
theorem claims_low {e : Entry} (h : LowTest e) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) {v w : Polys}
    (hv : ∀ r, v (.inr r) = w (.inr r)) : e.claims t c w1 v = e.claims t c w1 w := by
  have hw : ∀ r, (∃ p ∈ ({.inr r} : Finset Sessions.Poly), ∃ k, ¬ InLowWindow (v p k)) =
      ∃ p ∈ ({.inr r} : Finset Sessions.Poly), ∃ k, ¬ InLowWindow (w p k) := fun r => by
    simp only [Finset.mem_singleton, exists_eq_left, hv]
  unfold Entry.claims
  rcases h with ⟨h, r, hr⟩ | h | h | h <;> rw [h] <;> dsimp only
  · rw [hr]; congr 1; exact hw r
  · rw [low_congr hv]
  · rw [low_congr hv]
theorem tests_low (L : Setting) {e : Entry} (h : LowTest e) :
    L.tests e = e.claims L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim) := by
  rcases h with ⟨h, -⟩ | h | h | h <;> simp only [Setting.tests, h, Option.or_none]

/-! ## Step 8 -/

/-- The message of step 7 that the model reads. -/
def sevenOf (C : Ctx) (es : List Entry) : Claims :=
  if C.S.E₁ = C.J then claimsOf es else send7 H C.pk C.t C.V C.S (send6 C.V C.S)
/-- x is a message of step 7 that the honest E₂ can hear. -/
def Heard7 (C : Ctx) (x : Bytes) : Prop :=
  C.S.E₁ ≠ C.J → x = bytes7 C.a C.t C.J C.n C.p (send7 H C.pk C.t C.V C.S (send6 C.V C.S))
theorem Heard7.read (T : C.Named) (G : C.Good N b) {x : Bytes} (hx : Heard7 C x) (h : C.S.E₁ ≠ C.J) :
    read7 C.items [] x = (C.items.flatMap (ents7 C (send6 C.V C.S)), none) :=
  hx h ▸ read7_honest T G h _ _ [] [] rfl (by simp)
theorem judge7 (T : C.Named) (G : C.Good N b) (h : C.S.E₂ ≠ C.J) {x : Bytes} (hx : Heard7 C x) :
    sem C.host (judge C.a C.t C.J C.n C.p C.S.E₂ (read7 C.items [] x) (send6 C.V C.S) fun _ => pure ()) N b =
      pure ((match C.L₂.refusal (read7 C.items [] x) with | none => .ok () | some e => .error (some e), N), b) :=
  judge_plain G h (.inr rfl) _ _ (fun e he => ((read7_entries _ _ _).1 e he).1) fun e he _ => by
    obtain ⟨hi, hl⟩ := (read7_entries _ _ _).1 e he
    rw [other_E₂ G.valid.1]
    split_ifs with hJ
    · rw [tests_low _ hl, chalAt, G.w1 _ hi]
      refine claims_low hl _ _ _ fun r => found_eq T G hi ?_
      rw [send6, if_pos ((lists_iff G.valid.1).2 hi), Option.elim_some, hJ]
      exact if_pos (by simp [lowPolys])
    · rw [hx.read T G hJ] at he
      obtain ⟨i, -, he⟩ := List.mem_flatMap.mp he
      exact (tests_honest T e he).symm
theorem seven_read (T : C.Named) (G : C.Good N b) {x : Bytes} (hx : Heard7 C x)
    (hr : C.L₂.refusal (read7 C.items [] x) = none) : Read7 C.items [] (read7 C.items [] x).1 ∧
      Alike (sevenOf C (read7 C.items [] x).1) (claimsOf (read7 C.items [] x).1) ∧
      Takes7 H C.pk C.t C.V C.S (sevenOf C (read7 C.items [] x).1) := by
  obtain ⟨h2, hh⟩ := refusal_none hr
  have hR := (read7_entries _ _ _).2 h2
  have ha : Alike (sevenOf C (read7 C.items [] x).1) (claimsOf (read7 C.items [] x).1) := by
    unfold sevenOf
    split_ifs with hJ
    · exact fun _ => rfl
    · rw [hx.read T G hJ]; exact alike_honest G _
  refine ⟨hR, ha, takes7 T G hR (fun e he => (hh e he).2) ha ?_⟩
  unfold sevenOf
  split_ifs with hJ
  · exact claims_ok G hR fun e he => (hh e he).1
  · intro i cl hc
    rw [send7] at hc
    by_cases hu : UpTo C.S (Pass7 H C.pk C.t C.V C.S (send6 C.V C.S)) i
    · rw [if_pos hu] at hc; exact Option.mem_some_iff.mp hc ▸ ok_claimOf ..
    · rw [if_neg hu] at hc; cases hc
/-- Step 8 of the relay after the message x has come. -/
def eightOn (C : Ctx) (x : Bytes) : Run (List Entry × Finals) := do
  let r := read7 C.items [] x
  judge C.a C.t C.J C.n C.p C.S.E₂ r (← need none (ask (.step6 C.S))) fun _ => pure ()
  pure (r.1, ← need none (ask (.step8 C.S (claimsOf r.1))))
theorem eightOn_refused (T : C.Named) (G : C.Good N b) (h : C.S.E₂ ≠ C.J) {x : Bytes} (hx : Heard7 C x) {e : Abort}
    (hr : C.L₂.refusal (read7 C.items [] x) = some e) : sem C.host (eightOn C x) N b = pure ((.error (some e), N), b) :=
  (sem_bind_ok _ _ _ (ask6 G h none)).trans (sem_bind_error _ _ _ (by rw [judge7 T G h hx, hr]))
theorem eightOn_taken (T : C.Named) (G : C.Good N b) (h : C.S.E₂ ≠ C.J) {x : Bytes} (hx : Heard7 C x)
    (hr : C.L₂.refusal (read7 C.items [] x) = none) : sem C.host (eightOn C x) N b =
      pure ((.ok ((read7 C.items [] x).1, send8 C.V C.S (sevenOf C (read7 C.items [] x).1)), N),
        b.give C.S.E₂ (label C.mu) (Sessions.facts8 C.V C.S (sevenOf C (read7 C.items [] x).1))) := by
  refine (sem_bind_ok _ _ _ (ask6 G h none)).trans ?_
  refine (sem_bind_ok (a := ()) (N₁ := N) (b₁ := b) _ _ _ (by rw [judge7 T G h hx, hr])).trans ?_
  exact sem_bind_ok _ _ _ (sem_need_of (y := some _) none (by
    rw [sem_bookHost_ask, respond_step8]; dsimp only; rw [if_pos ⟨G.passed, h, (seven_read T G hx hr).2.2⟩]; rfl))
theorem step8_refused {x : Bytes} {e : Abort} (hr : C.L₂.refusal (read7 C.items [] x) = some e) :
    C.L₂.step8 x = .error e := by
  unfold Setting.step8; dsimp only; rw [items_eq, hr]; rfl
theorem step8_taken (T : C.Named) (G : C.Good N b) (h : C.S.E₂ ≠ C.J) {x : Bytes} (hx : Heard7 C x)
    (hr : C.L₂.refusal (read7 C.items [] x) = none) : C.L₂.step8 x =
      .ok (bytes8 C.a C.t C.J C.n C.p (send8 C.V C.S (sevenOf C (read7 C.items [] x).1)),
        facts8 C.p (read7 C.items [] x).1 (send8 C.V C.S (sevenOf C (read7 C.items [] x).1))) := by
  obtain ⟨hR, ha, -⟩ := seven_read T G hx hr
  unfold Setting.step8; dsimp only
  rw [items_eq, hr, ha.send8, bytes8_eq, facts8_eq, 
    ← answer8_send8 T G h hR (C.items.map (·.1)).dedup [] true rfl (by simp)]
  rfl
theorem told8_facts (T : C.Named) (G : C.Good N b) {x : Bytes} (hx : Heard7 C x)
    (hr : C.L₂.refusal (read7 C.items [] x) = none) {f : Told}
    (hf : f ∈ facts8 C.p (read7 C.items [] x).1 (send8 C.V C.S (sevenOf C (read7 C.items [] x).1))) :
    f.fact ∈ Sessions.facts8 C.V C.S (sevenOf C (read7 C.items [] x).1) := by
  obtain ⟨hR, ha, -⟩ := seven_read T G hx hr
  rw [ha.send8, facts8_eq] at hf
  rw [ha.facts8]
  generalize (read7 C.items [] x).1 = es at hR hf
  obtain ⟨ν, -, hf⟩ := List.mem_flatMap.mp hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨e, he, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨he, ht⟩ := List.mem_filter.mp he
    have hm : e ∈ es.filter (·.i = e.i) := List.mem_filter.mpr ⟨he, by simp⟩
    rcases hR.upTo (lays_of_valid G.valid.1) e.i with ⟨-, h⟩ | ⟨hu, hs⟩
    · rw [h] at hm; cases hm
    refine ⟨e.i, hu, .inl ⟨?_, failed_fact hf⟩⟩
    rw [opens_iff (.inr hs), passing_filter]
    rcases hs with ⟨cl, r, h, -⟩ | ⟨cl, h, -⟩ | ⟨cl, cl', h, -⟩ <;> rw [h] at hm ⊢
    · simp
    · simp
    · rcases List.mem_pair.mp hm with hm | hm <;> rw [hm] at ht <;> simp at ht
  · split_ifs at hf with hc
    · obtain ⟨i, rfl, y, hy, h0⟩ := hc
      rw [List.mem_singleton.mp hf]
      rw [send8] at hy
      split_ifs at hy with h1 h2
      · exact ⟨i, h1.1, .inr ⟨by simp [Told.fact], h1.2, h2⟩⟩
      · rw [← Option.mem_some_iff.mp hy] at h0; cases h0
      · cases hy
      · cases hy
    · cases hf
/-- The message of step 7 that comes to the honest E₂, and the run up to it. -/
theorem sem_eight (T : C.Named) (G : C.Good N b) (h : C.S.E₂ ≠ C.J) (m7 : Bytes) :
    ∃ b', Grows b b' ∧ match heard7 C.a C.s C.J C.key C.F C.κ C.p m7 with
      | none => sem C.host (eight C.a C.t C.J C.n C.p m7) N b = pure ((.error none, N), b')
      | some x => Heard7 C x ∧ sem C.host (eight C.a C.t C.J C.n C.p m7) N b = sem C.host (eightOn C x) N b' := by
  unfold heard7 eight
  by_cases hJ : C.S.E₁ = C.J
  · rw [if_pos hJ]
    exact ⟨b, .refl b, fun x => absurd hJ x, by dsimp only; rw [if_pos hJ]; rfl⟩
  · rw [if_neg hJ]
    cases hr : C.L₁.refusal (C.read6 []) with
    | some e =>
      rw [step7_refused _ hr]
      refine ⟨b, .refl b, ?_⟩
      dsimp only
      rw [if_neg hJ]
      exact sem_bind_error _ _ _ (by rw [sem_tryCatch, sem_map, sem_bind_error _ _ _ (seven_refused T G hJ _ hr)]; rfl)
    | none =>
      obtain ⟨o, ho, -⟩ := step7_taken T G hJ _ hr
      rw [ho]
      refine ⟨_, grows_give b C.S.E₁ (label C.mu) (facts7 H C.pk C.t C.V C.S (C.six [])), fun _ => ?_, ?_⟩
      · rw [Ctx.seven, Ctx.six, sixOf, if_neg h]
      · dsimp only
        rw [if_neg hJ]
        exact sem_bind_ok _ _ _ (by rw [sem_tryCatch, sem_map, sem_bind_ok _ _ _ (seven_taken T G hJ _ hr)]; rfl)

end Refine.Stateless.Code
