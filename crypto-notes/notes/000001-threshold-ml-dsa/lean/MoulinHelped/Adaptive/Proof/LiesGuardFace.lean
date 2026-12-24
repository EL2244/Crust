import MoulinHelped.Adaptive.Proof.LiesBase
/-! # A miss in the terms of the box is a miss in the terms of the state -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (stage back)
open MoulinHelped.Adaptive.Gap
open MoulinHelped.Adaptive.Queue (Lie)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Brief.Box G}
  {C : Crowd G} {key : KeyInfo} {F : Flying G} {t : Truth G} {τ : ℕ}

omit [Bad] in
theorem gvOf_mem {l : List ℕ} (v : Vals) (m : τ ∈ l) : gvOf l v τ = some (v (l.idxOf τ)).1 := by
  rw [gvOf, List.idxOf?_eq_some_iff.2 ⟨List.idxOf_lt_length_of_mem m, List.getElem_idxOf _,
    fun _ h => beq_eq_false_iff_ne.1 (List.not_of_lt_findIdx h)⟩, Option.map_some]
variable (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (L : Flies g s C key F)
include W hC L
/-- The signer has formed its messages of the earlier rounds. -/
theorem marked_before {n : ℕ} (h3 : 3 ≤ n) (hn : n < C.at F.a.transcript) : s.Marked F.a.party (F.a.transcript.upto (C.len + n)) := by
  have u := L.under.1
  rcases L.before with ⟨h, -⟩ | ⟨x, r, -, ea, -, m⟩
  · omega
  replace m : s.Marked F.a.party (back F.a.transcript 1) := by rw [ea]; exact m
  rw [back_eq u (by omega)] at m
  rcases Nat.lt_or_ge n (C.at F.a.transcript - 1) with e | e
  · have := W.tidy.mark_before hC W.shorts m (u.upto _) h3 (by rw [Crowd.at_upto (by omega)]; omega)
    rwa [Transcript.upto_upto _ (by omega)] at this
  · rwa [show C.at F.a.transcript - 1 = n by omega] at m
theorem truth_before (tr : Truthful g s (w.crowds ds) t) {n : ℕ} (h3 : 3 ≤ n) (hn : n < C.at F.a.transcript) :
    let d := F.a.transcript.upto (C.len + n)
    (n = 3 → ∀ τ ∈ C.ts F.a.transcript, ∀ k < 1536, (t d (1536 * (C.ts F.a.transcript).idxOf τ + k)).2 = imaged (g (.a key.rho)) τ C.tot k) ∧
    (n = 4 → ∀ τ ∈ C.live' g F.a.transcript key, (t d ((C.live' g F.a.transcript key).idxOf τ)).1 =
      testShare C.t (C.pool g key).maskedKey ((C.c' g F.a.transcript key τ).getD 0) τ C.tot) := by
  intro d
  obtain ⟨C', hC', u', S', key', K', ht', h1, h2⟩ := tr _ _ (marked_before W hC L h3 hn)
  obtain ⟨-, rfl⟩ := W.tidy.crowd_eq hC' hC u' (L.under.1.upto n)
  obtain ⟨S, K, ht⟩ := L.batch
  obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
  have a : C'.at d = n := Crowd.at_upto hn.le
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← Crowd.ts_pre (F.a.transcript.pre_upto (C'.len + n)) (h3.trans a.ge)]; exact h1 (a.trans e)
  · have cp := Crowd.c'_pre (C := C') (g := g) (key := key) (F.a.transcript.pre_upto (C'.len + n)) (e.ge.trans a.ge)
    rw [← cp.1, ← cp.2]; exact h2 (a.trans e)
variable (J : Tied g w s ds p γ b b') (tr : Truthful g s (w.crowds ds) t)
include J tr
theorem lie_iff : Lie g key F.a.transcript (stage F.f.step) F.f.step (C.c' g F.a.transcript key) (C.pool g key).maskedKey C.tot ↔
    Slips b' t ((F.less γ).call true) ∨ Tried t ((F.less γ).call true) := by
  obtain ⟨S, K, ht⟩ := L.batch
  obtain ⟨low, -⟩ := J.batch C (List.mem_of_getElem? hC) S key K ht
  have can : Canon g false C key (F.call false) := L.canon W.tidy hC J.extra
  have u := L.under.1
  have h3 : 3 ≤ C.at F.a.transcript := can.three
  have h6 : C.at F.a.transcript ≤ 6 := can.short.2
  have sg : stage F.f.step = C.at F.a.transcript - 3 := can.stage_eq
  set c := (F.less γ).call true with hc
  have ts : c.ts = C.ts F.a.transcript := can.ts_eq
  have ts' : (F.a.transcript.past.getD (stage F.f.step) {}).request.1 = c.ts := rfl
  have sc : c.step = F.f.step := rfl
  have fw (h4 : 4 ≤ C.at F.a.transcript) {τ} (m : τ ∈ c.ts) : (∃ n < 1536, ((F.a.transcript.past.getD (stage F.f.step - 1) {}).sum
      (1536 * c.ts.idxOf τ + n)).2 ≠ imaged (g (.a key.rho)) τ C.tot n) ↔ FalseW t c τ := by
    have e := (truth_before W hC L tr le_rfl (by omega)).1 rfl τ (ts ▸ m)
    rw [← ts, ← show c.first = F.a.transcript.upto (C.len + 3) from can.first_eq] at e
    exact exists_congr fun n => and_congr_right fun hn => by rw [e n hn]; rfl
  have cg : cut C.t.macCount (C.tot .macKeys) = cut C.t.macCount (b'.guards C.no) := by rw [low.total, cut_cut, min_self, min_self]
  have small {τ} (m : τ ∈ c.ts) : MacField.wide (macOf F.a.transcript.task τ C.tot) = Brief.elt #c.dg.task.signers τ 0 (b'.guards c.no) := by
    have lt : τ < C.t.attempts := (W.tidy.crowds.2 _ C hC).2.2.2.2 τ (Option.isSome_iff_ne_none.2 (can.tries.2.2 τ (ts ▸ m)))
    have := congrArg (fun y => MacField.wide (cut (4, 8) y)) (guardOf_guards C.t cg lt)
    simp only [cut_cut, MacField.wide_cut (n := (4, 8)) le_rfl le_rfl, show min 4 1284 = 4 from rfl, min_eq_left (Nat.le_add_right 8 _)] at this
    rw [show c.dg.task = C.t from u.t, show c.no = C.no from L.no, u.t]
    exact this.trans (Brief.wide_guard _)
  have idx (gv : ℕ → Option Moulin.Fp) (e : ∀ τ, Brief.names F.f.step τ ↔ gv τ ≠ none) : c.ts.filter (gv · ≠ none) = c.live :=
    List.filter_congr fun τ _ => decide_eq_decide.2 (e τ).symm
  have mem {τ} : τ ∈ c.live ↔ τ ∈ c.ts ∧ Brief.names F.f.step τ := List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  unfold Lie Slips Tried
  simp only [ts', sc]
  rcases sent_cases g C F.a.party F.a.transcript key h3 h6 with ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩ | ⟨n, e⟩
  · rw [show F.f.step = _ from congrArg (·.step) (L.sent.trans e)]; simp [sentW, briefSent, stage]
  · rw [show F.f.step = _ from congrArg (·.step) (L.sent.trans e)]; simp [sentGv, briefSent, stage]
  · have sx : F.f.step = .accept (gvOf (C.live' g F.a.transcript key) (C.rep F.a.transcript 5).sum) := by rw [L.sent, e]; rfl
    replace idx := idx _ fun τ => by rw [sx]; rfl
    replace fw := @fw (by omega)
    rw [sx] at fw mem ⊢
    simp only [idx, show ∀ v, stage (.accept v) = 2 from fun _ => rfl, show ¬ (2 = 3) by decide, false_and, or_false, true_and] at fw ⊢
    refine exists_congr fun τ => ⟨fun ⟨m, nm, li, z⟩ => ⟨mem.2 ⟨m, nm⟩, (fw m).1 li, ?_⟩, fun ⟨m, li, z⟩ =>
      ⟨(mem.1 m).1, (mem.1 m).2, (fw (mem.1 m).1).2 li, ?_⟩⟩
    · rw [small m] at z; exact z
    · rw [small (mem.1 m).1]; exact z
  · have sx : F.f.step = .release (gvOf (C.live' g F.a.transcript key) (C.rep F.a.transcript 5).sum) := by rw [L.sent, e]; rfl
    replace idx := idx _ fun τ => by rw [sx]; rfl
    replace fw := @fw (by omega)
    have lv : c.live = C.live' g F.a.transcript key := can.live_eq (show 4 ≤ C.at F.a.transcript by omega)
    have fv {τ} (m : τ ∈ c.live) : ¬ (gvOf (C.live' g F.a.transcript key) (C.rep F.a.transcript 5).sum τ = some (testShare F.a.transcript.task
        (C.pool g key).maskedKey ((C.c' g F.a.transcript key τ).getD 0) τ C.tot) ∧ ∑ i ∈ range 120 with Admitted F.a.transcript.task.row
          ((gvOf (C.live' g F.a.transcript key) (C.rep F.a.transcript 5).sum τ).getD 0) i, (C.tot (.noise τ) (1 + i)).1 = 1) ↔ FalseV t c τ := by
      have hot : c.hot τ = fun n => (C.tot (.noise τ) (1 + n)).1 :=
        funext fun n => congrArg (fun v : Vals => (v (1 + n)).1) (L.totals_less W J hC (x := .noise τ) nofun nofun nofun nofun)
      have e := (truth_before W hC L tr (n := 4) (by omega) (by omega)).2 rfl τ (lv ▸ m)
      refine not_congr (and_congr ?_ ?_)
      · rw [gvOf_mem _ (lv ▸ m), Option.some.injEq, u.t, ← e, lv, show c.dg = F.a.transcript from rfl, back_eq u (by omega),
          past_get u (by omega), n]
      · rw [Brief.Call.acc, sc, hot, sx]; rfl
    rw [sx] at fw mem ⊢
    simp only [idx, show ∀ v, stage (.release v) = 3 from fun _ => rfl, show ¬ (3 = 2) by decide, false_and, false_or, true_and] at fw ⊢
    refine ⟨fun ⟨τ, m, nm, h⟩ => ?_, fun h => ?_⟩
    · have m' := mem.2 ⟨m, nm⟩
      refine h.symm.imp (fun h => ⟨τ, m', (fv m').1 h.2, ?_⟩) fun li => ⟨τ, m', (fw m).1 li⟩
      have z := h.1
      rw [small m] at z; exact z
    · rcases h with ⟨τ, m, v, z⟩ | ⟨τ, m, li⟩
      · refine ⟨τ, (mem.1 m).1, (mem.1 m).2, .inr ⟨?_, (fv m).2 v⟩⟩
        rw [small (mem.1 m).1]; exact z
      · exact ⟨τ, (mem.1 m).1, (mem.1 m).2, .inl ((fw (mem.1 m).1).2 li)⟩
end MoulinHelped.Adaptive.Liar
