import MoulinHelped.Adaptive.Proof.MoreCommit
/-! # Draws that differ in rounds of four alone, and what the rest of the left run keeps -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

theorem old_start : Inv g P j Sx ω .init { coins := [], moved := [] } [] ∧
    Near P j ω' tot (.init : Stand G) { coins := [], moved := [] } .init { coins := [], moved := [] } :=
  ⟨⟨empty_subset _, Stand.sane_init, ⟨rfl, rfl, fun _ h => (nomatch h), rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩, fun _ h => (nomatch h), fun _ h => (nomatch h),
    Stand.sounds_init⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => (nomatch h)⟩
theorem highs_rise {m no : ℕ} {t : Task G} (h : Rises G m l l₁) (lt : no < m) : highs Sx l t no ≤ highs Sx l₁ t no := fun k => by
  unfold highs
  split_ifs
  exacts [h.levels lt k, le_rfl]
theorem Toward.back (fit : G.Fit) (h : Inv g P j Sx ω z n l) (st : z.Steps z₁) (later : Later g Sx z.w n l n₁ l₁) (t : Toward g P Sx zf nf z₁ n₁ l₁) :
    Toward g P Sx zf nf z n l := by
  let _ := Bad.of P
  have gr := grows_step fit h.sane.toTidy h.sub st
  refine ⟨gr.trans t.grows, fun no I hI y hy => ?_⟩
  obtain ⟨y₁, h₁, k₁, o₁, s₁, d₁⟩ := later.moved no I hI y hy
  have lt := (List.getElem?_eq_some_iff.1 hI).1
  have hI₁ : z₁.w.committed[no]? = some I := by
    obtain ⟨m, e⟩ : z.w.committed <+: z₁.w.committed := gr.passed
    rw [← e, List.getElem?_append_left lt]; exact hI
  obtain ⟨yf, hf, kf, of, sf, df⟩ := t.moved no I hI₁ y₁ h₁
  refine ⟨yf, hf, kf.trans k₁, ⟨of.1.trans o₁.1, of.2.trans o₁.2⟩, by rw [← sub_add_sub_cancel yf.secret y₁.secret, sf, s₁, sub_add_sub_cancel], ?_⟩
  have := (df.mono (highs_rise later.rises lt)).add d₁
  rwa [sub_add_sub_cancel] at this
theorem Toward.fall (h : Inv g P j Sx ω z n l) (hi : i ∈ P) (t : Toward g P Sx zf nf (z.without i) n l) : Toward g P Sx zf nf z n l :=
  letI := Bad.of P; ⟨(grows_fall h.sane.toTidy h.sub hi).trans t.grows, t.moved⟩
theorem toward_self : Toward g P Sx z n z n l := letI := Bad.of P
  ⟨.refl _, fun _ _ _ y hy => ⟨y, hy, rfl, ⟨rfl, rfl⟩, by rw [sub_self, sub_self], by rw [sub_self]; exact .zero⟩⟩
theorem shorn_eq {c c' : Coins G} (e : shorn c' = shorn c) : c' = { c with round := c'.round } := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := shorn_parts e
  cases c; cases c'; cases a1; cases a2; cases a3; cases a4; cases a5; cases a6; rfl
theorem redo_shorn (e : ∀ k, shorn (ω₁ k) = shorn (ω k)) (w : World G) : redo w ω₁ = redo w ω := by
  have a (k) := (shorn_parts (e k)).1
  have b (k) := (shorn_parts (e k)).2.1
  have r : redoRun w ω₁ = redoRun w ω := by funext x; simp only [redoRun, b]
  simp only [redo, a, r]
theorem gap_shorn (e : ∀ k, shorn (ω₁' k) = shorn (ω' k)) : gap P j ω₁' tot w n = gap P j ω' tot w n := by
  funext no i; simp only [gap, role_shorn (e _)]
theorem Inv.shift (h : Inv g P j Sx ω z n l) (e : ∀ k, shorn (ω₁ k) = shorn (ω k)) :
    Inv g P j Sx ω₁ z { n with coins := (List.range z.w.tables.length).map ω₁ } l := by
  refine ⟨h.sub, h.sane, ⟨rfl, (redo_shorn e _).trans h.fed.redo, h.fed.zero, h.fed.length, h.fed.moved, h.fed.first⟩, h.signer, fun b hb => ?_, h.clean⟩
  have L := h.live b hb
  obtain ⟨I, hI, a1, a2, a3⟩ := L.home
  exact ⟨⟨I, hI, a1, a2, fun m y hy => by rw [(shorn_parts (e _)).2.2.1]; exact a3 m y hy⟩, L.wait, L.ready⟩
theorem kept_shorn {X : Scene G} {c c' c₁ c₁' : Coins G} {dep mac} (e : shorn c₁ = shorn c) (e' : shorn c₁' = shorn c') (K : Kept P j X y dep mac c' c) :
    Kept P j X y dep mac c₁' c₁ := by
  rw [shorn_eq e, shorn_eq e']
  exact ⟨K.same, K.rows, K.dith, K.speech, K.out, K.share, K.pad, K.wide, K.away, K.mac⟩
theorem bent_shorn {X : Scene G} {c c' c₁ c₁' : Coins G} (e : shorn c₁ = shorn c) (e' : shorn c₁' = shorn c') (K : Patch.Bent P X c' c) :
    Patch.Bent P X c₁' c₁ := by
  rw [shorn_eq e, shorn_eq e']
  exact K
theorem Pact.shift (h : Pact g P j Sx ω ω' tot zf nf) (e : ∀ k, shorn (ω₁ k) = shorn (ω k)) (e' : ∀ k, shorn (ω₁' k) = shorn (ω' k)) (c : List (Coins G)) :
    Pact g P j Sx ω₁ ω₁' tot zf { nf with coins := c } := by
  have p (k) := shorn_parts (e k)
  have p' (k) := shorn_parts (e' k)
  refine ⟨fun k a b m => ?_, fun k i hi => ?_, fun k => ?_, ?_, fun k ne => h.passed k (by rwa [e, e'] at ne), h.total, fun no I hI y hy pt => ?_, h.dep, h.cover⟩
  · rw [(p k).1, (p' k).1]; exact h.rows k a b m
  · rw [(p k).2.1, (p' k).2.1, (p k).2.2.1, (p' k).2.2.1]; exact h.own k i hi
  · rw [(p k).2.2.2.1, (p' k).2.2.2.1, (p k).2.2.2.2.1, (p' k).2.2.2.2.1, (p k).2.2.2.2.2, (p' k).2.2.2.2.2]; exact h.late k
  · rw [redo_shorn e']; exact h.seen
  · obtain ⟨a, ha, κ, x, sid, kept, due, K, B, s1, s2⟩ := h.kept no I hI y hy pt
    refine ⟨a, ha, κ, x, sid, kept, due, kept_shorn (e _) (e' _) K, bent_shorn (e _) (e' _) B, ?_, ?_⟩
    · rw [(p' _).1, (p' _).2.1]; exact s1
    · rw [(p _).1, (p _).2.1]; exact s2
theorem Goal.shift (goal : Goal g P j Sx ω ω' tot zf nf lf) (e : ∀ k, shorn (ω₁ k) = shorn (ω k)) (e' : ∀ k, shorn (ω₁' k) = shorn (ω' k)) :
    Goal g P j Sx ω₁ ω₁' tot zf { nf with coins := (List.range zf.w.tables.length).map ω₁ } lf :=
  ⟨goal.fit, goal.out, goal.bears, goal.last, goal.inv.shift e, goal.pact.shift e e' _⟩
theorem Near.shift (near : Near P j ω' tot z n z' n') (e' : ∀ k, shorn (ω₁' k) = shorn (ω' k)) {c} (coins : c = (List.range z.w.tables.length).map ω₁') :
    Near P j ω₁' tot z n z' { n' with coins := c } :=
  ⟨near.falls, near.opened, (redo_shorn e' _).symm ▸ near.w, coins, near.moved, (gap_shorn e').symm ▸ near.s, near.mac⟩
/-- The points of a batch differ by a part of the moves to come. -/
theorem gap_batch {no : ℕ} {I} (tasks : ∀ I ∈ w.committed, I.1.1.Ok) (hI : w.committed[no]? = some I) (hy : n.moved[no]? = some y) (batch : I.1.1 matches .batch ..) :
    gap P j ω' tot w n no i = (zeroOn P I.1.1.committee i - zeroOn (insert j P) I.1.1.committee i) • (tot no - y.total) + Pi.single .pad (tot.dep no i) := by
  have ok := tasks I (List.mem_of_getElem? hI)
  have pos : I.1.1.attempts ≠ 0 := by
    generalize I.1.1 = t at ok batch
    rcases t with _ | ⟨S, key, K, k, w, T3⟩ | _
    · cases batch
    · have := ok.2.2.2.1; simp only [Task.attempts]; omega
    · cases batch
  simp only [gap, hI, hy, Option.bind_some, Option.map_some, Option.getD_some, role, pos, false_and, and_false, if_false, add_zero]
end MoulinHelped.Adaptive.More
