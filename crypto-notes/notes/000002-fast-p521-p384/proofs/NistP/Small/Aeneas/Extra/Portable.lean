import NistP.Small.Aeneas.Portable
import NistP.Small.Aeneas.Extra.PortableRun
import NistP.Small.Aeneas.Extra.Checks.All
/-! # The portable machine performs the further runs -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Port

theorem Port.moreOk_cpu (D : Dump) (cpu i A) : moreOk (forCpu D cpu) i A = moreOk D i A := by
  have pl (l) : ∀ pos, (forCpu D cpu).places pos l = D.places pos l := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun pos => by simp only [Dump.places, ih]; rfl
  have mk (i a b c d e f g) : (forCpu D cpu).make i a b c d e f g = { D.make i a b c d e f g with consts := (forCpu D cpu).constants.zipIdx.map (·.swap) } := by simp only [Dump.make, pl]; rfl
  have bt (j) : (forCpu D cpu).batch j = { D.batch j with consts := (forCpu D cpu).constants.zipIdx.map (·.swap) } := by
    delta Dump.batch; dsimp only; split <;> simp only [mk] <;> rfl
  have id : (forCpu D cpu).idle = { D.idle with consts := (forCpu D cpu).constants.zipIdx.map (·.swap) } := by delta Dump.idle; rw [mk]
  have ru : (forCpu D cpu).run i = { D.run i with consts := (forCpu D cpu).constants.zipIdx.map (·.swap) } := by
    have pn : (forCpu D cpu).plain i = { D.plain i with consts := (forCpu D cpu).constants.zipIdx.map (·.swap) } := by
      unfold Dump.plain; rw [show (forCpu D cpu).has = D.has from rfl, show (forCpu D cpu).method = D.method from rfl, show (forCpu D cpu).sums = D.sums from rfl]
      split <;> repeat' first | (simp only [mk, bt, id, Dump.lift]; rfl) | (simp only [mk, bt, id]; done) | split
    unfold Dump.run; rw [pn]; rfl
  simp only [moreOk, shaped, moreTree, treeFor, env, start, watching, consts_cpu, constant_cpu, ru, mk, show more (forCpu D cpu) i = more D i from rfl]; rfl

theorem fine_strided {C : Curve} {D : Dump} {R} (h : D.Fine C R) (l) : (D.strided l).Fine C R := by
  have pl (x) : ∀ pos, (D.strided l).places pos x = D.places pos x := by
    induction x with
    | nil => exact fun _ => rfl
    | cons a x ih => exact fun pos => by simp only [Dump.places, ih]; rfl
  have mk (i a b c d e f g) : (D.strided l).make i a b c d e f g = D.make i a b c d e f g := by simp only [Dump.make, pl]; rfl
  have ru : ∀ i ∈ [0, 1, 2, 12], ((D.strided l).run i).want = (D.run i).want := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Dump.run, Dump.plain, mk]
    exact ⟨rfl, rfl, rfl, rfl⟩
  unfold Dump.Fine at h ⊢
  rw [ru 0 (by simp), ru 1 (by simp), ru 2 (by simp), ru 12 (by simp)]
  exact h

theorem Port.further {C : Curve} {D : Dump} {X : Format C.p} {R T L} {inst : words.Element T L} (ar : Arith inst X) (tot : Total inst X) (fo : Fours X L.val) (s : Static C D L.val R) (pl : Port.Plain D)
    (six : (D.comb 2).shape.count = 1 ∧ (D.comb 2).shape.first 1 - (D.comb 2).shape.first 0 = 6) {cpu} (ok : (forCpu D cpu).Fine C R) {l : List ℕ} (c : ∀ i ∈ l, ∃ A, moreOk D i A)
    (all : ∀ i ∈ further, 20 ≤ i ∧ (i ∈ l ∨ i = 56 ∧ D.form.bits = 384)) (st : ∀ n ≤ 65, ∃ A, moreOk (D.strided n) 98 A) : Further C (forCpu D cpu) X (words.run inst) [119] := by
  refine ⟨fun i hi => (all i hi).2.elim (fun h => let ⟨_, k⟩ := c i h; performs ar tot fo (s.cpu cpu) (.plain ⟨ok, pl.1, pl.2.1, pl.2.2.2.2⟩) pl six (all i hi).1 ((moreOk_cpu ..).trans k)) ?_,
    fun n hn => let ⟨_, k⟩ := st n hn; performs (D := forCpu (D.strided n) cpu) ar tot fo (Static.cpu (D := D.strided n) s cpu) (.plain ⟨fine_strided ok n, pl.1, pl.2.1, pl.2.2.2.2⟩) pl six (by decide) ((moreOk_cpu ..).trans k)⟩
  rintro ⟨rfl, b⟩ _ _ _ _ _ _ ι _ _ me
  refine (me fun r => ?_).elim
  simp only [Says, Batch.Says, show (forCpu D cpu).consts.bits = 384 from b]
  intro _ _ _ h; exact absurd h (by decide)

theorem further384 (cpu) (ok : (kit384 cpu .P384).D.Fine P384 (2 ^ 384)) : Further P384 (kit384 cpu .P384).D format384 words.run384 [119] := by
  rw [dump384] at ok ⊢
  exact Port.further arith384 total384 (fun _ _ _ h => h.2) (R := 2 ^ 384) (by decide +kernel) (by decide +kernel) (by decide +kernel) ok more384 (by decide +kernel) strides384
theorem further521 (cpu) (ok : (kit521 cpu .P521).D.Fine P521 (2 ^ 576)) : Further P521 (kit521 cpu .P521).D format521 words.run521 [119] := by
  rw [dump521] at ok ⊢
  exact Port.further arith521 total521 (fun _ _ _ h => h.2) (R := 2 ^ 576) (by decide +kernel) (by decide +kernel) (by decide +kernel) ok more521 (by decide +kernel) strides521

end NistP.Small.Aeneas
