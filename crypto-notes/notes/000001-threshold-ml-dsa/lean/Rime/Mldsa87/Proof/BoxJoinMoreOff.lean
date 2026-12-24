import Rime.Mldsa87.Proof.BoxJoinEasy
import Rime.Mldsa87.Proof.BoxJoinFacts
import Rime.Mldsa87.Proof.BoxJoinMoreBase
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
  (g : (z : Sp W) → SV W Cn z)
variable {C' O g} {s : Front ρ W (Wait ρ W)} {u : Right ρ W}
theorem ih_askOff (h : Rel C' O g s u) (n : Fin W.qC) (ct : Dig) (c : Fin ρ.K → Option Challenge) : ih C' O (.askOff n ct c) u.1 =
    (s.book.mayOff n ct).elim (pure (none, u.1)) fun _ => sample (abortLaw ρ) >>= fun b =>
      if b then pure (some none, { u.1 with book := u.1.book.stop n }) else
      (fun f => (some (some f), { u.1 with book := u.1.book.note n (.inr ct) f })) <$>
        sample (tosses ρ.rate fun k => (c k).filter (admissible ρ.filt)) := by
  have key : u.1.book.mayOff n ct = s.book.mayOff n ct := by rw [h.book]; rfl
  dsimp only [ih, toIdeal]
  rw [key]
  cases s.book.mayOff n ct <;> rfl
theorem Rel.off (h : Rel C' O g s u) {n : Fin W.qC} {i S} (ht : s.book.toks n = some (i, S)) (hl : ¬ Leads i S)
    (hn : n ∉ s.book.asked) {x : Fin W.qC → Option (Content ρ W × (Fin ρ.K → Bool))} (same : ∀ m ≠ n, x m = s.book.said m)
    (off : ∀ c f, x n ≠ some (.inl c, f)) (ok : ({ s.book with asked := insert n s.book.asked, said := x } : Book ρ W).Ok)
    {b' : Book ρ W} (hb : b' = { s.book with asked := insert n s.book.asked, said := x, given := [] }) :
    Rel C' O g { s with book := { s.book with asked := insert n s.book.asked, said := x } } ({ u.1 with book := b' }, u.2) := by
  have z := h.ok.said_none hn
  refine { h with
    book := hb
    ok := ok
    used := fun tk j => (h.used tk j).trans ?_
    plans := fun c q e => (h.plans c q e).keep rfl (fun a p => ⟨p, rfl, fun _ _ _ => rfl⟩) fun m y p =>
      (same m fun k => by rw [k, z] at p; cases p).trans p
    leadAsked := fun m i' S' p q r => (mem_insert.1 r).elim (fun k => ?_) (h.leadAsked m i' S' p q)
    said := fun m c f p => h.said m c f ((same m fun k => off c f (k ▸ p)).symm.trans p) }
  · rcases e : s.book.slots tk with _ | a
    · simp only [usedOf, e]
    rcases e' : a.mates j with _ | m
    · simp only [usedOf, e, e']
    by_cases k : m = n
    · subst k
      have q := h.ok.mate tk a j m e e'
      rw [ht] at q; cases q
      simp only [usedOf, e, e', if_neg hn, mem_insert_self, if_true, if_neg hl]
    · simp only [usedOf, e, e', mem_insert, k, false_or, same m k]
  · subst k
    rw [show s.book.toks m = some (i', S') from p] at ht; cases ht; exact (hl q).elim
variable (C' O g)
theorem step_askOff (hf : Facts C' O) (n : Fin W.qC) (ct : Dig) (c : Fin ρ.K → Option Challenge) : StepOk C' O g (.askOff n ct c) := by
  intro s u F F' h _ le
  have live : (s.book.mayOff n ct).filter (fun _ => ¬ s.lost) = s.book.mayOff n ct := by
    cases s.book.mayOff n ct <;> simp [h.live]
  rw [mean_rightHost, ih_askOff h]
  simp only [waiting, live]
  rcases e : s.book.mayOff n ct with _ | ⟨i, S⟩
  · simp only [Option.elim_none]; rw [at_pure, law_pure]; exact le _ _ _ h
  obtain ⟨ht, hl, hn, -⟩ := Book.mayOff_iff.1 e
  simp only [Option.elim_some]
  rw [at_draw, law_draw]
  refine mean_mono _ fun b _ => ?_
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [at_map, law_map]
    exact mean_mono _ fun f _ => le _ _ _ (h.off ht hl hn (fun m k => update_of_ne k ..) (fun c f' => by rw [update_self]; nofun)
      (h.ok.note_off e f) (by rw [h.book]; rfl))
  · simp only [if_true]
    rw [at_pure, law_pure]
    exact le _ _ _ (h.off ht hl hn (fun _ _ => rfl) (fun c f => by rw [h.ok.said_none hn]; nofun) (h.ok.stop (by rw [ht]; rfl))
      (by rw [h.book]; rfl))
end Rime.Mldsa87.Box.Join
