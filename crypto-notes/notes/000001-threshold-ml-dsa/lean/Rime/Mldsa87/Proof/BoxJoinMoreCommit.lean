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
theorem ih_commit (h : Rel C' O g s u) (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) : ih C' O (.commit i S) u.1 =
    (s.fresh i S).elim (pure (none, u.1)) fun n => sample (voidLaw ρ) >>= fun b =>
      if b then pure (none, { u.1 with book := u.1.book.made n none }) else
      (fun r => (some r.1, { u.1 with book := u.1.book.made n (some (i, S)), x := update u.1.x n r.2 })) <$>
        sample (makeLaw O s.k.A (unif _) (Leads i S)) := by
  have key (d : Decidable (i ∈ honest S ∧ ∀ j ∉ W.C, (u.1.shares j).isSome)) :
      u.1.book.fresh.filter (fun _ => @decide _ d) = s.fresh i S := by
    rw [h.book]
    refine congrArg (Option.filter · s.book.fresh) (funext fun _ => decide_eq_decide.2 ?_)
    simp only [h.live, h.shares, Option.isSome_map, Bool.false_eq_true, not_false_eq_true, true_and]
  dsimp only [ih, toIdeal]
  rw [key, ← h.kA]
  cases s.fresh i S <;> rfl
theorem Rel.made (h : Rel C' O g s u) {n : Fin W.qC} (hn : s.book.fresh = some n) (all : ∀ j ∉ W.C, (s.shares j).isSome)
    {x : Option (Fin ρ.n × SignerSet (Gs ρ W))} (hx : ∀ y ∈ x, y.1 ∈ honest y.2) {im im' : Fin W.qC → Img ρ} (hi : im' = im)
    (same : ∀ m ≠ n, im m = s.x.img m) (kind : ∀ i S, x = some (i, S) → ¬ Leads i S → ∃ R w, im n = .plain R w)
    (serve : ∀ R d, im n = .lead R d → ∀ k, O.serves (d k)) {b : Bool} (hb : b = false) :
    Rel C' O g ⟨s.k, s.asked, s.img, s.shares, b, s.book.made n x, im, s.x.plan⟩
      (⟨u.1.A, u.1.r, u.1.asked, u.1.dealt, u.1.shares, u.1.book.made n x, im'⟩, u.2) := by
  have ne {m y} (e : s.book.toks m = some y) : m ≠ n := fun k => by rw [k, h.ok.fresh_none hn] at e; cases e
  have full {tk a} (e : s.book.slots tk = some a) : a.full im tk = a.full s.x.img tk := by
    obtain ⟨_, p, _⟩ := h.ok.slot tk a e
    rw [Slot.full, same tk (ne p), Slot.full]
  have elim {tk a} (e : s.book.slots tk = some a) (j) : (a.mates j).elim Img.mute im = (a.mates j).elim Img.mute s.x.img := by
    rcases p : a.mates j with _ | m
    exacts [rfl, same m (ne (h.ok.mate tk a j m e p))]
  have sum {tk a} (e : s.book.slots tk = some a) {M : Type} [AddCommMonoid M] (f : Img ρ → M) :
      (a.sum fun m => f (im m)) = a.sum fun m => f (s.x.img m) := sum_congr rfl fun j _ => by
    rcases p : a.mates j with _ | m
    exacts [rfl, congrArg f (same m (ne (h.ok.mate tk a j m e p)))]
  refine { h with
    live := hb
    full := fun _ j hj => by simpa only [h.shares, Option.isSome_map] using all j hj
    book := by show u.1.book.made n x = _; rw [h.book]; rfl
    img := hi
    ok := h.ok.made hn hx
    kinds := fun m i S p q => ?_
    served := fun m R d p => ?_
    slots := fun tk a e => ?_
    used := fun tk j => (h.used tk j).trans ?_
    plans := fun c q e => (h.plans c q e).keep rfl (fun a p => ⟨p, full p, fun k v ch => ?_⟩) fun _ _ => id
    leadAsked := fun m i S p q r => ?_
    said := fun m c f p a e q => h.said m c f p a e (full e ▸ q) }
  · by_cases k : m = n
    · subst k; exact kind i S (by simpa [Book.made] using p) q
    · show ∃ R w, im m = _
      rw [same m k]; exact h.kinds m i S (by simpa [Book.made, k] using p) q
  · by_cases k : m = n
    · subst k; exact serve R d p
    · exact h.served m R d ((same m k).symm.trans p)
  · obtain ⟨i, S, p, q⟩ := h.slots tk a e
    refine ⟨i, S, (update_of_ne (ne p) ..).trans p, q.trans (congrArg some ?_)⟩
    simp only [dataOf, full e, fun k => sum e fun y : Img ρ => y.images k]
  · rcases e : s.book.slots tk with _ | a
    · simp only [usedOf, Book.made, e]
    · simp only [usedOf, Book.made, e, full e]; rfl
  · have hm : a.mixed im v = a.mixed s.x.img v := sum p fun y => modq (mix v fun c => (y.cols c).1)
    simp only [sumOf, elim p, hm]; rfl
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (h.ok.asked m r)
    exact h.leadAsked m i S ((update_of_ne (ne e) ..).symm.trans p) q r
variable (C' O g)
theorem step_commit (hf : Facts C' O) (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) : StepOk C' O g (.commit i S) := by
  intro s u F F' h dead le
  rw [mean_rightHost, ih_commit h]
  simp only [waiting]
  rcases e : s.fresh i S with _ | n
  · simp only [Option.elim_none]; rw [at_pure, law_pure]; exact le _ _ _ h
  obtain ⟨hn, hp⟩ := Option.filter_eq_some_iff.1 e
  have hp := of_decide_eq_true hp
  simp only [Option.elim_some]
  rw [at_draw, law_draw]
  refine mean_mono _ fun b _ => ?_
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [at_map, law_map]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨plain, lead⟩ := make_support O hr
    by_cases c : Leads i S ∧ ¬ ∀ k, O.serves (r.1.1 k)
    · refine le_trans (le_of_eq (dead _ _ ?_)) zero_le'
      exact decide_eq_true c
    refine le _ _ _ (h.made hn hp.2.2 (fun y e => by cases e; exact hp.2.1) (by rw [h.img]) (fun m k => update_of_ne k ..)
      (fun i' S' e q => by cases e; rw [update_self]; exact plain q) (fun R d e => ?_) (decide_eq_false c))
    rw [update_self] at e
    obtain ⟨p, q⟩ := lead R d e
    exact q ▸ not_not.1 (not_and.1 c p)
  · simp only [if_true]
    rw [at_pure, law_pure]
    exact le _ _ _ (h.made hn hp.2.2 (fun _ e => by cases e) h.img (fun _ _ => rfl) (fun _ _ e => by cases e) (h.served n) h.live)
end Rime.Mldsa87.Box.Join
