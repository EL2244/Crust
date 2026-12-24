import Rime.Mldsa87.Proof.BoxLateStep
import Rime.Proof.Box.LoopBase
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Tokens (Head realHead lateHead)
open Rime.Lemmas.GadgetBinding (piPMF)
open Rime.Lemmas.OneRound.Tok (scheme)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn κ β : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn}
  {G : (z : Deep ρ W) → z.Ans}
theorem mean_mix {α : Type} (p : ℝ) (μ ν : PMF α) (Φ : α → ℝ≥0∞) :
    mean (Tok.mix p μ ν) Φ = mean (Tok.bias p) fun b => if b then mean μ Φ else mean ν Φ := by
  unfold Tok.mix; rw [mean_bind]; exact mean_congr _ fun b _ => by cases b <;> rfl
theorem fresh_spec {s : Front ρ W κ} {i S n} (h : s.fresh i S = some n) :
    s.book.fresh = some n ∧ s.lost = false ∧ i ∈ honest S ∧ ∀ j ∉ W.C, (s.shares j).isSome := by
  unfold Front.fresh at h
  obtain ⟨e, p⟩ := Option.filter_eq_some_iff.1 h
  simp only [decide_eq_true_eq] at p
  exact ⟨e, by simpa using p.1, p.2.1, p.2.2⟩
theorem made_toks {b : Book ρ W} {n n' : Fin W.qC} {x y} (e : (b.made n x).toks n' = some y) :
    (n' = n ∧ x = some y) ∨ (n' ≠ n ∧ b.toks n' = some y) := by
  by_cases k : n' = n
  · subst k; exact .inl ⟨rfl, by simpa [Book.made] using e⟩
  · exact .inr ⟨k, by simpa [Book.made, k] using e⟩
def made (m : Mid ρ W) (n : Fin W.qC) (x : Option (Fin ρ.n × SignerSet (Gs ρ W))) (lost : Bool) (h : Option (Head ρ)) (y : Img ρ) :
    Mid ρ W := ⟨m.k, m.asked, m.img, m.shares, lost, m.book.made n x,
  ⟨m.x.1.body, h.elim m.x.1.head (update m.x.1.head n), m.x.1.bares⟩, update m.x.2 n y⟩
theorem made_planAt {m : Mid ρ W} (ok : m.book.Ok) {n} (hn : m.book.fresh = some n) {x lost h y} :
    planAt O G (made m n x lost h y) = planAt O G m :=
  planOn_exist ok (fun n' e => update_of_ne (fun k : n' = n => by rw [k, ok.fresh_none hn] at e; cases e) ..) _ _
theorem made_bodyAt {m : Mid ρ W} (ok : Inv O m) {n} (hn : m.book.fresh = some n) {x lost h} {y : Img ρ}
    (hy : ∀ R w, y ≠ .plain R w) : bodyAt O (made m n x lost h y) = bodyAt O m := by
  funext n'
  by_cases e : n' = n
  · subst e
    have b := ok.blank n' (ok.ok.fresh_none hn)
    cases y with
    | plain R w => exact (hy R w rfl).elim
    | lead R d => simp only [bodyAt, bodyOn, made, update_self, b]
    | mute => simp only [bodyAt, bodyOn, made, update_self, b]
  · simp only [bodyAt, bodyOn, made, update_of_ne e]; rfl
theorem made_inv {m : Mid ρ W} (ok : Inv O m) {n i S} (hf : m.fresh i S = some n) {lost : Bool} {h : Option (Head ρ)} {y : Img ρ}
    (hl : Leads i S → ∃ h', h = some h' ∧ Lead O m.k.A h' y) (hp : ¬ Leads i S → ∃ R w, y = .plain R w) :
    Inv O (made m n (some (i, S)) lost h y) := by
  obtain ⟨hn, -, hi, hs⟩ := fresh_spec hf
  have z := ok.ok.fresh_none hn
  have said : m.book.said n = none := ok.ok.said_none fun k => by have := ok.ok.asked n k; rw [z] at this; cases this
  refine ⟨ok.ok.made hn fun x e => by cases e; exact hi, fun n' i' S' e l => ?_, fun n' i' S' e l => ?_, fun n' e j hj => ?_,
    fun n' e => ?_, fun n' e => ?_⟩
  · rcases made_toks e with ⟨rfl, u⟩ | ⟨k, u⟩
    · cases u; obtain ⟨h', rfl, hh⟩ := hl l
      simpa [made, update_self] using hh
    · cases h <;> simpa [made, update_of_ne k] using ok.lead n' i' S' u l
  · rcases made_toks e with ⟨rfl, u⟩ | ⟨k, u⟩
    · cases u; simpa [made, update_self] using hp l
    · simpa [made, update_of_ne k] using ok.plain n' i' S' u l
  · exact hs j hj
  · by_cases k : n' = n
    · subst k; exact said
    · exact ok.quiet n' (by simpa [made, update_of_ne k] using e)
  · by_cases k : n' = n
    · subst k; simp [made, Book.made] at e
    · simpa [made, update_of_ne k] using ok.blank n' (by simpa [made, Book.made, k] using e)
theorem nonces_plain (A : Mat) (R : Fin ρ.m → Pair) (w : Fin ρ.K → Vec 8 Fq) :
    nonces O A (.plain R w) 0 = each ρ.K fun k => given (nonce ρ) fun z => image A (z.1 + z.2) = w k :=
  congrArg (each ρ.K) (funext fun _ => if_pos rfl)
theorem mean_fibre {α γ : Type} {n : ℕ} (p : PMF α) (f : α → γ) (Ψ : (Fin n → α) → ℝ≥0∞) :
    mean (each n fun _ => p) Ψ = mean (each n fun _ => p.map f) fun w => mean (each n fun k => given p (f · = w k)) Ψ :=
  Rime.Core.Late.mean_each_fibre p f fun _ z => Ψ z
variable {F : β × Front ρ W (Kept ρ W) → ℝ≥0∞} {F' : β × Front ρ W (Staged ρ W) → ℝ≥0∞} {m : Mid ρ W} {n : Fin W.qC}
  {i : Fin ρ.n} {S : SignerSet (Gs ρ W)}
theorem keep_put (H : Next O G F F') {m' : Mid ρ W} (ok : Inv O m') (q : PMF (Body ρ))
    (hb : bodyAt O m' = update (bodyAt O m) n q) (hp : planAt O G m' = planAt O G m) (y : β) :
    mean q (fun b => mean (piPMF (bodyAt O m)) fun v => F (y, fillL m' (update v n b))) ≤
      mean (piPMF (planAt O G m)) fun v => F' (y, fillR m' v) := by
  have e := mean_pi_put (bodyAt O m) n q fun v => F (y, fillL m' v)
  rw [← e, ← hb, ← hp]; exact H y m' ok
theorem void_inv (ok : Inv O m) (hn : m.book.fresh = some n) : Inv O ({ m with book := m.book.made n none } : Mid ρ W) := by
  refine ⟨ok.ok.made hn nofun, fun n' i' S' e l => ?_, fun n' i' S' e l => ?_, fun n' e => ?_, ok.quiet, fun n' e => ?_⟩
  · rcases made_toks e with ⟨_, u⟩ | ⟨_, u⟩
    exacts [(nomatch u), ok.lead n' i' S' u l]
  · rcases made_toks e with ⟨_, u⟩ | ⟨_, u⟩
    exacts [(nomatch u), ok.plain n' i' S' u l]
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 e
    rcases made_toks e with ⟨_, u⟩ | ⟨_, u⟩
    exacts [(nomatch u), ok.loaded n' (by rw [u]; rfl)]
  · by_cases k : n' = n
    · subst k; exact ok.blank n' (ok.ok.fresh_none hn)
    · exact ok.blank n' ((update_of_ne k ..).symm.trans e)
theorem commit_lead (ok : Inv O m) (hf : m.fresh i S = some n) (hL : Leads i S) {F F'} (H : Next O G F F') :
    mean (lateHead O m.k.A) (fun x => mean (piPMF (bodyAt O m)) fun v => F (some (x.d, fun a => encode ρ.nu (x.D a)),
      fillL (made m n (some (i, S)) (decide (¬ ∀ k, O.serves (x.d k))) (some x) .mute) v)) ≤
    mean (makeLaw O m.k.A (imageLaw ρ .real m.k.A) (Leads i S)) fun x => mean (piPMF (planAt O G m)) fun v =>
      F' (some x.1, fillR (made m n (some (i, S)) (decide (Leads i S ∧ ¬ ∀ k, O.serves (x.1.1 k))) none x.2) v) := by
  have hn := (fresh_spec hf).1
  have e (P : Prop) [Decidable P] [Decidable (Leads i S ∧ P)] : decide (Leads i S ∧ P) = decide P :=
    decide_eq_decide.2 (and_iff_right hL)
  unfold lateHead makeLaw
  dsimp only
  rw [if_pos hL, mean_mix, mean_mix]
  refine mean_mono _ fun c _ => ?_
  cases c
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mean_bind, mean_bind]
    refine mean_mono _ fun R _ => ?_
    rw [mean_map, mean_map]
    refine mean_mono _ fun d _ => ?_
    rw [e]
    exact keep H (made_inv (y := .lead R d) ok hf (fun _ => ⟨_, rfl, .inr ⟨R, d, rfl, rfl⟩⟩) fun l => (l hL).elim)
      (made_bodyAt ok hn nofun) (made_planAt ok.ok hn) _
  · rw [if_pos rfl, if_pos rfl, mean_bind, mean_bind]
    refine mean_mono _ fun D _ => ?_
    rw [mean_map, mean_map]
    refine mean_mono _ fun d _ => ?_
    rw [e]
    exact keep H (made_inv (h := some ⟨D, d, fun _ => pure none⟩) (y := .mute) ok hf (fun _ => ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩)
      fun l => (l hL).elim) (made_bodyAt ok hn nofun) (made_planAt ok.ok hn) _
theorem commit_plain (ok : Inv O m) (hw : Wide ρ) (hf : m.fresh i S = some n) (hL : ¬ Leads i S) {F F'} (H : Next O G F F') :
    mean (bodies ρ true) (fun b => mean (piPMF (bodyAt O m)) fun v => F (some (shown m.k.A b),
      fillL (made m n (some (i, S)) m.lost none .mute) (update v n b))) ≤
    mean (makeLaw O m.k.A (imageLaw ρ .real m.k.A) (Leads i S)) fun x => mean (piPMF (planAt O G m)) fun v =>
      F' (some x.1, fillR (made m n (some (i, S)) (decide (Leads i S ∧ ¬ ∀ k, O.serves (x.1.1 k))) none x.2) v) := by
  obtain ⟨hn, hl, -, -⟩ := fresh_spec hf
  have na : n ∉ m.book.asked := fun k => by have := ok.ok.asked n k; rw [ok.ok.fresh_none hn] at this; cases this
  have e (P : Prop) [Decidable (Leads i S ∧ P)] : decide (Leads i S ∧ P) = m.lost := (decide_eq_false fun c => hL c.1).trans hl.symm
  have hI : imageLaw ρ .real m.k.A = (nonce ρ).map fun z => image m.k.A (z.1 + z.2) := if_pos rfl
  rw [mean_bodies m.k.A O.gad, hI]
  unfold makeLaw
  dsimp only
  rw [if_neg hL, mean_bind]
  refine mean_mono _ fun R _ => ?_
  rw [mean_map, mean_fibre (nonce ρ) fun z => image m.k.A (z.1 + z.2)]
  refine mean_mono _ fun w _ => ?_
  rw [e]
  have sat (k) : ∃ x, image m.k.A (x.1 + x.2) = w k ∧ nonce ρ x ≠ 0 := by
    obtain ⟨x, hx⟩ := Constants.image_surjective m.k.A (w k); exact ⟨(x, 0), by rw [add_zero]; exact hx, nonce_ne hw _⟩
  have hb : bodyAt O (made m n (some (i, S)) m.lost none (.plain R w)) =
      update (bodyAt O m) n ((nonces O m.k.A (.plain R w) 0).map (bodyOf R)) := by
    funext n'
    by_cases c : n' = n
    · subst c
      rw [update_self]
      unfold bodyAt bodyOn made
      dsimp only
      rw [update_self]
      exact if_neg na
    · rw [update_of_ne c]
      unfold bodyAt bodyOn made
      dsimp only
      rw [update_of_ne c]; rfl
  refine le_trans (le_of_eq ?_) (keep_put H (made_inv ok hf (fun l => (hL l).elim) fun _ => ⟨R, w, rfl⟩) _ hb
    (made_planAt ok.ok hn) _)
  rw [mean_map, nonces_plain]
  refine mean_congr _ fun z hz => ?_
  have s : shown m.k.A (bodyOf R z) = ((fun k => encode 13 (w k)), fun a => encode ρ.nu (image m.k.A (R a))) :=
    Prod.ext (funext fun k => congrArg (encode 13) (Rime.Core.given_mem (sat k) (Rime.Core.mem_support_each hz k))) rfl
  exact mean_congr _ fun v _ => congrArg (fun y => F (some y, _)) s
theorem step_commit (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) : Step C' O G (.commit i S) := by
  intro m ok hw F F' H
  unfold left right
  rw [mean_map, mean_map]
  rcases hf : m.fresh i S with _ | n
  · refine le_trans (mean_congr _ fun v _ => ?_).le ((H none m ok).trans (mean_congr _ fun v _ => ?_).le)
    · rw [held_commit_idle (r := fillL m v) hf, mean_pure]
    · rw [staged_commit_idle (r := fillR m v) hf, mean_pure]
  have hn := (fresh_spec hf).1
  rw [mean_congr _ fun v _ => held_commit (r := fillL m v) hf F, mean_congr _ fun v _ => staged_commit (r := fillR m v) hf F']
  refine (mean_comm _ _ _).trans_le (le_of_le_of_eq (mean_mono _ fun void _ => ?_) (mean_comm _ _ _))
  cases void
  · by_cases hL : Leads i S
    · refine le_trans (le_of_eq ?_) ((commit_lead ok hf hL H).trans_eq ?_)
      · exact (mean_congr _ fun v _ => (if_neg Bool.false_ne_true).trans (if_pos hL)).trans
          (mean_comm (lateHead O m.k.A) (piPMF (bodyAt O m)) _).symm
      · exact (mean_comm _ _ _).trans (mean_congr _ fun v _ => (if_neg Bool.false_ne_true).symm)
    · refine le_trans (le_of_eq ?_) ((commit_plain ok hw hf hL H).trans_eq ?_)
      · exact (mean_congr _ fun v _ => (if_neg Bool.false_ne_true).trans (if_neg hL)).trans (mean_comm _ _ _)
      · exact (mean_comm _ _ _).trans (mean_congr _ fun v _ => (if_neg Bool.false_ne_true).symm)
  · refine le_trans (mean_congr _ fun v _ => if_pos rfl).le (le_trans ?_ (mean_congr _ fun v _ => if_pos rfl).ge)
    exact keep H (void_inv ok hn) (bodyAt_congr rfl rfl rfl rfl) (planAt_congr rfl rfl rfl rfl rfl rfl) none
end Rime.Mldsa87.Box.Late
