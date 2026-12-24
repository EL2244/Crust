import Common.Threshold.Statement.Adaptive
import Common.Threshold.Proof.Guess
/-! # Proof of the adaptive theorems with key generation among the parties -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- A property of the last state that holds at the start and that each answer keeps holds at the end. -/
theorem Model.play_leaves (M : Model S) (C : Finset τ.Id) (A : Adversary S α) {B : Config S → Prop}
    (h₀ : ∀ pub state shared, B ⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩)
    (stay : ∀ x g, B g → Leaves (fun r => B r.2) (M.answer x g)) : Leaves (fun r => B r.2) (M.play C A) :=
  Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun x _ => Leaves.serve _ stay _ _ (h₀ x.1 x.2.1 x.2.2)

/-- A case split on the end of the adaptive game: each win falls to one guess `G`, under which the static game is won. -/
theorem guess_split [IsEmpty S.Ask] (Ma Ms : Model S) (ok : Command τ ⊕ S.In → Prop)
    (hMa : ∀ w i run x, Ma.allows w i run x ↔ ok x) (hMs : ∀ w i run x, Ms.allows w i run x ↔ ok x)
    (hca : ∀ w i, Ma.corruptible w i) (E : Env O RO) (A : Adversary S (Forgery τ)) (l l' : Fin 5)
    (P P' : Log S → Forgery τ → Prop) (Q : Log S → Forgery τ → τ.Id → Prop) (Gs : Finset (Finset τ.Id))
    {L : Config S → Prop} (hL : Leaves (fun r => L r.2) (Ma.play ∅ A)) (Good : Finset τ.Id → Log S → Forgery τ → Prop)
    (pick : ∀ g a, L g → Ma.Protects g.log (strictAt l) a.origin → P g.log a → g.log.Anchored a.origin (Q g.log a) →
      ∃ G ∈ Gs, (∀ i, g.log.Corrupt i → i ∈ G) ∧ Good G g.log a)
    (carry : ∀ G ∈ Gs, ∀ a ga k gs, Tracks ∅ G ga k gs → ¬ Diverged G ga → Ma.Protects ga.log (strictAt l) a.origin →
      P ga.log a → Good G ga.log a → Ms.Protects gs.log (strictAt l') a.origin ∧ P' gs.log a) :
    Ma.adv E ∅ ((Ma.forged l P).anchored Q) A ≤ ∑ G ∈ Gs, Ms.adv E G (Ms.forged l' P') (guess true ok ∅ G A) := by
  let q : Prog O RO ((Forgery τ × Config S) × Prop) := (Ma.play ∅ A).bind fun r =>
    (fun v => (r, v)) <$> S.verify r.2.log.pub r.1.origin.key r.1.msg r.1.sig
  let F (b : (Forgery τ × Config S) × Prop) : Prop :=
    ((b.2 ∧ Ma.Protects b.1.2.log (strictAt l) b.1.1.origin) ∧ P b.1.2.log b.1.1) ∧
      b.1.2.log.Anchored b.1.1.origin (Q b.1.2.log b.1.1)
  let H (G : Finset τ.Id) (a : Forgery τ) (g : Config S) : Prop := (∀ i, g.log.Corrupt i → i ∈ G) ∧ Good G g.log a
  have hgame : Ma.game ∅ ((Ma.forged l P).anchored Q) A = q.bind fun b => .ret (F b) := by
    simp only [q, F, Model.game, Goal.anchored, Model.forged, Model.valid, Prog.bind_eq, Prog.map_eq, Prog.pure_eq,
      Prog.bind_assoc, Prog.bind_ret_left]
  have hgood (G : Finset τ.Id) : q.bind (fun b => .ret (F b ∧ H G b.1.1 b.1.2)) = Ma.game ∅ (fun a g =>
      (S.verify g.log.pub a.origin.key a.msg a.sig).bind fun v => .ret (F ((a, g), v) ∧ H G a g)) A := by
    simp only [q, Model.game, Prog.bind_eq, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
  unfold Model.adv
  rw [hgame]
  refine (pr_le_sum E q (L := fun b => L b.1.2) (Leaves.bind hL fun r hr => Leaves.map _
    ((Leaves.of_forall (fun _ => trivial) _).mono fun _ _ => hr)) F (fun G b => F b ∧ H G b.1.1 b.1.2) Gs
    fun b hb hF => ?_).trans (sum_le_sum fun G hG => ?_)
  · obtain ⟨G, hG, h⟩ := pick _ _ hb hF.1.1.2 hF.1.2 hF.2
    exact ⟨G, hG, hF, h⟩
  rw [hgood]
  refine Prog.Le.pr E (simulate Ma Ms true ok ∅ G (empty_subset G) hMa hMs (fun w i => by simp [hca]) (fun _ => rfl)
    A _ _ (fun a ga k gs ht hd => ?_) fun a ga ⟨i, hi, h⟩ => ?_)
  · simp only [Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left, ht.pub]
    refine Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨⟨hv, hp⟩, hP⟩, _⟩, _, hg⟩ => ?_
    obtain ⟨a, b⟩ := carry G hG a ga k gs ht hd hp hP hg
    exact ⟨⟨hv, a⟩, b⟩
  · exact Prog.Never.bind (Leaves.of_forall (fun v => Prog.Never.ret fun h' => hi (h'.2.1 i h)) _)

/-- A key that a machine outside `G` announced counts in the reduction's game. -/
theorem Tracks.born {C G : Finset τ.Id} {ga gs : Config S} {k : Kept S} (ht : Tracks C G ga k gs) {h : Holding τ}
    (a : ga.log.Anchored h (· ∉ G)) : gs.log.Born h := by
  rcases a with a | ⟨c, hc, i, hi, hG, run, aux, hs, hn⟩
  · exact .inl (ht.pub ▸ a)
  · exact .inr ⟨c, hc, i, ht.pub.symm ▸ hi, run, aux, (ht.started_s ..).2 ⟨hG, hs⟩, (ht.noted_s ..).2 ⟨hG, hn⟩⟩

theorem guess_spared [Fintype τ.Id] [IsEmpty S.Ask] (f : Committee τ → ℕ) (E : Env O RO) (A : Adversary S (Forgery τ))
    (n : ℕ) (l : Fin 5) (hA : A.Corrupts n) (P P' : Log S → Forgery τ → Prop)
    (hP : ∀ (G : Finset τ.Id) (wa ws : Log S) a, Less G wa ws → (∀ i ∈ G, wa.Corrupt i) → P wa a → P' ws a) :
    (Model.adaptive f : Model S).adv E ∅ (((Model.adaptive f : Model S).forged l P).anchored Log.Spared) A ≤
      ∑ G ∈ (univ : Finset (Finset τ.Id)).filter (#· ≤ n),
        (Model.static f : Model S).adv E G ((Model.static f : Model S).forged l P') (guess true (fun _ => True) ∅ G A) := by
  refine guess_split _ _ _ (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ => trivial) E A l l P P' _ _
    (L := fun g => #g.log.corrupted ≤ n) ?_ (fun G w a => (∀ i ∈ G, w.Corrupt i) ∧ w.Anchored a.origin (· ∉ G))
    (fun g a hg _ _ ha => ⟨g.log.corrupted, mem_filter.2 ⟨mem_univ _, hg⟩, fun i => (Log.mem_corrupted _ _).2,
      fun i => (Log.mem_corrupted _ _).1, by simp only [Log.mem_corrupted]; exact ha⟩)
    fun G _ a ga k gs ht hd hp hPa ⟨hG, ha⟩ => ?_
  · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun x _ => (serve_corrupts _ _ n _ (hA _)).mono fun r h => ?_
    have : (⟨x.1, (∅ : Finset τ.Id).toList.map .corrupt⟩ : Log S).corrupted = ∅ := by
      ext i; simp [Log.mem_corrupted, Log.Corrupt]
    simpa only [this, card_empty, zero_add] using h
  · have L := ht.less hd hG
    refine ⟨⟨ht.born ha, fun h r => ?_⟩, hP G _ _ a L hG hPa⟩
    have := (protects_adaptive f hp).2 h (L.reach _ id r)
    unfold Model.Fit at this ⊢
    simpa only [L.honest (.static f) id] using this

theorem Proof.guessingSpared : GuessingSpared := by
  intro τ O RO S _ _ f E A n l hA
  exact ⟨guess_spared f E A n l hA _ _ fun G wa ws a L hG h => L.new _ id hG (fun c r => L.approved) (new_adaptive f h),
    guess_spared f E A n l hA _ _ fun G wa ws a L hG h => L.new _ id hG (fun c r => L.answered) (new_adaptive f h),
    guess_spared f E A n l hA _ _ fun G wa ws a L hG h y =>
      L.new _ id hG (fun c r => L.released) (new_adaptive f (h y))⟩

theorem Proof.dealtAnchored : DealtAnchored := by
  intro τ O RO S M E C A l P Q hD
  refine Prog.Le.pr E (Prog.Le.bind_leaves (M.play_leaves C A (B := fun g => g.log.Keyless)
    (fun pub state shared i run k ⟨x, o, n, he, _⟩ => by simp at he) (answer_keyless M hD)) fun r hk => ?_)
  simp only [Goal.anchored, Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left]
  refine Prog.Le.bind fun v => Prog.Le.ret fun h => ⟨h, ?_⟩
  rcases h.1.2.1 with g | ⟨c, -, i, -, run, aux, -, hn⟩
  · exact .inl g
  · exact absurd hn (hk i run _)

/-! ## One committee -/
theorem answer_unmoved (M : Model S) (hM : ∀ w i run x, M.allows w i run x → Model.noResharing x) (x : Move S)
    (g : Config S) (hu : g.log.Unmoved) : Leaves (fun r => r.2.log.Unmoved) (M.answer x g) := by
  cases x with
  | oracle o => exact Leaves.map _ (Leaves.of_forall (fun _ => hu) _)
  | step i run y =>
    simp only [Model.answer]; split_ifs with hc
    · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun c _ =>
        Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ j run' h new aux ⟨o, n, he⟩ => ?_
      rcases List.mem_cons.1 he with he | he
      · simp only [Event.step.injEq] at he
        obtain ⟨rfl, rfl, rfl, -, -⟩ := he
        exact hM _ _ _ _ hc.2.1
      · exact hu j run' h new aux ⟨o, n, he⟩
    · exact hu
  | corrupt i =>
    simp only [Model.answer]; split_ifs
    · intro j run' h new aux ⟨o, n, he⟩
      exact hu j run' h new aux ⟨o, n, by simpa [Log.add] using he⟩
    · exact hu
  | ideal c a =>
    simp only [Model.answer]; split_ifs
    · exact Leaves.map _ (Leaves.of_forall (fun _ => hu) _)
    · exact hu

/-- The guessed set has `g` machines. It holds the corrupt machines and those that took part in a request for the
message, and leaves out the machine that anchors the key. -/
theorem guess_one [Fintype τ.Id] [IsEmpty S.Ask] (c₀ : Committee τ) (f g : ℕ) (E : Env O RO) (A : Adversary S (Forgery τ))
    (hinj : ∀ p, Injective (S.card p)) (him : ∀ p, univ.image (S.card p) = c₀.parties) (hg : g < #c₀.parties)
    (l : Fin 5) (d : Log S → τ.Card → Request τ → Prop) (exact : Bool) (Q : Log S → Forgery τ → τ.Id → Prop)
    (hd : ∀ (G : Finset τ.Id) (ga gs : Config S) (k : Kept S), Tracks ∅ G ga k gs →
      ∀ c r, d gs.log c r → ∃ i, S.card gs.log.pub i = c ∧ i ∉ G ∧ d ga.log c r)
    (size : ∀ (w : Log S) (a : Forgery τ), (Model.one c₀ f True : Model S).Fit w a.origin →
      ¬ (Model.one c₀ f True : Model S).Trivial w (d w) exact a.origin a.msg l →
      #(w.corrupted ∪ takers ∅ d w a.origin a.msg) ≤ g ∧ ∀ i, Q w a i → i ∉ w.corrupted ∪ takers ∅ d w a.origin a.msg) :
    (Model.one c₀ f True : Model S).adv E ∅ (((Model.one c₀ f True : Model S).forged l fun w =>
        (Model.one c₀ f True : Model S).New w (d w) exact l).anchored Q) A ≤
      ∑ G ∈ univ.powersetCard g, (Model.one c₀ g False : Model S).adv E G ((Model.one c₀ g False : Model S).forged 0 fun w =>
        (Model.one c₀ g False : Model S).New w (d w) exact 0) (guess true Model.noResharing ∅ G A) := by
  refine guess_split _ _ _ (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ => trivial) E A l 0 _ _ _ _
    (L := fun g => g.log.Unmoved) (Model.play_leaves _ _ _ (fun pub state shared i run h new aux ⟨o, n, he⟩ => by simp at he)
      (answer_unmoved _ fun _ _ _ _ h => h))
    (fun G w a => w.Unmoved ∧ takers ∅ d w a.origin a.msg ⊆ G ∧ w.Anchored a.origin (· ∉ G))
    (fun ga a hu hp hn ha => ?_) fun G hG a ga k gs ht hdv hp _ ⟨hu, hX, ha⟩ => ?_
  · obtain ⟨hs, hQ⟩ := size ga.log a (hp.2 _ .first) (hn _ .first)
    have hN : g < #(univ : Finset τ.Id) := by rwa [← card_image_of_injective univ (hinj ga.log.pub), him]
    have fill (Y : Finset τ.Id) (hY : ga.log.corrupted ∪ takers ∅ d ga.log a.origin a.msg ⊆ Y) (hc : g ≤ #Y)
        (hA : ∀ G ⊆ Y, ga.log.Anchored a.origin (· ∉ G)) : ∃ G ∈ univ.powersetCard g, (∀ i, ga.log.Corrupt i → i ∈ G) ∧
          ga.log.Unmoved ∧ takers ∅ d ga.log a.origin a.msg ⊆ G ∧ ga.log.Anchored a.origin (· ∉ G) := by
      obtain ⟨G, h₁, h₂, h₃⟩ := exists_subsuperset_card_eq hY hs hc
      exact ⟨G, mem_powersetCard.2 ⟨subset_univ _, h₃⟩, fun i hi => h₁ (mem_union_left _ ((Log.mem_corrupted _ _).2 hi)),
        hu, subset_union_right.trans h₁, hA G h₂⟩
    rcases ha with ha | ⟨c, hc, i, hi, hq, rest⟩
    · exact fill univ (subset_univ _) hN.le fun _ _ => .inl ha
    · refine fill (univ.erase i) (fun j hj => mem_erase.2 ⟨fun e => hQ i hq (e ▸ hj), mem_univ _⟩)
        (by rw [card_erase_of_mem (mem_univ i)]; omega) fun G hG => .inr ⟨c, hc, i, hi, fun h => ?_, rest⟩
      exact (mem_erase.1 (hG h)).1 rfl
  · have hus : gs.log.Unmoved := fun i run h new aux hs => hu i run h new aux ((ht.started_s i run _).1 hs).2
    have hcom : a.origin.com = c₀ := (hp.2 _ .first).1
    refine ⟨⟨ht.born ha, fun h hr => ?_⟩, fun h hl => ?_⟩
    · rw [hus.reach hr]
      refine ⟨hcom, le_trans (card_le_card (t := G.image (S.card gs.log.pub)) fun c hc => ?_)
        (card_image_le.trans (mem_powersetCard.1 hG).2.le)⟩
      obtain ⟨hcp, hnh⟩ := mem_filter.1 hc
      rw [hcom, ← him gs.log.pub] at hcp
      obtain ⟨i, -, rfl⟩ := mem_image.1 hcp
      by_contra hni
      exact hnh ⟨⟨i, rfl, trivial⟩, fun ⟨j, hj, hcj, _⟩ => hni (mem_image.2 ⟨j, (ht.corrupt_s hdv j).1 hcj, hj⟩)⟩
    · rw [hus.line hl]
      rintro ⟨r, hr, c, -, hdr⟩
      obtain ⟨i, hi, hiG, hda⟩ := hd G ga gs k ht c r hdr
      refine hiG (hX (mem_filter.2 ⟨mem_univ _, notMem_empty _, r, hr, ?_⟩))
      rw [← ht.pub, hi]; exact hda

section Sizes
variable [Fintype τ.Id] {c₀ : Committee τ} {f : ℕ} (hinj : ∀ p, Injective (S.card p))
  (him : ∀ p, univ.image (S.card p) = c₀.parties) {d : Log S → τ.Card → Request τ → Prop} {exact : Bool} {w : Log S}
  {a : Forgery τ} (fit : (Model.one c₀ f True : Model S).Fit w a.origin)
include hinj him fit
/-- The machines of a set whose cards are corrupt or meet `P` are no more than such parties of the committee. -/
theorem card_le_parties {P : τ.Card → Prop} {X : Finset τ.Id} (hX : ∀ i ∈ X, P (S.card w.pub i) ∨ w.Corrupt i) :
    #X ≤ #{c ∈ a.origin.com.parties | P c ∨ ¬ (Model.one c₀ f True : Model S).Honest w a.origin c} := by
  rw [← card_image_of_injective X (hinj w.pub)]
  refine card_le_card fun c hc => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
  rw [mem_filter, fit.1, ← him w.pub]
  exact ⟨mem_image_of_mem _ (mem_univ i), (hX i hi).imp_right fun h hh => hh.2 ⟨i, rfl, h, fun h => h.1⟩⟩
theorem size_zero (t : ¬ (Model.one c₀ f True : Model S).Trivial w (d w) exact a.origin a.msg 0) :
    #(w.corrupted ∪ takers ∅ d w a.origin a.msg) ≤ f ∧
      ∀ i, w.Spared a i → i ∉ w.corrupted ∪ takers ∅ d w a.origin a.msg := by
  have e : takers ∅ d w a.origin a.msg = ∅ := eq_empty_of_forall_notMem fun i hi => by
    obtain ⟨-, -, r, hr, h⟩ := mem_filter.1 hi
    exact t ⟨r, hr, _, by rw [fit.1, ← him w.pub]; exact mem_image_of_mem _ (mem_univ i), h⟩
  rw [e, union_empty]
  refine ⟨le_trans ?_ fit.2, fun i hi h => hi ((Log.mem_corrupted _ _).1 h)⟩
  simpa only [false_or] using card_le_parties hinj him fit (P := fun _ => False) fun i hi =>
    .inr ((Log.mem_corrupted _ _).1 hi)
theorem size_one (hd : ∀ c r, d w c r → w.Approved c r)
    (t : ¬ (Model.one c₀ f True : Model S).Trivial w (d w) exact a.origin a.msg 1) :
    #(w.corrupted ∪ takers ∅ d w a.origin a.msg) ≤ c₀.T - 1 ∧
      ∀ i, w.Bystander a i → i ∉ w.corrupted ∪ takers ∅ d w a.origin a.msg := by
  refine ⟨?_, fun i hi h => ?_⟩
  · have := (card_le_parties hinj him fit (X := w.corrupted ∪ takers ∅ d w a.origin a.msg)
      (P := fun c => ∃ r : Request τ, (r.share = a.origin ∧ r.msg = a.msg) ∧ d w c r) fun i hi =>
      (mem_union.1 hi).symm.imp (fun h => (mem_filter.1 h).2.2) (Log.mem_corrupted _ _).1).trans_lt (not_le.1 t)
    rw [fit.1] at this; omega
  · rcases mem_union.1 h with h | h
    · exact hi.1 ((Log.mem_corrupted _ _).1 h)
    · obtain ⟨-, -, r, hr, h⟩ := mem_filter.1 h
      obtain ⟨j, hj, run, hs⟩ := hd _ _ h
      exact hi.2 run r hr.1 hr.2 (hinj _ hj ▸ hs)
end Sizes

theorem Proof.adaptiveOne : AdaptiveOne := by
  intro τ O RO S _ _ c₀ f E A hinj him hf hT
  have approved (G : Finset τ.Id) (ga gs : Config S) (k : Kept S) (ht : Tracks ∅ G ga k gs) (c r) :
      gs.log.Approved c r → ∃ i, S.card gs.log.pub i = c ∧ i ∉ G ∧ ga.log.Approved c r := fun ⟨i, hi, run, hs⟩ =>
    ⟨i, hi, ((ht.started_s ..).1 hs).1, i, ht.pub ▸ hi, run, ((ht.started_s ..).1 hs).2⟩
  have answered (G : Finset τ.Id) (ga gs : Config S) (k : Kept S) (ht : Tracks ∅ G ga k gs) (c r) :
      gs.log.Answered c r → ∃ i, S.card gs.log.pub i = c ∧ i ∉ G ∧ ga.log.Answered c r := fun ⟨y, i, hi, run, hs, hn⟩ =>
    ⟨i, hi, ((ht.started_s ..).1 hs).1, y, i, ht.pub ▸ hi, run, ((ht.started_s ..).1 hs).2, ((ht.noted_s ..).1 hn).2⟩
  exact ⟨guess_one c₀ f f E A hinj him (by omega) 0 Log.Approved false _ approved fun w a fit => size_zero hinj him fit,
    guess_one c₀ f f E A hinj him (by omega) 0 Log.Answered true _ answered fun w a fit => size_zero hinj him fit,
    guess_one c₀ f _ E A hinj him (by omega) 1 Log.Approved false _ approved
      fun w a fit => size_one hinj him fit fun _ _ h => h,
    guess_one c₀ f _ E A hinj him (by omega) 1 Log.Answered true _ answered fun w a fit t =>
      ⟨(size_one hinj him fit (fun _ _ ⟨_, i, hi, run, hs, _⟩ => ⟨i, hi, run, hs⟩) t).1, fun i hi h => by
        rcases mem_union.1 h with h | h
        · exact hi.1 ((Log.mem_corrupted _ _).1 h)
        · obtain ⟨-, -, r, hr, h⟩ := mem_filter.1 h
          exact hi.2 r hr.1 hr.2 h⟩⟩

/-! ## When the anchor costs nothing, and cards that are keys -/
theorem Proof.anchorOfEnough : AnchorOfEnough := by
  intro τ O RO S M w f hm out
  refine ⟨fun new => ?_, fun new => ?_⟩
  · have h := new _ .first
    by_contra hA
    refine h (le_trans out (card_le_card fun c hc => ?_))
    rw [mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    by_contra hn
    rw [not_or, not_not] at hn
    obtain ⟨i, e, hk⟩ := hc.2.resolve_right (not_not_intro hn.2)
    refine hA (.inr ⟨c, hc.1, i, e, ⟨fun hb => hn.2.2 ⟨i, e, hb, fun x => hm x.1⟩, fun run r a b s =>
      hn.1 ⟨r, ⟨a, b⟩, i, e, run, s⟩⟩, hk⟩)
  · have h := new _ .first
    by_contra hA
    refine h (le_trans out (card_le_card fun c hc => ?_))
    rw [mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    by_contra hn
    rw [not_or, not_not] at hn
    obtain ⟨i, e, hk⟩ := hc.2.resolve_right (not_not_intro hn.2)
    refine hA (.inr ⟨c, hc.1, i, e, ⟨fun hb => hn.2.2 ⟨i, e, hb, fun x => hm x.1⟩, fun r a b s =>
      hn.1 ⟨r, ⟨a, b⟩, e ▸ s⟩⟩, hk⟩)

theorem Proof.keyCardsFail : KeyCardsFail := by
  intro K _ a b hab N card hc
  refine ⟨fun h => ?_, fun ⟨P, h⟩ => ?_⟩
  · have := h (fun _ => a) (a₁ := 0) (a₂ := 1) (by simp [hc])
    simp at this
  · have h1 : a ∈ P := by rw [← h fun _ => a]; exact mem_image.2 ⟨0, mem_univ _, hc _ _⟩
    rw [← h fun _ => b] at h1
    obtain ⟨i, -, e⟩ := mem_image.1 h1
    exact hab (by rw [← e, hc])

/-! ## The cost of the reduction -/
theorem guessHost_calls [IsEmpty S.Ask] (b : Bool) (ok : Command τ ⊕ S.In → Prop) (G : Finset τ.Id) {c : ℕ}
    (hc : ∀ i run x t a, (S.step i run x t a).Calls (fun _ => true) c) (o : Move S → Bool) (u : ℕ)
    (ho : ∀ y, (o (.oracle y)).toNat = u) (x : Move S) (k : Kept S) {m : ℕ}
    (hm : (x.isOracle → u ≤ m) ∧ (x.isStep → u * c ≤ m ∧ (o x).toNat ≤ m)) : (guessHost b ok G x k).Calls o m := by
  cases x with
  | oracle y => exact ((Prog.Calls.call _).mono (ho y ▸ hm.1 rfl)).map
  | corrupt i => trivial
  | ideal _ a => exact isEmptyElim a
  | step i run x =>
    refine Prog.Calls.ite (Prog.Calls.ite trivial ?_) ((Prog.Calls.call _).mono (hm.2 rfl).2).map
    split
    · trivial
    · refine Prog.Calls.ite trivial (Prog.Calls.bind_le (a := u * c) (b := 0)
        (Prog.Calls.sample_bind fun t => Prog.Calls.via ?_ (hc ..)) (fun _ => trivial) (hm.2 rfl).1)
      rintro (y | a)
      · exact (Prog.Calls.call _).mono (by simp [ho])
      · exact isEmptyElim a
theorem Proof.guessCost : GuessCost := by
  intro τ O RO S _ α b ok C G A q s c hq hs hc
  refine ⟨fun x => Prog.Calls.map ?_, fun x => Prog.Calls.map ?_, fun x => Prog.Calls.map ?_⟩
  · simpa using Prog.Calls.serve_sum (o' := Move.isOracle) univ (fun b : Bool => if b then Move.isOracle else Move.isStep)
      (fun b => if b then 1 else c) (h := guessHost b ok G) (m := fun b => if b then q else s)
      (fun x k => guessHost_calls b ok G hc _ 1 (fun _ => rfl) x k (by cases x <;> simp [Move.isOracle, Move.isStep]))
      (fun b _ => by cases b; exacts [hs _, hq _]) _
  · simpa using Prog.Calls.serve (o' := Move.isStep) (k := 1) (h := guessHost b ok G)
      (fun x k => guessHost_calls b ok G hc _ 0 (fun _ => rfl) x k (by cases x <;> simp [Move.isStep])) (hs _) _
  · simpa using Prog.Calls.serve (k := 0) (h := guessHost b ok G)
      (fun x k => guessHost_calls b ok G hc _ 0 (fun _ => rfl) x k (by cases x <;> simp [Move.isStep])) (hs _) _
end Common.Threshold
