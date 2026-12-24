import NunatakCores.Proof.Reader.Opens
import MoulinCores.Proof.Counts
/-! # The honest signers keep the rules -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {B : Book p Γ} {s : Seen p} {V : Vault p}

theorem safe_of {x : Ask p} (h : s.Allows Q x) (hx : ∀ a, x ≠ .release a := by nofun) : Safe Q key x s V := ⟨h, fun a e => absurd e (hx a)⟩

theorem Inv.act (ok : Γ.Ok) (i : Inv Q g key B s V) {n r} (hr : B.At n r) (x : Act p Γ) :
    Runs Q g key (fun o s V => Inv Q g key o.2 s V) (B.act Q key.pub.pk n r x) s V := by
  have shows {y} (h1 : n ∈ B.spoiled) (h2 : (r.New n y ∨ r.Carries y) ∧ y ∈ B.made ∧ y ∉ B.shown ∧
      ∀ i, r.Names n i y → B.entered (n, i) = none) : s.Takes y := by
    obtain ⟨r', a, b, c⟩ := i.sound.spoiled n h1
    cases hr.unique a
    exact (i.linked.waiting _ n r y hr (B.pending_of (b _ (ok.hidden _)) (c _)) h2.1 h2.2.1 h2.2.2.1).2 h2.2.2.2
  cases x with
  | join j =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff]
    exact ⟨fun h => i.join hr h.1 h.2.1 h.2.2.1 h.2.2.2, fun _ => i⟩
  | fail j => simp only [Book.act, Runs.ite_iff, Runs.pure_iff]; exact ⟨i.fail, fun _ => i⟩
  | pass j =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff]
    exact ⟨fun h => i.pass ok hr h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2, fun _ => i⟩
  | nonce k v rest =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows Q (.nonce (n, k) v rest) := by_contra fun e => h.2.2 ((i.linked.made _).2 e)
    exact ⟨safe_of a, fun o ho => i.birth hr h.1 h.2.1 h.2.2 a ho (fun _ => rfl) rfl ⟨rfl, rfl⟩⟩
  | block k b v =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows Q (.block ((n, k), b) v) := by_contra fun e => h.2.2 ((i.linked.made _).2 e)
    exact ⟨safe_of a, fun o ho => i.birth hr h.1 h.2.1 h.2.2 a ho (fun _ => rfl) rfl ⟨rfl, rfl⟩⟩
  | enter k R =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have := i.enters ok hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 R
    exact ⟨safe_of this.1, this.2⟩
  | round k ρ v => simp only [Book.act, Runs.ite_iff, Runs.pure_iff]; exact ⟨fun h => i.round h.2.1 h.2.2, fun _ => i⟩
  | spoil => simp only [Book.act, Runs.ite_iff, Runs.pure_iff]; exact ⟨fun h => i.spoil hr h.1 h.2, fun _ => i⟩
  | showNonce m =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows Q (.showNonce m) := shows h.1 h.2
    exact ⟨safe_of a, fun o ho => i.shows ok hr h.1 (P := (· = .nonce m)) (k := .shown) (by rintro _ rfl; exact ⟨h.2.1, h.2.2.1⟩)
      (by simp) a ho rfl fun y => or_comm⟩
  | showBlock m =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    have a : s.Allows Q (.showBlock m) := shows h.1 h.2
    exact ⟨safe_of a, fun o ho => i.shows ok hr h.1 (P := (· = .block m)) (k := .shown) (by rintro _ rfl; exact ⟨h.2.1, h.2.2.1⟩)
      (by simp) a ho rfl fun y => or_comm⟩
  | showAttempt k =>
    simp only [Book.act, Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
    refine ⟨fun h => ?_, fun _ => i⟩
    obtain ⟨r', a, b, c⟩ := i.sound.spoiled n h.1
    cases hr.unique a
    obtain ⟨r', a, d, -, e⟩ := i.sound.entered _ h.2.1
    cases hr.unique a
    have plan := i.linked.plan _ r h.2.1 hr
    have names {y} (hy : (s.tries (n, k)).plan.Names y) : r.Names n k y := ⟨d, plan ▸ hy⟩
    have a : s.Allows Q (.spoil (n, k)) := by
      refine ⟨by_contra fun u => ?_, fun y hy => (i.linked.waiting _ n r y hr (B.pending_of (b _ (ok.hidden _)) (c _))
        (names hy).has (e y (names hy)) (h.2.2 y (names hy))).1 k (names hy) h.2.1⟩
      obtain ⟨c', u⟩ := Option.ne_none_iff_exists'.1 u
      obtain ⟨r', m, x, z, -⟩ := i.linked.settled _ c' u
      exact c _ (i.sound.tops (n, k) _ (by rw [z _ (ok.hidden _)]; nofun))
    exact ⟨safe_of a, fun o ho => i.shows ok hr h.1 (k := .spoiled (n, k)) (fun y hy => ⟨(names hy).has, e y (names hy)⟩)
      (by simp) a ho rfl fun y => or_congr_right ⟨fun u => plan ▸ u.2, names⟩⟩
  | top k j msg =>
    simp only [Book.act]
    split
    next v ρ u h1 h2 =>
      simp only [Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
      refine ⟨fun h => ?_, i.top (a := (n, k)) hr h1⟩
      have := i.settle (a := (n, k)) hr h1 h2 h
      exact ⟨safe_of this.1, this.2⟩
    next => exact i
  | hear k j w =>
    simp only [Book.act]
    split
    next v h1 =>
      simp only [digest, challengeOf, Runs.seq_iff, Runs.pure_iff, Runs.hash_iff]
      exact i.hear h1 w (by simp only [chalOf, muOf])
    next => exact i
  | openBlock k j b =>
    simp only [Book.act]
    split
    next st v h1 =>
      simp only [Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
      refine ⟨?_, fun _ => i⟩
      rintro ⟨rfl, h⟩
      rw [← Plan.at_slot] at h ⊢
      refine ⟨fun all => ?_, i.calls (a := (n, k)) hr h1 h⟩
      have := i.low (a := (n, k)) hr h1 h all
      exact ⟨safe_of this.1, this.2⟩
    next => exact i
  | tell k j ψ' =>
    simp only [Book.act]
    split
    next st v h1 =>
      simp only [Runs.ite_iff, Runs.pure_iff]
      refine ⟨fun _ => ?_, fun _ => i⟩
      split_ifs with h
      exacts [i.tell h1 h, i.close ..]
    next => exact i
  | openNonce k j =>
    simp only [Book.act]
    split
    next st v h1 =>
      simp only [Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
      refine ⟨?_, fun _ => i⟩
      rintro ⟨rfl, h⟩
      rw [← Plan.at_last] at h ⊢
      refine ⟨fun all => ?_, i.calls (a := (n, k)) hr h1 h⟩
      have := i.resp (a := (n, k)) hr h1 h all
      exact ⟨safe_of this.1, this.2⟩
    next => exact i
  | finish k j ψ =>
    simp only [Book.act]
    split
    next st v h1 =>
      simp only [Runs.ite_iff, Runs.pure_iff, Runs.map_iff]
      refine ⟨?_, fun _ => i⟩
      rintro ⟨rfl, all, tr⟩
      refine ⟨fun test => ⟨fun _ => ⟨i.release ok (a := (n, k)) hr all tr test, fun o ho => ?_⟩, fun _ => (i.close ..).sent _⟩,
        fun _ => i.close ..⟩
      rw [truly, direct_release] at ho
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      exact (i.close ..).sent _
    next => exact i
  | close k j => exact i.close ..

theorem Inv.step (ok : Γ.Ok) (i : Inv Q g key B s V) (x : Call p Γ) :
    Runs Q g key (fun o s V => Inv Q g key o.2 s V) (Book.step Q x B) s V := by
  cases x with
  | key =>
    refine ⟨safe_of trivial, fun o ho => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    exact i.keyed
  | propose r => exact i.propose ok r
  | act n x =>
    simp only [Book.step]
    split
    next k r h1 h2 => exact i.pub k h1 ▸ i.act ok h2 x
    next => exact i
  | drop j y =>
    simp only [Book.step, Runs.pure_iff]
    split
    next a h =>
      have : (B.close j a).kept j y = some .free := by simp [Book.close, Book.setPhase, Book.mark, h]
      exact (i.close j a).drop j y (by simp [this]) (by simp [this])
    next k h1 h => exact i.drop j y (by simp [h]) fun a e => h1 a (Option.some.inj (h.symm.trans e))
    next => exact i
  | restart j => exact i.restart j

theorem Inv.start : Inv Q g key ({} : Book p Γ) {} {} := by
  refine ⟨.start Q, nofun, ?_, ?_, ?_⟩ <;> constructor <;> simp [Book.At, Book.Pending]

theorem same_odds (ok : Γ.Ok) (A : Network p Γ (Bytes × Sig)) (g : Bytes → Out) :
    fixed (V := fun _ => Out) g (signing Q A) True = fixed (V := fun _ => Out) g (game Q (Prod.fst <$> around Q A)) True := by
  simp only [signing, game, play, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]
  refine congrArg _ (funext fun key => ?_)
  have run := (Runs.serve (Q := Q) (g := g) (key := key) (Inv Q g key)
    (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step Q x B) (by
      rintro (x | x) B s V i
      exacts [i, i.step ok x]) A {} {} {} .start).same
  rw [serve_map, fixed_fmap, mean_map]
  refine Eq.trans (mean_congr _ fun r hr => ?_) (congrArg (mean · _) run.1)
  obtain ⟨⟨⟨msg, σ⟩, B⟩, s, V⟩ := r
  have : s.signed = B.signed := (run.2 _ hr).linked.signed
  simp only [this, and_true]

/-! ## Counts -/
variable {c : Bytes ⊕ Ask p → ℕ} {j n : ℕ}
set_option maxRecDepth 8000 in
theorem costs_step (four : ∀ x, c (.inl x) ≤ j) (hj : 4 * j ≤ n) (one : ∀ x, c (.inr x) ≤ n) (x : Call p Γ) (B : Book p Γ) :
    MoulinCores.Costs c (Book.step Q x B) n := by
  have ask {β : Type} (y : Ask p) (f : y.Reply → β) : MoulinCores.Costs c (f <$> vault y) n := MoulinCores.Costs.map (MoulinCores.Costs.call (one y))
  cases x with
  | key => exact ask _ _
  | propose | drop | restart => trivial
  | act m x =>
    simp only [Book.step]
    split
    · cases x with
      | hear =>
        simp only [Book.act]
        split
        · have two {β : Type} (x : Bytes) (f : Out → Bytes) (k : Out → Out → β) :
              MoulinCores.Costs c (hash (p := p) x >>= fun o => hash (f o) >>= fun o' => pure (k o o')) (j + j) :=
            (MoulinCores.Costs.call (four _)).bind (fun _ => (MoulinCores.Costs.call (four _)).bind
              (fun _ => MoulinCores.Costs.pure _ 0) le_rfl) le_rfl
          exact MoulinCores.Costs.bind (a := j + j) (b := j + j) (two ..)
            (fun mu => MoulinCores.Costs.bind (a := j + j) (b := 0) (two ..) (fun _ => trivial) le_rfl) (by omega)
        · trivial
      | close => trivial
      | join | fail | pass | round | spoil => exact .ite trivial trivial
      | nonce | block | enter | showNonce | showBlock | showAttempt => exact .ite (ask _ _) trivial
      | top => simp only [Book.act]; split; exacts [.ite (ask _ _) trivial, trivial]
      | tell => simp only [Book.act]; split; exacts [.ite trivial trivial, trivial]
      | openBlock | openNonce => simp only [Book.act]; split; exacts [.ite (.ite (ask _ _) trivial) trivial, trivial]
      | finish i =>
        simp only [Book.act]
        split
        · split_ifs
          exacts [ask _ _, .pure _ _, .pure _ _, .pure _ _]
        · trivial
    · trivial
theorem costs_around {α : Type} (four : ∀ x, c (.inl x) ≤ j) (hj : 4 * j ≤ n) (one : ∀ x, c (.inr x) ≤ n) {A : Network p Γ α} {h m : ℕ}
    (hl : Law.Calls Sum.isLeft A h) (hr : Law.Calls Sum.isRight A m) : MoulinCores.Costs c (around Q A) (j * h + n * m) := by
  refine MoulinCores.Costs.serve ?_ (MoulinCores.Costs.two hl hr j n) _
  rintro (x | x) B
  exacts [MoulinCores.Costs.map (MoulinCores.Costs.call (four x)), costs_step four hj one x B]

theorem oneReader : OneReader := fun p Γ Q A ok =>
  ⟨le_antisymm (pr_le _ _ fun g => (same_odds ok A g).le) (pr_le _ _ fun g => (same_odds ok A g).ge), fun h m hl hr =>
    ⟨MoulinCores.costs_iff.1 ((costs_around (j := 1) (n := 4) (fun _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) hl hr).map.le (by omega)),
      MoulinCores.costs_iff.1 ((costs_around (j := 0) (n := 1) (fun _ => le_rfl) (by omega) (fun _ => le_rfl) hl hr).map.le (by omega))⟩⟩
end NunatakCores
