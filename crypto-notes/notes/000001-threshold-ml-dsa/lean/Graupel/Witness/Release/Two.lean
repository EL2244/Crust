import Graupel.Witness.Release.Bit
import Graupel.Witness.Release.TwoSpec
open Graupel.Proof Common.Hop
/-! # Graupel: an entry of the record excuses the request of its own run alone -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Live Graupel.Luck.Tie
open Graupel.Release (Entry entries padInputs Released)
open Graupel.Reuse (Plus ToldAt)
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator} {F : Primitives E} {T N n ρ : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task} {D : Dealt}
  {I : Finset Attempt} {msg : Bytes} {w : Conf F T N} {l : List Entry} {rid view : Digest} {β : Type}

/-! ## One signing run with the record -/
theorem Plays.early {p : Player F T N β} {P} (h : Plays g p w P) (early : Builds.Moves (Builds.Early F T N) p) :
    Noted g p w l fun r => P (r.1, r.2.1) ∧ r.2.2 = l := by
  show Sure g (p.serve (Control.noting (entries F T N)) (w, l)) _
  rw [serve_early entries_early early]
  exact sure_map.2 (Sure.mono h fun _ u => ⟨u, rfl⟩)
theorem early_open (pk x) : Builds.Moves (Builds.Early F T N) (Reuse.openRun F T N step ρ pk t t.signers rid x I msg) := by
  have round {x} (h : ∀ j, Builds.Early F T N (.step j ρ x)) := Builds.early_round h t.signers.toList
  unfold Reuse.openRun
  simp only [Misname.round_eq]
  exact (round fun _ => by exact trivial).bind fun _ => (Builds.early_asks _).bind fun _ => (Builds.early_asks _).bind fun _ =>
    (Builds.early_asks _).bind fun _ => (round fun _ => by exact trivial).bind fun _ => trivial
theorem round_new {vs j₀} {S : Prop} {live : ByAttempt (Kept E × Pick)} (L : List Party) (nd : L.Nodup) : ∀ {w : Conf F T N} {l}, Kept' D w →
    (j₀ ∈ L → State.run (w.state j₀) ρ = .told t rid view live) →
    (S → ∀ w' : Conf F T N, Kept' D w' → ∀ a, ∀ k ∈ live a, ∀ v ∈ vs a, ¬ Release.Opens w'.state t.signers (D.state E T N j₀).secrets a k v) →
    Noted g (round F T N ρ (.inr (.values vs)) L) w l fun r => ∀ e ∈ r.2.2, e ∈ l ∨ e.2.1 = ρ ∧ (S → e.1 ≠ j₀) := by
  induction L with
  | nil => exact fun _ _ _ _ => .inl
  | cons j L ih =>
    intro w l kept told shut
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    have same : Sure g ((model F T N).answer (.step j ρ (.inr (.values vs))) w) fun r => ∀ i, i ≠ j → r.2.state i = w.state i := by
      rw [Model.answer]
      split_ifs
      swap; · exact fun _ _ => rfl
      exact sure_skip fun _ => sure_skip fun _ => sure_pure.2 fun i ne => dif_neg ne
    refine sure_bind.2 (sure_map.2 ((same.and (kept.move _)).mono fun r ⟨same, kept'⟩ => Noted.map (Sure.mono (ih nd kept' (fun m => ?_) shut)
      fun _ all e m => (all e m).elim (fun m => (List.mem_append.1 m).symm.imp_right fun m => ?_) .inr)))
    · rw [same j₀ fun e => out (e ▸ m)]; exact told (.tail _ m)
    obtain ⟨i, run, vs', t', rid', view', live', a, k, v, x, now, value, o, rfl⟩ := Inside.mem_entries' m
    cases x
    refine ⟨rfl, fun s => ?_⟩
    rintro (rfl : j = j₀)
    cases (told (.head _)).symm.trans now
    exact shut s w kept a k value.1 v value.2 ((kept j).secrets ▸ o)
variable {κ : Keys} {a₀ : Fin (T - 1) → RQ} {K : Party × Party → Key} {blocks : List E.Block} {u : Party → Seed} {b : Digest × Bodies}
  {cmd : Party → ℕ → Command types → Prop} {left : Party → ByAttempt (Kept E)} {lie : Fin P4 → Fin P4}
  (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (small : #t.signers ≤ 4) (most : N ≤ 128)
  (exact : Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : E.Alike) (passes : ∀ b, E.passes b)
include few many good most passes in
theorem noted_run {F' : Primitives E} {R : Prop} (exact : R → Two.Up.Setup.Exact (setup E T N C) κ.below) (alike : R → E.Alike) (sh : Shape κ.table C n cmd w.log) (short : n ≤ 2 ^ 29) (fresh : ∀ j c, ¬ cmd j ρ c)
    (batch : Live.Batch F T N g (dealtBy F' T N κ a₀ K) t b.1 b.2 blocks u) (held : Kept' (dealtBy F' T N κ a₀ K) w)
    (h : ∀ j ∈ t.signers, Holding F T N g (dealtBy F' T N κ a₀ K) ρ t b.1 view b.2 blocks u I j (left j) (w.state j)) {a} (m : a ∈ I)
    {α} (eb : blocks[a.val / 7]? = some (E.eval κ.table α)) {j₀} (m₀ : j₀ ∈ t.signers)
    (truth : R → ∀ {before r view a y α} {w' : Conf F T N}, ToldAt F T N g (dealtBy F' T N κ a₀ K) ρ t b.1 blocks u I msg before r w'.state view →
      Shape κ.table C (n + 256) (Plus cmd ρ (request T N κ.table.pk t b.1 I msg) t.signers) w'.log →
      (∀ j ∈ t.signers, (before j).secrets = dealt F' T N κ a₀ K j ∧ (before j).Alive b.1) → r.picks a = some y →
      blocks[a.val / 7]? = some (E.eval κ.table α) → GoodChallenge y.2.2.2 ∧
        r.values a = some (rejectionTest (generate (seedOf κ.sk) α) a.position y.2.2.2 κ.s κ.Γ).1) :
    let q := request T N κ.table.pk t b.1 I msg
    let c := challenges g κ.table.A (digestOf g κ.table.pk msg) (∑ j ∈ t.signers, maskedW F (dealt F' T N κ a₀ K j) t.signers (u j) b.1 a (E.eval κ.table α))
    Noted g (reported F T N ρ lie κ.table.pk t b I msg) w l fun z => Shape κ.table C (n + 384) (Plus cmd ρ q t.signers) z.2.1.log ∧
      w.log.events ⊆ z.2.1.log.events ∧ Kept' (dealtBy F' T N κ a₀ K) z.2.1 ∧ l ⊆ z.2.2 ∧
      (∀ j ∈ t.signers, z.2.1.state j = (State.store (w.state j) b.1 (.ready t view b.2 fun a => if a ∈ I then none else left j a)).put ρ .idle) ∧
      (∀ e ∈ z.2.2, e ∈ l ∨ e.2.1 = ρ ∧ (R ∧ (∀ v, lie v ≠ v) → e.1 ≠ j₀)) ∧
      ((firstGood c).isSome → ∃ y, ∀ j ∈ t.signers, Finished F T N z.2.1.log y j q ∧ z.2.1.log.Started j ρ (.sign q)) ∧
      (R → lie = id → Meets κ.s κ.Γ a.position true (residues (seedOf κ.sk) α) c → ∃ x, ∀ j ∈ t.signers, (j, ρ, x) ∈ z.2.2) := by
  intro q c
  have room := room_of many good
  have has a (m : a ∈ I) : (blocks[a.val / 7]?).isSome := by
    obtain ⟨_, -, e, -⟩ := (h j₀ m₀).has a m
    simpa only [made, Option.isSome_map] using Option.isSome_of_mem e
  refine Noted.bind (Plays.early (Sure.and (plays_open (D := dealtBy F' T N κ a₀ K) (msg := msg) good sh short fresh batch h ⟨a, m⟩)
    (plays_kept held _)) (early_open ..)) ?_
  rintro ⟨⟨_, r⟩, w', l⟩ ⟨⟨⟨sh, sub, view₁, o, told, logs⟩, held'⟩, rfl⟩
  dsimp only at sh sub told logs held' ⊢
  have secrets j (m : j ∈ t.signers) : (State.store (w.state j) b.1 (.ready t view b.2 fun a => if a ∈ I then none else left j a)).secrets =
    dealt F' T N κ a₀ K j ∧ (State.store (w.state j) b.1 (.ready t view b.2 fun a => if a ∈ I then none else left j a)).Alive b.1 :=
    ⟨(h j m).secrets, _, _, _, _, update_self ..⟩
  have alive j (m : j ∈ t.signers) : State.Alive (w'.state j) b.1 := by rw [told.state j m]; exact ⟨_, _, _, _, update_self ..⟩
  have listed := told_listed told has lie
  have pick j (first : firstGood c = some j) : ∃ y, r.picks a = some y ∧ y.2.2.2 = c j := by
    obtain ⟨k, ct, found⟩ := offset_of first
    have pick := told.picks a m _ eb
    dsimp only at pick
    erw [found, Option.map_some] at pick
    exact ⟨_, pick, by dsimp only⟩
  have gets : R ∧ lie = id ∧ Meets κ.s κ.Γ a.position true (residues (seedOf κ.sk) α) c → Noted g (round F T N ρ
      (.inr (.values fun a => (r.values a).map lie)) t.signers.toList) w' l fun z => ∃ x, ∀ j ∈ t.signers, (j, ρ, x) ∈ z.2.2 := by
    rintro ⟨right, rfl, j, first, yes⟩
    have exact := exact right; have alike := alike right
    obtain ⟨y, pick, ec⟩ := pick j first
    obtain ⟨fine, value⟩ := truth right told sh secrets pick eb
    rw [← ec] at yes
    let k (j : Party) := (keptOf F ((dealtBy F' T N κ a₀ K).state E T N j).secrets t.signers (u j) b.1 a (E.eval κ.table α), y.2.2)
    let x (j : Party) := padInputs F ((dealtBy F' T N κ a₀ K).state E T N j).secrets (F.hash (.values (F.hash (.openers view₁ o))
      fun a => (r.values a).map id)) a (k j) (rejectionTest (generate (seedOf κ.sk) α) a.position y.2.2.2 κ.s κ.Γ).1
    refine Sure.mono (round_gets (ent := entries F T N) (z := fun j => (j, ρ, x j)) _ t.signers.nodup_toList held'
      (fun j m c => (good j (mem_toList.1 m)).2 ((sh.corrupt j).1 c))
      (by have := sh.short; have : t.signers.toList.length ≤ 128 := by simpa using card_le_univ t.signers
          omega) (fun j m => ⟨told_run told (mem_toList.1 m), alive j (mem_toList.1 m), listed j⟩) fun w'' held'' j _ now _ _ => ?_)
      fun _ ⟨_, got⟩ => ⟨x j₀, fun j m => ?_⟩
    · simp only [entries, now]
      refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
      rw [show liveAt F T N g (dealtBy F' T N κ a₀ K) t b.1 blocks u I r j a = some (k j) from mem_live.2 ⟨m, _, eb, y, pick, rfl⟩, value,
        Option.map_some, Option.bind_some, Option.bind_some, (held'' j).secrets]
      exact if_pos (((reads_clear held'' few many room most exact (k := k j) rfl (passes _) fine j).2 _).2 ⟨rfl, yes⟩)
    · simpa only [x, k, padInputs, Evaluator.lockInput, alike.value, alike.reject, alike.switch, Dealt.state, keptOf]
        using got j (mem_toList.2 m)
  refine Sure.mono (Sure.and (Sure.and (Plays.lift (round_message sh (by omega) (fun j m => (good j m).2) fun j m => ⟨_, rfl,
      (step_told (told_run told m) (alive j m) (listed j)).and (Reuse.step_closes (told_run told m) (alive j m) (listed j))⟩) held')
    (round_new (S := R ∧ ∀ v, lie v ≠ v) _ t.signers.nodup_toList held' (fun _ => told_run told m₀) fun lies w'' held'' a' k mk v mv opens => ?_))
    (show Noted g _ w' l fun z => R ∧ lie = id ∧ Meets κ.s κ.Γ a.position true (residues (seedOf κ.sk) α) c → ∃ x, ∀ j ∈ t.signers, (j, ρ, x) ∈ z.2.2 from
      if p : _ then Sure.mono (gets p) fun _ u _ => u else sure_all _ fun _ u => (p u).elim)) ?_
  · obtain ⟨n, b', eb', y, pick', rfl⟩ := mem_live.1 mk
    obtain ⟨id, rfl⟩ := batch.streams _ (List.mem_of_getElem? eb')
    obtain ⟨fine, value⟩ := truth lies.1 told sh secrets pick' eb'
    rw [Option.mem_def, value] at mv
    exact lies.2 _ ((Option.some.inj mv).trans (((reads_clear held'' few many room most (exact lies.1) (α := g (.streams id)) rfl (passes _) fine j₀).2 _).1 opens).1)
  rintro ⟨_, w'', l'⟩ ⟨⟨⟨⟨sh', yes, -, sub'⟩, held'', more⟩, new⟩, got⟩
  refine ⟨sh', List.Subset.trans sub sub', held'', more, fun j m => ?_, new, fun live => ?_, fun x e u => got ⟨x, e, u⟩⟩
  · obtain ⟨_, -, ⟨-, e⟩, -⟩ := yes j m
    exact e.trans (by rw [told.state j m]; exact Reuse.put_put ..)
  obtain ⟨j, first⟩ := Option.isSome_iff_exists.1 live
  obtain ⟨y, pick, -⟩ := pick j first
  refine ⟨(view₁, o, fun a => (r.values a).map lie), fun i n => ?_⟩
  obtain ⟨⟨_, s⟩, _, second⟩ := logs i n
  obtain ⟨_, -, ⟨⟨_, rfl, -⟩, -⟩, third⟩ := yes i n
  exact ⟨⟨⟨a, by dsimp only; rw [told.values a, pick]; rfl⟩, ρ, _, _, ⟨_, _, sub' s⟩, ⟨_, _, _, sub' s, .head _⟩, sub' second, third⟩, _, _, sub' s⟩

/-! ## Two runs -/
variable {I₁ I₂ : Finset Attempt} {m₁ m₂ : Bytes} {a₁ a₂ : Attempt} {α : Streams}
variable (F T N t I₁ I₂ m₁ m₂ msg) in
def twoRuns (pk : PK) (b : Digest × Bodies) : Player F T N (Forgery types) := reported F T N 1 id pk t b I₁ m₁ >>= fun _ =>
  reported F T N 2 (· + 1) pk t b I₂ m₂ >>= fun _ => breaker F T N pk msg
variable (g κ m₁ m₂ a₁ a₂ α) in
/-- The first good challenge of attempt a₁ is accepted, and attempt a₂ has a good challenge. -/
def Both (W : Attempt → Rounded) : Prop :=
  Meets κ.s κ.Γ a₁.position true (residues (seedOf κ.sk) α) (challenges g κ.table.A (digestOf g κ.table.pk m₁) (W a₁)) ∧
    (firstGood (challenges g κ.table.A (digestOf g κ.table.pk m₂) (W a₂))).isSome
include few many good small most exact alike passes in
theorem noted_two (h : Prepared F T N C g (dealtBy F T N κ a₀ K) t b w view blocks u) (held : Kept' (dealtBy F T N κ a₀ K) w)
    (has₁ : ∀ a ∈ I₁, t.Has a) (has₂ : ∀ a ∈ I₂, t.Has a) (apart : Disjoint I₁ I₂) (n₁ : a₁ ∈ I₁) (n₂ : a₂ ∈ I₂)
    (eb : blocks[a₁.val / 7]? = some (E.eval κ.table α)) {j₀} (m₀ : j₀ ∈ t.signers) :
    let q₁ := request T N κ.table.pk t b.1 I₁ m₁; let q₂ := request T N κ.table.pk t b.1 I₂ m₂
    Noted g (twoRuns F T N t msg I₁ I₂ m₁ m₂ κ.table.pk b) w [] fun z => z.1 = forged T N g κ.table.pk msg ∧
      Shape κ.table C 1408 (Plus (Plus (Began t) 1 q₁ t.signers) 2 q₂ t.signers) z.2.1.log ∧ (∀ x, (j₀, 2, x) ∉ z.2.2) ∧
      (Both g κ m₁ m₂ a₁ a₂ α (roundedAt F t w.state b.1) → ∃ x y₁ y₂, ∀ j ∈ t.signers, (j, 1, x) ∈ z.2.2 ∧
        (Finished F T N z.2.1.log y₁ j q₁ ∧ z.2.1.log.Started j 1 (.sign q₁)) ∧ Finished F T N z.2.1.log y₂ j q₂) := by
  intro q₁ q₂
  obtain ⟨α₂, eb₂⟩ : ∃ α₂, blocks[a₂.val / 7]? = some (E.eval κ.table α₂) := by
    have := ((h.ready j₀ m₀).has a₂).2 (has₂ a₂ n₂)
    rw [made, Option.isSome_map, Option.isSome_map] at this
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨id, rfl⟩ := h.batch.streams k (List.mem_of_getElem? e)
    exact ⟨_, e⟩
  refine (noted_run (R := True) few many good most passes (fun _ => exact) (fun _ => alike) h.shape (by omega) (fun _ _ u => by cases u.1) h.batch held
    (fun j m => h.holding one_ne_zero has₁ m) n₁ eb m₀ fun _ _ _ _ _ _ _ _ told _ s => toldAt_true told (fun j m => (s j m).1) few many good small most exact
      alike passes).bind ?_
  rintro ⟨_, w₁, l₁⟩ ⟨sh₁, -, held₁, -, state₁, new₁, done₁, got₁⟩
  refine (noted_run (R := True) (view := view) (left := fun j a => if a ∈ I₁ then none else (made F T N g (dealtBy F T N κ a₀ K) t b.1 blocks u j a).map (·.1))
    few many good most passes (fun _ => exact) (fun _ => alike) sh₁ (by omega) (by rintro _ _ (⟨u, -⟩ | ⟨-, u, -⟩) <;> cases u) h.batch held₁
    (fun j m => ?_) n₂ eb₂ m₀ fun _ _ _ _ _ _ _ _ told _ s => toldAt_true told (fun j m => (s j m).1) few many good small most exact alike passes).bind ?_
  · have old := h.holding (ρ := 2) two_ne_zero has₂ m
    dsimp only at state₁ ⊢
    rw [state₁ j m]
    exact ⟨old.secrets, (update_of_ne (show 2 ≠ 1 by decide) Run.idle (State.run (w.state j))).trans old.idle, update_self .., fun a n => by
      simpa only [if_neg (disjoint_right.1 apart n)] using old.has a n⟩
  rintro ⟨_, w₂, l₂⟩ ⟨sh₂, sub₂, held₂, more₂, -, new₂, done₂, -⟩
  refine Sure.mono (Plays.early (plays_breaker w₂) (Builds.early_asks _)) ?_
  rintro ⟨_, _, l₃⟩ ⟨⟨rfl, rfl⟩, rfl⟩
  refine ⟨rfl, sh₂, fun x m => ?_, fun ⟨yes, live⟩ => ?_⟩
  · rcases new₂ _ m with m | ⟨-, no⟩
    · rcases new₁ _ m with m | ⟨e, -⟩
      · cases m
      · exact absurd (show 2 = 1 from e) (by decide)
    · exact no ⟨trivial, next_ne⟩ rfl
  rw [h.rounded eb] at yes
  rw [h.rounded eb₂] at live
  obtain ⟨x, got⟩ := got₁ trivial rfl yes
  obtain ⟨y₁, done₁⟩ := done₁ (let ⟨_, e, _⟩ := yes; Option.isSome_of_mem e)
  obtain ⟨y₂, done₂⟩ := done₂ live
  refine ⟨x, y₁, y₂, fun j m => ⟨more₂ (got j m), ?_, (done₂ j m).1⟩⟩
  obtain ⟨⟨s, run, _, _, ⟨_, _, e₁⟩, ⟨_, _, _, e₂, e₂'⟩, e₃, e₄⟩, _, _, e₅⟩ := done₁ j m
  exact ⟨⟨s, run, _, _, ⟨_, _, sub₂ e₁⟩, ⟨_, _, _, sub₂ e₂, e₂'⟩, sub₂ e₃, sub₂ e₄⟩, _, _, sub₂ e₅⟩
theorem two_eq (win : Forgery types × Conf F T N × List Entry → Prog Oracle Oracle.Ans Prop) :
    Release.play F T N C (afterTwo F T N t I₁ I₂ m₁ m₂ msg) >>= win = batchThen F T N C t fun κ y =>
      (twoRuns F T N t msg I₁ I₂ m₁ m₂ κ.table.pk y.1).serve (Release.answer F T N) (y.2, []) >>= win := by
  have := play_dealt (C := C) fun tb => prepare F T N t >>= twoRuns F T N t msg I₁ I₂ m₁ m₂ tb.pk
  have early : Builds.Moves (Builds.Early F T N) (prepare F T N t) := by
    unfold prepare
    iterate 4 refine (Builds.early_round (fun _ => by exact trivial) _).bind fun _ => ?_
    trivial
  erw [this]
  unfold batchThen
  simp only [LawfulMonad.bind_assoc, serve_noted]
  simp only [show Release.answer F T N = noting (entries F T N) from rfl, serve_early entries_early early, bind_map_left]
theorem batch_bad {ε : ℝ} (room : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) :
    (Env.random Oracle.dist).Pr (batchThen F T N C t fun κ _ => pure (¬ Two.Up.Setup.Exact (setup E T N C) κ.below)) ≤ ε + 2 ^ (-193 : ℝ) := by
  refine le_of_eq_of_le (congrArg _ ?_) (bad_le room most few pos right (fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a =>
    sample (unif (Party × Party → Key)) >>= fun K => (fun _ => κ) <$> (prepare F T N t).serve (model F T N).answer
      ((dealtBy F T N κ a K).start F C)) id fun _ _ => sure_skip fun _ => sure_skip fun _ => sure_map.2 (sure_all _ fun _ => rfl))
  simp only [batchThen, LawfulMonad.bind_assoc, bind_map_left, id]
theorem batch_map {γ : Type} (f : β → γ) (k : Keys → (Digest × Bodies) × Conf F T N → Prog Oracle Oracle.Ans β) :
    f <$> batchThen F T N C t k = batchThen F T N C t fun κ y => f <$> k κ y := by simp only [batchThen, _root_.map_bind]
theorem batch_le {k k' k'' : Keys → (Digest × Bodies) × Conf F T N → Prog Oracle Oracle.Ans Prop}
    {P : ((z : Oracle) → z.Ans) → Keys → (Fin (T - 1) → RQ) → (Party × Party → Key) → (Digest × Bodies) × Conf F T N → Prop}
    (start : ∀ g κ a K, Plays g (prepare F T N t) ((dealtBy F T N κ a K).start F C) (P g κ a K))
    (h : ∀ g κ a K y, (∃ s, Opens κ.table.pk s) → P g κ a K y → fixed g (k κ y) True ≤ fixed g (k' κ y) True + fixed g (k'' κ y) True) :
    (Env.random Oracle.dist).Pr (batchThen F T N C t k) ≤
      (Env.random Oracle.dist).Pr (batchThen F T N C t k') + (Env.random Oracle.dist).Pr (batchThen F T N C t k'') :=
  random_le _ fun g => fixed_le (Inside.sure_opens.mono fun κ opens => fixed_le (sure_all _ fun a => fixed_le (sure_all _ fun K =>
    fixed_le (Sure.mono (start g κ a K) fun y u => h g κ a K y opens u))))
/-- The calls that decide Both. -/
def probeTwo (m₁ m₂ : Bytes) (a₁ a₂ : Attempt) (κ : Keys) (α : Streams) (W : Attempt → Rounded) : Prog Oracle Oracle.Ans Bool :=
  call (Oracle.H κ.table.pk.encode) >>= fun o => stage κ.table.A (take 64 o) m₁ (W a₁) >>= fun c => stage κ.table.A (take 64 o) m₂ (W a₂) >>=
    fun c' => pure (decide (Meets κ.s κ.Γ a₁.position true (residues (seedOf κ.sk) α) c ∧ (firstGood c').isSome))
theorem probeTwo_no {W} (no : ¬ Both g κ m₁ m₂ a₁ a₂ α W) : fixed g (probeTwo m₁ m₂ a₁ a₂ κ α W) true = 0 := by
  refine fixed_false (P := False) ?_ id
  unfold probeTwo
  with_reducible refine Sure.next (sure_ask _) (Sure.next (sure_stage κ.table.pk ..) (Sure.next (sure_stage κ.table.pk ..) (sure_pure.2 fun e => ?_)))
  rw [decide_eq_true_eq] at e
  exact no e
theorem avg_times {X : Type} (p : PMF X) (f : X → ℝ≥0∞) (c : ℝ≥0∞) : avg p (fun x => f x * c) = avg p f * c := by
  simp only [avg, ← mul_assoc, ENNReal.tsum_mul_right]
theorem probeTwo_low (ne : m₁ ≠ m₂) (W T) (apart : Luck.Tie.Apart κ.table.A) (new : ∀ x, T (.H x) = none) :
    meets κ.s κ.Γ a₁.position true (residues (seedOf κ.sk) α) * Builds.Value.found ≤
      lazy Oracle.dist (probeTwo m₁ m₂ a₁ a₂ κ α W) T true + (slip + (slip + (slip + 0))) := by
  refine key_low _ new (mul_le_one' (meets_le ..) Builds.Value.found_le) fun o T' old fresh => ?_
  rw [meets, ← avg_times]
  refine stage_low apart (length_take' (by norm_num) o) _ old (fresh _) (by simp)
    (fun _ => mul_le_one' (by split_ifs <;> simp) Builds.Value.found_le) fun c T'' L old' len only => ?_
  split_ifs with yes
  swap; · rw [zero_mul]; exact zero_le
  rw [one_mul]
  refine stage_low apart (length_take' (by norm_num) o) _ old' (fun m => (only _ m).elim (fresh _) fun e => ne e.symm) (by simp [len])
    (fun _ => by split_ifs <;> simp) fun c' _ _ _ _ _ => le_trans ?_ (decided_low _)
  simp only [yes, true_and]
  rfl
theorem twoMessages : TwoMessages := fun E F T N C t I₁ m₁ few many good any has I₂ m₂ ε any₂ has₂ apart ne small most pos right alike passes => by
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  obtain ⟨a₁, n₁⟩ := any; obtain ⟨a₂, n₂⟩ := any₂
  have room := room_of many good
  let bad (κ : Keys) : Prop := ¬ Two.Up.Setup.Exact (setup E T N C) κ.below
  have rare : (Env.random Oracle.dist).Pr (batchThen F T N C t fun κ _ => pure (bad κ)) ≤ _ := batch_bad room most few pos right
  have often (msg) (win : Forgery types × Conf F T N × List Entry → Prog Oracle Oracle.Ans Prop) (loses : ∀ g (κ : Keys) rid (w : Conf F T N) l x y₁ y₂,
      let q₁ := request T N κ.table.pk t rid I₁ m₁; let q₂ := request T N κ.table.pk t rid I₂ m₂
      Shape κ.table C 1408 (Plus (Plus (Began t) 1 q₁ t.signers) 2 q₂ t.signers) w.log → (∀ j ∈ t.signers, (j, 1, x) ∈ l ∧
        (Finished F T N w.log y₁ j q₁ ∧ w.log.Started j 1 (.sign q₁)) ∧ Finished F T N w.log y₂ j q₂) →
      Sure g (win (forged T N g κ.table.pk msg, w, l)) Not) : (Env.random Oracle.dist).Pr
      (Release.play F T N C (afterTwo F T N t I₁ I₂ m₁ m₂ msg) >>= win) ≤ 1 - (1 / 12 - (ε + 2 ^ (-193 : ℝ))) := by
    let rest (κ : Keys) (y : (Digest × Bodies) × Conf F T N) :=
      (twoRuns F T N t msg I₁ I₂ m₁ m₂ κ.table.pk y.1).serve (Release.answer F T N) (y.2, []) >>= win
    have either := batch_le (F := F) (C := C) (t := t) (k := fun κ y => (fun x => ¬ x ∨ bad κ) <$> rest κ y) (k' := fun κ y => Not <$> rest κ y)
      (k'' := fun κ _ => pure (bad κ)) (P := fun _ _ _ _ _ => True) (fun _ _ _ _ => sure_all _ fun _ => trivial) fun g κ _ _ y _ _ => by
        by_cases v : bad κ
        · rw [fixed_one (p := pure (bad κ)) v]; exact (PMF.coe_le_one ..).trans le_add_self
        · simp only [v, or_false]; exact le_self_add
    rw [← batch_map, pr_not, ← two_eq] at either
    have low : ENNReal.ofReal (rateOf true) * Builds.Value.found * Builds.Value.found ≤ avg keyGenDist (fun κ => avg (unif Streams) fun α =>
        meets κ.s κ.Γ a₁.position true (residues (seedOf κ.sk) α) * Builds.Value.found) + (.ofReal (2 ^ (-1480 : ℝ)) + .ofReal (2 ^ (-3100 : ℝ))) := by
      simp only [avg_times]
      exact (mul_le_mul_left (meets_dealt ..) _).trans ((add_mul ..).trans_le (add_le_add_right (mul_le_of_le_one_right' Builds.Value.found_le) _))
    have := (real_low (by rw [add_zero, ← add_assoc, ← two_mul, ← add_one_mul]; norm_num) (low.trans (add_le_add_left
      (batch_low passes few many good (has a₁ n₁) (fun _ _ => mul_le_one' (meets_le ..) Builds.Value.found_le) (probeTwo m₁ m₂ a₁ a₂)
        (fun κ α W T apart new => probeTwo_low ne W T apart new) _ fun g κ a₀ K b w view blocks u α h eb => ?_) _))).trans either
    · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num [rateOf])] at this
      have f := Builds.Value.found_ge
      have least : (1 : ℝ) / 12 + 1 / 2 ^ 20 ≤ rateOf true * Builds.Value.found.toReal * Builds.Value.found.toReal := by
        rw [rateOf, if_pos rfl]; nlinarith
      exact le_sub_comm.1 (sub_le_iff_le_add.2 ((le_sub_iff_add_le.2 least).trans (this.trans (add_le_add_right rare _))))
    by_cases both : Both g κ m₁ m₂ a₁ a₂ α (roundedAt F t w.state b.1)
    swap; · exact (probeTwo_no both).trans_le zero_le
    refine (PMF.coe_le_one ..).trans_eq (fixed_one (sure_map.2 ?_)).symm
    by_cases exact : bad κ
    · exact sure_all _ fun _ => .inr exact
    refine sure_bind.2 (Sure.mono (noted_two few many good small most (not_not.1 exact) alike passes h h.held has has₂ apart n₁ n₂ eb m₀) ?_)
    rintro ⟨_, w, l⟩ ⟨rfl, sh, -, done⟩
    obtain ⟨x, y₁, y₂, done⟩ := done both
    exact (loses g κ b.1 w l x y₁ y₂ sh done).mono fun _ => .inl
  have excused {κ : Keys} {rid} {w : Conf F T N} {did I msg σ} (sh : Shape κ.table C 1408 (Plus (Plus (Began t) 1 (request T N κ.table.pk t rid I₁ m₁)
      t.signers) 2 (request T N κ.table.pk t rid I₂ m₂) t.signers) w.log) (h : ∀ j ∈ t.signers, did j (request T N κ.table.pk t rid I msg)) :
      ¬ (model F T N).New w.log did true 4 ⟨⟨κ.table.pk, committee T N⟩, msg, σ⟩ := fun u => by
    refine u _ .first ⟨request T N κ.table.pk t rid I msg, ⟨rfl, rfl⟩,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl (h i n)⟩),
      fun i n _ => h i n, fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩
    rcases sh.started _ _ _ s with (⟨-, u⟩ | ⟨m, -⟩) | ⟨m, -⟩
    · cases u
    all_goals exact e ▸ m
  refine ⟨?_, often _ _ fun g κ rid w l x y₁ _ sh done => sure_map.2 (sure_all _ fun _ u => excused sh
      (fun j m => ⟨(done j m).2.1.1, 1, (done j m).2.1.2, (done j m).1⟩) (u.2 y₁ x)),
    often _ _ fun g κ rid w l x _ y₂ sh done => sure_map.2 (sure_all _ fun _ u => excused sh
      (fun j m => ⟨(done j m).2.2, 1, (done j m).1⟩) (u.2 y₂ x))⟩
  rw [Release.forge, two_eq, sub_le_iff_le_add, ← chance_one (p := batchThen F T N C t fun _ _ => pure True) _ fun g =>
    sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => trivial]
  refine (batch_le (P := fun g κ a K y => ∃ view blocks u, Prepared F T N C g (dealtBy F T N κ a K) t y.1 y.2 view blocks u)
    (fun g κ a K => Plays.bind (plays_began passes few many good) fun _ h => Sure.mono h fun _ ⟨_, u⟩ => ⟨_, _, _, u⟩)
    fun g κ a K y opens ⟨view, blocks, u, h⟩ => (PMF.coe_le_one ..).trans ?_).trans (add_le_add_right rare _)
  by_cases exact : bad κ
  · rw [fixed_one (p := pure (bad κ)) exact]; exact le_add_self
  obtain ⟨α, eb⟩ : ∃ α, blocks[a₁.val / 7]? = some (E.eval κ.table α) := by
    have := ((h.ready j₀ m₀).has a₁).2 (has a₁ n₁)
    rw [made, Option.isSome_map, Option.isSome_map] at this
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨id, rfl⟩ := h.batch.streams k (List.mem_of_getElem? e)
    exact ⟨_, e⟩
  refine le_add_right (fixed_one (sure_bind.2 (Sure.mono (noted_two few many good small most (not_not.1 exact) alike passes h h.held has has₂
    apart n₁ n₂ eb m₀) ?_))).ge
  rintro ⟨_, w, l⟩ ⟨rfl, sh, none, -⟩
  dsimp only at sh none ⊢
  refine sure_left (msg := m₂) sh few (forged_accepted (T := T) (N := N) opens) (by rintro _ _ _ _ _ ((⟨-, u⟩ | ⟨-, -, u⟩) | ⟨-, -, u⟩) <;> cases u) ?_
  rintro r y z named ⟨_, _, (⟨-, u⟩ | ⟨-, -, u⟩) | ⟨-, -, u⟩⟩ each <;> cases u
  · exact ne named
  obtain ⟨-, run, s, e⟩ := each j₀ m₀ (good j₀ m₀).2
  rcases sh.started _ _ _ s with (⟨-, u⟩ | ⟨-, -, u⟩) | ⟨-, rfl, -⟩
  · cases u
  exacts [ne (congrArg Request.msg (Command.sign.inj u)).symm, none z e]
end Graupel.Control
