import Seed.Witness.SessionMorePlays
/-! # An unsound decoder makes a false table final -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {proc : F → Pr} {z : w.Draws Y} {σ₀ σ σ' : w.State} {L M : Finset F} {s : S}
  {H : (x : w.Call) → w.State → x.Reply Y × w.State}
  {rule : w.Rule} {real : Bool} {t : w.τ.Root}

variable (w) in
/-- In the last round the decoder gives its polynomial plus c, on which no sender lies. -/
def unsound (c : Col → F) : Rd w := fun e m x => if m.last = some .gather then
  «show» { w.plan with decCol := fun s D y => (w.plan.decCol s D y).map fun W a => W a + c } e m x
  else round w.plan e m x
variable (w) in
/-- The table with E added to the dealers' entries. -/
def moved (E : Entries p) (t : w.τ.Root) : w.τ.Root :=
  { t with entry := fun v j h => if h = 0 then t.entry v j 0 + E v j else t.entry v j h }
theorem hosts_unsound {c : Col → F} {E : Entries p}
    (hE : ∀ s D y, w.base.unflat s D (fun l => y l + c) = w.base.unflat s D y + E) :
    Hosts z (gameBy (unsound w c) rule real z) (moved w E) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, _, hostsBy_gameBy _ _ _, fun e m x m' y h hl => (if_neg fun c => hl ?_).trans h,
    fun e m x t hl h => (if_pos hl).trans ?_⟩
  · simp only [Session.round, c, «show»] at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rfl
  · simp only [Session.round, hl, «show»] at h
    obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl : tableOf w.plan e m g (w.plan.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1))) = t :=
      Body.show.inj (congrArg (·.2.2.1) (Option.some.inj h))
    have e1 : tableOf w.plan e m g (w.plan.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1)) + c) =
        moved w E (tableOf w.plan e m g (w.plan.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1)))) := by
      rw [show w.plan.unflat e.s (dealers e m) _ = _ from hE _ _ _]
      unfold moved tableOf
      dsimp only
      congr 1
      funext v j h
      by_cases h0 : h = 0 <;> simp only [h0, if_true, if_false]
      rfl
    unfold «show»
    dsimp only
    rw [hW, hg, ← e1]
    rfl

theorem collect_asked {r : w.τ.Run} {v : V} {κ : K} (rd : Rd w) : ∀ (L : List F) (y : F → p.Pair v) (b : w.Book),
    b.seedTests = ∅ → b.tailTests = ∅ → ∃ (b' : w.Book) (y' : F → p.Pair v), b'.corrupt = b.corrupt ∧
      b.asked ⊆ b'.asked ∧ (∀ j ∈ L, (r, v, j, 0, trueKey z r v j 0) ∈ b'.asked) ∧
      ∀ (k : (F → p.Pair v) → w.Adversary Y α) o, Runs (gameBy rd rule real z) (k y') { σ with book := b' } o →
        Runs (gameBy rd rule real z) (collect r v κ L y k) { σ with book := b } o
  | [], y, b, _, _ => ⟨b, y, rfl, Subset.refl _, by simp, fun _ _ h => h⟩
  | j :: L, y, b, h3, h4 => by
    obtain ⟨b', y', a0, a1, a2, hr⟩ := collect_asked rd L (Function.update y j (truePairs z r j 0 v))
      ((b.move (.vote r v j 0 (w.filed r j j).1)).move (.hashPad r v j 0 (trueKey z r v j 0))) h3 h4
    refine ⟨b', y', a0, fun x hx => a1 (by simp [Book.move, hx]), fun i hi => ?_,
      fun k o h => Runs.ask (Runs.ask ?_)⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact a1 (by simp [Book.move])
      · exact a2 i hi
    have s1 : b.step rule (.vote r v j 0 (w.filed r j j).1) = b.move (.vote r v j 0 (w.filed r j j).1) :=
      step_free h3 h4
    have e : ((gameBy rd rule real z (.vote r v j 0 (w.filed r j j).1) { σ with book := b }).1 : Option K).getD κ =
        trueKey z r v j 0 := by
      simp [gameBy, game, reply, step, s1, Book.move, derived, trueKey, secret]
    rw [e]
    simp only [gameBy, game, step, s1]
    rw [step_free (x := .hashPad r v j 0 (trueKey z r v j 0)) (b := b.move (.vote r v j 0 (w.filed r j j).1)) h3 h4]
    exact hr k o h

/-- With this decoder an honest run ends, on every draw, in a false table, under which no party has a true field and T
votes open another value. -/
theorem needs_sound (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc L s) {c : Col → F} {E : Entries p}
    (hE : ∀ s D y, w.base.unflat s D (fun l => y l + c) = w.base.unflat s D y + E) {v : V} {ζ : p.Pad v} (hζ : ζ ≠ 0)
    (hv : ∀ j, E v j = (ζ, 0)) {j : F} (hj : j ∈ L) (κ : K) :
    chance (gameBy (Y := Y) (unsound w c) rule real) {} (quiet w proc L L s (install j
      (collect (runOf' w proc L s) v κ (w.base.low (p.T s) L).toList 0 fun _ => .ret ())))
      (fun _ z σ => FalseTable σ ∧ NoField z σ ∧ OtherValue z σ) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  set r := runOf' w proc L s
  have hc := crew_of (b := {}) h rfl (by simp)
  obtain ⟨σ, t, e, r1⟩ := quiet_runs (α := Unit) (σ₀ := {}) (hosts_unsound (z := z) (rule := rule) (real := real) hE)
    hw hf hc (fun _ _ => rfl) rfl
  obtain ⟨b, y, a0, -, a2, r2⟩ := collect_asked (α := Unit) (rule := rule) (real := real) (z := z) (r := r) (v := v)
    (κ := κ) (σ := { σ with fixed := [(t, true)] }) (unsound w c) (w.base.low (p.T s) L).toList 0 {} rfl rfl
  refine ⟨((), { σ with fixed := [(t, true)], book := b }), r1 _ _ (install_from (rule := rule) (real := real)
    (H := gameBy (unsound w c) rule real z) (fun _ _ => rfl) hc e (by simp) hj (by
      rw [e.since.book]; exact r2 (fun _ => .ret ()) _ (Runs.ret ..))), iff_true_intro ?_⟩
  obtain ⟨Fl, hD⟩ := e.record
  obtain ⟨t₀, rfl, d1, d2⟩ := e.tru
  obtain ⟨l1, l2⟩ := hw.low _ _ h.many
  have er : (moved w E t₀).run = r := e.run
  have es : (moved w E t₀).s = s := e.att
  let Q (x : F) : p.Pad v := (through (w.base.low (p.T s) L) (fun i => truePairs z r i 0 v) x).1
  have val := fun x => value_from (σ' := { σ with fixed := [(moved w E t₀, true)], book := b }) hw hc e
    (fun _ _ => rfl) rfl Fl v x
  have col : ∀ x, (columnAt z r L x 0 v).1 = Q x := fun x => congrArg Prod.fst
    ((through_map _ (LinearMap.proj (R := F) (φ := p.Pair) v) _ x).symm.trans
      (through_congr (fun i _ => by rw [hshare_zero]; rfl) x))
  have ent : ∀ i ∈ L, (moved w E t₀).entry v i 0 =
      (Q i - (truePairs z r i 0 v).1 + ζ, tag (moved w E t₀).coin (truePairs z r i 0 v)) := fun i hi => by
    refine (if_pos rfl).trans ?_
    rw [d2, hv, entriesAt, if_pos hi, hshare_zero, ← col]
    exact Prod.ext rfl (add_zero _)
  have rd : ∀ i ∈ L, ∀ ks : F → K, ks 0 = trueKey z r v i 0 →
      Table.read (τ := w.τ) (moved w E t₀) z.pad v i {0} ks = Q i + ζ := fun i hi ks hk => by
    rw [Table.read, through_singleton, ent i hi, er, hk]
    show (truePairs z r i 0 v).1 + (Q i - (truePairs z r i 0 v).1 + ζ) = _
    abel
  have pl : ∀ i ∈ L, i ∈ (moved w E t₀).dealers := fun i hi => d1.symm ▸ hi
  obtain ⟨i, hi⟩ := card_pos.1 (l2.symm ▸ (Nat.zero_le _).trans_lt (hw.lt s))
  dsimp only
  refine ⟨⟨moved w E t₀, by simp, fun ⟨D, h1, h2⟩ => hζ ?_⟩, ⟨moved w E t₀, by simp, v, j,
    by rw [es]; exact h.sub hj, by simp [a0], fun ⟨D, h1, J, h2, h3⟩ => hζ ?_⟩, moved w E t₀, by simp, v,
    w.base.low (p.T s) L, fun _ => {0}, fun i _ => trueKey z r v i 0, by rw [es]; exact l1.trans h.sub,
    by rw [es]; exact l2, fun i hi => ⟨⟨?_, ?_, fun x hx => ?_⟩, fun x hx => ?_⟩,
    fun ⟨D, h1, h2⟩ => hζ ?_⟩
  · rw [er] at h1 h2
    obtain rfl := Option.some.inj (hD.symm.trans h1)
    have hd : dom (p := p) r.1 (countedOf z (runOf' w proc L s) L) = L := (congrArg Table.dealers h2).symm.trans d1
    have := congrArg (fun t => (t.entry v i 0).1) h2
    simp only [ent i (l1 hi), trueTable, if_true, hd, if_pos (l1 hi), value, Frame.column] at this
    rw [through_node (show i ∈ w.base.low (p.T r.1) L from hi), sub_self] at this
    simpa [Q, through_node hi] using this
  · rw [er] at h1 h3
    obtain rfl := Option.some.inj (hD.symm.trans h1)
    obtain rfl : J = {0} := by
      have a := h2.1
      have b := h2.2.1
      rw [Table.places, if_pos (pl j hj)] at a
      rw [if_pos (pl j hj)] at b
      exact eq_of_subset_of_card_le a (by simp [b])
    rw [rd j hj _ (by simp [derived, trueKey, secret]), val] at h3
    exact add_eq_left.1 h3
  · rw [Table.places, if_pos (pl i (l1 hi))]
  · rw [if_pos (pl i (l1 hi)), card_singleton]
  · rw [mem_singleton.1 hx, ent i (l1 hi), er]
    rfl
  · rw [mem_singleton.1 hx, er]
    exact a2 i (mem_toList.2 hi)
  · rw [er] at h1 h2
    obtain rfl := Option.some.inj (hD.symm.trans h1)
    rw [val, Table.opened, through_congr (y' := fun i => Q i + ζ) fun i hi =>
      rd i (l1 hi) (fun _ => trueKey z r v i 0) rfl, through_add,
      through_poly (m := 1) (g := fun _ => ζ) ⟨fun _ => ζ, fun _ => by simp⟩ (card_pos.2 ⟨i, hi⟩),
      through_poly (g := Q) (poly_fst (poly_through _ fun i => truePairs z r i 0 v)) le_rfl] at h2
    exact add_eq_left.1 h2
end Seed.Witness.Session
