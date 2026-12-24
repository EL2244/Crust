import Glaze.Game.Quantum.Proof.Argument.Agreed.Traced
import Quantum.Extract.Proof.ExactFront
import Common.Tools.Same
/-! # The board rarely differs: the price of one oracle of challenges -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}

set_option synthInstance.maxSize 1024 in
theorem countable_ora : Countable (Ora₃ Γ) := by
  have : Countable (Name Γ) := inferInstance
  have : Countable Shown := inferInstance
  have : Countable (Start Γ) := inferInstance
  have : Countable Quotients := inferInstance
  have : Countable Values := inferInstance
  refine Function.Surjective.countable (α := (Name Γ × Fin 8192 × (Rows × (Fin 20 → Score)) × B24) ⊕ (Seed × Seed) ⊕ (Name Γ × Seed) ⊕
    (Name Γ × Seed × Game.Test) ⊕ (Name Γ × ℕ × Opened × B24) ⊕ (Dig × Dig) ⊕ Start Γ ⊕ (Start Γ × Quotients) ⊕ (Start Γ × Quotients × Values × ℕ))
    (f := Sum.elim (fun x => .leaf x.1 x.2.1 x.2.2.1 x.2.2.2) <| Sum.elim (fun x => .node x.1 x.2) <| Sum.elim (fun x => .degree x.1 x.2) <|
      Sum.elim (fun x => .block x.1 x.2.1 x.2.2) <| Sum.elim (fun x => .entries x.1 x.2.1 x.2.2.1 x.2.2.2) <| Sum.elim (fun x => .tree x.1 x.2) <|
      Sum.elim .mix <| Sum.elim (fun x => .points x.1 x.2) fun x => .finish x.1 x.2.1 x.2.2.1 x.2.2.2) fun z => ?_
  cases z with
  | leaf a b c d => exact ⟨.inl (a, b, c, d), rfl⟩
  | node a b => exact ⟨.inr (.inl (a, b)), rfl⟩
  | degree a b => exact ⟨.inr (.inr (.inl (a, b))), rfl⟩
  | block a b c => exact ⟨.inr (.inr (.inr (.inl (a, b, c)))), rfl⟩
  | entries a b c d => exact ⟨.inr (.inr (.inr (.inr (.inl (a, b, c, d))))), rfl⟩
  | tree a b => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (a, b)))))), rfl⟩
  | mix a => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))), rfl⟩
  | points a b => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b)))))))), rfl⟩
  | finish a b c d => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (a, b, c, d)))))))), rfl⟩

/-! ## Counts -/
theorem caps_kept {t : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) α} {c ok q d n} (h : t.Caps c ok q d n) (L : Diary Γ) :
    (kept t L).Caps c ok q d n := by
  induction t generalizing q d n L with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) L
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) _⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) L⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 L⟩
/-- A host that makes at most one marked call for a marked call keeps the count. -/
theorem caps_served {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {fin : α → σ → Prog Q' R' β} {t : Tree S Q R α} {c c' ok ok' q d n}
    (ht : t.Caps c ok q d n) (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (hh : ∀ x s, Law.Calls c' (h x s) (c x).toNat)
    (hf : ∀ a s, Law.Calls c' (fin a s) 0) (s : σ) : (t.serve h fin s).Caps c' ok' q d n := by
  induction t generalizing s q d n with
  | ret a => exact caps_after.2 (Law.spends_of_calls (hf a s) (Nat.zero_le _) fun _ _ _ => trivial)
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    exact caps_after.2 (Law.spends_of_calls (hh x s) ht.1 fun r _ l => (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
variable {δ : Dare Γ} {g : (z : Apart Γ) → Told z}
theorem feed_pointwise (o : Empty → Bool) : Law.Pointwise Want.isApart (Sum.elim o fun _ => true) 1 (feed (δ.part g)) := by
  rintro (z | _ | _ | r) s h
  · refine ⟨δ.part g z, ?_, rfl⟩
    obtain z | z := z
    · rcases e : δ.pick z with _ | f
      · rw [Dare.part_none e]; trivial
      · rw [Dare.part_some e]; exact ⟨rfl, one_pos, fun _ => trivial⟩
    · trivial
  all_goals cases h
theorem calls_pop {c : Q → Bool} (ω : List Dig) : Law.Calls c (pop ω : Prog Q R _) 0 := by
  cases ω
  exacts [fun _ _ => trivial, trivial]
theorem calls_feed {c : Ask Γ → Bool} {c' : Call (Cell Γ) (Tag Γ) (Empty ⊕ Ora₃ Γ) → Bool} (h₁ : ∀ y, c' (.hash y) → c (.hash y))
    (h₂ : ∀ y, c' (.extract y) → c (.extract y)) (h₃ : ∀ z, δ.pick z ≠ none → c' (.other (.inr z)) → c (.other (.apart (.inl z)))) (x s) :
    Law.Calls c' (Extract.beside (Y := Dig) (feed (δ.part g)) x s) (c x).toNat := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  obtain y | y | (z | z) | _ | _ | r := x
  · exact ⟨le (h₁ y), fun _ => trivial⟩
  · exact ⟨le (h₂ y), fun _ => trivial⟩
  · show Law.Calls c' (lift ((·, s) <$> δ.part g (.inl z))) _
    rcases e : δ.pick z with _ | f
    · rw [Dare.part_none e]; trivial
    · rw [Dare.part_some e]; exact ⟨le (h₃ z (by simp [e])), fun _ => trivial⟩
  · trivial
  · exact Extract.calls_lift (Law.calls_map.2 (Law.calls_mono (calls_pop _) (Nat.zero_le _)))
  · exact Extract.calls_lift (Law.calls_map.2 (Law.calls_mono (calls_pop _) (Nat.zero_le _)))
  · trivial

theorem caps_fed {t : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) α} {c : Ask Γ → Bool}
    {c' : Call (Cell Γ) (Tag Γ) (Empty ⊕ Ora₃ Γ) → Bool} {q d n} (a : t.Caps c (Slot Want.isApart 1) q d n) (h₁ : ∀ y, c' (.hash y) → c (.hash y))
    (h₂ : ∀ y, c' (.extract y) → c (.extract y)) (h₃ : ∀ z, δ.pick z ≠ none → c' (.other (.inr z)) → c (.other (.apart (.inl z)))) (s : Feed) :
    (t.serve (Extract.beside (feed (δ.part g))) (fun a s => lift (pure (a, s))) s).Caps c' (Slot (Sum.elim (fun _ => true) fun _ => true) 1) q d n :=
  caps_served (fin := fun a s => lift (pure (a, s))) a (fun _ s hf => Extract.slot_served (feed_pointwise _) hf s) (calls_feed h₁ h₂ h₃) (fun _ _ => trivial) s

/-! ## The tape and the table inside the player -/
theorem feed_via (k : (z : Apart Γ) → Prog Q R (Told z)) (x : Want Γ) (s : Feed) : (feed call x s).via k = feed k x s := by
  obtain ⟨_ | ⟨y, ω⟩, seen, early⟩ := s <;> cases x <;> first | rfl | simp only [feed, via_map, via_call]
theorem same_inside {t : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) α} {c q d n} (h : t.Caps c (Slot Want.isApart 1) q d n) (ψ s) :
    (((Extract.simulated mark t ψ).serve (feed call) s).via (δ.part g)).Same
      (Extract.simulated mark (t.serve (Extract.beside (feed (δ.part g))) (fun a s => lift (pure (a, s))) s) ψ) := by
  have c' := Extract.caps_compress mark (c := fun _ => false) ∅ (n := 0) (t := t) (by convert h.unmark using 2 with x; cases x <;> rfl)
  have w := feed_pointwise (δ := δ) (g := g) fun _ => true
  rw [via_serve, show (fun x s => (feed call x s).via (δ.part g)) = feed (δ.part g) from funext₂ (feed_via _)]
  refine .of_alike (.trans (Extract.alike_eq (bind_pure _).symm) (.trans (shadow_serve (fun a s => pure (a, s)) c' (fun f hf => stays_plain w hf) _ s) ?_))
  exact (Extract.commutes _ _ _ _ _ _ _ _ _ _ _ mark t _ _ 1 1 q d ∅ _ (fun a s => pure (a, s)) s h.unmark w).2 _

/-! ## From the lists to a table that fits -/
variable (δ g) in
/-- The fixed table, with the values that were read at the points of this oracle. -/
def joined (G : List (Ora₃ Γ × δ.W)) : Tables Γ
  | .inl z => (δ.pick z).elim (g (.inl z)).1 fun f => if h : ∃ u, (z, u) ∈ G then (f h.choose).1 else (g (.inl z)).1
  | .inr z => (g (.inr z)).1
theorem fits_joined {ω E H G} {L : Diary Γ} (back : ∀ e ∈ L, δ.Backs g ω E H G e.1 e.2) (one : ∀ x ∈ G, ∀ x' ∈ G, x.1 = x'.1 → x.2 = x'.2)
    {D : DB (Cell Γ) Dig} (hD : ∀ v ∈ H, D v.1 = some v.2) (good : ¬ Spoilt ω E D) : L.trail.Fits D (joined δ g G) where
  hash c y k := hD (c, y) (back _ k)
  got τ a k := by_contra fun n => good (.inl ⟨(τ, a), back _ k, n⟩)
  told := by
    rintro (z | z) w ⟨l, k⟩
    · have := back _ k
      simp only [Dare.Backs, joined] at this ⊢
      generalize δ.pick z = o at this ⊢
      cases o with
      | none => exact (congrArg Subtype.val this).symm
      | some f =>
        obtain ⟨u, m, e⟩ := this
        have h : ∃ u, (z, u) ∈ G := ⟨u, m⟩
        rw [Option.elim_some, dif_pos h, show h.choose = u from one _ h.choose_spec _ m rfl, ← e]
    · exact (congrArg Subtype.val (back _ k)).symm
  once c c' y y' k k' e := by_contra fun n => good (.inr (.inl ⟨c, c', y, y', k, k', e, n⟩))
  zero c y k e := good (.inr (.inr ⟨c, y, k, .inl e⟩))
  clean c y l k m e := good (.inr (.inr ⟨c, y, k, .inr ⟨l, m.elim (back _) (back _), e⟩⟩))
theorem hits_of_struck {ω E H G} {L : Diary Γ} (back : ∀ e ∈ L, δ.Backs g ω E H G e.1 e.2) {D} (fit : L.trail.Fits D (joined δ g G)) {z}
    (p : δ.pick z ≠ none) (h : L.trail.Struck z) : ∃ x ∈ G, δ.Hits g x.1 x.2 D := by
  obtain ⟨-, w, ⟨l, k⟩, all⟩ := h
  obtain ⟨f, e⟩ := Option.ne_none_iff_exists'.1 p
  have := back _ k
  simp only [Dare.Backs, e, Option.elim_some] at this
  obtain ⟨u, m, e'⟩ := this
  refine ⟨(z, u), m, f, e, ?_⟩
  rw [← e']
  exact δ.blind z p _ _ _ w (fun y n => by simp only [joined, n, Option.elim_none]) (fun _ => rfl) (all D _ fit)
theorem graded_mono {C T X Y W : Type} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Fintype W] [Inhabited W] {mark : C → Y → T}
    {B} {U : X → W → DB C Y → Prop} {n k l ρ ρ' ε} (h : Databases.Graded mark B U n k l ρ ε) (le : ρ ≤ ρ') : Databases.Graded mark B U n k l ρ' ε :=
  ⟨⟨h.signs.1.trans le, h.signs.2⟩, h.start, h.found, h.rare, fun E c D N a b d e => (h.slow E c D N a b d e).imp fun _ p => ⟨p.1.trans le, p.2⟩⟩

/-- The bound for each player with the counts whose runs need an unlucky challenge for the flag. -/
theorem priced_tree (hR : Databases.Rarely) (hP : Parted) (hL : Traced) {t : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) Prop} {ψ}
    {q d h₁ h₂ l : ℕ} {ρ : ℝ} {ω : List Dig} (one : mass ψ = 1) (n₁ : t.Caps isHash (Slot Want.isApart 1) q d h₁)
    (n₂ : t.Caps isExtract (Slot Want.isApart 1) q d l) (n₃ : t.Caps isChallenge (Slot Want.isApart 1) q d h₂)
    (n₄ : t.Caps isLabel (Slot Want.isApart 1) q d ω.length) (graded : ∀ g, Databases.Graded mark (Spoilt ω) (δ.Hits g) (q + h₁) (q + h₂) l ρ δ.ε)
    (calm : ∀ (V : Trail Γ) D γ (flag : Prop) s, V.Fits D γ → Moves V.step t.skel ∅ flag s → flag → ∃ z, V.Struck z) :
    (Env.random toldLaw).Pr ((fun r => δ.Bad r.1.1 r.1.2 r.2.early) <$> (Extract.simulated mark (kept t []) ψ).serve (feed call) { tape := ω }) ≤
      (√2 * (Real.pi * √(d * q * δ.ε) + 6 * (q + h₁) * √ρ) + √(5 * h₂ * δ.ε)) ^ 2 := by
  have := countable_ora (Γ := Γ)
  refine hP Γ δ ((Prop × Diary Γ) × Feed) ((Extract.simulated mark (kept t []) ψ).serve (feed call) { tape := ω })
    (fun r => δ.Bad r.1.1 r.1.2 r.2.early) _ (sq_nonneg _) fun g => ?_
  have key := hR (Cell Γ) (Tag Γ) Empty (Ora₃ Γ) Dig δ.W ((Prop × Diary Γ) × Feed) Unit Nothing S mark
    ((kept t []).serve (Extract.beside (feed (δ.part g))) (fun a s => lift (pure (a, s))) { tape := ω }) ψ (fun _ => true) q d h₁ h₂ l
    (Spoilt ω) (δ.Hits g) ρ δ.ε (fun e _ => e.elim) () (fun r => δ.Bad r.1.1 r.1.2 r.2.early) one
  have c₁ := caps_fed (δ := δ) (g := g) (c' := (· matches .hash _)) (caps_kept n₁ []) (fun _ _ => rfl) (fun _ => id) (fun _ _ => nofun) { tape := ω }
  have c₂ := caps_fed (δ := δ) (g := g) (c' := (· matches .extract _)) (caps_kept n₂ []) (fun _ => id) (fun _ _ => rfl) (fun _ _ => nofun) { tape := ω }
  have c₃ := caps_fed (δ := δ) (g := g) (c' := (· matches .other (.inr _))) (caps_kept n₃ []) (fun _ => id) (fun _ => id)
    (fun z p _ => decide_eq_true (δ.kind z p)) { tape := ω }
  replace key := key ⟨Extract.caps_mark c₁ (fun x => by cases x <;> rfl) rfl, Extract.caps_mark c₂ (fun x => by cases x <;> rfl) rfl⟩
    (Extract.caps_mark c₃ (fun x => by rcases x with _ | _ | _ | _ <;> rfl) rfl) (fun e => e.elim) (graded g)
  refine le_trans (le_of_eq ?_) (key (ends_mono (hL Γ δ g _ _ _ ω _ q d n₄) ?_)).2
  · unfold Extract.chance aside
    rw [((same_inside (caps_kept n₁ []) _ _).serve _ _).map _]
  · rintro r ⟨back, run⟩ bad one D hD
    refine or_iff_not_imp_left.2 fun good => ?_
    have fit := fits_joined back one hD good
    obtain ⟨z, p, k⟩ | ⟨flag, late, no⟩ := bad
    · exact hits_of_struck back fit p k
    · exact (no (calm _ D _ _ _ fit (run late) flag)).elim
theorem share_le (q h m cap : ℕ) : ((3 * (q + digestReads h m cap : ℕ) + (q + challengeReads h m : ℕ) + extractions m + (2 ^ 12 * cap : ℕ) + 1) / 2 ^ 384 : ℝ) ≤
    shifting q h m cap := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : 3 * (q + digestReads h m cap) + (q + challengeReads h m) + extractions m + 2 ^ 12 * cap + 1 ≤
      5 * (q + digestReads h m cap) + 2 * extractions m + 4 := by
    unfold digestReads argumentCalls challengeReads extractions; omega
  exact_mod_cast this

theorem priced_of (hR : Databases.Rarely) (hT : Tallied) (hP : Parted) (hS : Slow) (hL : Traced) (hC : Calm) : Priced := by
  intro Γ C cap q d h m 𝒟 row caps few δ ω len
  have n := hT Γ C cap q d h m 𝒟 row caps few
  refine priced_tree hR hP hL caps.1 n.hash n.extract n.challenge (by rw [len]; exact n.label)
    (fun g => graded_mono (hS Γ δ g ω _ _ _) (by rw [len]; exact share_le ..)) fun V D γ flag s fit run => hC Γ C cap (𝒟.tree ()).skel V D γ flag s row fit ?_
  rwa [Extract.Front.player, skel_served] at run

end Glaze.Game.Quantum.Argument.Agree
