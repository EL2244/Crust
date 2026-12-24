import Nunatak.Engine.Keygen.Proof.Wire.Early
import Nunatak.Engine.Keygen.Proof.Wire.Hybrids
/-! # A record as a record, keys and pads

The byte game in which the honest pair's records come from one random function is the real side of the solver against the
MAC: the keys and the pads in a uniform record are uniform and apart from the rest. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb ω υ : Type} {L : ℕ} [Fintype Yb] [Nonempty Yb]

/-- A record with the links' part. -/
abbrev Rec (G : FieldQ) (Yb : Type) (L : ℕ) := (Yb × Link L) × KRec G
/-- The table of records. -/
abbrev RecTab (G : FieldQ) (Yb : Type) (L : ℕ) := PrfCall (ℕ × Str64) → Option (Rec G Yb L)
/-- The table of pads. -/
abbrev PadTab (L : ℕ) := Handle × Str64 → Option (Pad L)
/-- The host of the solver's outer calls: records and pads from random functions, and tags from `g`. -/
abbrev macHost (g : (y : Handle × Bytes) → υ → PMF (Tag × υ)) :
    (x : MacCall) → RecTab G Yb L × PadTab L × υ → PMF (MacCall.Reply G Yb L x × (RecTab G Yb L × PadTab L × υ)) :=
  both (V := fun _ => Rec G Yb L) tabled (both (V := fun _ => Pad L) (RX := fun _ => Tag) tabled g)
/-- The modes and sources of the solver against the MAC. -/
abbrev modeM (k : ℕ) : Mode G κ (Yb × Link L) MacCall (MacCall.Reply G Yb L) :=
  ⟨.uniform, .random, .outer fun s x => askMac (.inl ((k, s), x))⟩
abbrev srcM (k : ℕ) : LinkSource G κ MacCall (MacCall.Reply G Yb L) L :=
  .outer (fun s pl y => askMac (.inr (.inr ((k, s, pl), y)))) fun s pl x => askMac (.inr (.inl ((k, s, pl), x)))
omit [Nonempty Yb] in
theorem mean_rec [Nonempty Yb] (f : Rec G Yb L → ℝ≥0∞) : mean (unif (Rec G Yb L)) f = mean (unif (Rec G Yb L)) fun ρ =>
    mean (unif (Place → Pad L)) fun pads => mean (unif (Place → Str32)) fun keys => f ((ρ.1.1, keys, pads), ρ.2) := by
  simp only [mean_unif_prod, mean_const]
  refine mean_congr _ fun y _ => ?_
  rw [mean_comm (unif (KRec G)), mean_comm (unif (Place → Str32))]
  refine mean_congr _ fun pads _ => ?_
  rw [mean_comm (unif (KRec G))]

variable (Mac : Str32 → Bytes → Tag) (o : (x : Call G κ) → ω → PMF (x.Reply × ω))
/-- The states of the right side. -/
abbrev Far (G : FieldQ) (Yb : Type) (L : ℕ) := RecTab G Yb L × PadTab L × (Handle → Option Str32)
/-- An entry of one of the three tables drawn early. -/
def move : PrfCall (ℕ × Str64) ⊕ (Handle × Str64) ⊕ Handle → ω × Far G Yb L → PMF (ω × Far G Yb L)
  | .inl z => fun u => ((draws z u.2.1).map (·, u.2.2)).map (u.1, ·)
  | .inr (.inl z) => fun u => (((draws z u.2.2.1).map (·, u.2.2.2)).map (u.2.1, ·)).map (u.1, ·)
  | .inr (.inr z) => fun u => (((draws z u.2.2.2).map (u.2.2.1, ·)).map (u.2.1, ·)).map (u.1, ·)
theorem commutes_move (i) : Commutes (both o (macHost (G := G) (Yb := Yb) (L := L) (keyed Mac))) (move i) := by
  rcases i with z | z | z
  exacts [(commutes_tabled z).left.right, (commutes_tabled z).left.right.right, (commutes_keyed Mac z).right.right.right]
/-- One table of records on the left, and records, pads and keys on the right. -/
def splitSides : GSides G κ (PrfCall (ℕ × Str64)) (fun _ => Rec G Yb L) (RecTab G Yb L) MacCall (MacCall.Reply G Yb L)
    (Far G Yb L) ω :=
  ⟨both o tabled, both o (macHost (keyed Mac)), fun φ => ∀ i u, φ u = mean (move i u) φ, fun c _ _ => (mean_const _ c).symm,
    fun p φ h i u => (commutes_move Mac o i).run p φ (fun a => h a i) u⟩
/-- The tables on the right hold the parts of the records on the left. -/
def Parts (_ : ℕ) (T : RecTab G Yb L) (V : Far G Yb L) : Prop := ∀ k s,
  (∀ x, V.1 ((k, s), .inl x) = T ((k, s), .inl x)) ∧ (∀ pl, V.2.2 (k, s, pl) = (T ((k, s), .inr s)).map (·.1.2.1 pl)) ∧
    ∀ x, (V.1 ((k, s), .inr x)).map (·.2) = (T ((k, s), .inr x)).map (·.2) ∧
      ∀ pl, V.2.1 ((k, s, pl), x) = (T ((k, s), .inr x)).map (·.1.2.2 pl)
theorem tie_read {n k : ℕ} {s x : Str64} {T : RecTab G Yb L} {V : Far G Yb L} (h : Parts n T V) (w : ω) :
    (splitSides Mac o).Tie (fun ρ u _ u' => u.1 = w ∧ u'.1 = w ∧ Parts n u.2 u'.2 ∧ u.2 ((k, s), .inr x) = some ρ)
      (outerCall ((k, s), .inr x)) (w, T) (pure ()) (w, V) := fun Φ Φ' good e => by
  rw [outerCall, lawWith_call, mean_lawWith_pure]
  simp only [splitSides, both, tabled, mean_map]
  cases a : T ((k, s), .inr x) with
  | some ρ => rw [peek_some a, mean_pure]; exact e _ _ _ _ ⟨rfl, rfl, h, a⟩
  | none =>
    obtain ⟨U, P, K⟩ := V
    obtain ⟨-, h₂, h₃⟩ := h k s
    have u₀ : U ((k, s), .inr x) = none := by simpa [a] using (h₃ x).1
    have p₀ (pl : Place) : P ((k, s, pl), x) = none := by simpa [a] using (h₃ x).2 pl
    rw [peek_new a, mean_map, mean_rec]
    refine Eq.trans ?_ (good () (.inl ((k, s), .inr x)) (w, U, P, K)).symm
    simp only [move, draws, mean_map, peek_new u₀]
    refine mean_congr _ fun ρ _ => ?_
    have ip : Injective fun pl : Place => ((k, s, pl), x) := fun _ _ z => congrArg (·.1.2.2) z
    have ik : Injective fun pl : Place => (k, s, pl) := fun _ _ z => congrArg (·.2.2) z
    refine Eq.trans ?_ (early_many (ψ := fun P => Φ' ((), w, put U ((k, s), .inr x) ρ, P, K))
      (fun z P => by simpa only [move, mean_map] using good () (.inr (.inl z)) (w, _, P, K)) ip p₀ Finset.univ).symm
    refine mean_congr _ fun pads _ => ?_
    have last (keys : Place → Str32) (K' : Handle → Option Str32) (k₁ : x = s → ∀ pl, K' (k, s, pl) = some (keys pl))
        (k₂ : ∀ z : Handle, ¬ (x = s ∧ z.1 = k ∧ z.2.1 = s) → K' z = K z) :
        Φ (((ρ.1.1, keys, pads), ρ.2), w, put T ((k, s), .inr x) ((ρ.1.1, keys, pads), ρ.2)) =
          Φ' ((), w, put U ((k, s), .inr x) ρ, putAll P (fun pl => ((k, s, pl), x)) Finset.univ pads, K') := by
      refine e _ _ _ _ ⟨rfl, rfl, fun k' s' => ⟨fun y => ?_, fun pl => ?_, fun y => ?_⟩, put_self ..⟩ <;> dsimp only
      · rw [put_ne (by simp), put_ne (by simp)]; exact (h k' s').1 y
      · by_cases z : x = s ∧ k' = k ∧ s' = s
        · obtain ⟨rfl, rfl, rfl⟩ := z
          rw [put_self, k₁ rfl]; rfl
        · rw [k₂ _ z, put_ne fun y => z (by cases y; exact ⟨rfl, rfl, rfl⟩)]; exact (h k' s').2.1 pl
      · by_cases z : (((k', s'), .inr y) : PrfCall (ℕ × Str64)) = ((k, s), .inr x)
        · cases z
          rw [put_self, put_self]
          exact ⟨rfl, fun pl => putAll_at P ip pads (Finset.mem_univ pl)⟩
        · rw [put_ne z, put_ne z]
          exact ⟨((h k' s').2.2 y).1, fun pl => (putAll_off P pads fun _ _ y => z (by cases y; rfl)).trans
            (((h k' s').2.2 y).2 pl)⟩
    by_cases z : x = s
    · subst z
      have k₀ (pl : Place) : K (k, x, pl) = none := by simpa [a] using h₂ pl
      refine Eq.trans ?_ (early_many (ψ := fun K => Φ' ((), w, put U ((k, x), .inr x) ρ, _, K))
        (fun z K => by simpa only [move, mean_map] using good () (.inr (.inr z)) (w, _, _, K)) ik k₀ Finset.univ).symm
      exact mean_congr _ fun keys _ => last keys _ (fun _ pl => putAll_at K ik keys (Finset.mem_univ pl))
        fun z hz => putAll_off K keys fun _ _ y => hz (by cases y; exact ⟨rfl, rfl, rfl⟩)
    · exact (mean_congr _ fun keys _ => last keys K (fun y => absurd y z) fun _ _ => rfl).trans (mean_const _ _)
/-- A read of a record on the left against a call on the right whose answer the tables then hold. -/
theorem tie_known {α α' : Type} {n k : ℕ} {s x : Str64} {T : RecTab G Yb L} {V : Far G Yb L} (h : Parts n T V) (w : ω)
    {f : Rec G Yb L → α} {y : MacCall} {f' : MacCall.Reply G Yb L y → α'}
    {Rel : α → ω × RecTab G Yb L → α' → ω × Far G Yb L → Prop} (known : ∀ T V ρ, Parts n T V → T ((k, s), .inr x) = some ρ →
      ∃ v, macHost (keyed Mac) y V = .pure (v, V) ∧ Rel (f ρ) (w, T) (f' v) (w, V)) :
    (splitSides Mac o).Tie Rel (f <$> outerCall ((k, s), .inr x)) (w, T) (f' <$> askMac y) (w, V) := by
  refine .of_eq (bind_pure_comp ..).symm (pure_bind () fun _ => f' <$> askMac y).symm ((tie_read Mac o h w).bind ?_)
  rintro ρ ⟨_, T⟩ _ ⟨_, V⟩ ⟨rfl, rfl, h, e⟩ Φ Φ' - r
  obtain ⟨v, e₁, e₂⟩ := known T V ρ h e
  rw [mean_lawWith_pure, mean_lawWith_map, askMac, outerCall, lawWith_call]
  show _ = mean ((macHost (keyed Mac) y V).map _) _
  rw [e₁, PMF.pure_map, mean_pure]
  exact r _ _ _ _ e₂
theorem tie_batch {n k : ℕ} {s x : Str64} {T : RecTab G Yb L} {V : Far G Yb L} (h : Parts n T V) (w : ω) :
    (splitSides Mac o).Tie (fun a u a' u' => a = a' ∧ u.1 = u'.1 ∧ Parts n u.2 u'.2)
      (outerCall ((k, s), .inl x)) (w, T) (askMac (.inl ((k, s), .inl x))) (w, V) := fun Φ Φ' _ e => by
  rw [askMac, outerCall, outerCall, lawWith_call, lawWith_call]
  simp only [splitSides, both, tabled, mean_map]
  cases a : T ((k, s), .inl x) with
  | some ρ => rw [peek_some a, peek_some (((h k s).1 x).trans a), mean_pure, mean_pure]; exact e _ _ _ _ ⟨rfl, rfl, h⟩
  | none =>
    rw [peek_new a, peek_new (((h k s).1 x).trans a), mean_map, mean_map]
    refine mean_congr _ fun ρ _ => e _ _ _ _ ⟨rfl, rfl, fun k' s' => ⟨fun y => ?_, fun pl => ?_, fun y => ?_⟩⟩ <;> dsimp only
    · by_cases z : (((k', s'), .inl y) : PrfCall (ℕ × Str64)) = ((k, s), .inl x)
      · rw [z, put_self, put_self]
      · rw [put_ne z, put_ne z]; exact (h k' s').1 y
    · rw [put_ne (by simp)]; exact (h k' s').2.1 pl
    · rw [put_ne (by simp), put_ne (by simp)]; exact (h k' s').2.2 y

variable (C : Code G L) (nm : Str64 → Bytes → Str64) (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat)
theorem tie_seed {n k : ℕ} (r : Run G κ (Yb × Link L)) (i : Party) (key : Str32) (s : Str64) (T₀ : Tables G (Yb × Link L))
    {T : RecTab G Yb L} {V : Far G Yb L} (h : Parts n T V) (w : ω) :
    (splitSides Mac o).Tie (fun a u a' u' => a = a' ∧ a.2 = T₀ ∧ u.1 = u'.1 ∧ Parts n u.2 u'.2)
      (answer F c (modeP k) r i (.seed c key s) T₀) (w, T) (answer F c (modeM k) r i (.seed c key s) T₀) (w, V) := by
  simp only [answer, if_true, valsRec, Functor.map_map]
  refine tie_known Mac o h w fun T V ρ h e => ?_
  obtain ⟨v, e₁, e₂⟩ := Option.map_eq_some_iff.1 (((h k s).2.2 s).1.trans (congrArg _ e))
  exact ⟨v, by simp only [both, tabled, peek_some e₁, PMF.pure_map], by rw [e₂], rfl, rfl, h⟩
theorem more_split : More Mac F c expandA Parts (fun _ r _ r' _ => r' = r) (splitSides Mac o) modeP (fun _ => .byRecord)
    modeM srcM := by
  have ho : Oracles (splitSides (Yb := Yb) (L := L) Mac o) := oracles_of rfl rfl
  have kp {n k : ℕ} {t v : RecTab G Yb L} {t' v' : Far G Yb L} (h : Parts n v v') :
      Keeps Parts (fun _ (r : Run G κ (Yb × Link L)) _ r' _ => r' = r) n k t t' v v' := ⟨h, fun _ _ _ _ _ l => l⟩
  refine ⟨⟨ho, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro k r t _ t' rfl
    exact .of_eq rfl rfl
  · rintro n k _ t r t' w i bad honest lt g rfl hi
    refine (tie_same (Inv := fun T u T' u' => T' = T ∧ Parts n u u') ?_ _ ⟨rfl, g⟩).map ?_
    · rintro x w _ t T t' ⟨rfl, g⟩
      cases x with
      | oracle x => exact tie_oracle ho (Inv := fun T u T' u' => T' = T ∧ Parts n u u') x ⟨rfl, g⟩
      | derive p ss s =>
        simp only [answer, pairRec]
        split
        · refine ((tie_lookup_same _ T.1 (.inr s) _ _).map (Rel₂ := fun a t₁ a' t₁' => a = a' ∧ t₁ = (w, t) ∧ t₁' = (w, t')) ?_).map ?_
          · rintro a _ _ _ ⟨rfl, h⟩
            exact ⟨rfl, h⟩
          · rintro a _ _ _ ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, g⟩
        · exact .pure ⟨rfl, rfl, rfl, g⟩
      | seed p key s =>
        by_cases e : p = c
        · subst e
          refine (tie_seed Mac o F p r i key s T g w).mono ?_
          rintro _ _ _ _ ⟨rfl, -, e, g⟩
          exact ⟨rfl, e, rfl, g⟩
        · simp only [answer, if_neg e]
          exact .pure ⟨rfl, rfl, rfl, g⟩
      | decaps j ct =>
        simp only [answer]
        split <;> exact .pure ⟨rfl, rfl, rfl, g⟩
      | _ => exact .pure ⟨rfl, rfl, rfl, g⟩
    · rintro ⟨a, T⟩ u ⟨_, _⟩ u' ⟨rfl, e, ⟨⟩, g⟩
      exact ⟨rfl, e, rfl, kp g⟩
  · rintro n k r t _ t' w i x lt g rfl hi -
    refine (tie_batch Mac o g w).map ?_
    rintro a _ _ _ ⟨rfl, e, g⟩
    exact ⟨rfl, e, rfl, kp g⟩
  · rintro k r t _ t' i rfl
    rfl
  · rintro n k ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, T₁⟩ T t _ t' w i lt g ⟨⟩ hi h3
    refine (tie_seed Mac o F c _ i _ _ T g w).mono ?_
    rintro _ _ _ _ ⟨rfl, -, e, g⟩
    exact ⟨rfl, e, rfl, kp g⟩
  · rintro n k ⟨_, _, P, _, _, _⟩ ⟨_, _, _, _, _, T₁⟩ T t _ t' w i ρ j v x lt g ⟨⟩ hi h3 e hx
    rcases x with y | y | b
    · simp only [linkHost, linkAt, e, if_true, valsRec, Functor.map_map]
      refine tie_known Mac o g w fun T V z h e => ?_
      have := ((h k (P i).sid).2.1 (place ρ v)).trans (congrArg _ e)
      exact ⟨_, by simp only [both, keyed, peek_some this, PMF.pure_map], rfl, rfl, rfl, kp h⟩
    · simp only [linkHost, linkAt, e, if_true, valsRec, Functor.map_map]
      refine tie_known Mac o g w fun T V z h e => ?_
      have := (((h k (P i).sid).2.2 y).2 (place ρ v)).trans (congrArg _ e)
      exact ⟨_, by simp only [both, tabled, peek_some this, PMF.pure_map], rfl, rfl, rfl, kp h⟩
    · exact absurd rfl (hx b)
  · rintro k r t _ t' i o rfl - -
    rfl
/-- The byte game with random records is the real side of the solver against the MAC. -/
theorem split_eq (B : Adversary G κ Yb) (w : ω) :
    wins (both o tabled) (play C nm Mac F c expandA modeP (fun _ => .byRecord) B) (w, fun _ => none) =
      wins (both o (macHost (keyed Mac))) (macPlay C nm Mac F c expandA B) (w, fun _ => none, fun _ => none, fun _ => none) := by
  refine (more_split Mac o F c expandA).wins_eq C nm (fun ρ s s' w t t' h => ?_) B
    ⟨rfl, rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, fun _ _ _ h => by simp at h⟩
  unfold Run.draw
  exact .sample _ fun _ => .sample _ fun _ => .sample _ fun _ => .pure (h.append h.2.2.1 rfl fun _ _ _ _ l => l)
/-- The solver against the MAC beside a host of its challenge. -/
theorem wins_toPrfMac (g : (y : Handle × Bytes) → υ → PMF (Tag × υ)) (B : Adversary G κ Yb) (t : υ) :
    wins (onRight (RX := fun _ => Tag) g) (toPrfMac C nm Mac F c expandA B) t =
      wins (both (ro Call.law) (macHost g)) (macPlay C nm Mac F c expandA B) (fun _ => none, fun _ => none, fun _ => none, t) := by
  let abs (u : Tab (OwnCall.Reply (G := G) (κ := κ) Yb L) × υ) : Tab (Call.Reply (G := G) (κ := κ)) × RecTab G Yb L × PadTab L × υ :=
    (fun x => u.1 (.inl x), fun x => u.1 (.inr (.inl x)), fun x => u.1 (.inr (.inr x)), u.2)
  unfold wins
  rw [toPrfMac, aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via]
  refine mean_abs abs ?_ _ _ _
  rintro (x | x | x | y) ⟨T, u⟩ <;> simp only [lawWith_call, under, keeps, both, tabled, abs]
  · cases e : T (.inl x) with
    | some v => rw [ro_some Call.law (T := fun x => T (.inl x)) e]; simp only [lawWith_pure, PMF.pure_map]
    | none =>
      rw [ro_none Call.law (T := fun x => T (.inl x)) e]
      simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      congr 1; funext v
      simp only [comp, Prod.mk.injEq, true_and, and_true]
      refine ⟨funext fun z => ?_, funext fun z => upd_ne (by simp), funext fun z => upd_ne (by simp)⟩
      by_cases a : z = x
      · subst a; rw [upd_self, upd_self]
      · rw [upd_ne a, upd_ne (by simpa using a)]
  · cases e : T (.inr (.inl x)) with
    | some v => rw [peek_some (T := fun x => T (.inr (.inl x))) e]; simp only [lawWith_pure, PMF.pure_map]
    | none =>
      rw [peek_none (T := fun x => T (.inr (.inl x))) e]
      simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      congr 1; funext v
      simp only [comp, Prod.mk.injEq, true_and, and_true]
      refine ⟨funext fun z => upd_ne (by simp), funext fun z => ?_, funext fun z => upd_ne (by simp)⟩
      by_cases a : z = x
      · subst a; rw [upd_self, upd_self]
      · rw [upd_ne a, upd_ne (by simpa using a)]
  · cases e : T (.inr (.inr x)) with
    | some v => rw [peek_some (T := fun x => T (.inr (.inr x))) e]; simp only [lawWith_pure, PMF.pure_map]
    | none =>
      rw [peek_none (T := fun x => T (.inr (.inr x))) e]
      simp only [lawWith_map, lawWith_sample, PMF.map_comp]
      congr 1; funext v
      simp only [comp, Prod.mk.injEq, true_and, and_true]
      refine ⟨funext fun z => upd_ne (by simp), funext fun z => upd_ne (by simp), funext fun z => ?_⟩
      by_cases a : z = x
      · subst a; rw [upd_self, upd_self]
      · rw [upd_ne a, upd_ne (by simpa using a)]
  · simp only [lawWith_map, lawWith_call, PMF.map_comp, onRight]; rfl

end Nunatak.Engine.Keygen.Wire
