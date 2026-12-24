import MoulinTracked.Signer.Witness.Proof
import MoulinTracked.Signer.Proof.Kits
/-! # Proofs of the further witnesses and of the controls -/
noncomputable section
namespace MoulinTracked.Signer.Witness
open Common Moulin Classical Function
open Moulin.Witness (key challenge)
open IdealSigner (Oracle Caps Attempt Output Stage wide lazy_mul ok_iff muAt fixed_digest fixed_mu)
open IdealSigner.Witness (table mem_bind mem_draw here pick_full pub key_mem Off pick_passes)
open Common.Hop (chance_on leaves_bind)
open Shared.Gauss.Core (leaves_ite leaves_any' support_fixed)
open Shared.Gauss.Four (Ends ends_bind ends_then ends_pure)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy asking picking challenge
variable [K : Kit]

omit K in
theorem probes : Probes :=
  ⟨⟨by simp [Quantum.mass, probing, Pi.single_apply, apply_ite]; exact Finset.mem_univ _, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩,
  fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩

/-! ## Controls -/
/-- No attempt holds a pick whose challenge it was tested on. -/
def Stuck (ok : Stage → Prop) (σ : State) : Prop := ∀ b ∈ σ.blocks, ∀ j, ok (b.2 j).stage
theorem Stuck.get {ok} {σ : State} (h : Stuck ok σ) {no j τ} (e : σ.attempt no j = some τ) : ok τ.stage := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hf
  exact h (no, f) (by simp [e]) j
theorem Stuck.set {ok} {σ : State} (h : Stuck ok σ) (no j) {τ : Attempt} (e : ok τ.stage) : Stuck ok (σ.setAttempt no j τ) := by
  intro b hb i
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  split_ifs
  · by_cases c : i = j
    · subst c; simpa only [update_self] using e
    · simpa only [update_of_ne c] using h a ha i
  · exact h a ha i
def Unanswered : (x : Call) → x.Reply → Prop | .release .., r => r = none | _, _ => True
attribute [local irreducible] pick digest in
theorem stuck (n s) (x : Call) (hx : ∀ no j c, x = .test no j c → 0 < n → ¬ Filter c) (σ) (h : Stuck (Off n) σ) :
    Leaves (fun y => Stuck (Off n) y.2 ∧ Unanswered x y.1) (answer ⟨0, 1, n⟩ s x σ) := by
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [answer]
  · exact fun _ => ⟨h, trivial⟩
  · exact leaves_ite (fun _ _ => ⟨h, trivial⟩) fun _ => ⟨h, trivial⟩
  · split; exacts [fun _ => ⟨h, trivial⟩, ⟨h, trivial⟩]
  · split; exacts [fun _ _ => ⟨h, trivial⟩, ⟨h, trivial⟩]
  · split; exacts [fun _ _ => ⟨h, trivial⟩, ⟨h, trivial⟩]
  · exact leaves_ite (fun _ _ => ⟨h, trivial⟩) fun _ => ⟨h, trivial⟩
  · split
    swap; · exact ⟨h, trivial⟩
    refine leaves_ite (fun _ _ _ => ⟨fun b hb j => ?_, trivial⟩) fun _ => ⟨h, trivial⟩
    rcases List.mem_append.1 hb with hb | hb
    exacts [h b hb j, List.mem_singleton.1 hb ▸ trivial]
  · split
    · refine leaves_ite (fun c => leaves_any' _ fun _ => ?_) fun _ => ⟨h, trivial⟩
      exact leaves_bind (pick_passes _ _ _) fun p hp => ⟨h.set _ _ ⟨Nat.zero_lt_of_lt c, hp⟩, trivial⟩
    · exact ⟨h, trivial⟩
  · split
    · have := h.get ‹_›
      exact ⟨h.set _ _ ⟨this.2, hx _ _ _ rfl this.1⟩, trivial⟩
    · exact ⟨h, trivial⟩
  · split
    · have := h.get ‹_›
      split_ifs with e
      · exact (this.2 (e ▸ this.1 _ rfl)).elim
      · exact (this.2 (e ▸ this.1 _ rfl)).elim
      · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
theorem never (k n other) (ho : 0 < n → ∃ c, other = some c ∧ ¬ Filter c) : (game ⟨0, 1, n⟩ .message).chance (signer k other) = 0 := by
  rw [game, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  have go {x k l} {σ : Pair × State} (hx : ∀ no j c, x = .test no j c → 0 < n → ¬ Filter c) (h : Stuck (Off n) σ.2)
      (next : ∀ y : x.Reply × State, Stuck (Off n) y.2 ∧ Unanswered x y.1 →
        Ends g ((k y.1).serve (host ⟨0, 1, n⟩) (σ.1, y.2) >>= l) (· = false)) :
      Ends g ((Prog.ask x k : Prog Call Call.Reply Output).serve (host ⟨0, 1, n⟩) σ >>= l) (· = false) := by
    change Ends g ((host _ x σ >>= fun y => (k y.1).serve (host _) y.2) >>= l) _
    rw [LawfulMonad.bind_assoc, host, bind_map_left]
    exact ends_bind (support_fixed g (stuck n σ.1 x hx σ.2 h)) next
  suffices e : ∀ s, Ends g ((signer k other ()).serve (host ⟨0, 1, n⟩) (s, State.empty) >>= fun r =>
      wins (call <| Oracle.hash ·) .message r.1 r.2.2) (· = false) from
    fun h => Bool.noConfusion (ends_then (g := g) (p := sample Stock.key) e true h)
  intro s
  refine go (σ := (s, State.empty)) nofun nofun fun _ h => ?_
  iterate 5 refine go nofun h.1 fun _ h => ?_
  change Ends g ((asking _ >>= _).serve (host _) _ >>= _) _
  rw [Moulin.Proof.Up.serve_bind, asking_serve, LawfulMonad.bind_assoc, bind_map_left]
  refine ends_then fun p => go (fun _ _ c e pos => ?_) h.1 fun _ h => go nofun h.1 fun y h => ?_
  · obtain ⟨c', rfl, bad⟩ := ho pos
    cases e; exact bad
  obtain ⟨r, σ⟩ := y
  obtain rfl : r = none := h.2
  change Ends g (wins (call <| Oracle.hash ·) .message ⟨none, if false = true ∧ _ then _ else []⟩ σ) _
  intro b hb
  rw [if_neg (by simp), fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_false] at hb
  · exact (PMF.mem_support_pure_iff ..).1 hb
  · rintro ⟨_, -, ⟨_, h, -⟩ | ⟨_, h, -⟩⟩ <;> cases h
omit K in
theorem refused : Refused := fun k => ⟨never k 0 _ nofun, never k 1 _ fun _ => ⟨_, rfl, by
  unfold Moulin.Filter
  simp only [Moulin.Witness.auto_eq fun i => if i < 49 then 1 else 0,
    Moulin.Witness.sides_eq fun i => Moulin.Witness.auto (fun i => if i < 49 then 1 else 0) i ^ 2]
  decide +kernel⟩⟩
theorem next {C g x k l} {σ : Pair × State} {E : x.Reply × State → Prop} (h : Ends g (answer C σ.1 x σ.2) E)
    (n : ∀ y, E y → Ends g ((k y.1).serve (host C) (σ.1, y.2) >>= l) (· = false)) :
    Ends g ((Prog.ask x k : Prog Call Call.Reply Output).serve (host C) σ >>= l) (· = false) := by
  change Ends g ((host _ x σ >>= fun y => (k y.1).serve (host _) y.2) >>= l) _
  rw [LawfulMonad.bind_assoc, host, bind_map_left]
  exact ends_bind h n
attribute [local irreducible] pick digest in
theorem forges_at (j : Slot) : 0 < (game ⟨0, 1, 1⟩ .message).chance (forger j [0]) ∧ 0 < (game ⟨0, 0, 0⟩ .mu).chance (forger j [0]) ∧
    ∀ new, (game ⟨0, 1, 1⟩ new).chance (forger j []) = 0 := by
  refine ⟨keyed _ key_mem ?_, keyed _ key_mem ?_, fun new => ?_⟩
  · obtain ⟨d, hd⟩ := (each K.m fun _ => dither K.d₁ K.d₂).support_nonempty
    obtain ⟨a⟩ := K.nePub; obtain ⟨β⟩ := K.neSec
    let τ (i : Slot) := Attempt.make K.size (K.source.nonce a β i) (noise (coinAt 0)) 0 0 (d i)
    let σ₀ : State := { made with drawn := [(0, a)] }
    let σ : State := { σ₀ with blocks := [(0, τ)] }
    have g0 : σ.attempt 0 j = some (τ j) := rfl
    refine step (some a, σ₀) (by
      rw [answer, if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]; exact mem_draw a (PMF.mem_support_uniformOfFintype _) (here _)) ?_
    refine step (_, σ) (by
      rw [answer, show σ₀.drawn.lookup 0 = some a from rfl]; dsimp only
      rw [if_pos ⟨rfl, rfl, Nat.zero_lt_one⟩]
      exact mem_draw (β, fun _ => (coinAt 0, 0)) (PMF.mem_support_uniformOfFintype _) (mem_draw d hd (here _))) ?_
    obtain ⟨mu, hmu⟩ := (fixed table (digest (call <| Oracle.hash ·) pub.1 [0])).support_nonempty
    refine step (_, { σ.setAttempt 0 j _ with log := [([0], mu)] }) (by
      rw [answer, g0]
      exact mem_bind mu hmu (mem_bind _ ((pick_full _ _ _).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) (here _))) ?_
    change true ∈ (fixed table (wins (call <| Oracle.hash ·) .message
      ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ ⟨_, _, some pub, _, [([0], mu)], _⟩)).support
    rw [fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
    · exact (PMF.mem_support_pure_iff ..).2 rfl
    · exact ⟨pub, rfl, .inl ⟨_, rfl, ⟨(ok_iff ..).2 ⟨by simp [size, centred], rfl⟩, by simp [weight]⟩, by simp [IdealSigner.Fresh.Holds]⟩⟩
  · refine step (none, made) (by rw [answer, if_neg fun h => Nat.not_lt_zero _ h.2.2]; exact here _)
      (step (none, made) (here _) (step (none, made) (here _) ?_))
    change true ∈ (fixed table (wins (call <| Oracle.hash ·) .mu
      ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ made)).support
    rw [fixed_wins (H := fun _ => Moulin.Witness.answer) fun _ => rfl, decide_eq_true]
    · exact (PMF.mem_support_pure_iff ..).2 rfl
    · exact ⟨pub, rfl, .inl ⟨_, rfl, ⟨(ok_iff ..).2 ⟨by simp [size, centred], rfl⟩, by simp [weight]⟩, nofun⟩⟩
  rw [game, chance_on, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_mul Oracle.law (p' := pure false) 0 fun g => ?_).trans (by simp)) zero_le)
  rw [zero_mul, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
  suffices e : ∀ s, Ends g ((forger j [] ()).serve (host ⟨0, 1, 1⟩) (s, State.empty) >>= fun r =>
      wins (call <| Oracle.hash ·) new r.1 r.2.2) (· = false) from
    fun h => Bool.noConfusion (ends_then (g := g) (p := sample Stock.key) e true h)
  intro s
  refine next (σ := (s, State.empty)) (E := fun y => y.2.blocks = [] ∧ y.2.log = [] ∧ y.2.drawn = [])
    (support_fixed g (leaves_ite (fun _ _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl⟩)) fun y h => ?_
  refine next (E := fun y => y.2.blocks = [] ∧ y.2.log = [] ∧ y.2.drawn = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ => h, h])) fun y h => ?_
  refine next (E := fun y => y.2.blocks = [] ∧ y.2.log = [] ∧ y.2.drawn = []) (support_fixed g (by simp only [answer]; split; exacts [fun _ _ => h, h])) fun y h => ?_
  refine next (E := fun z => z.2.blocks = [] ∧ z.2.log = [] ∧ (z.2.key = none ∨ ∃ p, z.2.drawn.lookup 0 = some p)) (support_fixed g (by
    refine leaves_ite (fun _ p => ⟨h.1, h.2.1, .inr ⟨p, by simp [h.2.2]⟩⟩) fun c => ⟨h.1, h.2.1, .inl ?_⟩
    by_contra e
    exact c ⟨Option.isSome_iff_ne_none.2 e, by rw [h.2.2]; rfl, by rw [h.2.2]; exact Nat.zero_lt_one⟩)) fun y h => ?_
  refine next (E := fun z => z.2.log = [] ∧ (z.2.key = none ∨ ∃ τ, z.2.attempt 0 j = some τ ∧ τ.stage = .made)) (support_fixed g (by
    simp only [answer]; split
    · refine leaves_ite (fun _ _ _ => ⟨h.2.1, .inr ⟨_, by simp [State.attempt, h.1]; rfl, rfl⟩⟩) fun c => ⟨h.2.1, .inl ?_⟩
      by_contra e
      exact c ⟨Option.isSome_iff_ne_none.2 e, by rw [h.1]; rfl, by rw [h.1]; exact Nat.zero_lt_one⟩
    · rename_i hn
      exact ⟨h.2.1, .inl (h.2.2.resolve_right fun ⟨_, e⟩ => by rw [e] at hn; cases hn)⟩)) fun y h => ?_
  refine next (E := fun z => ∀ k ∈ z.2.key, ([], muAt (fun x => g (.hash x)) k.1 []) ∈ z.2.log) (by
    rcases hk : y.2.key with _ | ⟨pk, t⟩
    · simp only [answer, hk]; exact ends_pure fun k e => nomatch hk.symm.trans e
    obtain ⟨⟨x, E, r, a, e, w, st⟩, at', rfl⟩ := h.2.resolve_left (by rw [hk]; nofun)
    simp only [answer, hk, at', h.1, List.length_nil, Nat.zero_lt_one, if_true]
    refine ends_bind (P := (· = muAt (fun x => g (.hash x)) pk [])) (fun b hb => ?_) fun mu e => ends_then fun _ => ends_pure ?_
    · rw [fixed_digest (H := fun x => g (.hash x)) fun _ => rfl, fixed_mu] at hb; exact (PMF.mem_support_pure_iff ..).1 hb
    · intro k hk'; obtain rfl := Option.some.inj (hk.symm.trans hk'); exact e ▸ List.mem_cons_self) fun y h => ?_
  change Ends g (wins (call <| Oracle.hash ·) new ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩ y.2) _
  intro b hb
  rw [fixed_wins (H := fun x => g (.hash x)) fun _ => rfl, decide_eq_false] at hb
  · exact (PMF.mem_support_pure_iff ..).1 hb
  · rintro ⟨k, hk, ⟨_, ⟨⟩, -, fresh⟩ | ⟨_, e, -⟩⟩
    · cases new <;> exact fresh (List.mem_map_of_mem (h k hk))
    · cases e
omit K in
theorem forges : Forges := forges_at
theorem bounded_of {B0 : ℝ} {D : ℝ≥0∞} (p1 r1 p2 r2 p3 r3 a : ℕ)
    (hB : Rejection.General K.source B0 D a (p1 / 2 ^ r1) (p2 / 2 ^ r2) (p3 / 2 ^ r3)) :
    Rejection.Bounded K.source B0 D (fun n Q ε => .ofReal ((1 + (p1 : ℝ) / 2 ^ r1) ^ n * (1 + (p2 : ℝ) / 2 ^ r2) ^ Q) ^ (1 / (a : ℝ)) *
      ε ^ (((a : ℝ) - 1) / a) + n * .ofReal ((p3 : ℝ) / 2 ^ r3)) (fun _ _ => True) := by
  have one (p r : ℕ) : ENNReal.ofReal (1 + (p : ℝ) / 2 ^ r) = 1 + p / 2 ^ r := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), frac, ENNReal.ofReal_one]
  have e (n Q : ℕ) : ENNReal.ofReal ((1 + (p1 : ℝ) / 2 ^ r1) ^ n * (1 + (p2 : ℝ) / 2 ^ r2) ^ Q) =
      (1 + p1 / 2 ^ r1) ^ n * (1 + p2 / 2 ^ r2) ^ Q := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), one, one]
  simp only [e, frac]; exact hB
omit K in
theorem premised : Premised :=
  ⟨⟨widths18.var_pos, widths18.split_pos, by norm_num, by positivity, by positivity, by positivity, tested18, dithered18,
      @bounded_of lines18 _ _ 197 54 395 65 59 188 1680 (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection18.1.1 <;> rfl)⟩,
    widths35.var_pos, widths35.split_pos, by norm_num, by positivity, by positivity, by positivity, tested35, dithered35,
      @bounded_of lines35 _ _ 391 57 111 65 29 185 464 (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection35.1.1 <;> rfl)⟩
end MoulinTracked.Signer.Witness
