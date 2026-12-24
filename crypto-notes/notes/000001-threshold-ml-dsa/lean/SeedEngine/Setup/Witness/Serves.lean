import SeedEngine.Setup.Proof.Feeds
import SeedEngine.Setup.Witness.Designs
import SeedEngine.Keyed.Witness.Reads
import SeedEngine.Witness.GameHonest
/-! # Witness: a set-up that serves the engine -/
noncomputable section
namespace SeedEngine.Setup.Witness.Serving
open Finset Classical Common Function
open _root_.SeedEngine.Setup.Setting _root_.SeedEngine.Setup.Proof Setup.Proof.Net
open SeedEngine.Setting (Has)
open GyreHelped.Links (Key Digest)

/-! ## A set-up for each engine -/

/-- The least member of a set, or `j₀` if it has none. -/
def least {H : Type} [LinearOrder H] (j₀ : H) (B : Finset H) : H := if h : B.Nonempty then B.min' h else j₀
theorem least_mem {H : Type} [LinearOrder H] (j₀ : H) {B : Finset H} (h : B.Nonempty) : least j₀ B ∈ B := by
  rw [least, dif_pos h]; exact B.min'_mem h

variable (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying)

/-- The holders that have the key of a set. -/
def having (U : E.Sets ⊕ E.family) : Finset E.H := univ.filter (Has · (setName U))

theorem mem_having {j U} : j ∈ having E U ↔ Has j (setName U) := by simp [having]

/-- One run for each holder makes the seeds and the keys for covers. The two least members derive a key. The labels of the engine are
the further labels. Keys lie in any finite group, and the three hashes are any. -/
@[reducible] def under (j₀ : E.H) (K' : Type) [AddCommGroup K'] [Fintype K'] (h₁ : Unit × (E.H → Option Digest) → Digest)
    (h₂ : K' × Digest × (E.Sets ⊕ E.family) → Digest) (h₃ : List Digest → Digest) : Setting where
  H := E.H
  Terms := Unit
  S := E.Sets ⊕ E.family
  sets' := ⟨.inl E.plus⟩
  rank := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  Id := E.H
  holders _ := univ
  members _ := having E
  maker _ U := least j₀ (having E U)
  next _ U := least j₀ ((having E U).erase (least j₀ (having E U)))
  corrupt := E.corrupt
  K := K'
  Dg := Digest
  X := K.Label
  Out := K.Ans
  hashName := h₁
  hashKey := h₂
  hashList := h₃

variable {E K} {j₀ : E.H} {K' : Type} [AddCommGroup K'] [Fintype K'] {h₁ h₂ h₃}

/-- It serves the engine. -/
def serves (e : K' ≃ K.Key) : Serves E K (under E K j₀ K' h₁ h₂ h₃) :=
  ⟨.refl _, fun _ => .rfl, fun _ => True, fun _ _ => (map_refl ..).symm, .refl _, fun _ _ _ => (map_refl ..).symm, e, .refl _, fun _ => .refl _⟩

theorem under_ok (a : E.f + 2 ≤ Fintype.card E.H) (b : ∀ B ∈ E.family, 2 ≤ #B) : (under E K j₀ K' h₁ h₂ h₃).Ok := fun _ U => by
  refine ⟨subset_univ _, fun ne => ?_⟩
  have two : 2 ≤ #(having E U) := by
    rcases U with U | B
    · have : having E (.inl U) = U.1ᶜ := by ext; rw [mem_having, mem_compl]; rfl
      rw [this, card_compl, U.2]; omega
    · have : having E (.inr B) = B.1 := by ext; rw [mem_having]; exact and_iff_left B.2
      rw [this]; exact b B.1 B.2
  have m := least_mem j₀ ne
  have n := least_mem j₀ (B := (having E U).erase (least j₀ (having E U))) 
    (let ⟨b, x, y⟩ := exists_mem_ne two (least j₀ (having E U)); ⟨b, mem_erase.2 ⟨y, x⟩⟩)
  exact ⟨m, mem_of_mem_erase n, (ne_of_mem_erase n).symm⟩

/-- **A set-up for each engine.** Take an engine with `f + 2` or more holders whose sets for covers have two or more members, and keys that
form a group. Then some setting of set-ups meets the premise on families and makes the keys of this engine on all its terms. -/
theorem exists_serves (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (a : E.f + 2 ≤ Fintype.card E.H) (b : ∀ B ∈ E.family, 2 ≤ #B)
    (K' : Type) [AddCommGroup K'] [Fintype K'] (e : K' ≃ K.Key) : ∃ P : Setting, P.Ok ∧ ∃ T : Serves E K P, ∀ τ, T.fits τ :=
  have : Nonempty E.H := Fintype.card_pos_iff.1 (by omega)
  ⟨under E K (Classical.arbitrary _) K' (fun _ => 0) (fun _ => 0) fun _ => 0, under_ok a b, serves e, fun _ => trivial⟩

/-! ## A salt after the admission, and not before -/
section Draw
variable {P : Setting} (T : Serves E K P) (X : E.Profile) (F : P.Dg → K.Fn) {B σ : Type} {RB : B → Type}

/-- After messages `pre` to the set-up, party `i` is asked for a salt, admits the run `m`, and is asked again. The event is that the first
request is refused and the second gives a salt. -/
def thenDraws (pre : Prog B RB Unit) (i : E.H) (m : P.Id) : Joint K P B RB Prop := do
  pre.via fun c => .ask (.inl (.inl c)) .ret
  let a : Option E.Dg ← .ask (.inr (.run (.draw i))) .ret
  let _ ← .ask (.inr (.admit i m)) .ret
  let b : Option E.Dg ← .ask (.inr (.run (.draw i))) .ret
  pure (a = none ∧ b.isSome)

variable (h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ))
/-- Below the gate. -/
abbrev base := Common.under (Common.under h (keeps (V := Two RB Look.Ans) (SeedEngine.Setting.Hash.law E))) (onRuns (RB := RB) T X F)
/-- All levels. -/
abbrev host := Common.under (base T X F h) (Feed.gate₀ (RB := RB) T)

theorem base_low (c : B ⊕ P.Look) (x) : base T X F h (.inl c) x = (h c x.2.2).map fun r => (r.1, x.1, x.2.1, r.2) := by
  simp only [Common.under, onRuns, keeps, lawWith, lawWith_map, lawWith_call, PMF.map_bind, PMF.bind_map, PMF.pure_map,
    PMF.map_comp, comp_def]
  rfl
theorem host_low (c : B) (x) : host T X F h (.inl (.inl c)) x = (h (.inl c) x.2.2.2).map fun r => (r.1, x.1, x.2.1, x.2.2.1, r.2) := by
  show PMF.map _ (lawWith _ ((·, x.1) <$> call _) _) = _
  rw [lawWith_map, lawWith_call, base_low]
  simp only [PMF.map_comp]; rfl

theorem draws_sure {pre : Prog B RB Unit} {i m} (hi : i ∉ E.corrupt) {u : σ} (s Tb)
    (good : Sure h (do pre.via fun c => .ask (.inl c) .ret; .ask (.inr (.result m)) .ret) u
      fun a _ => ∃ r ∈ a, r.party = T.same i ∧ T.fits r.terms) :
    Sure (host T X F h) (thenDraws pre i m) (⟨none, fun _ => none, fun _ => False⟩, s, Tb, u) fun a _ => a := by
  let t₀ : Gate E P := ⟨none, fun _ => none, fun _ => False⟩
  have e : lawWith (host T X F h) (pre.via fun c => .ask (.inl (.inl c)) .ret) (t₀, s, Tb, u) =
      (lawWith h (pre.via fun c => .ask (.inl c) .ret) u).map fun r => (r.1, t₀, s, Tb, r.2) := by
    clear good
    induction pre generalizing u with
    | ret a => simp only [Prog.via, lawWith, PMF.pure_map]
    | draw l k ih => simp only [Prog.via, lawWith, ih, PMF.map_bind]
    | ask c k ih =>
      show (host T X F h _ _).bind _ = PMF.map _ ((h _ _).bind _)
      rw [host_low, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1)
  refine Sure.bind (P := fun _ x => x.1 = t₀ ∧ Sure h (.ask (.inr (.result m)) .ret) x.2.2.2
    fun a _ => ∃ r ∈ a, r.party = T.same i ∧ T.fits r.terms) (fun r hr => ?_) ?_
  · rw [e, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨rfl, fun z hz => good z (mem_lawWith_seq.2 ⟨y, hy, hz⟩)⟩
  rintro - ⟨_, x⟩ ⟨rfl, k⟩
  refine Sure.bind (P := fun a y => a = none ∧ y = (t₀, x)) (Sure.under (.pure ⟨rfl, rfl⟩)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Sure.bind (P := fun _ y => (y.1.runs i).isSome ∧ y.2.1.known.isSome) (Sure.under (Sure.bind
    (P := fun a _ => ∃ r ∈ a, r.party = T.same i ∧ T.fits r.terms) (.ask fun r hr => ?_) ?_)) ?_
  · rw [base_low, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact k y (lawWith_call h _ _ ▸ hy)
  · rintro _ y ⟨r, rfl, a, b⟩
    dsimp only
    rw [if_pos ⟨a, b, .inr ⟨rfl, id⟩⟩]
    exact Sure.map (Sure.under (.pure ⟨by simp, rfl⟩))
  · rintro - y ⟨a, b⟩
    refine Sure.bind (P := fun v _ => v.isSome) (Sure.under ?_) fun _ _ k => .pure ⟨rfl, k⟩
    simp only [Feed.gate₀, gate, if_pos a]
    refine Sure.map (Sure.under ?_)
    simp only [onRuns, SeedEngine.Setting.asks, SeedEngine.Setting.hashOnly, SeedEngine.Setting.engine, if_pos (And.intro hi b),
      via_map, via_sample]
    exact Sure.map fun _ _ => rfl

/-- **A salt needs an admitted run.** Over any `Env` for the set-up, let messages lead surely to a stored run of an honest party on the
terms that serve the engine. Then this party refuses to draw a salt before it admits the run, and draws one after. -/
theorem draws (W : Env (B ⊕ P.Look) (Two RB Look.Ans)) {pre : Prog B RB Unit} {i m} (hi : i ∉ E.corrupt)
    (good : ∀ a ∈ (W.law do pre.via fun c => .ask (.inl c) .ret; .ask (.inr (.result m)) .ret).support,
      ∃ r ∈ a, r.party = T.same i ∧ T.fits r.terms) : W.Pr (above T X F (thenDraws pre i m)) = 1 := by
  rw [Env.Pr, apply_true fun a ha => ?_, ENNReal.toReal_one]
  simp only [Env.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha good
  obtain ⟨u, hu, r, hr, rfl⟩ := ha
  simp only [above, aside, lawWith_map, lawWith_serve, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hr
  exact draws_sure T X F W.answer hi _ _ (fun z hz => good _ ⟨u, hu, z, hz, rfl⟩) y hy
end Draw

/-! ## On four holders -/
section Small
variable (P : Setting)

/-- The environment calls the ideal step itself: it starts runs, and it plays the adversary. -/
abbrev Direct := (P.Id × P.H × P.Terms) ⊕ P.Adv
/-- The simulator that hands these calls on. -/
@[reducible] def passes : P.Simulator (Direct P) fun _ => Unit :=
  ⟨Unit, .pure (), fun | .inl _, _ => pure ((), ()) | .inr a, _ => .ask a fun _ => .ret ((), ())⟩
variable {P}
/-- The call of the ideal step that a message makes. -/
def direct : Direct P → P.Both
  | .inl x => .inl (.start x.1 x.2.1 x.2.2)
  | .inr a => .inr a

theorem told (c : Direct P) (s : Promise.St P) : Common.under Promise.host (front Sum.getLeft? (passes P)) (.inl c) ((), s) =
    .pure ((), (), Promise.next (direct c) s.1, s.2) := by
  rcases c with c | c
  · show PMF.map _ ((Promise.host _ _).bind _) = _
    rw [Promise.host_start, PMF.pure_bind]; exact PMF.pure_map _ _
  · show PMF.map _ ((Promise.host _ _).bind _) = _
    rw [Promise.host_adv, PMF.pure_bind]; exact PMF.pure_map _ _
/-- The messages of a list, in turn. -/
def tellAll : List (Direct P) → Prog (Direct P) (fun _ => Unit) Unit
  | [] => pure ()
  | c :: l => .ask c fun _ => tellAll l
theorem told_all {α : Type} (l : List (Direct P)) (k : Prog (Direct P ⊕ P.Look) (Two (fun _ => Unit) Look.Ans) α) (s : Promise.St P) :
    lawWith (Common.under Promise.host (front Sum.getLeft? (passes P))) (do (tellAll l).via fun c => .ask (.inl c) .ret; k) ((), s) =
      lawWith (Common.under Promise.host (front Sum.getLeft? (passes P))) k
        ((), l.foldl (fun s c => Promise.next (direct c) s) s.1, s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => exact (congrArg (PMF.bind · _) (told c s)).trans ((PMF.pure_bind ..).trans (ih _))
theorem next_start {s : P.Func} {m i τ} (a : s.opened m = none) (b : i ∉ P.corrupt) (c : i ∈ P.holders τ) :
    Promise.next (direct (.inl (m, i, τ))) s = { s with opened := update s.opened m (some (i, τ)) } := if_pos ⟨a, b, c⟩
theorem next_join {s : P.Func} {m n i τ} (a : s.name m = none) (b : s.opened m = some (i, τ))
    (c : ∀ m' i' τ', s.opened m' = some (i', τ') → τ' = τ ∧ (i' = i → m' = m)) :
    Promise.next (direct (.inr (.join m n))) s = { s with name := update s.name m (some n) } :=
  if_pos ⟨a, i, τ, b, fun m' i' τ' x y => ⟨(c m' i' τ' y).1, fun e => by rw [(c m' i' τ' y).2 e, a] at x; cases x⟩⟩
theorem kept_store {s : P.Func} {m n i τ k t} (a : s.opened m = some (i, τ)) (b : s.name m = some n) (c : s.named n = none)
    (d : ∀ j ∈ P.holders τ, j ∉ P.corrupt → ∃ m', s.opened m' = some (j, τ) ∧ s.name m' = some n) :
    (Promise.next (direct (.inr (.store m k t))) s).kept m = some (⟨i, τ, n⟩, k, t) := by
  simp only [direct, Promise.next, a, b, if_pos d, Promise.kept_iff, update_self, c, Option.getD_none, and_self]
end Small

open SeedEngine.Witness (Small.G)
open Keyed.Witness (bitKeying bits_meet)

/-- A set-up for the small engine, with keys of 32 bytes and digests of 64 bytes. -/
@[reducible] def four : Setting := under Small.G (bitKeying Small.G) (0 : Fin 4) Key (fun _ => 0) (fun _ => 0) fun _ => 0
/-- It serves the engine. -/
def fourServes : Serves Small.G (bitKeying Small.G) four :=
  serves (Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]))
theorem four_ok : four.Ok := under_ok (by simp) fun _ h => (notMem_empty _ h).elim

/-- The three honest holders start and join one name, and holder 1 stores, with any named values. -/
def enter (n : four.Dg) (k : four.S → four.K) (t : four.Streams) : List (Direct four) :=
  [.inl ((1 : Fin 4), (1 : Fin 4), ()), .inl ((2 : Fin 4), (2 : Fin 4), ()), .inl ((3 : Fin 4), (3 : Fin 4), ()),
    .inr (.join (1 : Fin 4) n), .inr (.join (2 : Fin 4) n), .inr (.join (3 : Fin 4) n), .inr (.store (1 : Fin 4) k t)]

theorem entered (n k t) : ((enter n k t).foldl (fun s c => Promise.next (direct c) s) (Promise.first four).1).kept (1 : Fin 4) =
    some (⟨(1 : Fin 4), (), n⟩, k, t) := by
  have c (j : Fin 4) (h : j ≠ 0) : j ∉ four.corrupt := notMem_singleton.2 h
  simp only [enter, List.foldl]
  rw [next_start rfl (c 1 (by decide)) (mem_univ _), next_start (by simp) (c 2 (by decide)) (mem_univ _),
    next_start (by simp) (c 3 (by decide)) (mem_univ _),
    next_join (P := four) (m := (1 : Fin 4)) (i := (1 : Fin 4)) (τ := ()) rfl (by simp),
    next_join (P := four) (m := (2 : Fin 4)) (i := (2 : Fin 4)) (τ := ()) (by simp) (by simp),
    next_join (P := four) (m := (3 : Fin 4)) (i := (3 : Fin 4)) (τ := ()) (by simp) (by simp)]
  · refine kept_store (by simp) (by simp) rfl fun j _ h => ⟨j, ?_⟩
    have : j ≠ 0 := notMem_singleton.1 h
    fin_cases j <;> simp at this ⊢
  all_goals
    refine fun m i τ h => ⟨rfl, fun e => ?_⟩
    simp only [update_apply] at h
    split_ifs at h <;> simp_all

/-- **On four holders, holder 1 draws a salt after it has admitted its stored run, and not before.** The set-up is the ideal step, and
holder 0 is corrupt. -/
theorem four_draws (X : Small.G.Profile) (F : four.Dg → (bitKeying Small.G).Fn) (n k t) : (idealWith Sum.getLeft? (passes four)).Pr
    (above fourServes X F (thenDraws (tellAll (enter n k t)) (1 : Fin 4) (1 : Fin 4))) = 1 := by
  refine draws _ X F _ (by decide : (1 : Fin 4) ∉ ({0} : Finset (Fin 4))) fun a ha => ?_
  simp only [Env.law, idealWith, func, Env.served, Env.random, PMF.pure_bind, PMF.pure_map, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  replace hr := (told_all _ _ (Promise.first four)).trans (lawWith_call ..) ▸ hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  rw [Promise.host_result (entered n k t), PMF.mem_support_map_iff] at hz
  obtain ⟨w, -, rfl⟩ := hz
  cases mem_lawWith_pure.1 hy
  exact ⟨_, rfl, rfl, trivial⟩

/-- An environment of the whole protocol on the toy KEM: holder 1 starts a set-up, admits its run and is asked for a salt. -/
def short (F : four.K → four.Known) : Joint (bitKeying Small.G) four (Wire (toy four F)) Wire.Ans Prop :=
  .ask (.inl (.inl (.start 1 1 ()))) fun _ => .ask (.inr (.admit (1 : Fin 4) 1)) fun _ =>
    .ask (.inr (.run (.draw (1 : Fin 4)))) fun a : Option Small.G.Dg => .ret a.isSome

/-- The premises on the engine: four holders with one corrupt, a program with one input, streams of bits and the set `C⁺` alone. -/
theorem four_premises : Premises (bitKeying Small.G) (SeedEngine.Witness.Small.profile fun _ => SeedEngine.Witness.Small.inputProgram)
    {Small.G.plus} SeedEngine.Witness.Small.matching q 0 1 (1 / 2 ^ 300) := by
  refine ⟨SeedEngine.Witness.Small.ok, SeedEngine.Witness.Small.profile_ok fun _ => SeedEngine.Witness.Small.input_good, by decide,
    fun c hc => ?_, .inr fun x y h => ?_, (bits_meet ..).1, mem_singleton_self _, fun U hU => ?_⟩
  · obtain rfl := mem_singleton.1 hc; exact SeedEngine.Witness.Small.residues_Z.ge
  · obtain rfl := Option.some.inj h; exact SeedEngine.Witness.Small.not_linked (ρ := .input)
  · rw [mem_singleton.1 hU]; exact Subset.rfl

/-- **The premises of the claim from the KEM to the engine can be met.** On four holders with one corrupt, a program with one input, streams
of bits, the set `C⁺` alone, a set-up with keys of 32 bytes, a toy KEM and an environment with one request for a salt meet them all. This
environment is refused at the admission. `Witness.PassesAtSize` has a batch that passes in the real world. -/
theorem whole_premises (F : four.K → four.Known) :
    four.Ok ∧ Premises (bitKeying Small.G) (SeedEngine.Witness.Small.profile fun _ => SeedEngine.Witness.Small.inputProgram)
      {Small.G.plus} SeedEngine.Witness.Small.matching q 0 1 (1 / 2 ^ 300) ∧
    Counted (short F) ⟨0, 0, 1, 0, 0⟩ 0 ∧ (short F).Calls (Sum.elim Wire.isHash fun _ => false) 0 := by
  refine ⟨four_ok, four_premises, ⟨⟨?_, ?_, ?_, ?_, fun _ _ _ => le_rfl⟩, ?_⟩, ?_⟩
  all_goals exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩

end SeedEngine.Setup.Witness.Serving
