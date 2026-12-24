import Seed.Proof.LazySession
import Seed.Proof.SessionSigned
/-! # The simulator and the reduction for real signatures are local -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset Seed.Session Seed.Session.Real
variable {D F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn] {cells : Cells D} {Ss SK O Rn Sg : Type} [Fintype Ss] [Nonempty Ss]
  (sig : Option (Pr ⊕ P) → Sig Ss L SK (Msg w Dg O) Rn Sg)

theorem brief_strip (sd : Pr ⊕ P → Ss) (x : SCall w Dg O Rn Sg) (v) : Brief 2 (strip (Y := Y) sig sd x v) := by
  cases x with
  | kem y => exact brief_ite _ (brief_pure _) (brief_ask _ _)
  | round π y sg c => exact brief_ask _ _
  | fix t sg => exact brief_bind (b := 1) (brief_call _) fun _ => brief_ite _ (brief_ask _ _) (brief_pure _)
  | signSeed a => exact brief_ask _ _
  | _ => exact brief_pure _
theorem unsign_lazy : Local (.table (Pr ⊕ P) (.one Ss)) (whole _) (fun _ => 2) (Fintype.card (Pr ⊕ P))
    fun 𝒜 : SAdversary w Dg Y Ss O Rn Sg α => unsign sig 𝒜 := by
  have first : Knows (.table (Pr ⊕ P) (.one Ss)) (Fintype.card (Pr ⊕ P)) fun sd => sd := by
    simpa only [mul_one] using knows_all (a := 1) fun a => (knows_one Ss).row (I := Pr ⊕ P) a
  refine local_of ⟨(Pr ⊕ P → Ss) × (Pr → View w Dg),
    fun sd => pure (sd, fun π => (false, .sid (w.attempt π), fun _ => none)),
    fun _ x u => (fun r => (r.1, u.1, r.2)) <$> strip sig u.1 x u.2, fun _ o => pure o.1, fun _ => True, fun 𝒜 => ?_,
    ⟨(Classical.arbitrary _, fun π => (false, .sid (w.attempt π), fun _ => none)), trivial⟩, fun _ => trivial,
    fun _ _ _ _ => leaves_true _, first.map _ _ _, fun x u _ => reads_const (brief_map (brief_strip sig _ x _) _),
    fun _ => reads_pure _⟩
  exact congrArg (sample _ >>= ·) (funext fun sd => serve_kept (strip sig) sd 𝒜 _ fun o => pure o.1)

theorem sOut_eq (W : World w) (z : Draws w Dg Y) (σ : State w Dg) (vk π x sg) :
    sOut sig vk W.fr z (σ.to _) π x sg =
      let y : Inbox p (Real.τ w Dg) := fun j => (verified sig vk (viewOf W.fr z (σ.to _) π) (w.attempt π) x sg j).filter
        fun y => Parses (w := W.fr) (z.to _) (w.attempt π) y.1
      if Allowed σ π then Session.round (kplan W z) (kenv W z π
        (if (σ.mem π).last = some .join then joinList (w.attempt π) y else (σ.mem π).joins)) (σ.mem π) y else none :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

section Parts
variable {z : D → Draws w Dg Y} (hz : Entries1 cells z) {co : D → Coins w}
  (hc : ∀ r i j b, Knows cells 1 (co · r i j b)) (sd : Pr ⊕ P → Sd) (la : P → K) (κ : Kem Sd Cn EK Sd Ct K)
  (σ : State w Dg) (vk : Pr ⊕ P → L)
include hz hc
theorem k_view (π : Pr) :
    Knows cells (6 * wide F V) fun d => viewOf (World.fr ((sd, la, co d), κ)) (z d) (σ.to _) π :=
  let z₀ : Draws w Dg Y := Classical.arbitrary _
  (k_context (fed hz hc π (σ.mem π).joins) (kplan ((sd, la, w.coins), κ) z₀)
    (kenv ((sd, la, w.coins), κ) z₀ π (σ.mem π).joins) (σ.mem π)).map
      fun c => (decide ((σ.mem π).last = some .join), c, (σ.mem π).joins)
theorem k_sOut (π x sg) :
    Knows cells (57 * square F V) fun d => sOut sig vk (World.fr ((sd, la, co d), κ)) (z d) (σ.to _) π x sg := by
  have := sizes (F := F) (V := V)
  let z₀ : Draws w Dg Y := Classical.arbitrary _
  let J (y : Inbox p (Real.τ w Dg)) : Joins (F := F) w.τ :=
    if (σ.mem π).last = some .join then joinList (w.attempt π) y else (σ.mem π).joins
  have h : Knows cells (6 * wide F V + (1 + 1)) fun d j => (verified sig vk
      (viewOf (World.fr ((sd, la, co d), κ)) (z d) (σ.to _) π) (w.attempt π) x sg j).filter fun y =>
        Parses (w := World.fr ((sd, la, co d), κ)) ((z d).to _) (w.attempt π) y.1 := by
    refine ((k_view hz hc sd la κ σ π).pair ((hz.hash (.part none)).pair (hz.hash (.slice none)))).of_fixes
      fun d d' e => funext fun j => ?_
    simp only [Prod.mk.injEq] at e
    have : ∀ b, Parses (w := World.fr ((sd, la, co d), κ)) ((z d).to _) (w.attempt π) b =
        Parses (w := World.fr ((sd, la, co d'), κ)) ((z d').to _) (w.attempt π) b := fun b => by
      rcases b with _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ <;> simp only [Parses, Draws.to, In.to, e.2.1, e.2.2]
    simp only [e.1, this]
  simp only [sOut_eq]
  refine Knows.mono (h.bind (f := fun y d => if Allowed σ π then Session.round
    (kplan ((sd, la, co d), κ) (z d)) (kenv ((sd, la, co d), κ) (z d) π (J y)) (σ.mem π) y else none) fun y =>
      knows_ite _ (k_round (fed hz hc π (J y)) (kplan ((sd, la, w.coins), κ) z₀)
        (kenv ((sd, la, w.coins), κ) z₀ π (J y)) (σ.mem π) y) (knows_const _)) ?_
  omega
/-- What an answer of the reduction takes from the game. -/
theorem k_parts' (real : Bool) (ss : Pr ⊕ P → Ss) (l : List (P × O)) (x : SCall w Dg O Rn Sg) :
    Knows cells (cost (· matches .round ..) (64 * square F V) 4 x) fun d =>
      let w' := World.fr ((sd, la, co d), κ)
      (offered vk w' (z d) (σ.to _) x, asked sig vk w' (z d) (σ.to _) x,
        fun s => sReply sig vk w' real (z d) (σ.to _) ss l s x, (sStep sig vk w' (z d) (σ.to _) x).to w) := by
  have := sizes (F := F) (V := V)
  cases x with
  | kem y =>
    by_cases hb : y.Bare
    · refine (knows_const ()).of_fixes fun d d' _ => ?_
      rcases y with y | _ | _ | _ | _ <;> first | cases hb | skip
      simp only [offered, asked, sReply, sStep, hb, if_true]
      rfl
    · refine ((k_both hz hc sd la κ σ real y).of_fixes fun d d' e => ?_).mono ?_
      · rw [Prod.mk.injEq] at e
        simp only [offered, asked, sReply, hb, if_false, e.1, true_and, Prod.mk.injEq]
        rcases y with y | _ | _ | _ | _
        · simp only [sStep, hb, if_false]
          exact e.2
        all_goals rfl
      · rcases y with y | _ | _ | _ | _
        · cases y <;> first | exact le_rfl | exact absurd trivial hb
        all_goals exact le_rfl
  | round π y sg c =>
    refine Knows.mono (((k_view hz hc sd la κ σ π).pair ((k_sOut sig hz hc sd la κ σ vk π y sg).bind (b := 1)
      (f := fun o d => (o, o.map fun m => name (z d) σ (w.attempt π, m.1.joins))) fun o => ?_)).of_fixes
        fun d d' e => ?_) (show _ ≤ 64 * square F V by omega)
    · cases o with
      | none => exact knows_const (none, none)
      | some m => exact (k_name hz σ (w.attempt π, m.1.joins)).map fun n => (some m, some n)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      rw [← e2] at e3
      simp only [offered, asked, sReply, sStep, e1, ← e2, true_and, Prod.mk.injEq]
      generalize sOut sig vk _ (z d) _ π y sg = o at e3 ⊢
      rcases o with _ | ⟨m, t⟩
      · rfl
      · have e4 : name (z d) σ (w.attempt π, m.joins) = name (z d') σ (w.attempt π, m.joins) := Option.some.inj e3
        exact congrArg (fun n => ({ σ with
          mem := Function.update σ.mem π m, log := (π, t.1, t.2.1) :: σ.log
          named := if m.last = some .join then σ.named else n
          record := fun r => if m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none then
            some (m.counted, m.files) else σ.record r } : State w Dg)) e4
  | fix t sg =>
    refine ((hz.hash (.root t)).of_fixes fun d d' e => ?_).mono (by simp [cost])
    simp only [offered, asked, sReply, sStep, e, apply_ite (State.to · w), true_and, Prod.mk.injEq]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  | signSeed a => exact (knows_const ()).of_fixes fun _ _ _ => by cases a <;> rfl
  | _ => exact (knows_const ()).of_fixes fun _ _ _ => rfl
end Parts

variable (real : Bool) (kem : Kem Sd Cn EK DK Ct K) (a : Pr ⊕ P)
abbrev Held' (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) (Dg O Ss Sg : Type) :=
  ((((Pr ⊕ P → Sd) × (P → K)) × (Pr ⊕ P → Ss)) × L) × (State w Dg × List (P × O)) × List (Msg w Dg O) ×
    Option (Msg w Dg O × Sg)
/-- The host that keeps the seeds, the secrets and the challenge's key. -/
def forgeHost (d : SDraws w Dg Y Ss) (x : SCall w Dg O Rn Sg) (u : Held' w Dg O Ss Sg) :=
  (fun r => (r.1, u.1, (r.2.1.1.to w, r.2.1.2), r.2.2)) <$>
    forger sig real kem a (((u.1.1.1.1, u.1.1.1.2, d.1.1.2.2), d.1.2), u.1.1.2) u.1.2 x
      ((u.2.1.1.to _, u.2.1.2), u.2.2)
/-- The answer from its parts. -/
def forgeBy {β : Type} (u : Held' w Dg O Ss Sg) (y : List ((Pr ⊕ P) × Msg w Dg O × Sg) ×
    Option (((Pr ⊕ P) × Msg w Dg O) × Rn) × (Option Sg → β) × State w Dg × List (P × O)) :
    Prog (Option (Msg w Dg O × Rn)) (Sig.Reply L Sg) (β × Held' w Dg O Ss Sg) :=
  let found := u.2.2.2 <|> (y.1.find? fun o =>
    o.1 = a ∧ (sig (some a)).verify u.1.2 o.2.1 o.2.2 ∧ o.2.1 ∉ u.2.2.1).map (·.2)
  match y.2.1 with
  | none => pure (y.2.2.1 none, u.1, y.2.2.2, u.2.2.1, found)
  | some r => if r.1.1 ≠ a then pure (y.2.2.1 (some (signWith sig u.1.1.2 r.1 r.2)), u.1, y.2.2.2, u.2.2.1, found)
    else if found.isSome then pure (y.2.2.1 none, u.1, y.2.2.2, u.2.2.1, found)
    else (fun s : Sg => (y.2.2.1 (some s), u.1, y.2.2.2, r.1.2 :: u.2.2.1, found)) <$>
      call (R := Sig.Reply L Sg) (some (r.1.2, r.2))
theorem forgeHost_eq (d : SDraws w Dg Y Ss) (x : SCall w Dg O Rn Sg) (u : Held' w Dg O Ss Sg) :
    forgeHost sig real kem a d x u =
      let w' := World.fr ((u.1.1.1.1, u.1.1.1.2, d.1.1.2.2), onSeeds kem)
      let vk := Function.update (keysOf sig u.1.1.2) a u.1.2
      forgeBy sig a u (offered vk w' d.1.2 (u.2.1.1.to _) x, asked sig vk w' d.1.2 (u.2.1.1.to _) x,
        fun s => sReply sig vk w' real d.1.2 (u.2.1.1.to _) u.1.1.2 u.2.1.2 s x,
        (sStep sig vk w' d.1.2 (u.2.1.1.to _) x).to w, said [x] ++ u.2.1.2) := by
  unfold forgeHost forger forgeBy
  dsimp only [World.fr]
  generalize asked sig _ _ d.1.2 _ x = o
  cases o with
  | none => rfl
  | some r => dsimp only; split_ifs <;> rfl
theorem brief_forgeBy {β : Type} (u : Held' w Dg O Ss Sg) (y) : Brief 1 (forgeBy (β := β) sig a u y) := by
  unfold forgeBy
  dsimp only
  split
  · exact brief_pure _
  · exact brief_ite _ (brief_pure _) (brief_ite _ (brief_pure _) (brief_ask _ _))
theorem forgeOn_eq (key : L) (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) : forgeOn sig real kem a 𝒜 key =
    whole (SDraws w Dg Y Ss) >>= fun d => pure ((((d.1.1.1, d.1.1.2.1), d.2), key), ({}, []), [], none) >>=
      fun s => 𝒜.serve (forgeHost sig real kem a d) s >>= fun o => pure o.2.2.2.2 := by
  unfold forgeOn
  refine congrArg (sample _ >>= ·) (funext fun d => ?_)
  rw [pure_bind]
  have := serve_abs (fun st : Forging (withSecrets w d.1.1 (onSeeds kem)) Dg O (Msg w Dg O) Sg =>
    (((((d.1.1.1, d.1.1.2.1), d.2), key), (st.1.1.to w, st.1.2), st.2) : Held' w Dg O Ss Sg))
    (h := forger sig real kem a d key) (h' := forgeHost sig real kem a d) (fun _ _ => rfl) 𝒜 (({}, []), [], none)
  exact ((congrArg (· >>= fun o => pure o.2.2.2.2) this).symm.trans (bind_map_left ..)).symm

theorem signed : SignedLazy Y sig kem := fun α => by
  refine ⟨unsign_lazy sig, fun 𝒜 n => ⟨fun h => unsign_one h,
    fun h => unsign_calls sig (by simp) (by simp) (by simp) (by simp) h⟩, fun real a key => ?_⟩
  let cells := ((secretCells w).prod (drawCells w Dg Y)).prod (.table (Pr ⊕ P) (.one Ss))
  have seeds : Knows (.table (Pr ⊕ P) (.one Ss)) (Fintype.card (Pr ⊕ P)) fun sd => sd := by
    simpa only [mul_one] using knows_all (a := 1) fun a => (knows_one Ss).row (I := Pr ⊕ P) a
  have first : Knows cells _ fun d => ((d.1.1.1, d.1.1.2.1), d.2) := (secret_seeds (w := w)).fst.fst.pair seeds.snd
  refine local_of ⟨_, _, _, _, fun _ => True, forgeOn_eq sig real kem a key,
    ⟨((Classical.arbitrary _, key), ({}, []), [], none), trivial⟩,
    fun _ => leaves_true _, fun _ _ _ _ => leaves_true _, Reads.mono (first.use (b := 1) (f := fun s _ =>
      pure ((s, key), (({} : State w Dg), []), [], none)) fun s => reads_const (brief_pure _)) (by omega),
    fun x u _ => ?_, fun _ => reads_pure _⟩
  simp only [forgeHost_eq]
  refine Reads.mono ((k_parts' sig entries1.both (co := fun d : SDraws w Dg Y Ss => d.1.1.2.2)
    (fun r i j b => (secret_coins r i j b).fst.fst) u.1.1.1.1 u.1.1.1.2 (onSeeds kem) u.2.1.1
      (Function.update (keysOf sig u.1.1.2) a u.1.2) real u.1.1.2 u.2.1.2 x).use
        (f := fun y _ => forgeBy sig a u (y.1, y.2.1, y.2.2.1, y.2.2.2, said [x] ++ u.2.1.2))
        fun y => reads_const (brief_forgeBy sig a u _)) ?_
  have := sizes (F := F) (V := V)
  cases x <;> first | exact le_rfl | (show 64 * square F V + 1 ≤ 120 * square F V; omega)
end Seed.Lz
