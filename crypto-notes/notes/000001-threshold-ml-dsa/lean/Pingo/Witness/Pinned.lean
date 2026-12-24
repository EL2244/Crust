import Pingo.Witness.Written
import Pingo.Game.Engine.Steps
import Pingo.Statement.Programs

/-! # Pingo: the counts admit lists of moves, and the game with the engine runs the steps

The other witnesses meet the counts with adversaries that ask no honest party for a step. Here the counts hold for each fixed list of
moves that stays within them, so the caps admit requests for pools, proofs and answers in the stated numbers. No claim here says that a
request is answered. Apart from steps 2 and 3 and the replies of the engine, a signer takes the steps of the protocol with ideal coins on
the same tapes, and a corrupt party reads the tapes and pages of its groups and no others. The key-only forgers output nothing that
the adversary cannot output. -/
noncomputable section
namespace Pingo.Witness.Pinned
open Classical Finset Function Common Common.Threshold Pingo.Coin

section Lists
variable {Q α σ : Type} {R : Q → Type} (a : α)
/-- Makes the listed calls, and ends with `a`. -/
def plays : List Q → Prog Q R α
  | [] => .ret a
  | x :: l => .ask x fun _ => plays l
theorem calls_plays (o : Q → Bool) : ∀ (l : List Q) (n : ℕ), l.countP o ≤ n → Law.Calls o (plays (R := R) a l) n
  | [], _, _ => trivial
  | x :: l, n, h => by
    rw [List.countP_cons] at h
    refine ⟨?_, fun _ => calls_plays o l _ ?_⟩ <;> cases e : o x <;> simp [e] at h ⊢ <;> omega
theorem weighs_plays (w : Q → ℕ) (o : Q → Bool) (c : ℕ) : ∀ (l : List Q) (n : ℕ), (∀ x ∈ l, w x ≤ (o x).toNat * c) →
    l.countP o * c ≤ n → Weighs w (plays (R := R) a l) n
  | [], _, _, _ => trivial
  | x :: l, n, k, h => by
    have := k x List.mem_cons_self
    rw [List.countP_cons, add_mul] at h
    refine ⟨?_, fun _ => weighs_plays w o c l _ (fun y m => k y (List.mem_cons_of_mem _ m)) ?_⟩ <;>
      cases e : o x <;> simp [e] at h this ⊢ <;> omega
theorem tallies_plays (w : Q → σ → ℕ × σ) (φ : σ → ℕ) (I : σ → Prop) : ∀ (l : List Q) (s : σ) (n : ℕ),
    (∀ x ∈ l, ∀ s, I s → I (w x s).2 ∧ (w x s).1 + φ (w x s).2 ≤ φ s) → I s → φ s ≤ n → Tallies w (plays (R := R) a l) s n
  | [], _, _, _, _, _ => trivial
  | x :: l, s, n, k, i, h => by
    have := k x List.mem_cons_self s i
    exact ⟨by omega, fun _ => tallies_plays w φ I l _ _ (fun y m => k y (List.mem_cons_of_mem _ m)) this.1 (by omega)⟩
end Lists

variable {Γ : Family} {κ : Arith Γ}
/-- The kinds of moves that are counted. -/
def steps : Move (whole κ) → Bool | .step .. => true | _ => false
def starts : Move (whole κ) → Bool | .step _ _ (.inl (.other _)) => true | _ => false
def proves : Move (whole κ) → Bool | .step _ _ (.inr (.old (.prove ..))) => true | _ => false
def answers : Move (whole κ) → Bool | .step _ _ (.inr (.old (.answer ..))) => true | _ => false

/-- **The counts hold for each list of moves within them.** All pools have the layout `L`, and their lists of step 2 lie in `X`, so the
attempts of a pool count once, however many signers take its list. -/
theorem listed_covers {α : Type} (out : α) (L : Layout Γ) (X : Finset (Place Γ → Salt)) (l : List (Move (whole κ))) (N : Budget)
    (one : ∀ i n M, .step i n (.inl (.other (some M))) ∈ l → M = L) (names : ∀ i n y, .step i n (.inr (.old (.coins y))) ∈ l → y ∈ X)
    (q : l.countP Move.isOracle ≤ N.q) (m : l.countP steps ≤ N.m) (n : l.countP starts ≤ N.n)
    (w : l.countP starts * (L.blocks * L.size) ≤ N.w) (a : #X * (L.blocks * L.size) ≤ N.a)
    (s : l.countP proves ≤ N.s) (r : l.countP answers ≤ N.r) : N.Covers (κ := κ) fun _ => plays out l := fun _ => by
  refine ⟨calls_plays _ _ _ _ q, calls_plays _ _ _ _ m, calls_plays _ _ _ _ n, weighs_plays _ _ starts _ _ _ (fun x hx => ?_) w,
    tallies_plays _ _ (fun s => Set.ncard {y | y ∈ X ∧ (L, y) ∉ s.2} * (L.blocks * L.size))
      (fun s => ∀ i n M, s.1 i n = some (.other (some M)) → M = L) _ _ _ (fun x hx t I => ?_) (fun _ _ _ => nofun) (by simpa using a),
    calls_plays _ _ _ _ s, calls_plays _ _ _ _ r⟩
  · rcases x with _ | ⟨i, k, (_ | _ | _ | _ | (_ | M)) | _⟩ | _ | _ <;> try exact Nat.zero_le _
    cases one i k M hx
    simp [starts]
  · rcases x with _ | ⟨i, k, c | y⟩ | _ | _ <;> try exact ⟨I, (Nat.zero_add _).le⟩
    · refine ⟨fun i' k' M e => ?_, by simp [plainStep, naming]⟩
      simp only [plainStep, Sum.map_inl, id, Option.elim, naming] at e
      split_ifs at e
      · by_cases u : i' = i
        · subst u
          by_cases v : k' = k
          · subst v
            simp only [update_self, Option.some.injEq] at e
            exact one _ _ _ (e ▸ hx)
          · simp only [update_self, update_of_ne v] at e
            exact I _ _ _ e
        · rw [update_of_ne u] at e
          exact I _ _ _ e
      · exact I _ _ _ e
    · rcases y with y | _ | _ <;> try exact ⟨I, by simp [plainStep, naming, Inbound.plain]⟩
      cases y <;> try exact ⟨I, by simp [plainStep, naming, Inbound.plain]⟩
      rename_i y
      simp only [plainStep, Sum.map_inr, Option.elim, naming, Inbound.plain]
      rcases e : t.1 i k with _ | _ | _ | _ | _ | _ | M <;> try exact ⟨I, (Nat.zero_add _).le⟩
      cases I _ _ _ e
      refine ⟨I, ?_⟩
      dsimp only
      split_ifs with old
      · simp [Set.insert_eq_of_mem old]
      · have : {z | z ∈ X ∧ (L, z) ∉ insert (L, y) t.2} = {z | z ∈ X ∧ (L, z) ∉ t.2} \ {y} := by
          ext z; simp; tauto
        rw [this, ← Set.ncard_sdiff_singleton_add_one (s := {z | z ∈ X ∧ (L, z) ∉ t.2}) ⟨names _ _ _ hx, old⟩, add_mul, one_mul, add_comm]

/-- For each run below `a` and each signer of `L`, the start of a pool and its list of step 2. -/
def pools (κ : Arith Γ) (L : Layout Γ) (name : ℕ → Place Γ → Salt) (a : ℕ) : List (Move (whole κ)) :=
  (List.range a).flatMap fun n => (List.finRange Γ.row.T).flatMap fun j =>
    [.step (L.S j) n (.inl (.other (some L))), .step (L.S j) n (.inr (.old (.coins (name n))))]
theorem count_pools (L : Layout Γ) (name : ℕ → Place Γ → Salt) (a c : ℕ) (o : Move (whole κ) → Bool)
    (h : ∀ i n y, List.countP o [.step i n (.inl (.other (some L))), .step i n (.inr (.old (.coins y)))] = c) :
    (pools κ L name a).countP o = Γ.row.T * c * a := by
  simp only [pools, List.countP_flatMap, Function.comp_def, h, List.map_const', List.sum_replicate, List.length_range,
    List.length_finRange, smul_eq_mul]
  ring
theorem mem_pools {L : Layout Γ} {name : ℕ → Place Γ → Salt} {a : ℕ} {v : Move (whole κ)} (h : v ∈ pools κ L name a) :
    ∃ n < a, ∃ i, v = .step i n (.inl (.other (some L))) ∨ v = .step i n (.inr (.old (.coins (name n)))) := by
  simp only [pools, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨n, hn, j, -, h⟩ := h
  exact ⟨n, hn, _, h⟩

/-- **The caps are met with moves made.** On each row, for pools of up to 1,024 attempts and all lists of step 2, the counts at the caps hold
for an adversary that has each of the `T` signers start `2⁶²` runs and take their lists, and then asks for `T' 2⁶⁴` proofs and
`T 2⁶⁴` answers. In the proof these requests go to one run. -/
theorem caps_busy (row : Γ.row ∈ rows) (κ : Arith Γ) (L : Layout Γ) (size : L.blocks.val * L.size ≤ 1024) {α : Type} (out : α)
    (name : ℕ → Place Γ → Salt) :
    ∃ l : List (Move (whole κ)), l.countP proves = Γ.row.active * 2 ^ 64 ∧ l.countP answers = Γ.row.T * 2 ^ 64 ∧
      (full Γ.row.T Γ.row.active).Covers (κ := κ) (fun _ => plays out (pools κ L name (2 ^ 62) ++ l)) ∧
      (full Γ.row.T Γ.row.active).relayed.Capped Γ.row.T Γ.row.active := by
  have z := Coin.Proof.rowSizes.2 _ row
  have hT := z.corrupt; have hA := z.active
  let i : Party Γ := L.S ⟨0, by omega⟩
  let y : Move (whole κ) := .step i 0 (.inr (.old (.prove 0 0 0)))
  let u : Move (whole κ) := .step i 0 (.inr (.old (.answer 0 0 0 0 fun _ => ⟨0, [], 0, 0, 0, 0⟩)))
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ 62 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Γ.row.active * 2 ^ 64 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Γ.row.T * 2 ^ 64 := ⟨_, rfl⟩
  rw [← ha]
  have count (o : Move (whole κ) → Bool) : (List.replicate b y ++ List.replicate c u).countP o =
      (if o y then b else 0) + if o u then c else 0 := by
    simp only [List.countP_append, List.countP_replicate]
  have all (o : Move (whole κ) → Bool) (k : ℕ)
      (h : ∀ i n y, List.countP o [.step i n (.inl (.other (some L))), .step i n (.inr (.old (.coins y)))] = k) :
      (pools κ L name a ++ (List.replicate b y ++ List.replicate c u)).countP o =
      Γ.row.T * k * a + ((if o y then b else 0) + if o u then c else 0) := by
    rw [List.countP_append, count, count_pools L name a k o h]
  have mem {v} (h : v ∈ pools κ L name a ++ (List.replicate b y ++ List.replicate c u)) : v ∈ pools κ L name a ∨ v = y ∨ v = u := by
    simp only [List.mem_append, List.mem_replicate] at h; tauto
  have few : #((range a).image name) ≤ 2 ^ 62 := card_image_le.trans (by rw [card_range, ha])
  refine ⟨List.replicate b y ++ List.replicate c u, by rw [count]; simp [y, u, proves, hb],
    by rw [count]; simp [y, u, answers, hc],
    listed_covers out L ((range a).image name) _ _ (fun _ _ M h => ?_) (fun _ _ _ h => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_, full_capped _ _⟩
  · rcases mem h with e | e | e
    · obtain ⟨_, _, _, e | e⟩ := mem_pools e <;> cases (show _ = Move.step _ _ _ from e); rfl
    all_goals cases (show _ = Move.step _ _ _ from e)
  · rcases mem h with e | e | e
    · obtain ⟨n, hn, _, e | e⟩ := mem_pools e <;> cases (show _ = Move.step _ _ _ from e)
      exact mem_image_of_mem _ (mem_range.2 hn)
    all_goals cases (show _ = Move.step _ _ _ from e)
  · rw [all _ 0 fun _ _ _ => rfl]; simp [y, u, Move.isOracle]
  · rw [all _ 2 fun _ _ _ => rfl]; simp only [y, u, steps, full, if_true]; rw [ha]; omega
  · rw [all _ 1 fun _ _ _ => rfl]; simp [y, u, starts, full, ha]
  · rw [all _ 1 fun _ _ _ => rfl]; simp only [y, u, starts, full, if_false, Bool.false_eq_true]
    calc _ ≤ (17 * 2 ^ 62) * 1024 := Nat.mul_le_mul (by rw [ha]; omega) size
      _ ≤ _ := by norm_num
  · exact (Nat.mul_le_mul few size).trans (by norm_num [full])
  · rw [all _ 0 fun _ _ _ => rfl]; simp [y, u, proves, full, hb]
  · rw [all _ 0 fun _ _ _ => rfl]; simp [y, u, answers, full, hc]

/-- A program that calls oracles and reads tapes runs alike on the tapes of both protocols. -/
theorem quiet_alike {α : Type} {pid} {Z : α → Prop} (bad bad') (i : Party Γ) (z : Ideal Γ) (S : κ.Pages) (out) (p : Code Γ α)
    (h : Game.Engine.Within (Game.Engine.Quiet pid) Z p) :
    (p.via (inward out)).serve ((whole κ).link bad i) (z.tapes, S) =
      (fun r => (r.1, z.tapes, S)) <$> onOracles (p.serve ((scheme Γ).link bad' i) z) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (h b))
  | ask x k ih =>
    rcases x with x | x
    · exact congrArg (Prog.ask _) (funext fun r => ih r (h.2 r))
    · cases x with
      | read A c => exact ih _ (h.2 _)
      | _ => exact h.1.elim

/-- **Apart from the engine the two protocols take the same steps.** On each command, and on each message of `scheme` other than those of steps
2 and 3, a signer with the engine makes the calls and draws of the signer with ideal coins on the same state and tapes, and sends and keeps
what that signer does. The replies of the engine are outside. -/
theorem same_steps (bad bad') (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ In Γ) (h2 : ∀ list, x ≠ .inr (.coins list))
    (h3 : x ≠ .inr .roots) (s : Signer κ) (z : Ideal Γ) (S : κ.Pages) :
    ((whole κ).step i n (x.map id .old) () s).serve ((whole κ).link bad i) (z.tapes, S) =
      (fun r => ((((r.1.1.1, none), r.1.1.2), { s with state := r.1.2 }), z.tapes, S)) <$>
        onOracles (((scheme Γ).step i n x () s.state).serve ((scheme Γ).link bad' i) z) := by
  have e : s.step i n (x.map id .old) = s.old i n x none := by
    rcases x with t | y
    · rfl
    · cases y <;> first | rfl | exact (h2 _ rfl).elim
  have w : ∃ pid, Game.Engine.Within (Game.Engine.Quiet pid) (fun _ => True) (s.state.step i n x) := by
    by_cases hx : Game.Engine.Special s.state i n x
    · rcases x with (_ | _ | _ | _ | (_ | L)) | y <;> try exact hx.elim
      · rw [Game.Engine.step_name hx]
        exact ⟨none, (Game.Engine.Within.sample _).map fun _ _ => trivial⟩
      · cases y <;> first | exact hx.elim | exact (h2 _ rfl).elim | exact (h3 rfl).elim
    · exact ⟨_, (Game.Engine.step_within hx).mono (fun _ h => h) fun _ _ => trivial⟩
  obtain ⟨_, w⟩ := w
  have q := quiet_alike (κ := κ) bad bad' i z S none _ w
  show (Prog.serve _ (_ <$> s.step i n (x.map id .old)) _) = _ <$> onOracles (Prog.serve _ (_ <$> s.state.step i n x) _)
  rw [e, Signer.old, serve_map, serve_map, q, serve_map, onOracles, onOracles, via_map]
  simp only [Functor.map_map]

/-- **A corrupt party reads the tapes and pages of its groups, and no others**, in the game of the claims with the engine. A read in the
name of an honest party is refused. -/
theorem corrupt_reads (g : Config (whole κ)) (i : Party Γ) (A : Finset (Party Γ)) :
    let M : Model (whole κ) := .static fun _ => Γ.row.f
    (∀ c, M.answer (.ideal (some i) (.cell A c)) g =
      pure (if g.log.Corrupt i then some (if i ∈ A then g.shared.1 A c else default) else none, g)) ∧
    ∀ d, M.answer (.ideal (some i) (.page A d)) g =
      pure (if g.log.Corrupt i then some (if i ∈ A then g.shared.2 A d else default) else none, g) := by
  refine ⟨fun c => ?_, fun d => ?_⟩ <;> by_cases bad : g.log.Corrupt i <;> by_cases mem : i ∈ A <;>
    simp [Model.answer, Read.answer, bad, mem] <;> rfl

/-- The program ends with a value that meets `Z`, on all draws and replies. -/
abbrev Gives {Q α : Type} {R : Q → Type} (Z : α → Prop) (p : Prog Q R α) : Prop := Game.Engine.Within (fun _ => True) Z p
open Game.Engine in
/-- **The key-only forgers output nothing that the adversary cannot output.** If all outputs of the adversary, on all views, draws and
replies, meet `Z` once formatted, so do those of the forgers. The claim does not tie an output to the run in which it is made. -/
theorem handed_on (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (A : Adversary (whole κ) (Forgery (types Γ)))
    (Z : Bytes × Sig → Prop) (hA : ∀ v, Gives (fun f => Z (format f.msg, f.sig)) (A v)) (N : Budget) (L k n : ℕ) (o : h.Open) (key) :
    Gives Z (forgerLooped C h some (relay C A) N L k n o key) ∧ Gives Z (fixedLooped C h some (relay C A) N L k n o key) := by
  have r (v) : Gives (fun f => Z (format f.msg, f.sig)) (relay C A v) :=
    (Within.sample _).bind fun _ _ => ((hA _).serve (fun _ _ _ => .any _) _).map fun _ z => z
  have s : Gives Z (reduction C h some (relay C A) o) :=
    (Within.any _).bind fun _ _ => (Within.sample _).bind fun _ _ => (Within.sample _).bind fun _ _ =>
      ((((r _).serve (fun _ _ _ => .any _) _).map fun _ z => z).serve (fun _ _ _ => .any _) _).map fun _ z => z
  have e : Gives Z (exactPlayer C h some (relay C A) o) := by
    unfold exactPlayer JointTest.Test.Player.across
    exact s.via fun _ _ => .any _
  refine ⟨((s.via fun _ _ => .any _).serve (fun _ _ _ => .any _) _).map fun _ z => z, ?_⟩
  unfold fixedLooped JointTest.Test.forger KeyOnly.toNma
  exact Within.map (Within.serve (Z := Z) (e.via fun _ _ => .any _) (fun _ _ _ => .any _) _) fun _ z => z
end Pingo.Witness.Pinned
