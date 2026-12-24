import SeedEngine.Keyed.Witness.Terms
import SeedEngine.Keyed.Proof.Exposed
import SeedEngine.Proof.Game.MendFew
import Common.Tools.OracleTable
/-! # From keys to streams: controls in runs of the engine

On four holders with `f = 1`, the honest holder 1 starts two batches, with three targets and with four. The environment looks at the two
names and at the two MACs toward the honest holder 2. -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Common Finset Function Classical Setting Keyed.Proof SeedEngine.Witness.Small
open scoped ENNReal
variable {K : G.Keying}

/-- The name with this choice of program and the salt `a` at each place. -/
def nameOf (four : Bool) (a : Option Dg) : Name := ⟨four, fun _ => a.getD default, default, default, false⟩

/-- The name and the MAC toward holder 2 in the answer to a start. -/
def seen (o : Option (Dg × (Fin 4 → ZMod (2 ^ 64)))) : Option (Dg × ZMod (2 ^ 64)) := o.map fun r => (r.1, r.2 2)

/-- Two starts of holder 1, and a test `E` on both names and MACs. -/
def twice (k : K.Named) (E : Dg × ZMod (2 ^ 64) → Dg × ZMod (2 ^ 64) → Prop) : K.Holder Prop := do
  let _ ← call (R := KCall.Ans K) (.fix k)
  let a : Option Dg ← call (R := KCall.Ans K) (.run (.draw 1))
  let o ← call (R := KCall.Ans K) (.run (.start 1 (nameOf false a) 0))
  let b : Option Dg ← call (R := KCall.Ans K) (.run (.draw 1))
  let o' ← call (R := KCall.Ans K) (.run (.start 1 (nameOf true b) 0))
  pure (∃ y y', seen o = some y ∧ seen o' = some y' ∧ E y y')

/-- The counts of this environment. -/
def twiceCounts : Counts := ⟨0, 2, 2, 0, 2⟩

theorem twice_counts (k : K.Named) (E) : twiceCounts.Keeps (twice k E) ∧ (twice k E).Calls (KCall.mark Call.reads) 2 := by
  have few (h : (twice k E).Calls (KCall.mark Call.starts) 2) : Few KCall.taken 2 (twice k E) ∅ := by
    refine Few.of_calls (fun c r h => ?_) h ∅
    rcases c with c | _ | _
    · cases c <;> first | rfl | exact absurd h (by simp [KCall.taken, Call.taken])
    all_goals cases h
  refine ⟨⟨?_, ?_, ?_, ?_, few ?_⟩, ?_⟩ <;>
    refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩⟩⟩⟩ <;>
      simp [KCall.mark, twiceCounts, Call.reads, Call.starts]

/-- What is left of the run: two salts and two names, with the MACs `m` by program and name. -/
def names (m : Bool → Dg → ZMod (2 ^ 64)) (E : Dg × ZMod (2 ^ 64) → Dg × ZMod (2 ^ 64) → Prop) : Prog G.Hash (Hash.Ans G) Prop := do
  let a ← sample (unif Dg)
  let r : Dg ← call (R := Hash.Ans G) (.name (nameOf false (some a)))
  let b ← sample (unif Dg)
  let r' : Dg ← call (R := Hash.Ans G) (.name (nameOf true (some b)))
  pure (E (r, m false r) (r', m true r'))

theorem law_names (m E) : G.oracle.law (names m E) True =
    mean (unif Dg) fun r => mean (unif Dg) fun r' => ind (E (r, m false r) (r', m true r')) := by
  rw [Env.law_true]
  refine (mean_pure _ _).trans ?_
  show mean (lawWith (ro (Hash.law G)) (names m E) fun _ => none) (fun r => ind r.1) = _
  rw [names, mean_lawWith_sample_seq]
  refine (mean_congr _ fun a _ => ?_).trans (mean_const _ _)
  rw [mean_lawWith_call_seq, ro_none _ rfl, mean_map]
  refine mean_congr _ fun r _ => ?_
  rw [mean_lawWith_sample_seq]
  refine (mean_congr _ fun b _ => ?_).trans (mean_const _ _)
  rw [mean_lawWith_call_seq, ro_none, mean_map]
  · exact mean_congr _ fun r' _ => mean_pure _ _
  · simp [nameOf]

theorem draw_eq {s : G.Real} (hs : s.known.isSome) : ∃ s' : Dg → G.Real,
    (∀ a, (s' a).known = s.known ∧ (s' a).hid = s.hid ∧ (s' a).salt 1 = some a) ∧
    engine twoPrograms (.draw 1) s = sample (unif Dg) >>= fun a => pure (some a, s' a) := by
  refine ⟨_, ?_, if_pos (And.intro (by decide : (1 : Fin 4) ∉ G.corrupt) hs)⟩
  exact fun _ => ⟨rfl, rfl, by simp⟩

theorem start_eq {s : G.Real} (four) {a} (hs : s.salt 1 = some a) : ∃ s' : Dg → G.Real,
    (∀ r, (s' r).known = s.known ∧ (s' r).hid = s.hid) ∧
    engine twoPrograms (.start 1 (nameOf four (some a)) 0) s = call (R := Hash.Ans G) (.name (nameOf four (some a))) >>= fun r =>
      pure (some (r, fun v => if v ∈ (idle four).targets ∧ v ≠ 1 then (s.table (idle four)).join r 1 v else 0), s' r) := by
  have f : Request.Fits (G := G) ⟨idle four, (nameOf four (some a)).salt, fun _ _ => (nameOf four (some a)).source⟩ 1 (s.salt 1) 0
      (fun g k o => (s.memory 1 g k o).bind (·.address)) (s.stood 1) := by
    rw [hs]
    exact fits (T := if four then univ else {0, 1, 2}) (ρ := .idle) (x := nameOf four (some a)) (by cases four <;> simp) _ _ _
  refine ⟨_, ?_, if_pos f⟩
  exact fun _ => ⟨rfl, rfl⟩

theorem two_target (four : Bool) : (2 : Fin 4) ∈ (idle four).targets ∧ (2 : Fin 4) ≠ 1 := by
  cases four; exacts [⟨(by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))), by decide⟩, ⟨mem_univ _, by decide⟩]

/-- The run on tables. -/
theorem twice_tables (S : Finset G.Sets) (F : K.Fn) (g : K.Streams) (h : G.Table) (k : K.Named) (E) :
    Prod.fst <$> ((twice k E).via (dress S F g)).serve (engine twoPrograms) (.first h) = names (fun _ r => h.join r 1 2) E := by
  have mix (s : G.Real) (P r) : (s.table P).join r 1 2 = s.hid.join r 1 2 := if_pos (quiet.2 (by decide))
  simp only [twice, via_bind, via_call, via_pure, dress, serve_seq, serve_call, serve_pure, map_bind, map_pure, names]
  obtain ⟨s₁, h₁, e₁⟩ := draw_eq (s := { Real.first h with known := some (fun P => Answers.table fun u =>
    K.read P u (if u.key ∈ hiddenKeys S then g (.inl u) else k.at F (.inl u))) }) rfl
  erw [pure_bind, e₁, bind_assoc]
  refine congrArg _ (funext fun a => ?_)
  obtain ⟨s₂, h₂, e₂⟩ := start_eq false (h₁ a).2.2
  erw [pure_bind, e₂, bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨s₃, h₃, e₃⟩ := draw_eq (s := s₂ r) (by rw [(h₂ r).1, (h₁ a).1]; rfl)
  erw [pure_bind, e₃, bind_assoc]
  refine congrArg _ (funext fun b => ?_)
  obtain ⟨s₄, -, e₄⟩ := start_eq true (h₃ b).2.2
  erw [pure_bind, e₄, bind_assoc]
  refine congrArg _ (funext fun r' => ?_)
  simp only [pure_bind, seen, Option.map_some, Option.some.injEq, exists_and_left, exists_eq_left', if_pos (two_target _), mix,
    (h₃ b).2.1, (h₂ r).2, (h₁ a).2.1]
  rfl

theorem opened_start (S : Finset G.Sets) (F : K.Fn) (g : K.Streams) {s : G.Real × Option K.Named} {four a} (hs : s.1.salt 1 = some a) :
    ∃ (s' : Dg → G.Real) (m : Dg → Fin 4 → ZMod (2 ^ 64)), (∀ r, (s' r).known = s.1.known ∧
      m r 2 = K.read (idle four) (.join r 1 2) (g (.inl (.join r 1 2)))) ∧
    (opened twoPrograms S F (.run (.start 1 (nameOf four (some a)) 0)) s).via (answering g) =
      call (R := Hash.Ans G) (.name (nameOf four (some a))) >>= fun r => pure (some (r, m r), s' r, s.2) := by
  let t : G.Program → G.Answers := fun P u => K.read P u
    (if u.key ∈ hiddenKeys S then g (.inl u) else (s.2.getD (Classical.arbitrary _)).at F (.inl u))
  have r : (fun c => (route S F (s.2.getD (Classical.arbitrary _)) c).via (answering g)) = give t := by
    funext c
    rcases c with z | ⟨j, P, u⟩
    · rfl
    · simp only [route, via_map, give, t]; split_ifs <;> rfl
  obtain ⟨s', hs', e⟩ := start_eq four hs
  choose T hT hT' using fun n => reading_give t 1 (idle four) (fun u => ∃ v, u = .join n 1 v) (T := (t (idle four)).table)
    fun u _ => congrFun (entries_table _) u
  refine ⟨s', fun n v => if v ∈ (idle four).targets ∧ v ≠ 1 then (T n).join n 1 v else 0, fun n => ⟨(hs' n).1, ?_⟩, ?_⟩
  · refine (if_pos (two_target _)).trans ?_
    refine (hT' n (.join n 1 2) (has_pair (by decide)) ⟨2, rfl⟩).trans ?_
    exact congrArg (K.read (idle four) (.join n 1 2)) (if_pos pair_hidden)
  · simp only [opened, via_map, via_via, r, asks, via_bind, hashOnly_give, e, bind_assoc, pure_bind, map_bind]
    refine congrArg _ (funext fun n => ?_)
    show _ <$> (reading 1 (idle four) _ >>= _).via (give t) = _
    rw [via_bind, hT, pure_bind]; rfl

/-- The run in query form. -/
theorem twice_streams (S : Finset G.Sets) (F : K.Fn) (g : K.Streams) (k : K.Named) (E) :
    (exposed twoPrograms S F (twice k E)).via (answering g) =
      names (fun four r => K.read (idle four) (.join r 1 2) (g (.inl (.join r 1 2)))) E := by
  have draw (s : G.Real × Option K.Named) (hs : s.1.known.isSome) : ∃ s' : Dg → G.Real, (∀ a, (s' a).known = s.1.known ∧
      (s' a).salt 1 = some a) ∧ (opened twoPrograms S F (.run (.draw 1)) s).via (answering g) =
        sample (unif Dg) >>= fun a => pure (some a, s' a, s.2) := by
    obtain ⟨s', h, e⟩ := draw_eq hs
    exact ⟨s', fun a => ⟨(h a).1, (h a).2.2⟩, by
      simp only [opened, asks, hashOnly, e, via_bind, via_sample, via_pure, map_bind, map_pure]⟩
  simp only [exposed, twice, serve_seq, serve_call, serve_pure, map_bind, map_pure, names, via_bind, via_pure]
  obtain ⟨s₁, h₁, e₁⟩ := draw ({ Real.first (Classical.arbitrary _) with known := some fun _ => Classical.arbitrary _ }, some k) rfl
  erw [pure_bind, e₁, bind_assoc]
  refine congrArg _ (funext fun a => ?_)
  obtain ⟨s₂, m, h₂, e₂⟩ := opened_start S F g (four := false) (s := (s₁ a, some k)) (h₁ a).2
  erw [pure_bind, e₂, bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨s₃, h₃, e₃⟩ := draw (s₂ r, some k) (by rw [(h₂ r).1, (h₁ a).1]; rfl)
  erw [pure_bind, e₃, bind_assoc]
  refine congrArg _ (funext fun b => ?_)
  obtain ⟨s₄, m', h₄, e₄⟩ := opened_start S F g (four := true) (s := (s₃ b, some k)) (h₃ b).2
  erw [pure_bind, e₄, bind_assoc]
  refine congrArg _ (funext fun r' => ?_)
  simp only [pure_bind, seen, Option.map_some, Option.some.injEq, exists_and_left, exists_eq_left', (h₂ r).2, (h₄ r').2]

theorem runOn_twice (S : Finset G.Sets) (F : K.Fn) (g : K.Streams) (k : K.Named) (E) : runOn twoPrograms S F g (twice k E) True =
    mean (unif Dg) fun r => mean (unif Dg) fun r' => ind (E (r, K.read (idle false) (.join r 1 2) (g (.inl (.join r 1 2))))
      (r', K.read (idle true) (.join r' 1 2) (g (.inl (.join r' 1 2))))) := by
  rw [runOn, twice_streams, law_names]

theorem streamed_twice (S : Finset G.Sets) (F : K.Fn) (k : K.Named) (E) :
    streamed S F (real twoPrograms) (twice k E) True = mean (unif G.Table) fun h =>
      mean (unif Dg) fun r => mean (unif Dg) fun r' => ind (E (r, h.join r 1 2) (r', h.join r' 1 2)) := by
  simp only [streamed, sameGame G twoPrograms, twice_tables, PMF.bind_const]
  rw [← mean_ind_true, mean_bind]
  simp only [mean_ind_true, law_names]

theorem card_mac : (Fintype.card (ZMod (2 ^ 64)) : ℝ≥0∞)⁻¹ = 1 / 2 ^ 64 := by rw [ZMod.card, one_div]; norm_num

/-- In the engine on uniform values the first MAC is zero with chance `2⁻⁶⁴`. -/
theorem streamed_zero (S : Finset G.Sets) (F : K.Fn) (k : K.Named) :
    streamed S F (real twoPrograms) (twice k fun y _ => y.2 = 0) True = 1 / 2 ^ 64 := by
  rw [streamed_twice, mean_comm]
  refine (mean_congr _ fun r _ => ?_).trans (mean_const _ _)
  simp only [mean_const]
  rw [← mean_unif_congr tableEquiv]
  exact (mean_at (Y := Use.Ans G) (.join r 1 2) fun v => ind (v = 0)).trans ((mean_ind_eq _ _).trans ((unif_apply _).trans card_mac))

theorem mean_label {G : Setting} (K : G.Keying) (l : K.Label) (φ : K.Ans l → ℝ≥0∞) :
    mean (unif K.Streams) (fun g => φ (g l)) = mean (unif (K.Ans l)) φ := mean_at (Y := K.Ans) l φ

theorem mean_mac {G : Setting} (K : G.Keying) {u : G.Use} (e : K.Raw u ≃ ZMod (2 ^ 64)) :
    mean (unif K.Streams) (fun g => ind (e (g (.inl u)) = 0)) = 1 / 2 ^ 64 :=
  (mean_label K (.inl u) fun v => ind (e v = 0)).trans ((mean_unif_congr e fun v => ind (v = 0)).trans
    ((mean_ind_eq _ _).trans ((unif_apply _).trans card_mac)))

theorem readCost_zero (G : Setting) [G.Chosen] (N : Counts) (m : ℕ) : G.readCost N m 0 0 = 0 := by simp [readCost]

/-- Streams that are the values themselves, with the reading `f` of MACs. -/
@[reducible] def macKeying (f : ZMod (2 ^ 64) → ZMod (2 ^ 64)) : G.Keying where
  Key := Bool
  Raw := Use.Ans _
  read _
    | .join .. => f
    | _ => id
  Other := Unit
  Out _ := Bool

/-- **Control: a weak function shows in a run of the engine.** If `F` gives the MAC zero under all keys, the first MAC of an honest party
toward another is zero surely on keys, and with chance `2⁻⁶⁴` on uniform streams. The PRF terms sum to `1 - 2⁻⁶⁴`. -/
theorem weak_mac (S : Finset G.Sets) (F : (macKeying id).Fn) (hF : ∀ κ r, F κ (.inl (.join r 1 2)) = (0 : ZMod (2 ^ 64)))
    (k : (macKeying id).Named) :
    let A := twice k fun y _ => y.2 = 0
    keyed twoPrograms S F A True = 1 ∧ unkeyed twoPrograms S F A True = 1 / 2 ^ 64 ∧ terms twoPrograms S F ∅ A = 1 - 1 / 2 ^ 64 := by
  intro A
  have a : keyed twoPrograms S F A True = 1 := by
    rw [keyed, ← mean_ind_true, mean_bind]
    simp only [mean_ind_true, A, runOn_twice, hF, id, ind_true, mean_const]
  have b : unkeyed twoPrograms S F A True = 1 / 2 ^ 64 := by
    rw [unkeyed, ← mean_ind_true, mean_bind]
    simp only [mean_ind_true, A, runOn_twice, mean_const]
    rw [mean_comm]
    refine (mean_congr _ fun r _ => ?_).trans (mean_const _ _)
    exact mean_mac (macKeying id) (u := .join r 1 2) (Equiv.refl _)
  refine ⟨a, b, ?_⟩
  rw [← (toStreams _ _ _ F S A).1, a, b]; simp

/-- **Control: values must be close to uniform.** If all programs read each MAC as zero, they read alike, and the engine on uniform
streams lies `1 - 2⁻⁶⁴` or more from the engine on uniform values. With `δ = 0` the bound of `ToValues` would be zero. -/
theorem near_needed (S : Finset G.Sets) (F : (macKeying fun _ => 0).Fn) (P : G.Program) (k : (macKeying fun _ => 0).Named) :
    let A := twice k fun y _ => y.2 = 0
    twoPrograms.Shaped ∧ (macKeying fun _ => 0).Alike twoPrograms P ∧ twiceCounts.Keeps A ∧
      A.Calls (KCall.mark Call.reads) 2 ∧ G.readCost twiceCounts 2 0 0 = 0 ∧
      1 - 1 / 2 ^ 64 ≤ statDist (unkeyed twoPrograms S F A) (streamed S F (real twoPrograms) A) := by
  intro A
  refine ⟨twoPrograms_shaped, fun _ _ _ => rfl, (twice_counts _ _).1, (twice_counts _ _).2, readCost_zero .., ?_⟩
  have a : unkeyed twoPrograms S F A True = 1 := by
    rw [unkeyed, ← mean_ind_true, mean_bind]
    simp only [mean_ind_true, A, runOn_twice, ind_true, mean_const]
  refine le_trans ?_ ((le_abs_self _).trans (abs_apply_sub_le _ _ True))
  rw [a, streamed_zero]; simp

/-- **Control: two ways to read cost a clash.** Two programs read MACs in two ways, each exactly uniform. If
their names get one digest, the two MACs differ on streams and agree on a table. So the engines lie `2⁻⁶⁴` or more apart, for digests
of 64 bits, and the bound of `ToValues` without the term for a clash would be zero. -/
theorem clash_needed (S : Finset G.Sets) (F : twoWays.Fn) (k : twoWays.Named) :
    let A := twice k fun y y' => y.1 = y'.1 ∧ y.2 ≠ y'.2
    twoWays.Reads twoPrograms 0 1 ∧ twiceCounts.Keeps A ∧ A.Calls (KCall.mark Call.reads) 2 ∧
      G.readCost twiceCounts 2 0 0 = 0 ∧
      1 / 2 ^ 64 ≤ statDist (unkeyed twoPrograms S F A) (streamed S F (real twoPrograms) A) := by
  intro A
  refine ⟨two_ways.2.1, (twice_counts _ _).1, (twice_counts _ _).2, readCost_zero .., ?_⟩
  have a : unkeyed twoPrograms S F A True = 1 / 2 ^ 64 := by
    rw [unkeyed, ← mean_ind_true, mean_bind]
    simp only [mean_ind_true, A, runOn_twice]
    refine (mean_congr _ fun g _ => ?_).trans (mean_const _ _)
    refine (mean_congr _ fun r _ => mean_congr _ fun r' _ => ind_congr (p' := r = r') ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩).trans
      (mean_same.trans (by rw [card_Dg, one_div]; norm_num))
    subst h
    exact fun e => absurd (left_eq_add.1 ((read_three _ _).symm.trans (e.trans (read_four _ _)))) (by decide : ¬ (1 : ZMod (2 ^ 64)) = 0)
  have b : streamed S F (real twoPrograms) A True = 0 := by
    rw [streamed_twice]
    refine le_antisymm (mean_le _ fun h _ => mean_le _ fun r _ => mean_le _ fun r' _ => (ind_neg ?_).le) zero_le
    rintro ⟨rfl, e⟩
    exact e rfl
  refine le_trans ?_ ((le_abs_self _).trans (abs_apply_sub_le _ _ True))
  rw [a, b]; simp

end SeedEngine.Keyed.Witness
