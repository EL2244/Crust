import MoulinMajority.Sealed.Adaptive.Keys.Witness.SignsSim
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Won
import MoulinMajority.Sealed.Adaptive.Witness.Signs
/-! # The network makes a key and signs with it, across falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Adaptive.Sealed.Witness (Single Times)
open MoulinMajority.Sealed.Seen.Any (g₁)
open MoulinMajority.Witness.Keyed (s₁ A₁ ρ₁ msg₁ key_facts)
open Shared.Games Moulin.Proof
open Shared.Gauss.Live (fineOut fineBall fine_ball)
variable {G : Setup} {W : Gear G} {o : Tables G} {dec : Bytes → Inner G} {N : ℕ}

theorem paced_signing (hN : N ≤ 30) (c : Sealed.Witness.Course G Unit) (hc : c.N ≤ 30) (F : Times G) : Paced (fun _ => signing W N c F) (230 * G.n) univ.offDiag 1 := by
  have later (s) := (plays_turns (W := W) c s (c.N + 10)).bind fun x => plays_hashing (Sealed.Witness.finish c x)
  refine ⟨fun _ => Law.calls_map.2 (calls_acting (fun _ => rfl) (Law.calls_mono (calls_add (calls_turns (a := 1) (b := G.n) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
    (by simpa [starting] using calls_toEach (c := (!·.isOracle)) (k := fun _ => 1) fun _ => le_rfl) _) fun _ => relayed_moves
      (calls_add (m := 0) (Sealed.Witness.few_turns c _ _) fun _ => Sealed.Witness.few_hashing _)) (by nlinarith)) _), fun _ => ⟨fun i => ?_, ?_⟩⟩
  · refine Law.calls_map.2 (calls_acting (fun _ => rfl) (Law.calls_mono (calls_add (calls_turns (a := 0) (b := 1) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) ?_ _)
      fun _ => (later _).calls (fun _ => rfl) (fun _ => rfl) fun j run x u => ?_) (by simp)) _)
    · simpa [starting] using calls_toEach (c := keyStart i) (k := fun j => if j = i then 1 else 0) fun j => by by_cases u : j = i <;> simp [keyStart, u]
    · rcases x with _ | _ | _ | _ <;> first | rfl | (cases u; exact Bool.and_false _)
  · refine Law.calls_map.2 (calls_acting (fun _ => rfl) (Law.calls_mono (calls_add (calls_turns (a := 0) (b := 0) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) ?_ _)
      fun _ => (later _).calls (fun _ => rfl) (fun _ => rfl) fun j run x u => ?_) (by simp)) _)
    · simpa [starting] using calls_toEach (c := outside univ.offDiag) (k := fun _ => 0) fun j => by simp +contextual [outside, mates_born, eq_comm]
    · rcases x with _ | _ | _ | _ <;> first | rfl | (cases u; simp [outside, shifted, mates])
theorem ran_host {α : Type} {q : Net W α} {w a z} (h : runs o q ⟨fun _ => none, w⟩ = (a, z)) : ran o (Prod.fst <$> q.serve (acting W) fun _ => none) w = (a, z.w) := by
  rw [ran_map]; exact Prod.ext (congrArg (fun y : α × Both W => y.1) h) (congrArg (fun y : α × Both W => y.2.w) h)
/-- A suited table. The run key is the identifier. -/
def suited (g : (z : Box.Ora) → z.Ans) (T T' : Table G) : Tables G
  | .inl (.inl z) => g z
  | .inl (.inr (.hash (.rid (.batch ..) _))) => (1 : Dig)
  | .inl (.inr (.hash _)) => (0 : Dig)
  | .inl (.inr (.keyed _ (.run rid _))) => rid
  | .inl (.inr (.streams k a b)) => if k = 0 then T a b else T' a b
  | .inl (.inr (.dither _ _ _ i _)) => (MoulinMajority.Sealed.ditherAt_onto (G := Old G) i (Moulin.Proof.Chain.zero_dither _)).choose
  | .inr (.wide _) => fun _ => OnBytes.Witness.tbWide
  | z => (Oracle.law G z).support_nonempty.some
theorem suited_is (g) (T T' : Table G) : Suited g T T' (suited g T T') :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ a b _ => (if_pos rfl : (if (0 : Dig) = 0 then T a b else T' a b) = _), fun _ => MoulinMajority.Sealed.Keys.wideOf_zero⟩, fun _ _ _ _ _ u => if_neg u,
    fun _ _ _ i _ => (MoulinMajority.Sealed.ditherAt_onto (G := Old G) i (Moulin.Proof.Chain.zero_dither _)).choose_spec, fun _ _ _ _ (e : (1 : Dig) = 0) => absurd (congrFun e 0) (by decide)⟩
theorem mark_of_age {D : Form G Unit} {w : Log (Sealed.layered D)} {i rid k} (m : k ∈ Sealed.ages w i rid) : ∃ j run x y l, .step j run x y l ∈ w.events ∧ ∃ t, y.2 = some (t, rid, k) := by
  obtain ⟨e, m, u⟩ := List.mem_filterMap.1 m
  rcases e with ⟨_, _, _, ⟨_, _ | ⟨t, r, n⟩⟩, _⟩ | _ <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at u
  exact ⟨_, _, _, _, _, m, t, u.1.2 ▸ u.2 ▸ rfl⟩
theorem signsAcrossFalls : SignsAcrossFalls := fun G hG B => by
  have ready : Ready G := ⟨hG.1, hG.2.1 ▸ ⟨⟨0, hG.2.2.1⟩, mem_univ _⟩, hG.2.2.2.2⟩
  have ok := Sealed.Witness.single_ok hG
  have all (i : Party G) : i ∈ G.members 0 := hG.2.1 ▸ mem_univ i
  obtain ⟨T, N, key, c, P₀, b, E, u, ⟨pads, δ, near⟩, -, few, co, home, img, zero, hu⟩ :=
    MoulinMajority.Sealed.Keys.Seen.key_course (G := Old G) ok rfl ready.2.1 g₁ key_facts.1 (by rw [show (Old G).params 0 = _ from hG.sizes.2.2]; exact key_facts.2.2.1) (downTable ∅ B)
  obtain ⟨T', r, N', κ', p, cw, cz, P, plays⟩ := MoulinMajority.Sealed.Seen.Any.plays (G := Old G) key c ok rfl hG.2.1 hG.2.2.1 home zero
  refine ⟨g₁, s₁, upTable T, upTable T', N, N', key.up, msg₁, ⟨pads, near⟩, fun e => by simpa [s₁] using congrFun e ⟨768, by norm_num⟩, ⟨_, suited_is ..⟩,
    let ⟨W, dec, k, u⟩ := some_gear G (Sealed.Witness.single_le hG) MoulinMajority.Sealed.Keys.Seen.Stand.stand; ⟨W, dec, u, fun _ _ _ _ _ => stand_decaps k ..⟩, fun W dec j₀ => ?_⟩
  intro cs hW
  refine ⟨paced_signing few cs plays.long.2, fun o K h x F g su un bears nf nc => ?_⟩
  obtain ⟨K', hK⟩ := true_keys (K := K) un
  obtain ⟨y, z₀, r₀, st, f⟩ := turns_run (F := F.fall) ready hW su.1.weak co hu hK (N + 5) le_rfl
  let D := MoulinMajority.Sealed.Keys.formOf (W.down ∅)
  let v (i : Party G) := curve (G.f 0) c (G.point i)
  let κ (i : Party G) : Ring G := upRing fun j => if j ∈ G.members key.committee then names o W K h x (trueCts o W K h x i) i j else none
  let st₁ (i : Party G) : MoulinMajority.Sealed.Store (Old G) := ([(i, key, v i)], fun j => K' (pairOf i j), h i)
  let w₀ : Config (Sealed.layered (formOf W)) := ⟨⟨([key.up], ()), []⟩, fun i => (upStore (st₁ i), {}), []⟩
  let s : Times G := { F with fall := fun i => (F.fall i).map (· - (N + 5)) }
  have hm : Matches D (formOf W) := gear_matches W
  have hκ (i j) : keyAt o W i (laterStores o W K h x i) j (κ i j) = K' (pairOf i j) :=
    (congrArg (fun e => keyAt o W i _ j (Option.map upHandle e)) (if_pos (home ▸ all j))).trans (hK i (all i) j)
  have hok := MoulinMajority.Sealed.Seen.Any.whole_ok (G := Old G) (key := key) ok hG.2.1 hG.2.2.1 home
  have nar := (MoulinMajority.Sealed.decodes (Old G) ok (Sealed.Witness.single_le hG)).2 univ key 4
  have sh (j) : MoulinMajority.Sessions.share (st₁ j).1 (MoulinMajority.Sealed.Seen.whole (Old G) key 4) j = some (curve (MoulinMajority.Sealed.Seen.whole (Old G) key 4).f c (G.point j)) := by
    rw [show (MoulinMajority.Sealed.Seen.whole (Old G) key 4).f = G.f key.committee from rfl, home]; simp [st₁, v, MoulinMajority.Sessions.share, MoulinMajority.State.share, MoulinMajority.Sealed.Seen.whole, MoulinMajority.Task.parties]
  have S : MoulinMajority.Sealed.Seen.Any.Scene D (Sealed.Witness.down (batchTable o)) K' st₁ (oldDec dec) key c T' r N' κ' p cw cz P [key] := by
    refine ⟨⟨fun _ _ => rfl, rfl, fun x y z i c => su.2.2.1 x y z i c, fun k a b => funext fun u => ?_, plays.calm, fun n => ?_,
      fun t i past x n e => hW.old t i past x (MoulinMajority.Sealed.Keys.slim_of_narrow n) e, fun i => (nar i hok).1, fun i => (nar i hok).2,
      fun i => ⟨hok, rfl, mem_univ _, congrArg Option.isSome (sh i)⟩⟩, plays, funext su.1.1, sh, fun _ => rfl⟩
    · refine (congrFun (su.2.1 _ (if k = 0 then 1 else k) _ a b ?_) u.up).trans (congrArg (T' a b) (use_down_up u))
      split_ifs with e
      exacts [fun e => absurd (congrFun e 0) (by decide), e]
    · rw [plays.named]; split_ifs <;> rfl
  have hc : Sealed.Witness.course D (oldDec dec) key N' [key] j₀ = cs :=
    congrArg (fun y => (⟨dec, key.up, N', ⟨y, univ, msg₁, .attempts [0]⟩, j₀⟩ : Sealed.Witness.Course G Unit)) (up_holding hm.level [key] key).symm
  have recs (i) : (z₀.held i).2.records = [(key.up, v i, κ i)] := (st.holds (by omega) i).2.1.trans (if_pos ⟨rfl, all i⟩)
  have side₀ : Side key.up v κ K' (laterStores o W K h x) z₀ ⟨fun _ => none, w₀⟩ z₀ := by
    have tw (i) : Twins i key.up (v i) (κ i) (fun j => K' (pairOf i j)) (laterStores o W K h x i) (upStore (st₁ i), {}) (z₀.held i) :=
      ⟨by unfold laterStores startedAll; split_ifs <;> rfl, (st.holds (by omega) i).1, st.tidy.armed i, recs i, fun p => (st.holds (by omega) i).2.2 _ (Nat.succ_pos p), nofun⟩
    refine ⟨fun _ => ⟨nofun, nofun⟩, st.tidy.taken, fun _ => ⟨.inr, fun u => u.resolve_left nofun⟩, tw, fun i => ?_,
      fun _ _ _ _ _ => ⟨.inl, fun u => u.resolve_right fun ⟨_, _, _, m, _⟩ => nomatch m⟩, fun _ _ _ => rfl, fun _ _ _ _ _ => nofun⟩
    split_ifs with u
    exacts [rfl, st.tidy.taken.stands u ▸ tw i]
  have batch : ∀ n ≤ N' + 10, ∃ x₁ z z', Sealed.Witness.Stage D (batchTable o) K' st₁ (oldDec dec) key c T' r N' κ' p [key] w₀ s n x₁ z ∧
      runs o ((Sealed.Witness.turns (formOf W) cs s n).via (relayed W)) z₀ = (x₁, z') ∧ Side key.up v κ K' (laterStores o W K h x) z₀ z z' := by
    intro n hn
    induction n with
    | zero =>
      obtain ⟨x₁, z, e, a⟩ := Sealed.Witness.turns_run (j₀ := j₀) (s := s) (w₀ := w₀) hm S rfl (fun _ => rfl) 0 hn
      cases e
      exact ⟨_, _, z₀, a, rfl, side₀⟩
    | succ n ih =>
      obtain ⟨x₁, z, z', a, e, sd⟩ := ih (by omega)
      obtain ⟨x₂, z₂, e₂, a₂⟩ := a.next (j₀ := j₀) hm S (by omega)
      rw [hc] at e₂
      obtain ⟨z₃, e₃, sd'⟩ := side_runs hκ su.2.2.2 st.tidy.mute (plays_turn cs s x₁ n) sd fun pos i u => by
        obtain ⟨k, m, lt⟩ := (f i).1.1 u
        exact (sd.taken i).2 ((a.taken i).2 ⟨0, by simp only [s, Option.mem_def.1 m, Option.map_some, show k - (N + 5) = 0 by omega]; rfl, Nat.pos_of_ne_zero pos⟩)
      rw [e₂] at e₃ sd'
      exact ⟨x₂, z₂, z₃, a₂, by rw [Sealed.Witness.turns, Hop.via_bind, runs_then o e]; exact e₃, sd'⟩
  obtain ⟨x₁, z, z₁, a, e, sd₁⟩ := batch _ le_rfl
  obtain ⟨c₁, fa, -⟩ := a.facts
  have tb : (fun z => o (.inl (.inl z))) = g₁ := funext su.1.1
  obtain ⟨z', e', sd⟩ := side_runs (full := False) hκ su.2.2.2 st.tidy.mute (plays_hashing (Sealed.Witness.finish cs x₁)) sd₁ nofun
  have fin := Sealed.Witness.finish_eq (j₀ := j₀) S fa
  rw [hc] at fin
  rw [Sealed.Witness.runs_hashing, show (fun z => batchTable o (.inl z)) = g₁ from tb, fin] at e' sd
  dsimp only at e' sd
  have k := a.kept
  have run : ran o (signing W N cs F) (opening W K h x) = (some (Correct.assemble (key.pk A₁) (enc' 14 (Common.image A₁ ρ₁)) P
      (modq ρ₁.1 + Correct.offset P.k + scale P.c (modq s₁.1))), z'.w) := by
    refine ran_host ((runs_then o r₀).trans ?_)
    rw [Hop.via_bind]
    exact (runs_then o e).trans e'
  have fell (i) : z'.w.log.Corrupt i ↔ ∃ n ∈ F.fall i, n < N + 5 + (N' + 10) := by
    rw [sd.corrupt, sd.taken, a.taken, (f i).1]
    cases e : F.fall i <;> simp [s, e]
    omega
  have few' : G.Bears (fallen z'.w.log) := fun ρ => (card_le_card (inter_subset_inter_left fun j m => by
    obtain ⟨k, a, -⟩ := (fell j).1 (mem_fallen.1 m); simp [Option.mem_def.1 a])).trans (bears ρ)
  have ng : ¬ z'.w.log.Corrupt g := fun u => by obtain ⟨n, u, -⟩ := (fell g).1 u; rw [nf] at u; cases u
  have ng' := not_or.1 ((sd.corrupt g).not.1 ng)
  have marks {t rid} (u : Ran z'.w.log t rid) : t = born G ∧ rid = 0 ∨ t = .batch univ key.up 4 ∧ rid ≠ 0 := by
    obtain ⟨i, _, _, _, n, _, m, e⟩ := u
    rcases (sd.steps ..).1 m with m | ⟨-, _, ⟨w, y₁⟩, m', -, rfl⟩
    · exact .inl (st.tidy.marks _ _ ⟨_, _, _, _, _, _, m, e⟩)
    · obtain rfl : y₁ = some (t, rid, n) := e
      exact .inr ⟨k.marks _ _ _ _ _ _ _ _ m', sd.marks _ _ _ _ _ m' (t, rid, n) rfl⟩
  have good (rid) : Good z'.w.log g rid := by
    refine ⟨ng, ?_⟩
    rw [sd.ages g rid ng'.2]
    refine List.nodup_append.2 ⟨(k.line g nc (fun u => ng'.1 ((sd.taken g).2 u)) rid).1, (st.tidy.line g rid).1, fun _ m _ m' _ => ?_⟩
    obtain ⟨_, _, _, _, _, m, _, e⟩ := mark_of_age m
    obtain ⟨_, u⟩ := ran_of_age m'
    exact sd.marks _ _ _ _ _ m _ e (st.tidy.marks _ _ u).2
  have stored : Stored z'.w.log key.up := by
    obtain ⟨_, _, _, _, m, e⟩ := st.tidy.stored g ng'.2 _ (recs g ▸ List.mem_singleton_self _)
    exact ⟨g, _, _, _, _, (sd.steps ..).2 (.inl m), e⟩
  have one {k} : Stored z'.w.log k → k = key.up := fun ⟨i, _, _, _, _, m, e⟩ => by
    rcases (sd.steps ..).1 m with m | ⟨-, _, _, -, -, rfl⟩
    swap; · cases e
    obtain ⟨r, m, e⟩ := st.tidy.kept _ _ _ _ _ m k e
    rw [recs] at m
    exact e ▸ congrArg (·.1) (List.mem_singleton.1 m)
  have hT : key.t = Common.image A₁ s₁ := img.symm
  obtain ⟨acc, others, less⟩ := MoulinMajority.Sealed.Seen.Any.verified key.rho
  have pk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [← hT]; rfl
  rw [← pk, ← plays.picked] at acc others less
  have req : upRequest (MoulinMajority.Sealed.Seen.Any.request D key [key]) = cs.r := congrArg (·.r) hc
  refine ⟨_, z'.w, mem_of_ran o run, ⟨⟨few', fun t rid u => ⟨g, ?_, good rid⟩⟩, ⟨?_, ?_⟩, stored⟩, ⟨?_, fun m => ⟨?_, ?_⟩⟩, ⟨⟨key_facts.1, (su.1.1 _).symm ▸ img⟩, ?_⟩,
    fun i => ⟨fell i, fun n m => ⟨fun pos lt => ?_, fun le => ?_⟩⟩, fun i m nf n mn two lt => ?_⟩
  · rcases marks u with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [everyone_born ▸ all g, mem_univ g]
  · refine (Set.ncard_le_ncard (t := {0}) fun r v => v.elim fun _ v => ?_).trans (by rw [Set.ncard_singleton]; exact ready.2.2)
    exact ((marks v).resolve_right fun u => nomatch u.1).2
  · refine (Set.ncard_le_ncard (t := ∅) fun r v => ?_).trans (by simp)
    obtain ⟨_, _, _, v⟩ := v
    rcases marks v with u | u <;> exact nomatch u.1
  · refine (fixed_left ..).trans ?_
    rw [tb]; exact acc
  · rintro ⟨y, S', ts, my, -, sub, many, ap⟩
    rw [one my, show key.up.committee = 0 from home] at sub many
    obtain ⟨j, mj, nj⟩ := one_stands ready many sub ((few' 0).trans (Nat.le_succ _))
    obtain ⟨i, rfl, run, m'⟩ := ap j mj (mem_fallen.not.1 nj)
    have := (sd.started st.tidy.mute (not_or.1 ((sd.corrupt _).not.1 (mem_fallen.not.1 nj))).2 ..).1 m'
    exact congrArg (·.msg) (Command.sign.inj (k.asked _ run _ this).1)
  · rintro rfl
    refine ⟨_, univ, [0], stored, rfl, by rw [show key.up.committee = 0 from home, hG.2.1], by
      rw [show key.up.committee = 0 from home, card_univ, Fintype.card_fin]; exact hG.sizes.2.1, fun j _ u => ⟨j, rfl, 1, ?_⟩⟩
    have u' := not_or.1 ((sd.corrupt j).not.1 u)
    have := a.approved (by omega) j fun v => u'.1 ((sd.taken j).2 v)
    rw [req] at this
    exact (sd.started st.tidy.mute u'.2 ..).2 this
  · have ct : P.ct = take 48 fineOut := by rw [plays.picked]
    have pc : P.c = fineBall := by rw [plays.picked]
    have ch : sampleInBall (g₁ (.h P.ct)) = P.c := by rw [ct, pc]; exact (congrArg sampleInBall (MoulinMajority.Witness.Keyed.hash_ct (enc' 14 (Common.image A₁ ρ₁)))).trans fine_ball
    rw [tb]
    refine ⟨?_, ?_, ?_, others, ?_⟩
    · show ∃! y : Bytes, y.length = 832 ∧ take 48 (g₁ (.h y)) = P.ct
      rw [ct]; exact MoulinMajority.Witness.Keyed.hit_once _
    · intro y n (u : take 48 (g₁ (.h y)) ≠ P.ct)
      rw [ct] at u; exact MoulinMajority.Witness.Keyed.Beside.filter_once _ y n u
    · show 2 ^ 21 < size (centred (scale (sampleInBall (g₁ (.h P.ct))) (scaleUp (high key.t))))
      rw [ch, pc, hT]; exact MoulinMajority.Witness.Keyed.wider_key
    · show Correct.Refused g₁ (key.pk A₁) msg₁ P.ct (_ - scale (sampleInBall (g₁ (.h P.ct))) _)
      rw [ch]; exact less
  · rw [(if_pos ((f i).1.2 ⟨n, m, lt⟩)).mp (sd.state i)]
    obtain ⟨-, rc, b, mb, t, l, d, -⟩ := (f i).2 n m lt (all i) pos
    exact ⟨rc, b, mb, t, l, d⟩
  · have tw := (if_neg fun u => by obtain ⟨k, m', lt⟩ := (f i).1.1 u; cases m.symm.trans m'; omega).mp (sd.state i)
    refine ⟨⟨_, tw.records ▸ List.mem_singleton_self _, rfl⟩, fun two lt => ?_⟩
    obtain ⟨b, mb, ins⟩ := a.shown i (n - (N + 5)) (by simp only [s, Option.mem_def.1 m, Option.map_some]; rfl) (by omega) (by have : cs.N = N' := rfl; omega)
    exact ⟨⟨b, κ i, v i, 0⟩, by rw [Option.mem_def, tw.procs 0, Option.mem_def.1 mb]; rfl, ins⟩
  · have c₀ : ¬ z₀.w.log.Corrupt i := fun u => by obtain ⟨k, m', -⟩ := (f i).1.1 u; rw [nf] at m'; cases m'
    obtain ⟨b, -, ⟨a', ma, sb⟩, ⟨run, y, y', step⟩, -, stopped⟩ := a.twin (by omega) i m (by simp only [s, nf]; rfl)
    obtain ⟨u, ev⟩ := stopped n mn two lt
    refine ⟨u, b.rid, b.age, (sd.steps ..).2 (.inr ⟨c₀, _, _, ev, rfl, by rw [sb.t.symm.trans (k.tasks i 0 a' ma)]; rfl⟩), fun gd => Sealed.Witness.forks step ev nofun ?_⟩
    exact (List.nodup_append.1 (sd.ages i b.rid c₀ ▸ gd.2)).1
end MoulinMajority.Adaptive.Sealed.Keys.Witness
