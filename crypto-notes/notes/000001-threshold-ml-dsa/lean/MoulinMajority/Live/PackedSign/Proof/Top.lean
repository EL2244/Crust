import MoulinMajority.Live.PackedSign.Proof.Most
import MoulinMajority.Live.Hints.Proof.ReachOf
import MoulinMajority.Live.Hints.Proof.FewEmpty
/-! # The chances add up -/
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinMajority.Live.PackedSign
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum Common.Threshold MoulinMajority.Threshold MoulinMajority.Linking.Mch
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {g : Oracles} {D : Driver G} {msg : Bytes}

theorem network_odds (hD : AllAt D msg) (hl : D.late = ∅) (hG : G.Ok) {n} (room : Room G D.committee D.runs n) (packs : Packs G D.committee) :
    avg (lawWith (step Task.plan (strict G g)) (network D n ()) (.empty, GameState.init.2, false))
      (fun r => mark1 (r.2.2.2 = false ∧ r.1.1.1.committee = D.committee ∧ ¬ Done D.committee msg (n - Hints.empties r.1) r.1)) ≤ n * tiny := by
  have hρ := planned G hG
  refine (avg_tail _ (List.map unpack) (fun tale ws z => mark1 (z.2.2 = false ∧ tale.1.committee = D.committee ∧
    ¬ Done D.committee msg (n - Hints.empties (tale, ws, [])) (tale, ws, []))) _).trans_le ?_
  rw [besideT_drop, lawWith_map, Tool.Hyb.avg_map, drop_bind, drop_hearS]
  change avg (lawWith _ (Prog.serve _ (.ask (.inr ({}, {})) fun a => (forgetCommands (firstBatches a.key
    (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a) >>= fun l => pure (a.key, l))) {}) _) _) _ ≤ _
  rw [Prog.serve, lawWith_bind]
  refine (avg_bind ..).trans_le (avg_le_of _ _ _ fun x hx => ?_)
  have start : MoulinMajority.Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have hz := reached_law _ start x hx
  dsimp only [faithful] at hx
  rw [if_pos ⟨rfl, rfl, rfl⟩, lawWith_map] at hx
  obtain ⟨⟨s, z⟩, hs', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have one : z.2.2 = true ∨ s.key.committee ≠ D.committee ∨ Keyed g D s.key z s ∧ Grew (D.runs * #(G.members D.committee)) (.empty, GameState.init.2, false) z := by
    rcases e : ((G.members D.committee).sort (· ≤ ·)).head? with _ | i <;> rw [e] at hs'
    · cases (PMF.mem_support_pure_iff ..).1 hs'; exact .inr (.inl (Nat.succ_ne_self _))
    · have hi := (mem_sort _).1 (List.mem_of_mem_head? e)
      exact (keyed_rule earlyRule keyDoor keyAlike hG hρ hi _ start _ hs').imp_right (Or.imp_right fun h => ⟨h, keyed_counts hG hρ i _ _ hs'⟩)
  rw [drop_bind]
  refine le_trans (le_of_eq (Hints.beside_bind (faithful D (n + 1)) (strict G g) (forgetCommands (firstBatches s.key D.size n { queue := D.late.sort (· ≤ ·) }))
    (fun l => pure (s.key, l)) (m := {}) { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n + 1 }
    fun y t => mark1 (t.2.2 = false ∧ y.1.1.1.committee = D.committee ∧ ¬ (y.1.1.1.committee = D.committee ∧ n - y.1.1.2.1.2.countP (fun x => decide ¬ x.2.Nonempty) ≤
      #((y.1.1.2.2.map unpack).map (·.batch.transcript.sid)).toFinset ∧ ∀ w ∈ y.1.1.2.2.map unpack, Fine y.1.1.1 msg w)))) ?_
  rcases one with lost | ne | ⟨⟨hk, u, held, sh⟩, c₁, c₂, c₃⟩
  · exact (avg_le_of _ _ 0 fun r hr => ((Hints.beside_pure ..).trans (mark1_neg fun h => by rw [lost_law _ lost r hr] at h; cases h.1)).le).trans zero_le
  · exact (avg_le_of _ _ 0 fun r hr => ((Hints.beside_pure ..).trans (mark1_neg fun h => ne h.2.1)).le).trans zero_le
  rw [← hk] at room packs c₁
  refine le_trans (avg_le_avg fun r hr => (Hints.beside_pure ..).trans_le (mark1_imp fun h => ⟨?_, fun wh => h.2.2 ⟨hk, ?_, fun w hw => ?_⟩⟩))
    (life_odds (u := u) (p := { queue := D.late.sort (· ≤ ·) }) (m := {})
    (s := { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n + 1 }) hD hG (n + 1) room packs n 0 (Nat.zero_add _) hz held
    ⟨rfl, by rw [hl], rfl, rfl, rfl, rfl⟩ ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩ rfl rfl rfl rfl sh (empty_subset _)
    (by simpa [World.empty] using c₁) c₂ c₃.le nofun)
  · have held' := (held_steady s.key u).free (free_of_calls (m := {}) (calls_none (fun x => decide_eq_false (by
      rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds])) _) r hr) held
    rintro (e | ⟨i, hi, x, hx, e⟩)
    · rw [h.1] at e; cases e
    · exact e ((glob hG hρ (reached_law _ hz r hr)).single i _ _ _ hx (held'.1 i hi))
  · rw [sids_unpack]; exact Nat.sub_le_iff_le_add.2 wh.1
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    exact (wh.2 w' hw').1
theorem chance_tale (P : RunSummary G → Prop) [∀ y, Decidable (P y)] (n : ℕ) :
    (game fun (o : Output G) _ => pure (decide (P o.1))).chance (network D n) ≤ (game fun (o : Output G) _ => pure (decide (P o.1))).chance (Live.network D n) := by
  change (Correct.watched fun (o : Output G) _ => pure (decide (P o.1))).chance _ ≤ (Correct.watched fun (o : Output G) _ => pure (decide (P o.1))).chance _
  rw [watched_eq, watched_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono fun g => ?_)
  rw [fixed_ind (fun (o : Output G) _ => P o.1), fixed_ind (fun (o : Output G) _ => P o.1)]
  exact ((avg_tail _ (List.map unpack) (fun tale _ _ => mark1 (P tale)) _).trans (avg_tail _ id (fun tale _ _ => mark1 (P tale)) _).symm).le
theorem completes (hD : AllAt D msg) (hl : D.late = ∅) (hG : G.Ok) {n εk} (room : Room G D.committee D.runs n) (packs : Packs G D.committee) (key : KeyEnds D n εk) :
    (game fun o _ => pure (decide ¬ Done D.committee msg (n - Hints.empties o) o)).chance (network D n) ≤ εk + n / 2 ^ 31 + checkError G := by
  have hρ := planned G hG
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hd' : d.toReal ≤ checkError G := by
    rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), checkError, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (half_le.trans (by norm_num)) (Nat.cast_nonneg _)
  have one := chance_le_add (E := fun o _ => ¬ Done D.committee msg (n - Hints.empties o) o) (E₁ := fun (o : Output G) _ => o.1.1.committee ≠ D.committee)
    (E₂ := fun (_ : Output G) _ => False) (network D n) (network D n) (d := d + n * tiny)
    (ENNReal.add_ne_top.2 ⟨dt, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩) fun g => by
    refine le_trans ?_ (add_le_add le_self_add (add_le_add (Correct.lost_le (g := g) hG (network D n)) (network_odds (g := g) hD hl hG room packs)))
    rw [Hop.val, ← avg_add', ← avg_add']
    refine avg_le_avg fun r hr => ?_
    by_cases l : r.2.2.2 = true
    · rw [if_pos l]; exact le_add_left (le_add_right (mark1_le _))
    by_cases k : r.1.1.1.committee = D.committee
    · exact le_add_left (le_add_left (mark1_imp fun h => ⟨by simpa using l, k, h⟩))
    · rw [mark1_pos (k : _ ≠ _)]; exact le_add_right (mark1_le _)
  have k' : (Correct.watched fun (o : Output G) _ => pure (decide (o.1.1.committee ≠ D.committee))).chance (network D n) ≤ εk :=
    (chance_tale (fun y => y.1.committee ≠ D.committee) n).trans key
  have z0 : (Correct.watched fun (_ : Output G) _ => pure (decide False)).chance (network D n) ≤ 0 := by
    have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
    exact (Find.chance_le_of_fixed (fun (_ : Output G) _ => pure (decide False)) (network D n) 0 ENNReal.zero_ne_top fun g =>
      ((fixed_ind (fun _ _ => False) _).trans_le (avg_le_of _ _ _ fun _ _ => (mark1_neg id).le))).trans_eq ENNReal.toReal_zero
  rw [ENNReal.toReal_add dt (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top), ENNReal.toReal_mul (a := n), ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), mul_one_div] at one
  change (Correct.watched fun o _ => pure (decide ¬ Done D.committee msg (n - Hints.empties o) o)).chance (network D n) ≤ _
  linarith
theorem network_signs_of (rest : RestTailTask) (D : Driver G) (m : Bytes) (n n' : ℕ) {ρ ε : ℝ} {E : Output G → Prop} (hG : G.Ok) (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (fit : FailsFit (.ofReal ρ) (.ofReal ε)) (link : Link (network D n) E m n') : let M : ℝ := moves G D n
    (game (outLast (Missed E))).chance (network D n) ≤ 2 * checkError G + G.maxKeys / 2 ^ 146 +
      samplerFactor G * ((ρ + (M + 1) / 2 ^ 368) ^ n' + ((D.runs + n) * G.n : ℕ) / 2 ^ 82 + D.runs * (ε + 1 / 2 ^ 198 + M / 2 ^ 241)) := by
  intro M
  set r := (D.runs + n) * G.n
  have h := signs G (network D n) E m n' (moves G D n) _ _ _ _ (.ofReal (1 / 2 ^ 88)) hG (ENNReal.ofReal_pos.2 hρ).ne' fit
    (fun t ht => rest G t hG ht.1 _ (card_others hG ht).le) link (few_moves D n) (calls_like (fun _ => rfl) (network_starts D n)) (calls_like (fun _ => rfl) (network_opens D n))
  have f0 : 0 ≤ checkError G := by unfold checkError; positivity
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have M0 : 0 ≤ M := Nat.cast_nonneg _
  have hM : (moves G D n : ℝ) = M := rfl
  clear_value M
  have hu : 0 ≤ 2 * checkError G + G.maxKeys / 2 ^ 146 := by positivity
  have hy : 0 ≤ (r : ℝ) / 2 ^ 82 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have hz : 0 ≤ D.runs * (ε + 1 / 2 ^ 198 + M / 2 ^ 241) := by positivity
  have b : (r : ℝ≥0∞) * (64 * .ofReal (1 / 2 ^ 88)) ≤ .ofReal (r / 2 ^ 82) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have c : (D.runs : ℝ≥0∞) * (.ofReal Chain.eMatrix + .ofReal ε + (1024 * moves G D n : ℕ) * .ofReal (1 / 2 ^ 251)) ≤
      .ofReal (D.runs * (ε + 1 / 2 ^ 198 + M / 2 ^ 241)) := by
    have mat : Chain.eMatrix ≤ 1 / 2 ^ 198 := by
      have : (1 : ℝ) / 2 ^ 4400 ≤ 1 / 2 ^ 199 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine (add_le_add le_rfl this).trans (le_of_eq ?_)
      norm_num
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hε (by positivity), add_comm (ENNReal.ofReal ε), ← ENNReal.ofReal_natCast (1024 * _), ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    push_cast
    exact le_of_eq (by rw [hM]; ring)
  have hx : 0 ≤ (ρ + (M + 1) / 2 ^ 368) ^ n' := pow_nonneg (add_nonneg hρ.le (div_nonneg (by linarith) (pow_nonneg zero_le_two _))) _
  have all := add_nonneg hu (mul_nonneg r0 (add_nonneg (add_nonneg hx hy) hz))
  rw [← ENNReal.ofReal_le_ofReal_iff all]
  refine h.trans ?_
  have a : (.ofReal ρ + oldPoints (1059 * moves G D n + 3) : ℝ≥0∞) ^ n' ≤ .ofReal ((ρ + (M + 1) / 2 ^ 368) ^ n') := by
    have w : 0 ≤ (M + 1) / 2 ^ 368 := div_nonneg (by linarith) (pow_nonneg zero_le_two _)
    rw [ENNReal.ofReal_pow (add_nonneg hρ.le w), ENNReal.ofReal_add hρ.le w]
    gcongr
    exact hM ▸ stale_le _
  rw [ENNReal.ofReal_add hu (mul_nonneg r0 (add_nonneg (add_nonneg hx hy) hz)), ENNReal.ofReal_mul r0, ENNReal.ofReal_add (add_nonneg hx hy) hz,
    ENNReal.ofReal_add hx hy]
  gcongr
theorem signer_unnamed (D : Driver G) (n o₀) : Law.Calls (fun x => decide ¬ Unnamed x) (signer D n o₀ ()) 0 := by
  rw [Opens.plain_eq]
  refine Hop.calls_add (n := 0) (m := 0) (calls_like (fun _ => by simp [Plain]) (plain_moves D n)) fun y => ?_
  split
  · exact Law.calls_map.2 (calls_via_zero (fun z => Hop.calls_call _ (by simp [Plain])) _)
  · exact Hop.calls_pure _
theorem opens_of (hG : G.Ok) {c n k : ℕ} (o₀ : Threshold.Opened G) :
    (game fun y _ => pure (decide (Enough c msg n k y ∧ Signed (y.1, y.2.2)))).chance (network D n) ≤ (Correct.watched (opensPacked c msg)).chance (signer D n o₀) := by
  rw [game, Correct.watched, Hop.chance_on, Hop.chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono fun g => ?_)
  rw [Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [signer, serve_seq, LawfulMonad.bind_assoc, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r m => ?_
  by_cases u : Enough c msg n k r.1 ∧ Signed (r.1.1, r.1.2.2)
  swap; · rw [decide_eq_false u]; exact (show (PMF.pure false : PMF Bool) true = 0 by simp).trans_le zero_le
  obtain ⟨o', mo', v', -⟩ := u.2
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨o', mo', v'⟩ : (r.1.2.2.find? (·.valid)).isSome)
  obtain ⟨sg, task, ok, ne, sid, ⟨w, -, l, ml, mo⟩, rest⟩ := signed_outcomes hG D g r m u.1.1 o (List.mem_of_find?_eq_some ho)
  have F := Opens.formed w l ml o mo
  have e (x) : decide (Continues c msg ((o.opened x).getD o₀) r.2.1) = true := by
    obtain ⟨S, K, ht⟩ := task
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 sid
    simp only [Outcome.opened, ht, hI, Option.getD_some, Continues, Threshold.Opened.transcript, ← F.1]
    exact decide_eq_true (ht ▸ rest)
  simp only [ho, Common.serve_map]
  rw [Opens.serve_oracles]
  simp only [bind_map_left, opensPacked, e, Bool.and_true, id_map']
  rw [Opens.opens_valid o₀ F (List.find?_some (p := fun o : Outcome G => o.valid) ho) sg task ok ne sid]
  exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self _).symm
theorem opensWith : OpensWith := fun G c attempts search m n k ρ ε o₀ hG room packs hρ hε fit => by
  set D : Driver G := oneSession c 256 attempts search m ∅ with hD
  have a₁ := completes (D := D) (msg := m) (fun _ => rfl) rfl hG room packs (Hints.key_ends D n hG room (card_pos.1 (by have := packs.room.2; change 0 < #(G.members c); omega)) rfl)
  have a₂ := (chance_tale (D := D) (fun y => k < y.2.2.1.countP fun x => decide ¬ x.2.Nonempty) n).trans (Hints.fewEmpty G D n k hG)
  have a := Hints.chance_or (network D n) (fun o => ¬ Enough c m n k o) (fun o => ¬ Done c m (n - Hints.empties o) o) (fun o => k < Hints.empties o)
    fun o h => (not_and_or.1 h).imp_right not_le.1
  have b := network_signs_of Main.rest_tail_task D m n (n - k) hG hρ hε fit (linked hG D m n k)
  have c' := Opens.neither (network D n) (Enough c m n k) fun o => Signed (o.1, o.2.2)
  refine le_trans ?_ (c'.trans (opens_of hG o₀))
  have eb : outLast (Missed (Enough D.committee m n k)) = fun (y : Output G) (_ : State G) =>
      pure (decide (Enough c m n k y ∧ ¬ Signed (y.1, y.2.2))) := funext₂ fun y _ => congrArg pure (decide_eq_decide.2 Iff.rfl)
  have em : (moves G D n : ℝ) = 2 ^ 24 * (G.n + 1) ^ 2 * (256 + n ^ 2) := by
    rw [moves, show D.runs = 256 from rfl]; push_cast; ring
  rw [eb, em, show D.runs = 256 from rfl] at b
  have a' := a.trans (add_le_add a₁ a₂)
  refine le_trans ?_ (sub_le_sub_left (add_le_add a' b) 1)
  have : (0 : ℝ) ≤ n / 2 ^ 53 := by positivity
  simp only [failure, Hints.failure, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add]
  rw [mul_add _ _ (1 / 2 ^ 14 : ℝ)]
  linarith
theorem packed_le (c : ℕ) (A : Adversary G (Threshold.Opened G)) : (Correct.watched (opensPacked c msg)).chance A ≤ (game opens).chance A := by
  rw [game, Correct.watched, Hop.chance_on, Hop.chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono fun g => ?_)
  rw [Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r _ => ?_
  rw [opensPacked, fixed_map]
  cases decide (Continues c msg r.1 r.2.1)
  · simp [PMF.map_apply]
  · simp [PMF.map_apply]
theorem first_at (all : #(G.members 0) = 25) (t : G.threshold 0 = 17) (key : KeyInfo) (K) (home : key.committee = 0) :
    Packed.first key K = (.batch (G.members 0) key ⟨K, 5, 17⟩ : Task G) := by
  have len : ((G.members 0).sort (· ≤ ·)).length = 25 := by rw [length_sort, all]
  simp only [Packed.first, home, Selector.widen, Setup.f, t, len, List.length_take]
  rw [if_neg (by decide)]
  show Task.batch (List.take 25 _).toFinset key ⟨K, 5, 17⟩ = _
  rw [List.take_of_length_le len.le, sort_toFinset]
theorem atCaps_of (h : Opens) (fig : Hints.Figure) : AtCaps := by
  let G : Setup := ⟨25, 1180591620717411303424, 8388608, 18446744073709551616, 0, 18446744073709551616, univ.filter (17 ≤ ·.val), fun _ => 0,
    fun j => j + 1, fun _ => 17, fun _ => .c32⟩
  have on (ρ) : G.members ρ = if ρ = 0 then univ else ∅ := by
    ext j; by_cases h : ρ = 0 <;> simp [Setup.members, G, h, eq_comm]
  have eight : #G.corrupt = 8 := by decide
  have all : #(G.members 0) = 25 := by rw [on, if_pos rfl]; rfl
  have ok : G.Ok := by
    refine ⟨fun j => ⟨Nat.le_add_left .., by have := j.2; simp only [G] at this ⊢; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, ?_, ?_⟩⟩
    · exact (card_le_card inter_subset_right).trans (by rw [eight]; simp [G, Setup.f])
    · by_cases h : ρ = 0 <;> simp [on, h, G]
  have sz : Clean.Sizes G G.maxRuns := by simp [Clean.Sizes, G]
  have packs : Packs G 0 := ⟨by rw [all]; decide, by
    rw [on, if_pos rfl, show (univ : Finset (Party G)).sort (· ≤ ·) = List.finRange 25 from Fin.sort_univ 25]; decide⟩
  refine ⟨G, ok, sz, all, rfl, by rw [on, if_pos rfl, univ_inter, eight], packs, first_at all rfl, fun K z m o₀ => ?_⟩
  intro A
  have a := h G 0 K z m (2 ^ 20) (2 ^ 10) o₀ ok ⟨by rw [all]; simp only [G]; omega, by simp only [G]; omega, by simp only [G]; omega, by simp only [G]; omega⟩ packs
  have f := fig G sz (by decide)
  have one : 1 - (1 / 2 ^ 9 : ℝ) ≤ (Correct.watched (opensPacked 0 m)).chance A := le_trans (by rw [failure]; norm_num at f ⊢; linarith) a
  exact ⟨one, fun i => relayReaches G i _ _ ok (signer_unnamed _ _ o₀) (one.trans (packed_le 0 A))⟩
end MoulinMajority.Live.PackedSign
