import MoulinHelped.Witness.NonzeroKeyFast.Key
import MoulinHelped.Witness.Runs.RestFitsLate
/-! # A key generation in the static game whose tag key is 1 -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Handover
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More MoulinHelped.Witness.Keyed MoulinHelped.Fast.Witness
open Moulin.Proof.Box (Ora)
variable {G : Setup} {g : Oracles}

/-- With no corrupt party, a table gives any secrets of the kept values and leaves the rest. -/
theorem exists_aim (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (T : Table G) (e : Vals) :
    ∃ T' : Table G, (∀ i j u, u ≠ .point true → u ≠ .deal true → T' i j u = T i j u) ∧
      (∀ n, Find.totals t (own' t T' δ) false n = Find.totals t (own' t T δ) false n) ∧
      ∃ P : ℕ → Vals, (∀ j ∈ t.dealtTo true, t.plan.points t j (own' t T' δ j) true = curve t.f P (G.point j)) ∧
        cut (t.plan.count t true) (P 0) = cut (t.plan.count t true) e := by
  obtain ⟨shift, hu, hmove⟩ := shifts G t true hG ht
  obtain ⟨P, hP⟩ := Find.points_curve hG ht hn (agree_ownOf t T (dithOf t δ)) true
  let v : Vals := e - P 0
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, (own' t T δ j).received, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) T v
  have out (j : Party G) : j ∉ G.corrupt := hC ▸ notMem_empty j
  have same : ∀ i j u, u ≠ .point true → u ≠ .deal true → (T + shift v) i j u = T i j u := fun i j u h1 h2 => by
    show T i j u + shift v i j u = _
    rw [hu v i j u h1 h2, add_zero]
  have hs (U : Table G) (j) : (own' t U δ j).streams = (S.holds U j).streams := by
    funext i; simp [SessionView.holds, own', ownOf, S, out]
  have hhand : ∀ j, (own' t (T + shift v) δ j).received true = (own' t T δ j).received true := by
    intro j; funext i
    show t.plan.entry t i (own' t (T + shift v) δ i) true j = t.plan.entry t i (own' t T δ i) true j
    rw [entry_congr t t.plan i (hs _ i), (hpts i (out i)).1, entry_congr t t.plan i (hs _ i)]
  refine ⟨T + shift v, same, fun n => ?_, fun k => if k = 0 then P 0 + cut (t.plan.count t true) v else P k, fun j hj => ?_, ?_⟩
  · have hf (j i : Party G) (u : Use) (hu' : u = .point false ∨ u = .deal false) :
        ((own' t (T + shift v) δ j).streams i).1 u = ((own' t T δ j).streams i).1 u ∧
        ((own' t (T + shift v) δ j).streams i).2 u = ((own' t T δ j).streams i).2 u := by
      rcases hu' with rfl | rfl <;> exact ⟨same _ _ _ (by simp) (by simp), same _ _ _ (by simp) (by simp)⟩
    simp only [Find.totals]
    rw [through_congr' G.point (s := t.core false) (g := fun j => t.plan.points t j (own' t T δ j) false) fun j _ =>
      points_congr' t t.plan j false (hf j) (funext fun i => congrFun
        (entry_congr' t t.plan i (o := own' t (T + shift v) δ i) (o' := own' t T δ i) false fun l u h => (hf i l u h).1) j)]
  · rw [points_congr' t t.plan j (o' := S.holds (T + shift v) j) true (fun i u _ => by rw [hs]; exact ⟨rfl, rfl⟩) (hhand j), (hpts j (out j)).2 hj,
      points_congr' t t.plan j (o := S.holds T j) (o' := own' t T δ j) true (fun i u _ => by rw [hs]; exact ⟨rfl, rfl⟩) rfl,
      show t.plan.points t j (own' t T δ j) true = _ from hP j hj]
    simp only [vanishing, hC, inter_empty, prod_empty, one_smul, curve, sum_range_succ', Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, if_true,
      pow_zero]
    abel
  · funext k; simp only [if_true, cut, v, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ext <;> dsimp only <;> split_ifs <;> simp
theorem making_keys (r : Row) (kept e : ℕ → Affine) :
    (keygenProgram r kept e).Gives fun out => out.shared .macKeys = below 2968 (MoulinHelped.after 10147 kept) := by
  unfold keygenProgram
  dsimp only
  refine gives_bind _ ?_
  rintro ⟨⟨tied, gm, x1⟩, gates⟩
  dsimp only
  exact gives_bind _ fun _ => gives_bind _ fun _ => .done rfl

def Home (t : Task G) (x : Ask) : Prop := ∀ key sh, x = .store key sh → key.committee = t.committee
theorem keyQ_home (t : Task G) (hn : t.receivers = ∅) (D₀ : Transcript G) (j : Party G) : ∃ f k, keyQ t D₀ j = .send f k ∧ ∀ r l, EveryL (Calm1L t) (Home t) (k r l) := by
  refine ⟨_, _, rfl, fun r l => ?_⟩
  refine EveryL.map (P := Calm1L t) (A := Home t) (fun _ => (none : Option ReadyBatch)) (p := openChecked t j (· .seedCoin) >>= _) ?_
  refine EveryL.bind (everyL_opened t j _ _) fun ω => ?_
  refine EveryL.bind (EveryL.ask fun _ _ h => by cases h) fun Am => ?_
  refine EveryL.bind (EveryL.ask fun _ _ h => by cases h) fun gw => ?_
  refine EveryL.bind (everyL_spread t j _ _ _ _) fun z => ?_
  obtain ⟨Tz, y⟩ := z
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  refine EveryL.bind (everyL_tagTest t j hn _ _ _ _ _) fun _ => ?_
  unfold storing
  exact EveryL.bind (EveryL.ask fun _ _ h => by cases h; rfl) fun _ =>
    EveryL.bind (EveryL.flight ⟨subset_rfl, fun h => absurd h (by simp), fun _ _ _ _ => rfl⟩) fun _ =>
      EveryL.ask fun _ _ h => by cases h
theorem lateAt_home (g : Oracles) (t : Task G) (hn : t.receivers = ∅) (S own D₀) (j : Party G) : ∀ n,
    EveryL (Calm1L t) (Home t) (lateAt g t S own (keyQ t D₀) (n + 1) j).2 ∧ ∀ x ∈ (lateAt g t S own (keyQ t D₀) (n + 1) j).1, Home t x
  | 0 => by
    obtain ⟨f, k, hfk, hk⟩ := keyQ_home t hn D₀ j
    have h0 : (lateAt g t S own (keyQ t D₀) 0 j).2 = .send f k := by simp only [lateAt, hfk]; rfl
    rw [lateAt, h0]; exact servedLog_keeps g _ (hk _ _)
  | n + 1 => by
    have ih := (lateAt_home g t hn S own D₀ j n).1
    rw [lateAt]
    generalize (lateAt g t S own (keyQ t D₀) (n + 1) j).2 = q at ih
    cases q with
    | send m k => exact servedLog_keeps g _ (ih.2 _ _)
    | done b => exact ⟨ih, fun _ h => by cases h⟩
    | fail => exact ⟨ih, fun _ h => by cases h⟩
    | ask x k => exact ⟨ih, fun _ h => by cases h⟩
theorem store_home {t : Task G} (hn : t.receivers = ∅) {S own D₀ m} {j : Party G} {key sh}
    (h : Ask.store key sh ∈ (lateAt g t S own (keyQ t D₀) m j).1) : key.committee = t.committee := by
  cases m with
  | zero =>
    obtain ⟨f, k, hfk, -⟩ := keyQ_home t hn D₀ j
    simp only [lateAt, hfk, servedLog] at h; cases h
  | succ n => exact (lateAt_home g t hn S own D₀ j n).2 _ h key sh rfl

/-- The state after the key generation of committee ρ. -/
structure Made (g : Oracles) (ρ : ℕ) (k : Pair) (key : KeyInfo) (c : ℕ → Vals) (w : World G) (s : State G) : Prop where
  path : ∃ xs, PathN g Play.init xs (w, (s, false))
  len : w.runs.length = #(G.members ρ)
  runs : ∀ a ∈ w.runs, a.transcript.task = .keygen ρ ∧ a.wait = none ∧ ∀ i, a.own.1.named i = none
  passed : w.committed.length = 1 ∧ ∀ y ∈ w.committed, y.2 = 0
  home : key.committee = ρ
  image : Common.image (g (Ora.a key.rho)) k = key.t
  zero : cut (2944, 1280) (c 0) = keyAndGram (G.params ρ).row k ∧ TrueTags (c 0)
  tag : tagKey (c 0) = 1
  held : ∀ j ∈ G.members ρ, (j, key) ∈ s.reports ∧ (j, key, curve (G.f ρ) c (G.point j)) ∈ s.stored
  only : ∀ x ∈ s.stored, x.2.1.committee = ρ ∧ x.2.2 = curve (G.f ρ) c (G.point x.1)
theorem keyed (hG : G.Ok) (hC : G.corrupt = ∅) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) (hnb : #(G.members ρ) ≤ G.maxRuns) (hR : 0 < G.maxKeys)
    (g : Oracles) {s : Pair} (hs : InRange s) (hb' : bits (G.params ρ).row s = (true, true)) : ∃ key c w z, Made (G := G) g ρ s key c w z := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hh : hon (Task.keygen ρ : Task G) = G.members ρ := by rw [hon, hC]; exact sdiff_empty
  generalize htm : (Task.keygen ρ : Task G) = t at ht hh
  replace htm := htm.symm
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  have hcnt : t.plan.count t true = (13171 + 8, 2741 + 16) := by subst htm; rfl
  obtain ⟨T₀, -, h2, hT₀⟩ := exists_totalsC shifts hG t ht hn (planned G hG t ht hk) δ fun n => if n < t.plan.signs then sgKey s n else 0
  obtain ⟨T, hsame, hd₀, P, hP, hP0⟩ := exists_aim hG hC t ht hn (planned G hG t ht hk) δ T₀ fun n =>
    (if n < 10155 then sgKey s (30984 + (n - 33)) else (narrow 1 (n - 10155)).1, (narrow 1 (n - 1317)).2)
  rw [hcnt] at hP0
  have p1 (n) (h : n < 13179) : (P 0 n).1 = if n < 10155 then sgKey s (30984 + (n - 33)) else (narrow 1 (n - 10155)).1 := by
    simpa [cut, h] using congrArg Prod.fst (congrFun hP0 n)
  have p2 (n) (h : n < 2757) : (P 0 n).2 = (narrow 1 (n - 1317)).2 := by simpa [cut, h] using congrArg Prod.snd (congrFun hP0 n)
  have hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0 := fun _ c h => absurd (hC ▸ h) (notMem_empty c)
  have hlate (i j) : T i j .online = 0 := (hsame i j .online nofun nofun).trans (h2 i j)
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := not_bad_of t ht _
    (fun n hn => by rw [hd₀, hT₀ n (by omega), if_pos hn]; exact sgKey_ne n) fun c hc => by rw [hd₀, hT₀ _ (by omega), if_neg (by omega)]
  have tot (n) : Find.totals t (own' t T δ) true n = (P 0 n).1 := by
    obtain ⟨Q, hQ⟩ := Find.points_curve hG ht hn (agree_ownOf t T (dithOf t δ)) false
    exact congrFun (congrFun (Find.totals_eq hG ht hn (o := own' t T δ) (c := fun b => if b then P else Q) fun b => by cases b; exacts [hQ, hP]) true) n
  have hsg : ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sgKey s n := fun n hn => by
    by_cases l : n < 30984
    · rw [seen_sign _ l, hd₀, hT₀ n (by omega), if_pos (by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 30984 + j := ⟨n - 30984, by omega⟩
      rw [seen_cube, tot, p1 _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, -, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb (program_sure_key t ρ htm _ hsg)
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi'⟩ := ht.2.1
  have hi : i ∈ hon t := mem_sdiff.2 ⟨hi', hC ▸ notMem_empty i⟩
  let own (j : Party G) : OutputShares := (entryAt t T δ r [] n j κ).out + Pi.single .wideMask 0
  have hown : ∀ j, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j (t.padSet j) (own' t T δ j).streams .online) := fun j => by
    simp only [own, entryAt, own_ge_twoC t T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
      Pi.single_zero]
  have hrep' : Find.Replies t (own' t T δ) (L t T δ r (n + 1)) := replies_true t (own' t T δ) r fun _ => haud
  have hz : KeyKeep t own s := key_out hG htm ht (agree_ownOf t T (dithOf t δ)) hrep' (hd i hi') hs (by rw [htm]; exact hb') hsg
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩) fun j _ => hown j
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := key_stored g t (hon t) own (D t T δ r (n + 1)) hG ht hn hk ⟨i, hi⟩ hs hz
  obtain ⟨c, hc0, htt, hc⟩ := key_shared g t (hon t) own (D t T δ r (n + 1)) hG ht hn hk hs hz
  have tag : tagKey (c 0) = 1 := by
    obtain ⟨r₂, out, -, e, -, -, gives, -⟩ := pass_sem planned hG ht hn (agree_ownOf t T (dithOf t δ)) hrep' (hd i hi')
    have hm : out.shared .macKeys = below 2968 (MoulinHelped.after 10147 (cell true)) := gives _ (by subst htm; exact making_keys _ _ _)
    have key' (j) (hj : j ∈ t.parties) : cut (8, 16) (skip (2952, 1296) (curve t.f c (G.point j))) = cut (8, 16) (skip (10155, 1317) (curve t.f P (G.point j))) := by
      rw [← narrow_wide, ← narrow_wide, ← hc j hj, ← hP j (by simpa [Task.dealtTo, hn] using hj)]
      refine congrArg narrow (((keyTagged_parts _ _).2.1).trans (wide_ext (fun a ha => ?_) fun a ha => ?_))
      · simp only [skip, hown, Pi.add_apply, Pi.single_eq_of_ne (show Output.macKeys ≠ .pad from nofun), Pi.zero_apply, add_zero, e, Plan.ended, hm, below,
          if_pos (show 8 * 1 + a < 2968 by omega), MoulinHelped.after, Plan.eval]
        rw [show 10147 + (8 * 1 + a) = 10155 + a by omega]; rfl
      · simp only [skip, hown, Pi.add_apply, Pi.single_eq_of_ne (show Output.macKeys ≠ .pad from nofun), Pi.zero_apply, add_zero, e, Plan.ended, htr, if_true,
          if_pos (show 16 * 1 + a < 1328 by omega)]
        rw [show 1301 + (16 * 1 + a) = 1317 + a by omega]
    have lin (m : ℕ × ℕ) (u : ℕ → Vals) (x : ℕ) : cut (8, 16) (skip m (curve t.f u x)) = curve t.f (fun k => cut (8, 16) (skip m (u k))) x :=
      (map_curve ((cutL (8, 16)).comp (skipL m)) t.f u x :)
    have inj : Set.InjOn G.point t.parties := (hG.2 t.committee).1.injOn.mono ht.1
    have big : t.f + 1 ≤ #t.parties := by
      subst htm; have : G.minBatch ρ ≤ #(G.members ρ) := ht.2.2.1
      have := le_max_right (G.threshold ρ) (2 * G.f ρ + 1); show G.f ρ + 1 ≤ #(G.members ρ); unfold Setup.minBatch at *; omega
    have at0 (u : ℕ → Vals) : through G.point t.parties (fun a => curve t.f u (G.point a)) 0 = u 0 :=
      (through_curve inj (fun a _ => (hG.1 a).2) big u 0).trans (by simp [curve, sum_range_succ'])
    have : cut (8, 16) (skip (2952, 1296) (c 0)) = cut (8, 16) (skip (10155, 1317) (P 0)) := by
      rw [← at0 fun k => cut (8, 16) (skip (2952, 1296) (c k)), ← at0 fun k => cut (8, 16) (skip (10155, 1317) (P k))]
      exact sum_congr rfl fun j hj => by simp only [← lin, key' j hj]
    rw [tagKey, ← wide_cut (n := (8, 16)) le_rfl le_rfl, this, wide_cut le_rfl le_rfl, ← wide_narrow 1]
    exact wide_ext (fun a ha => by simp only [skip]; rw [p1 _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left])
      fun a ha => by simp only [skip]; rw [p2 _ (by omega), Nat.add_sub_cancel_left]
  have hlc := lcalm_keyX t g _ sdiff_subset (hon_union _) own (D t T δ r (n + 1)) 9
    fun m hm j _ => fly_of_nofail t g _ _ _ hm j (hnf m hm j)
  subst htm
  have hen := enters_listG g ρ T δ r n (fun _ => κ) (fun _ => 0) (fun _ => Witness.wide_zero g)
    ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨w, hy, hw, hl, hpw⟩ := Walks.early_walk g (.keygen ρ) T δ r (fun n => by simp only [r, firstReplies]; split_ifs <;> rfl) pins hδ ht ⟨i, hi⟩ hN
    hcalm (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1) World.empty GameState.init.2 false _ (fun j _ => rfl)
    (by simp only [World.empty, List.length_nil, hh]; omega) (fun _ _ _ => hR) (by simp [World.empty]) (by simp [World.empty])
    (by simpa [World.empty] using firstReplies_nonce (.keygen ρ : Task G)) hen
  replace hl : w.runs.length = #(hon (Task.keygen ρ : Task G)) := by simpa [World.empty] using hl
  replace hpw : w.committed = [(rid₀ (.keygen ρ) T δ r, 0)] := by simpa [World.empty, passedAfter] using hpw
  obtain ⟨z', hp, hs', hf⟩ := Walks.late_rounds_walk g (.keygen ρ) (hon (.keygen ρ)) own (fun _ => 0) (D (.keygen ρ) T δ r (n + 1))
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r (n + 1))) [] (fun j => ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).idxOf j)
    (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 9 0 _ le_rfl
    (lhalf_zeroG g ρ _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) (own j) j) } (List.nil_append _))
    (fun x hx => absurd hx List.not_mem_nil)
  obtain ⟨xs, hall, -⟩ := hy.trans g hp
  refine ⟨key, c, w, z', ⟨xs, hall⟩, hl.trans (congrArg card hh), fun a ha => ?_, ⟨by rw [hpw]; rfl, fun y hy => ?_⟩, hhome, hT0, ⟨hc0, htt⟩, tag,
    fun j hj => ⟨hs'.reports j (hh ▸ hj) 9 (by simp) key (hrep j), ?_⟩, fun x hx => ?_⟩
  · obtain ⟨j, hj, e⟩ := run_of_mem (by simpa [World.empty] using hw) hl ha
    refine ⟨by rw [e, runAt_dg]; rfl, ?_, fun i => hw.named a ha i (hC ▸ notMem_empty i)⟩
    rw [e, if_pos hj]; simp only [runAt, hd j (mem_sdiff.1 hj).1]; rfl
  · rw [hpw] at hy; rw [List.mem_singleton.1 hy]
  · obtain ⟨sh, h⟩ := hst j
    have := hs'.recs j (hh ▸ hj) 8 (by simp) key _ h
    rwa [store_share g _ _ _ _ h, hc j hj] at this
  · obtain h | ⟨hx1, m, sh, hm, e⟩ := hf x hx
    · exact absurd h List.not_mem_nil
    · exact ⟨store_home rfl hm, by rw [e, store_share g _ _ _ _ hm, hc _ (mem_sdiff.1 hx1).1]; rfl⟩
end MoulinHelped.Witness.Handover
