import MoulinMajority.Sealed.Witness.Course
import MoulinMajority.Sealed.Witness.Acting
import MoulinMajority.Sealed.Witness.BesideInner
/-! # The network signs beside a corrupt signer, under a key other than 0 -/
open Common Common.Hop Shared.Gauss MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Sealed.Seen.Wide
open Classical Finset Function Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sessions (types share holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs tq
open MoulinMajority.Witness.More MoulinMajority.Witness.Keyed MoulinMajority.Witness.Keyed.Beside
open MoulinMajority.Packed.Wit (waveQG)
open MoulinMajority.Linking.Mch (fixed_via)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {G : Setup}

/-- The table of the run, with any answers P at the other points. -/
def nearTable (g : Oracles) (T : Table G) (P : (x : Point G) → x.Ans) : Tables G
  | .inl z => g z
  | .inr (.streams _ a b) => T a b
  | .inr (.dither _ _ _ i _) => (ditherAt_onto i (dith_mem _)).choose
  | .inr x => P x
theorem near_eq {g : Oracles} {T : Table G} {P o} (h : Alike (nearTable g T P) o) : o = nearTable g T fun x => o (.inr x) := by
  funext z
  rcases z with z | x
  · exact h.1 z
  · cases x <;> first | rfl | exact h.2.1 .. | exact h.2.2 ..
theorem holding_one {l : List KeyInfo} {key} (m : key ∈ l) (all : ∀ k ∈ l, k = key) : holding G Unit (fun _ _ => 3) [key] key = holding G Unit (fun _ _ => 3) l key := by
  simp only [holding, List.mem_singleton, exists_eq_left]
  congr 2; ext j; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun u => ⟨key, m, rfl, u⟩, fun ⟨k, a, _, b⟩ => all k a ▸ b⟩

attribute [local irreducible] pickOffset least Up.Table.pick in
theorem signs_corrupt : SignsBesideCorrupt := by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨g, hA₁, once, fails, hver⟩ : ∃ g : Oracles, (∀ rho, g (Box.Ora.a rho) = A₁) ∧ (∃! x : Bytes, x.length = 832 ∧ take 48 (g (.h x)) = take 48 Live.fineOut) ∧
      (∀ y : Bytes, y.length = 832 → take 48 (g (.h y)) ≠ take 48 Live.fineOut → ¬ Moulin.Proof.Filter (sampleInBall (g (.h (take 48 (g (.h y))))))) ∧
      ∀ rho, let pk : PK := ⟨rho, A₁, high (Common.image A₁ s₁)⟩
      let wt : Digits := enc' 14 (Common.image A₁ (μ₁ + ρ₁))
      let p : Pick := ⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩
      let z : Vec 5 Fq := modq (μ₁ + ρ₁).1 + Correct.offset p.k + scale p.c (modq s₁.1)
      Up.Table.pick g Class.c32.row A₁ (Up.Table.mu g pk msg₁) wt = some p ∧
        Correct.Accepted g pk msg₁ (Correct.assemble pk wt p z) ∧ (∀ m ≠ msg₁, Correct.Refused g pk m p.ct z) ∧
        ∀ l ≠ [], l.Sublist [modq μ₁.1, modq ρ₁.1, Correct.offset p.k, scale p.c (modq s₁.1)] → Correct.Refused g pk msg₁ p.ct (z - l.sum) :=
    ⟨_, fun _ => rfl, hit_once _, filter_once _, verifies_table⟩
  have all₀ : (Task.keygen 0 : Task fourth).parties = univ := fourth_on
  obtain ⟨xs₀, key, w₀, st, hk₀, hk⟩ := key_beside fourth_ok (.keygen 0) rfl
    ⟨subset_rfl, ⟨⟨0, by decide⟩, all₀ ▸ mem_univ _⟩, by rw [all₀]; decide, trivial⟩ (card_pos.1 (by rw [hon_card all₀]; norm_num))
    (by rw [hon_card all₀]; decide) (by decide) g rng hbits
  have hT := hk.image
  have home : key.committee = 0 := hk.home
  have hok := tq_ok key home
  obtain ⟨T', n, κ', apart', long, calm, done, ⟨u, hu, hux⟩, ⟨K, hK, hu0, hm0, hn0, h0, hj⟩, -, -, -⟩ := batch_beside key home
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Ky, hK0, hin, hall⟩ := hk.line
  replace hK0 : Ky 0 = keyAndGram (tq key).row s₁ := by rw [hK0]; exact congrArg (fun x => keyAndGram (fourth.params x).row s₁) home.symm
  obtain ⟨-, l, no, -, m⟩ := Sessions.driven_path fourth_ok hk₀.1 Lineage.inv_init.duty fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact ⟨_, hk.runs b mb⟩
  obtain ⟨⟨W, dec, hW⟩, nar⟩ := decodes fourth fourth_ok (by decide)
  let c : Party fourth := ⟨3, by decide⟩; let j₀ : Party fourth := ⟨0, by decide⟩
  let F := form l key W
  let given : Sessions.Shares fourth := [(c, key, curve 1 Ky (fourth.point c))]
  let sv := update (stores st key) c (given, fun _ => 0, 0)
  have h₀ : j₀ ∈ hon (tq key) := (mem_hon rfl _).2 (show 0 < 3 by norm_num)
  have hon' (j) (u : j ≠ c) : j ∈ hon (Task.keygen 0 : Task fourth) := mem_sdiff.2 ⟨all₀ ▸ mem_univ _, fun v => u (mem_singleton.1 v)⟩
  have sh (j) : share (sv j).1 (tq key) j = some (curve 1 Ky (fourth.point j)) := by
    by_cases u : j = c
    · subst u; simp [sv, given, share, State.share, Task.parties]
    simp only [sv, update_of_ne u, share_stores]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin j (hon' j u), by simp⟩ : (st.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have e : x.1 = j := by have := List.find?_some hx; exact (of_decide_eq_true this).1
    simp only [State.share, Task.parties, mem_univ, if_true, hx, Option.map_some]
    rw [hall x (List.mem_of_find?_eq_some hx), e]; rfl
  have mk : key ∈ (pubOf st key).1 := List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hin j₀ (hon' j₀ (by decide)), by simp⟩, rfl⟩
  have only (k) (v : k ∈ (pubOf st key).1) : k = key := by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 v; exact of_decide_eq_true (List.mem_filter.1 my).2
  let z : Request (types fourth Unit) := ⟨holding fourth Unit F.level (pubOf st key).1 key, univ, msg₁, .attempts [0]⟩
  let own (j) : OutputShares := update (κ'.out j (own' (tq key) T' δ₁ j) + Pi.single .pad (padOver j univ (own' (tq key) T' δ₁ j).streams .online)) .key
    ((share (sv j).1 (tq key) j).getD 0)
  have hown (j) : own j .key = curve 1 Ky (fourth.point j) ∧ ∀ x, x ≠ .key → x ≠ .pad → own j x = κ'.out j (own' (tq key) T' δ₁ j) x :=
    ⟨by simp only [own, update_self, sh, Option.getD_some], fun x a b => by simp only [own, update_of_ne a, Pi.add_apply, Pi.single_eq_of_ne b, add_zero]⟩
  have card : (tq key).f + 1 ≤ #(tq key).parties := by rw [tq_f]; show 1 + 1 ≤ #(univ : Finset (Fin 4)); simp
  let p (_ : Party fourth) := loaded g (tq key) key (D (tq key) T' δ₁ (repliesQ key) (n + 1 + 1)) κ'.revealed (Ky 0 - K 0 .keyMask)
  obtain ⟨load, ends⟩ := load_all fourth_ok g hok rfl j₀ card key (D (tq key) T' δ₁ (repliesQ key) (n + 1 + 1)) κ'.revealed (own := own)
    (K := fun m => Ky m - K m .keyMask) fun j => by rw [(hown j).1, (hown j).2 .keyMask nofun nofun, hK, tq_f]; simp only [curve, smul_sub, sum_sub_distrib]
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := MoulinMajority.Witness.Keyed.Beside.rounds key u hux
  rw [hA₁] at hT
  have hA : ∀ j, (p j).A = A₁ := fun j => hA₁ _
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₁)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  have Pt : take 48 Live.fineOut = P.ct := congrArg (·.ct) hP
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  let D₀ : Transcript fourth := ⟨tq key, []⟩
  have ht : D₀.task = tq key := rfl
  have hf : D₀.task.f = 1 := tq_f key
  have inj : Set.InjOn fourth.point D₀.task.parties := fun a _ b _ h => Fin.ext (Nat.succ.inj h)
  have many : D₀.task.f + 1 ≤ #D₀.task.parties := card
  have onK (j) (x) (hx : x ∈ [Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j) x = curve 1 (K · x) (fourth.point j) :=
    ((hown j).2 x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx)).trans (hK j x)
  have onc (j) : ∀ x ∈ read4, (own j) x = curve 1 (K' · x) (fourth.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), (hown j).1]
  have word : ((D (tq key) T' δ₁ (repliesQ key) (n + 1 + 1)).reply 4).word = 0 := by
    rw [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD]
    cases e : (L (tq key) T' δ₁ (repliesQ key) (n + 1 + 1))[4 - 1]? with
    | none => rfl
    | some r => exact MoulinMajority.Witness.Keyed.Beside.no_words key _ _ _ (List.mem_of_getElem? e)
  have rho : Common.image A₁ (rounded (tq key) u 0) = Common.image A₁ ρ₁ := by simp only [Common.image, r1, r2]
  have img (j) : (p j).image 0 = some (Common.image A₁ ρ₁) := by
    simp only [p, loaded, hu, word, hA₁, Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  have W0 (k : Fin (6 * 256)) : (cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' 0 (.nonce 0)))) k).2 = Common.image A₁ μ₁ k :=
    signW_at A₁ _ μ₁ (fun k hk => congrArg (·.2) (hn0 k hk)) k
  have hgo : ∀ j, GoesAt g own p D₀ msg₁ P j := fun j => by
    refine wave_fits_at D₀.task D₀.task.parties own p (fun j => muAt g (p j) msg₁) msg₁ subset_rfl inj (fun a _ => (fourth_ok.1 a).2)
      many hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) (fun _ => rfl) (fun j c hc => ?_)
      (fun j _ => by rw [hf, ← Pc]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQG g p D₀ [0] msg₁) (fun _ => rfl) j
    · rw [pickW_eq, hc, img j, hA j, ht, ← pick, ← hwt, MoulinMajority.Witness.Keyed.image_sum]
      refine congrArg₂ (Up.Table.pick g Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k)))
      rw [muAt, hA j]; rfl
    · have e := gv_true D₀.task x₁ s₁ (m := fun _ => 0) (d := fun k => (cut (2816, 0) (Ky 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
        (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
          show (Ky 0 (2816 + k)).1 = _
          rw [hK0, ht]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]) Live.fineBall
      simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, ht]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  let qW := waveQG g p D₀ [0] msg₁
  have hq : ∀ j, EveryL (Calm1L (tq key)) AnyAsk (qW j) := fun j => (waveQ_facts (tq key) j (p j) [0] msg₁ _).1
  have hkd : ∀ j, Kinds (waveKinds (tq key)) (qW j) := fun j => (waveQ_facts (tq key) j (p j) [0] msg₁ _).2
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g (tq key) univ own qW n j = .send f k :=
    fun n hn j => fly_of_nofailW (tq key) g _ _ _ hq hkd _ (by show n < 6; omega) j (Packed.Wit.wave_nofailG g own p D₀ [0] msg₁ j (hgo j).go n hn)
  have hcalm := lcalm_ofW (tq key) g own qW 5 hq (fun n hn j _ => hfly n hn.le j) fun n _ i _ j _ _ _ _ _ hi hj => align_ofW (tq key) g _ _ _ hq hkd _ n i j hi hj
  have said (j) : (bodyOf (lqW g (tq key) univ own qW 1 j) (own j)).toCoordinator = cut (0, 1536 * 1) (signW (p j).A [0] (own j)) ∧
      (bodyOf (lqW g (tq key) univ own qW 5 j) (own j)).toCoordinator = MoulinMajority.Witness.Keyed.zAt P.c (own j) := by
    obtain ⟨c1, c2, c3, c4, h1, h2, pk, h3, h4, a4⟩ := hgo j
    have tk := takenW_of _ pk a4
    obtain ⟨f₁, k₁, e₁, -, hb₁⟩ := wave_two_step g (tq key) j (p j) [0] msg₁ (muAt g (p j) msg₁) (heardAtW g (tq key) univ own qW 0 j)
    obtain ⟨f₅, k₅, e₅, hb₅⟩ := wave_sends_six g (tq key) j (p j) [0] msg₁ (muAt g (p j) msg₁) (heardAtW g (tq key) univ own qW 0 j) _ _ _ _ h1 h2
      (by rw [liveW_of _ pk]; simp) h3 h4 (by rw [tk]; simp)
    rw [(lqW_walk g (tq key) univ own qW 1 j).trans e₁, (lqW_walk g (tq key) univ own qW 5 j).trans e₅, bodyOf, bodyOf, hb₅, tk, MoulinMajority.Witness.Keyed.zAt]
    refine ⟨hb₁ _, congrArg ofQ (funext fun k => ?_)⟩
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_of _ pk]
  have wl (j) (_ : j ∈ D₀.task.parties) : cut (0, 1536 * 1) (signW (p j).A [0] (own j)) =
      curve D₀.task.f (fun m => cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' m (.nonce 0))))) (fourth.point j) := by
    rw [hA j, hf, lin_on_curve (lin_signW A₁ [0]) (.nonce 0) (signW_reads A₁) (onc j _ (by simp [read4]))]
    exact map_curve (cutL _) ..
  obtain ⟨cw, hcw⟩ := fit_of_curve wl
  have cw0 := fit_unique inj (fun a _ => (fourth_ok.1 a).2) many hcw wl 0 (Nat.zero_le _)
  have zl (j) (_ : j ∈ D₀.task.parties) : MoulinMajority.Witness.Keyed.zAt P.c (own j) = curve D₀.task.f (fun m => MoulinMajority.Witness.Keyed.zAt P.c (K' m)) (fourth.point j) := by
    rw [hf]; exact lin_keep (lin_signZs _ _) (zAt_reads _) (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = MoulinMajority.Witness.Keyed.zAt P.c (K' 0) := fit_unique inj (fun a _ => (fourth_ok.1 a).2) many hcz zl 0 (Nat.zero_le _)
  have low (k : Fin (5 * 256)) : (K 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((flat μ₁ k : ℤ) : Fq) = _
    rw [flat, if_pos (by omega), nth_fin]; rfl
  have vz : (fun k : Fin (5 * 256) => (cz 0 k).2) + Correct.offset P.k + modq ρ₁.1 = modq (μ₁ + ρ₁).1 + Correct.offset P.k + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (Ky 0 k).2 = _
      have := k.2
      rw [hK0]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    rw [show modq (μ₁ + ρ₁).1 = modq μ₁.1 + modq ρ₁.1 from funext fun _ => Int.cast_add _ _]
    funext k
    simp only [Pi.add_apply]
    rw [cz0, zAt_at, e, show (K' 0 (.nonce 0) k).2 = _ from low k]; ring
  let σ := Correct.assemble (key.pk A₁) wt P (modq (μ₁ + ρ₁).1 + Correct.offset P.k + scale P.c (modq s₁.1))
  refine ⟨fourth, F, dec, nearTable g T' fun x => x.law.support_nonempty.some, key, n + 1 + 1, repliesQ key, z, ρ₁, c, given, fourth_ok, rfl, rfl, tq_f key, mem_univ _, sz fun _ => by simp [ρ₁], sz fun _ => by simp [ρ₁],
    Law.calls_map.2 (no ▸ drive_calls startsBatch l), hW, fun o' al => ?_⟩
  rw [near_eq al]
  generalize (fun x => o' (.inr x) : (x : Point fourth) → x.Ans) = Q
  set o := nearTable g T' Q
  have fair : Fair F o (fun _ => 0) sv dec key 4 T' δ₁ (repliesQ key) (n + 1 + 1) := ⟨fun i j => by
      by_cases u : i = c
      · subst u; simp only [sv, update_self]
      · simp only [sv, update_of_ne u]; rfl,
    ⟨apart', fun _ _ _ i k => ((ditherAt_onto i (dith_mem _)).choose_spec.trans (by
      rw [δ₁, nth_fin, Task.roundingRow, show (whole fourth key 4).committee = 0 from home]; rfl)), by simp only [δ₁, nth_fin]⟩, fun _ _ _ => rfl,
    calm_all apart' rfl rfl h₀ calm done, fun k => by unfold repliesQ; split_ifs <;> rfl, hW, fun i => (nar _ _ _ i hok).1, fun i => (nar _ _ _ i hok).2,
    fun i => ⟨hok, rfl, mem_univ _, congrArg Option.isSome (sh i)⟩⟩
  obtain ⟨th, nn, y, c₀, c₀', w₁, c₁, e₀, e₀', e₁, b₁, -⟩ := before_one fair (pubOf st key) none nofun
  obtain rfl : c₀ = c₀' := congrArg Prod.snd e₀'
  obtain ⟨cc, a, w₂, w₆, e₂, pub, atc, s₂, s₆⟩ := onward_ran (u := own) (p := p) fair j₀ done (fun _ => rfl) (fun _ => rfl) load ends (msg := msg₁) (l := (pubOf st key).1)
    (fun i => by
      by_cases u : i = c
      · subst u; simp only [sv, update_self]; exact holding_one mk only
      · refine congrArg (holding _ _ _ · key) ?_
        simp only [sv, update_of_ne u, stores, pubOf, mine, List.map_map]; refine List.map_congr_left fun y _ => ?_; dsimp only [Function.comp]; split_ifs <;> rfl)
    (fun j => by rw [img j]; nofun) rfl hfly hcalm b₁ ρ₁
  have fin : eval (ora o) (finishAt (whole fourth key 4) key msg₁ ρ₁ w₂ w₆) = some σ := by
    have y₂ : (fit fourth.point (whole fourth key 4).parties (whole fourth key 4).f fun i => (w₂ i).body.toCoordinator) = some cw := by
      simp only [s₂]; exact (congrArg _ (funext fun j => (said j).1)).trans hcw
    have y₆ : (fit fourth.point (whole fourth key 4).parties (whole fourth key 4).f fun i => (w₆ i).body.toCoordinator) = some cz := by
      refine (congrArg _ (funext fun j => ?_)).trans hcz
      obtain ⟨y, e⟩ := s₆ j; rw [e]; exact (said j).2
    unfold finishAt; dsimp only
    rw [if_pos ⟨fun i => by obtain ⟨y, e⟩ := s₆ i; rw [e], by rw [y₂]; rfl, by rw [y₆]; rfl⟩, y₂, y₆]
    simp only [eval_bind, eval_pure, Option.getD_some, eval_steer]
    have gA : eval (ora o) (call (Box.Ora.a key.rho) : X _) = A₁ := hA₁ _
    have ew : (enc' 14 fun k : Fin (6 * 256) => (cw 0 k).2 + Common.image A₁ ρ₁ k : Digits) = wt := by
      rw [cw0, ← hwt, MoulinMajority.Witness.Keyed.image_sum]; exact congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k))
    rw [gA, ew]
    erw [pick]
    exact congrArg (fun v => some (Correct.assemble _ _ _ v)) vz
  have all : ran o (networkAt F dec key 4 (n + 1 + 1) (repliesQ key) z ρ₁) ⟨⟨pubOf st key, []⟩, fun i => (sv i, {}), ()⟩ = (some σ, cc) :=
    (ran_then o e₀).trans ((ran_then o e₁).trans (e₂.trans (congrArg (·, cc) fin)))
  let start : Config (layered F) := ⟨⟨pubOf st key, fourth.corrupt.toList.map .corrupt⟩, fun i => (stores st key i, {}), ()⟩
  obtain ⟨out, H⟩ := acted o (c := c) (s := (given, fun _ => 0, 0)) (networkAt F dec key 4 (n + 1 + 1) (repliesQ key) z ρ₁) (w := start)
    (v := ⟨⟨pubOf st key, []⟩, fun i => (sv i, {}), ()⟩) (d := ({}, [])) ⟨rfl, by simp [start, fourth, c]; rfl, nofun, fun i u => by simp only [start, sv, update_of_ne u],
      by simp only [sv, update_self], fun run => by simp [Log.Started]⟩
  rw [all] at out H
  generalize hr : ran o _ start = res at out H
  have pub' : res.2.log.pub = pubOf st key := H.pub.trans pub
  have T3 : z.share.com.T = 3 := rfl
  have bad (h j) (u : ¬ (model F).Honest res.2.log h j) : j ∈ ({c} : Finset _) := by
    by_contra v
    exact u ⟨⟨j, rfl, trivial⟩, fun ⟨i, e, w, _⟩ => v (by cases e; exact mem_singleton.2 ((H.corrupt _).1 w))⟩
  have prot : (model F).Protects res.2.log true z.share := by
    refine ⟨.inl ⟨key, pub' ▸ mk, by rw [pub'], fun k v _ => ?_⟩, fun h v => ?_⟩
    · rw [pub'] at v ⊢
      rw [only k v]
      exact ⟨rfl, le_trans (by rw [home]; rfl) (Nat.le_add_right ..)⟩
    obtain rfl : h = z.share := by
      induction v with
      | first => rfl
      | next _ a ih =>
        subst ih
        obtain ⟨aux, a⟩ := a
        refine absurd (T3.symm.trans_le (le_trans a (card_le_card (t := {c}) fun j m => (mem_filter.1 m).2.elim ?_ (bad _ j)))) (by decide)
        rintro ⟨i, -, run, y, l, m⟩
        rw [H.events, List.mem_append] at m
        obtain ⟨_, e⟩ := (atc.mute _ _ _ _ _ (List.mem_filter.1 (m.resolve_right (by simp))).1).2 _ rfl; cases e
    exact ⟨(card_le_card (t := {c}) fun j m => bad _ j (mem_filter.1 m).2).trans_lt (by rw [T3]; decide),
      (card_le_card (t := {c}) fun j m => bad _ j (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T3]; decide)⟩
  have ver (pb msg s) : fixed o ((layered F).verify pb z.share.key msg s) = fixed g (KeyOnly.accepts hash 55 (key.pk A₁) msg s) := by
    refine (fixed_via _ g o (fun _ => rfl) _).trans ?_
    show fixed g (KeyOnly.accepts hash 55 ⟨key.rho, g (Box.Ora.a key.rho), high key.t⟩ msg s) = _
    rw [hA₁]; rfl
  refine ⟨(some σ, res.2), ?_, ⟨σ, rfl, fun i run x y t rid n l m => ?_, pub' ▸ mk, by rw [pub'], ?_⟩, ?_⟩
  · rw [Model.play, fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf st key, fun i => (stores st key i, {}), ()), ?_, ?_⟩
    · show _ ∈ (fixed o (_ >>= _)).support
      rw [fixed_bind, fixed_via _ g o fun _ => rfl]
      erw [Threshold.serve_map', fixed_map]
      refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
      refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
      exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
    · dsimp only
      rw [if_pos (show c ∈ fourth.corrupt from mem_singleton_self _), Option.elim_some]
      have := Seen.eval_mem o ((Prod.fst <$> (networkAt F dec key 4 (n + 1 + 1) (repliesQ key) z ρ₁).serve (acting F c (given, fun _ => 0, 0)) ({}, [])).serve (model F).answer start)
      rwa [show Hop.eval o _ = _ from (ran_map o ..).trans (by rw [hr, out])] at this
  · let j₁ : Party fourth := ⟨1, by decide⟩
    rw [H.events, List.mem_append] at m
    refine ⟨j₁, atc.marks _ _ _ _ _ _ _ _ (List.mem_filter.1 (m.resolve_right (by simp))).1 ▸ mem_univ _, fun v => absurd ((H.corrupt _).1 v) (by decide), ?_⟩
    rw [H.ages (by decide)]; exact (atc.line j₁ one_ne_zero rid).1
  · show fixed o ((layered F).verify _ z.share.key msg₁ σ >>= _) = _
    rw [fixed_bind, ver, acc, PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, prot⟩)
  · rintro _ ⟨⟩
    have ch : sampleInBall (g (.h P.ct)) = P.c := by
      unfold Up.Table.pick at pick
      obtain ⟨j, -, e⟩ := Option.map_eq_some_iff.1 pick
      rw [← e]
    show (∃! y : Bytes, y.length = 832 ∧ take 48 (g (.h y)) = P.ct) ∧
      (∀ y : Bytes, y.length = 832 → take 48 (g (.h y)) ≠ P.ct → ¬ Moulin.Proof.Filter (sampleInBall (g (.h (take 48 (g (.h y))))))) ∧ 2 ^ 21 < size (centred (scale (sampleInBall (g (.h P.ct))) (scaleUp (high key.t)))) ∧
      (∀ m ≠ msg₁, Correct.Refused g (key.pk (g (.a key.rho))) m P.ct σ.z) ∧ ∃ s : Pair, Common.image (g (.a key.rho)) s = key.t ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
        ∀ l ≠ [], l.Sublist [modq ρ₁.1, scale (sampleInBall (g (.h P.ct))) (modq s.1)] → Correct.Refused g (key.pk (g (.a key.rho))) msg₁ P.ct (σ.z - l.sum)
    rw [hA₁, ch]
    refine ⟨Pt ▸ once, Pt ▸ fails, by rw [← hT, ← Pc]; exact wider_key, others, s₁, hT, sz fun i => by simp only [s₁]; split_ifs <;> simp,
      sz fun i => by simp only [s₁]; split_ifs <;> simp, fun l ne sub => less l ne (sub.trans ?_)⟩
    exact .cons _ (.cons_cons _ (.cons _ (.refl _)))
end MoulinMajority.Sealed.Seen.Wide
