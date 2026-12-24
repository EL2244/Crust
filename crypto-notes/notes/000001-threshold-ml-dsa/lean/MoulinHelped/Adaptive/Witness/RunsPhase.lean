import MoulinHelped.Adaptive.Witness.RunsReady
import MoulinHelped.Witness.NonzeroKey.All
/-! # A key, and a phase whose moves are known, in the static game -/
open Common Common.Hop Shared.Gauss MoulinHelped.Correct
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Across
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More MoulinHelped.Witness.Keyed
open Moulin.Proof.Box (Ora X)

/-- Three parties hold shares of s with true tags on the polynomials c. -/
structure Shares {G : Setup} (g : Oracles) (key : KeyInfo) (s : Pair) (c : ℕ → Vals) (z : State G) : Prop where
  home : key.committee = 0
  finds : Box.Finds (g (Ora.a key.rho)) key.t s
  zero : cut (2944, 1280) (c 0) = keyAndGram Class.c32.row s
  tags : TrueTags (c 0)
  stored : ∀ j v, (j, key, v) ∈ z.stored ↔ v = curve 1 c (G.point j)
theorem key_run (g : Oracles) (s : Pair) (rng : InRange s) (hb : bits Class.c32.row s = (true, true)) :
    ∃ xs, ∃ z : Play (trio 1), ∃ key c, PathN g Play.init xs z ∧ Shares g key s c z.2.1 := by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT, c, h0, tags, hc⟩ := key_made g s rng hb
  obtain ⟨xs, w, sM, hp, -, -, hst, -, -, hfrom⟩ := key_fits_from he hl
  refine ⟨xs, _, key, c, hp, hl.home, ⟨rng, hT⟩, h0, tags, fun j v => ⟨fun m => (hfrom _ m).trans (hc j), ?_⟩⟩
  rintro rfl
  obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
  exact ((hfrom _ hv).trans (hc j) : v = _) ▸ hv

abbrev p₀ : Party (trio 1) := ⟨0, by decide⟩
abbrev p₁ : Party (trio 1) := ⟨1, by decide⟩
abbrev p₂ : Party (trio 1) := ⟨2, by decide⟩
/-- A ready batch, three openings in the order of the parties, and the replies of the phase. -/
structure PhaseRun {G : Setup} (p₀ p₁ p₂ : Party G) (t : Task G) (g : Oracles) (key : KeyInfo) (w : World G) (b : Bool) (s₀ s₁ s₂ s₃ s₄ : State G) (e : Party G → ℕ)
    (D₀ : Transcript G) (msg : Bytes) (share : Party G → Vals) (x : ℕ → Moulin.Fp) (k : Fin 8192) (σ : Sig)
    (ys : List (Move G)) : Prop where
  reached : ∃ xs, PathN g Play.init xs (w, (s₀, b))
  cut : ∃ K M I T, Cut g t K M (w, (s₀, b)) I T ∧ M.2.1.stored = s₀.stored ∧ D₀.sid = some I
  quiet : s₀.sessions = []
  task : D₀.task = t
  loads : ∀ j, ∃ a, s₀.runs[e j]? = some a ∧ a.party = j ∧ a.transcript = D₀ ∧ ∃ p, a.result = some (some p)
  untagged : ∀ τ ∈ s₀.tags, τ.2.1 ≠ waveDg D₀ [0] msg
  first : (∃ y, fixed g (State.answer realHooks (.sign (e p₀) [0] msg) s₀) = .pure (y, s₁)) ∧ s₁.runs.length = s₀.runs.length + 1 ∧
    s₁.runs[e p₁]? = s₀.runs[e p₁]? ∧ s₁.sessions =
      (key.keyNo, waveDg D₀ [0] msg, msg, Hop.eval g (digest hash (key.pk (g (Ora.a key.rho))) msg)) :: s₀.sessions
  second : (∃ y, fixed g (State.answer realHooks (.sign (e p₁) [0] msg) s₁) = .pure (y, s₂)) ∧ s₂.runs.length = s₁.runs.length + 1 ∧
    s₂.runs[e p₂]? = s₀.runs[e p₂]?
  third : ∃ y, fixed g (State.answer realHooks (.sign (e p₂) [0] msg) s₂) = .pure (y, s₃)
  rest : Path Task.plan g (w, (s₃, b)) ys (w, (s₄, b)) ∧ ∀ x ∈ ys, ∃ c r p, x = .online (.next c r p)
  tagged : ∀ j, (j, waveDg D₀ [0] msg, (0 : Party G → Vals)) ∈ s₄.tags
  sent : ∀ j, ∃ a ∈ s₄.runs, a.party = j ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] msg).past ∧
    a.log.length = 6 ∧ ∃ y ∈ a.log.head?, y.2.toCoordinator = share j
  shown : ∀ j, ∃ a ∈ w.peerRun (waveDg D₀ [0] msg) j, ∃ κ ∈ a.result, κ.revealed 0 = some x
  response : σ.z = fun i : Fin (5 * 256) => (through G.point (univ.erase p₂) share 0 i).2 +
    dy w (waveDg D₀ [0] msg) (2816 * candidateOf t ((waveDg D₀ [0] msg).reply 3) 0 + i) + (rounded t x 0).1 i + offset k i
  accepted : Accepted g (key.pk (g (Ora.a key.rho))) msg σ
  others : ∀ m ≠ msg, Correct.Refused g (key.pk (g (Ora.a key.rho))) m σ.ct σ.z
  less : Correct.Refused g (key.pk (g (Ora.a key.rho))) msg σ.ct (σ.z - fun i : Fin (5 * 256) => (through G.point (univ.erase p₂) share 0 i).2)

/-- The points of the signers, the terms of the response, and the state sm after n rounds of replies. -/
structure PhaseMore {G : Setup} (p₂ : Party G) (g : Oracles) (key : KeyInfo) (w : World G) (b : Bool) (s₀ s₁ s₂ s₃ s₄ : State G) (e : Party G → ℕ)
    (D₀ : Transcript G) (msg : Bytes) (share : Party G → Vals) (σ : Sig) (ys : List (Move G)) (s : Pair) (n : ℕ)
    (o : Party G → OutputShares) (c : Chal) (x : ℕ → Moulin.Fp) (k : Fin 8192) : Prop where
  picked : Picked g Class.c32.row (key.pk (g (Ora.a key.rho))) msg (enc' 14 (imageOf (g (Ora.a key.rho)) fun i =>
    (through G.point (univ.erase p₂) (o · (.nonce 0)) 0 i).2 + dy w (waveDg D₀ [0] msg) (2816 * candidateOf D₀.task ((waveDg D₀ [0] msg).reply 3) 0 + i) +
      (flat (rounded D₀.task x 0) i : ℤ))) ⟨k, σ.ct, c⟩
  loads : ∀ j, ∃ a, s₀.runs[e j]? = some a ∧ a.own.2 = o j ∧ ∃ p, a.result = some (some p) ∧ p.image 0 ≠ none
  sent : ∀ j, ∃ a ∈ s₄.runs, a.party = j ∧ a.own.2 = o j ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] msg).past ∧
    a.log.length = 6 ∧ ∃ y ∈ a.log.head?, y.2.toCoordinator = share j
  terms : (fun i : Fin (5 * 256) => (through G.point (univ.erase p₂) share 0 i).2) =
    (fun i : Fin (5 * 256) => (through G.point (univ.erase p₂) (o · (.nonce 0)) 0 i).2) + scale c (modq s.1)
  weight : #{i | c i ≠ 0} = 49
  high : 523776 < size (centred (scale c fun i => (((key.pk (g (Ora.a key.rho))).t1 i).val * 2 ^ 13 : Fq)))
  lessNonce : Correct.Refused g (key.pk (g (Ora.a key.rho))) msg σ.ct
    (σ.z - fun i : Fin (5 * 256) => (through G.point (univ.erase p₂) (o · (.nonce 0)) 0 i).2)
  lessKey : Correct.Refused g (key.pk (g (Ora.a key.rho))) msg σ.ct (σ.z - scale c (modq s.1))
  only : ∀ y ∈ s₂.sessions ++ s₄.sessions, y.2.1 = waveDg D₀ [0] msg
  cut : ∃ ya yb sm, ys = ya ++ yb ∧ Path Task.plan g (w, (s₃, b)) ya (w, (sm, b)) ∧ Path Task.plan g (w, (sm, b)) yb (w, (s₄, b)) ∧
    (∀ y ∈ s₁.sessions, y ∈ sm.sessions) ∧ (∀ y ∈ s₀.stored, y ∈ sm.stored) ∧ ∀ j, ∃ a ∈ sm.runs, a.party = j ∧ a.own.2 = o j ∧
      a.transcript.task = D₀.task ∧ a.transcript.past.drop n = (waveDg D₀ [0] msg).past ∧ a.log.length = n + 1

attribute [local irreducible] pickOffset least Up.Table.pick in
theorem phase_more (at' : ℕ) (hat' : at' ≤ 5) : ∃ g key s c w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys,
    Shares g key s c s₀ ∧ s.1 ≠ 0 ∧ PhaseRun p₀ p₁ p₂ (tb key) g key w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys ∧
      ∃ o c', PhaseMore p₂ g key w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share σ ys s at' o c' x k := by
  obtain ⟨rng, pass, hbits, s2, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  obtain ⟨g, hA₁, t1, hver⟩ := Keyed.verifies
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT, Kr, hK0, tags, hKy⟩ := key_made g s₁ rng hbits
  let Ky (m : ℕ) : Vals := cut (2944, 1280) (Kr m)
  have hK0' := hK0
  change Ky 0 = _ at hK0
  obtain ⟨T', δ', N', κ', hbe, hN', ⟨u, hu, hux⟩, ⟨K, hK, hu0, hm0, hn0, h0, hj⟩, hfields, hshare⟩ := batch_made.1 key hl.home
  obtain ⟨⟨w, s, b⟩, d, own, p, D₀, hat, hpath, ⟨cK, cM, hcut, hcs⟩, hfrom, hshort, hwv, hsuf, hruns₀, htab, ⟨no, hno, hpass⟩, hd, hkey, hown⟩ := ready_alone he hl hbe
  obtain ⟨pick, acc, others, less⟩ := hver key.rho
  obtain ⟨r1, r2⟩ := batch_made.2 key u hux
  rw [hA₁] at hT
  have hA : ∀ j, (p j).A = A₁ := fun j => (hown j).1.trans (hA₁ _)
  have hpk : key.pk A₁ = ⟨key.rho, A₁, high (Common.image A₁ s₁)⟩ := by rw [hT]; rfl
  rw [← hpk] at pick acc others less
  generalize hwt : (enc' 14 (Common.image A₁ (μ₁ + ρ₁)) : Digits) = wt at pick acc others less
  generalize hP : (⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩ : Pick) = P at pick acc others less
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have ht : D₀.task = tb key := hat.task
  have hold : D₀.task.parties = univ := by rw [ht]; rfl
  have hf : D₀.task.f = 1 := by rw [ht]; exact tb_f key
  have inj : Set.InjOn (trio 1).point D₀.task.parties := by rw [hold]; exact trio_point_inj
  have many : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [ht]; exact trio_many key
  have onK (j) (x) (hx : x ∈ [Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j).2 x = curve 1 (K · x) ((trio 1).point j) :=
    ((hown j).2.1 x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx) (by rintro rfl; simp at hx)).trans (hK j x hx)
  have onY (j) : (own j).2 .key = curve 1 Ky ((trio 1).point j) := (hkey j).1.trans ((congrArg _ (hKy j)).trans (cut_line ..))
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) ((trio 1).point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), onY j]
  have hsane : w.Sane Task.plan := sane_reached (trio_ok 1) hat.reached
  let a := runAt (tb key) T' δ' batchReplies N' j₀
  have adg : a.transcript = D (tb key) T' δ' batchReplies N' := runAt_dg ..
  have akept : a.result = some κ' := by
    obtain ⟨n, rfl⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
    simp only [a, runAt, hbe.done j₀]
  obtain ⟨n, hn⟩ : ∃ n, N' = n + 1 := ⟨N' - 1, by omega⟩
  have arid : a.transcript.sid = some (rid₀ (tb key) T' δ' batchReplies) := by rw [adg, hn]; exact D_rid ..
  obtain ⟨ca, hca⟩ := List.getElem?_of_mem (hruns₀ j₀)
  have four : 4 ≤ N' := by
    have := (Later.kept_long (trio_ok 1) (hsane.runs ca a hca) akept).2.1 (by rw [adg]; rfl)
    rwa [adg, D, List.length_reverse, L_length] at this
  have word (e : Transcript (trio 1)) (h : (D (tb key) T' δ' batchReplies N').past <:+ e.past) : (e.reply 4).word = 0 := by
    obtain ⟨l, h⟩ := h
    have e' : e.past = l ++ (L (tb key) T' δ' batchReplies N').reverse := h.symm
    rw [Transcript.reply, e', List.reverse_append, List.reverse_reverse, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [L_length]; omega), List.getElem?_eq_getElem (by rw [L_length]; omega), Option.getD_some]
    exact words_zero _ _ _ _ (List.getElem_mem _)
  have rho : Common.image A₁ (rounded (tb key) u 0) = Common.image A₁ ρ₁ := by simp only [Common.image, r1, r2]
  have img (j) : (p j).image 0 = some (Common.image A₁ ρ₁) := by
    rw [(hown j).2.2]
    simp only [hu, word _ (List.suffix_refl _), hA₁, Option.map_some, rho, Pi.zero_apply, Prod.snd_zero, zero_add]
  have W0 (k : Fin (6 * 256)) : (cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' 0 (.nonce 0)))) k).2 = Common.image A₁ μ₁ k :=
    signW_at A₁ _ μ₁ (fun k hk => congrArg (·.2) (hn0 k hk)) k
  have hdv := hd (fun m => Ky m - K m .keyMask) fun j => by rw [onY, onK j .keyMask (by simp), curve_less]
  have hgo : ∀ j, GoesAt g own p D₀ msg₁ P j := fun j => by
    refine wave_fits_at D₀.task univ (fun j => (own j).2) p (fun j => muAt g (p j) msg₁) msg₁ (subset_univ _) inj (fun a _ => trio_point_le a)
      many hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) hdv (fun j c hc => ?_)
      (fun j _ => by rw [hf, ← Pc]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ g p D₀ [0] msg₁) (fun _ => rfl) j
    · rw [pickW_eq, hc, img, hA, ht, ← pick, ← hwt, Keyed.image_sum]
      refine congrArg₂ (Up.Table.pick g Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => congrArg (· + _) (W0 k)))
      rw [muAt, hat.pool j, hA]; rfl
    · have e := gv_true D₀.task x₁ s₁ (m := fun _ => 0) (d := fun k => (cut (2816, 0) (Ky 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hm0, hK0, sub_zero, zero_add]; exact FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
        (fun k _ => (hu0 k).trans (by simp [slot, ntt])) (fun k hk => by
          show (Ky 0 (2816 + k)).1 = _
          rw [hK0, ht]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]; rfl) Live.fineBall
      simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, ht]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  have open' (j) (s' : State (trio 1)) (hs : s'.runs[d j]? = s.runs[d j]?) (hm : s'.attemptsSpent ≤ 2) :
      ∃ y s'', fixed g (State.answer realHooks (.sign (d j) [0] msg₁) s') = PMF.pure (y, s'') ∧ s''.runs.length = s'.runs.length + 1 ∧
        (∀ x ∈ s'.tags, x ∈ s''.tags) ∧ (j, waveDg D₀ [0] msg₁, (0 : Party (trio 1) → Vals)) ∈ s''.tags ∧ s''.attemptsSpent ≤ s'.attemptsSpent + 1 ∧
        (∀ i, i ≠ d j → i < s'.runs.length → s''.runs[i]? = s'.runs[i]?) ∧
        (∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ s''.runs[s'.runs.length]? = some (waveRun a (p j) [0] msg₁ (muAt g (p j) msg₁))) ∧
        s''.sessions = (key.keyNo, waveDg D₀ [0] msg₁, msg₁, Hop.eval g (digest hash (key.pk (g (Ora.a key.rho))) msg₁)) :: s'.sessions := by
    obtain ⟨a, ha, e₁, e₂, e₃, e₄⟩ := hat.loads j
    have hts : [0] ≠ [] ∧ [0].Pairwise (· < ·) ∧ (∀ τ ∈ [0], (p j).image τ ≠ none) ∧
        s'.attemptsSpent + (if a.transcript.task.IsSpender a.party then [0].length else 0) ≤ (trio 1).maxAttempts :=
      ⟨by simp, by simp, fun τ hτ => by obtain rfl := List.mem_singleton.1 hτ; rw [img]; nofun, by
        show _ ≤ 32; split_ifs <;> simp <;> omega⟩
    obtain ⟨y, s'', f, l, t, -, -, -, -, t', m, o, n⟩ := wave_step g s' (d j) a (hs.trans ha) (p j) e₄ [0] msg₁ hts
    refine ⟨y, s'', f, l, t, by have := t' (by rw [e₂, hold]; exact mem_univ _); rwa [e₁, e₂] at this, by rw [m]; split_ifs <;> simp, o,
      ⟨a, e₁, e₂, e₃, n⟩, ?_⟩
    rw [wave_adds (hs.trans ha) e₄ hts f, e₂, muAt, hat.pool, hA, hA₁]
  have lt (j) : d j < s.runs.length := by obtain ⟨a, ha, -⟩ := hat.loads j; exact (List.getElem?_eq_some_iff.1 ha).1
  have ne {i j} (h : i ≠ j) : d i ≠ d j := fun e => h (hat.inj e)
  have met : s.attemptsSpent = 0 := hat.met
  obtain ⟨y₁, sa, f₁, l₁, t₁, g₁, m₁, o₁, n₁, e₁⟩ := open' p₀ s rfl (by omega)
  obtain ⟨y₂, sb, f₂, l₂, t₂, g₂, m₂, o₂, n₂, e₂⟩ := open' p₁ sa (o₁ _ (ne (by decide)) (lt _)) (by omega)
  have at₂ : sb.runs[d p₂]? = s.runs[d p₂]? := (o₂ _ (ne (by decide)) (by have := lt p₂; omega)).trans (o₁ _ (ne (by decide)) (lt _))
  obtain ⟨y₃, sc, f₃, l₃, t₃, g₃, -, o₃, n₃, e₃⟩ := open' p₂ sb at₂ (by omega)
  have three (j : Party (trio 1)) : j = p₀ ∨ j = p₁ ∨ j = p₂ := by revert j; decide
  have tg (j) : (j, waveDg D₀ [0] msg₁, (0 : Party (trio 1) → Vals)) ∈ sc.tags := by
    rcases three j with rfl | rfl | rfl
    exacts [t₃ _ (t₂ _ g₁), t₃ _ g₂, g₃]
  obtain ⟨ys, sd, hp₂, hkeep, hx, ⟨ya, yb, sm, ey, pa, pb, ka, mid⟩, lb, cb, -, -, hsent⟩ := phase_replies at' hat' g own p D₀ msg₁ hold hgo w sc b s.runs.length (fun j => by
    have a₁ := lt p₁; have a₂ := lt p₂
    rcases three j with rfl | rfl | rfl
    · obtain ⟨a, h1, h2, h3, h4⟩ := n₁
      exact ⟨a, h1, h2, h3, ((o₃ s.runs.length (by omega) (by omega)).trans (o₂ _ (by omega) (by omega))).trans h4⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := n₂
      exact ⟨a, h1, h2, h3, by rw [show s.runs.length + (p₁ : ℕ) = sa.runs.length from l₁.symm, o₃ _ (by omega) (by omega), h4]⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := n₃
      exact ⟨a, h1, h2, h3, by rw [show s.runs.length + (p₂ : ℕ) = sb.runs.length from by show _ + 2 = _; omega, h4]⟩) tg
  have low (k : Fin (5 * 256)) : (K 0 (.nonce 0) k).2 = modq μ₁.1 k := by
    have := k.2
    refine (congrArg (·.2) (hn0 k (by omega))).trans ?_
    show ((flat μ₁ k : ℤ) : Fq) = _
    rw [flat, if_pos (by omega), nth_fin]; rfl
  have sum1 : modq (μ₁ + ρ₁).1 = modq μ₁.1 + modq ρ₁.1 := funext fun _ => Int.cast_add _ _
  have part : (fun i : Fin (5 * 256) => (through (trio 1).point (univ.erase p₂) (fun j => Keyed.zAt P.c (own j).2) 0 i).2) =
      modq μ₁.1 + scale P.c (modq s₁.1) := by
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (Ky 0 k).2 = _
      have := k.2
      rw [hK0]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    have zl : (fun j => Keyed.zAt P.c (own j).2) = fun j => curve 1 (fun m => Keyed.zAt P.c (K' m)) ((trio 1).point j) :=
      funext fun j => lin_keep (lin_signZs _ _) (zAt_reads _) (onc j)
    rw [zl, through_curve (trio_point_inj.mono (by simp)) (fun a _ => trio_point_le a) (by decide)]
    funext k
    rw [show curve 1 (fun m => Keyed.zAt P.c (K' m)) 0 = Keyed.zAt P.c (K' 0) by simp [curve, sum_range_succ], zAt_at, e, show (K' 0 (.nonce 0) k).2 = _ from low k]
    rfl
  have nonce : (fun i : Fin (5 * 256) => (through (trio 1).point (univ.erase p₂) (fun j => (own j).2 (.nonce 0)) 0 i).2) = modq μ₁.1 := by
    rw [funext fun j => onK j (.nonce 0) (by simp), through_curve (trio_point_inj.mono (by simp)) (fun a _ => trio_point_le a) (by decide)]
    funext k
    rw [show curve 1 (K · (.nonce 0)) 0 = K 0 (.nonce 0) by simp [curve, sum_range_succ]]; exact low k
  have p₃ : Path Task.plan g (w, (s, b)) _ (w, (sc, b)) := Path.append _ (Path.single g (after_mem g w s b _ _ _ f₁))
    (Path.append _ (Path.single g (after_mem g w sa b _ _ _ f₂)) (Path.single g (after_mem g w sb b _ _ _ f₃)))
  have dt : (waveDg D₀ [0] msg₁).task = tb key := ht
  have mate (i) := mate_runAt hsane hN' (hruns₀ i) dt (hsuf.trans (List.suffix_cons _ _))
  have f0 (n) : dy w (waveDg D₀ [0] msg₁) n = 0 := by
    refine Eq.trans (sum_congr (by rw [dt]) fun i _ => ?_) (hfields n)
    have long := log_long hsane hN' (hruns₀ i)
    rw [mate, Option.elim_some, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), Option.elim_some,
      told_runAt rfl rfl hsane hN' (hruns₀ i) htab rfl _ (List.getElem?_eq_getElem (by rw [List.length_reverse]; omega))]
  have more : PhaseMore p₂ g key w b s sa sb sc sd d D₀ msg₁ (fun j => Keyed.zAt P.c (own j).2)
      (assemble (key.pk A₁) wt P (modq (μ₁ + ρ₁).1 + offset P.k + scale P.c (modq s₁.1))) ys s₁ at' (fun j => (own j).2) P.c u P.k := by
    refine ⟨?_, fun j => (hat.loads j).imp fun a h => ⟨h.1, by rw [h.2.2.2.1], _, h.2.2.2.2, by rw [img]; nofun⟩, fun j => ?_, by rw [part, nonce],
      Pc ▸ Live.fine_weight, by rw [hA₁, hpk, ← Pc]; exact t1, ?_, ?_, fun y my => ?_,
      ya, yb, sm, ey, pa.1, pb.1, fun y my => ka.2.1 _ (by rw [e₃, e₂]; simp [my]), fun y my => ka.2.2.1 _ (recs_path' p₃ _ my), mid⟩
    · have tn : through (trio 1).point (univ.erase p₂) (fun j => (own j).2 (.nonce 0)) 0 = K 0 (.nonce 0) := by
        rw [funext fun j => onK j (.nonce 0) (by simp), through_curve (trio_point_inj.mono (by simp)) (fun a _ => trio_point_le a) (by decide)]
        simp [curve, sum_range_succ]
      have e : both (fun i => (K 0 (.nonce 0) i).2 + 0 + ((flat (rounded (tb key) u 0) i : ℤ) : Fq)) = (modq (μ₁ + ρ₁).1, modq (μ₁ + ρ₁).2) := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.2
        · show (K 0 (.nonce 0) i).2 + 0 + ((flat _ i : ℤ) : Fq) = ((μ₁.1 i + ρ₁.1 i : ℤ) : Fq)
          rw [hn0 i (by omega)]
          simp only [flat, if_pos (show i.val < 1280 by omega), nth_fin, add_zero, Int.cast_add]
          exact congrArg (_ + ·) (congrFun r1 i)
        · show (K 0 (.nonce 0) (1280 + i)).2 + 0 + ((flat _ (1280 + i) : ℤ) : Fq) = ((μ₁.2 i + ρ₁.2 i : ℤ) : Fq)
          rw [hn0 _ (by omega)]
          simp only [flat, if_neg (show ¬ 1280 + i.val < 1280 by omega), Nat.add_sub_cancel_left, nth_fin, add_zero, Int.cast_add]
          exact congrArg (_ + ·) (congrFun r2 i)
      simp only [tn, f0, ht, imageOf, e, hA₁]
      rw [show A₁.app (modq (μ₁ + ρ₁).1) + modq (μ₁ + ρ₁).2 = Common.image A₁ (μ₁ + ρ₁) from rfl, hwt, Picked, Up.fixed_bind,
        fixed_eval _ (noDraw_digest _ _), PMF.pure_bind, fixed_eval _ (noDraw_steer _ _ _ _), eval_steer]
      exact congrArg PMF.pure pick
    · obtain ⟨a, h1, h2, h0, -, h3, h4, b₁, b₂, b₃, b₄, b₅, b₆, h5, -, -, h6⟩ := hsent j
      refine ⟨a, h1, h2, by rw [h0], h3, h4, by simpa using congrArg List.length h5, ?_⟩
      rcases e : a.log with _ | ⟨y, l⟩ <;> rw [e] at h5
      · cases h5
      · exact ⟨y, rfl, by rw [show y.2 = b₆ from (List.cons.inj h5).1]; exact h6⟩
    · have := less [modq μ₁.1] (List.cons_ne_nil _ _) (.cons_cons _ (List.nil_sublist _))
      rw [List.sum_singleton] at this; rw [hA₁, nonce]; exact this
    · have := less [scale P.c (modq s₁.1)] (List.cons_ne_nil _ _) (.cons _ (.cons _ (.cons _ (.refl _))))
      rw [List.sum_singleton] at this; rw [hA₁]; exact this
    · obtain ⟨xs₀, hp₀⟩ := hpath
      rw [show sd.sessions = sc.sessions from waves_pathN (trio_ok 1) hp₂ (inv_reached (trio_ok 1) ⟨_, Path.append _ hp₀.1 p₃⟩), e₃, e₂, e₁,
        show s.sessions = [] from hwv] at my
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at my
      rw [my]
  refine ⟨g, key, s₁, Kr, w, b, s, sa, sb, sc, sd, d, D₀, msg₁, fun j => Keyed.zAt P.c (own j).2, u, P.k,
    assemble (key.pk A₁) wt P (modq (μ₁ + ρ₁).1 + offset P.k + scale P.c (modq s₁.1)), ys,
    ⟨hat.home, ⟨rng, by rw [hA₁]; exact hT⟩, hK0', tags, fun j v => ⟨fun m => (hfrom _ m).trans (hKy j), fun e => e ▸ hKy j ▸ (hkey j).2⟩⟩,
    fun e => by simpa [s₁] using congrFun e ⟨768, by norm_num⟩,
    ⟨hpath, ⟨cK, cM, _, _, hcut, hcs, (rid_suffix (ht.trans (by rfl)) hsuf (D_past_ne hN')).trans (adg ▸ arid)⟩, hwv, ht, fun j => (hat.loads j).imp fun a h => ⟨h.1, h.2.1, h.2.2.1, _, h.2.2.2.2⟩, fun τ m e => ?_,
    ⟨⟨_, f₁⟩, l₁, o₁ _ (ne (by decide)) (lt _), e₁⟩, ⟨⟨_, f₂⟩, l₂, at₂⟩, ⟨_, f₃⟩,
    ⟨hp₂.1, fun x m => let ⟨_, _, r, p, e⟩ := hx x m; ⟨_, r, p, e⟩⟩, fun j => hkeep.1 _ (tg j), fun j => ?_, fun j => ⟨_, mate j, κ', ?_, hu⟩, ?_,
    by rw [hA₁]; exact acc, by rw [hA₁]; exact others, ?_⟩, _, _, more⟩
  · have := hshort τ m (by rw [e]; exact ht)
    rw [e] at this; simp [waveDg] at this
  · obtain ⟨a, h1, h2, -, -, h3, h4, b₁, b₂, b₃, b₄, b₅, b₆, h5, -, -, h6⟩ := hsent j
    refine ⟨a, h1, h2, h3, h4, by simpa using congrArg List.length h5, ?_⟩
    rcases e : a.log with _ | ⟨y, l⟩ <;> rw [e] at h5
    · cases h5
    · exact ⟨y, rfl, by rw [show y.2 = b₆ from (List.cons.inj h5).1]; exact h6⟩
  · simp only [hn, runAt, (hn ▸ hbe).done j]; rfl
  · funext i
    rw [congrFun part i, f0, show (((rounded (tb key) u 0).1 i : ℤ) : Fq) = _ from congrFun r1 i]
    show (modq (μ₁ + ρ₁).1 + offset P.k + scale P.c (modq s₁.1)) i = _
    rw [sum1]; simp only [Pi.add_apply]; ring
  · rw [hA₁, part]
    have := less [modq μ₁.1, scale P.c (modq s₁.1)] (List.cons_ne_nil _ _) (.cons_cons _ (.cons _ (.cons _ (.refl _))))
    rwa [List.sum_cons, List.sum_singleton] at this
theorem phase_run : ∃ g key s c w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys,
    Shares g key s c s₀ ∧ s.1 ≠ 0 ∧ PhaseRun p₀ p₁ p₂ (tb key) g key w b s₀ s₁ s₂ s₃ s₄ e D₀ msg share x k σ ys :=
  let ⟨g, key, s, c, w, b, s₀, s₁, s₂, s₃, s₄, e, D₀, msg, share, x, k, σ, ys, h₁, h₂, h₃, _⟩ := phase_more 0 (by omega)
  ⟨g, key, s, c, w, b, s₀, s₁, s₂, s₃, s₄, e, D₀, msg, share, x, k, σ, ys, h₁, h₂, h₃⟩
end MoulinHelped.Witness.Across
