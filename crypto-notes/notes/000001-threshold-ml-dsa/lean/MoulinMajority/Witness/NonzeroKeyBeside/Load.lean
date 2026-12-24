import MoulinMajority.Witness.NonzeroKey.Run
import MoulinMajority.Witness.NonzeroKeyBeside.Key
/-! # The batch and its load beside corrupt parties -/
open Moulin.Engine MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness.Keyed.Beside
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof _root_.Common MoulinMajority.Witness.More
open MoulinMajority.Packed.Wit (PathW startsCN roundsCN round_passCN rounds_storedN)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem early_pathCN (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (hP : Pins) (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support)
    (ht : t.Ok) (hne : (hon t).Nonempty) {N : ℕ} (hN : 1 < N) (hcalm : CalmC t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ hon t, after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool) (s' : State G)
    (hs : ∀ j ∈ hon t, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #(hon t) ≤ G.maxRuns)
    (hcap : ∀ j ∈ hon t, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, ∀ i ∉ G.corrupt, b.own.1.named i = none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #(hon t))
    (he : Enters g t T δ r w₀.committed (N - 1) κ ((hon t).sort (· ≤ ·)) s₀ s') :
    ∃ xs w', PathW g (w₀, (s₀, b)) xs (w', (s', b)) ∧
      HalfC t T δ r (numberedC t w₀.runs.length) (N - 1) (hon t) w' ∧ w'.runs.length = w₀.runs.length + #(hon t) ∧
      w'.committed = passedAfter w₀.committed (rid₀ t T δ r) := by
  have hsort : ∀ j ∈ (hon t).sort (· ≤ ·), j ∈ hon t := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := startsCN g t T δ r hP hδ ht (s₀, b) hs ((hon t).sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hlen₁ : w₁.runs.length = w₀.runs.length + #(hon t) := by rw [hr₁]; simp
  have hw₁ : HalfC t T δ r (numberedC t w₀.runs.length) 0 ∅ w₁ := first_halfC t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  obtain ⟨xs₂, w₂, hp₂, hw₂, hl₂, hq₂⟩ := roundsCN g t T δ r hP hδ (numberedC t w₀.runs.length) (numberedC_inj t _) hne
    hcalm (s₀, b) (N - 1) 0 w₁ (by omega) hw₁
    (fun m _ hm j hj => by obtain ⟨m', k', h, -⟩ := hcalm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩)
    (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₃, w₃, hp₃, hw₃, hl₃, hq₃, -, ht₃⟩ := round_passCN g t T δ r hP hδ (numberedC t w₀.runs.length) (numberedC_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ b ((hon t).sort (· ≤ ·)) ∅ w₂ s₀ s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) (by simpa using hw₂)
    (fun h => absurd h (by omega)) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hpa₁]; exact he)
  refine ⟨_ ++ (xs₂ ++ xs₃), w₃, PathW.append g hp₁ (PathW.append g hp₂ hp₃), by simpa using hw₃, by rw [hl₃, hl₂, hlen₁], ?_⟩
  have hne' : ((hon t).sort (· ≤ ·)) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_sort] at this; exact hne.card_pos.ne' this
  rw [hq₃ hne', hq₂, hpa₁]

/-- What each party holds after the load. -/
def loaded (g : Oracles) (t : Task G) (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Moulin.Fp)) (x : Vals) : ReadyBatch :=
  ⟨key, g (Ora.a key.rho), fun k => (cut (2816, 0) x k).1, fun τ => (told τ).map fun x k =>
    ((D₀.reply 4).word (1536 * τ + k)).2 + Common.image (g (Ora.a key.rho)) (rounded t x 0) k⟩
theorem load_at (hG : G.Ok) (g : Oracles) {t : Task G} (ht : t.Ok) (all : t.parties = univ) (some' : (hon t).Nonempty) (card : t.f + 1 ≤ #t.parties)
    (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Moulin.Fp)) {own : Party G → OutputShares} {K : ℕ → Vals}
    (line : ∀ j, own j .key - own j .keyMask = curve t.f K (G.point j)) : LCalmX g t (hon t) own (fun j => batchQ t key D₀ told j) 2 ∧
      ∀ j, lq g t (hon t) own (fun j => batchQ t key D₀ told j) 2 j = .done (some (loaded g t key D₀ told (K 0))) := by
  set q := lq g t (hon t) own fun j => batchQ t key D₀ told j
  have inj : Set.InjOn G.point (t.parties : Set (Party G)) := (point_injOn hG t.committee).mono (coe_subset.2 ht.1)
  have le : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (point_le hG a).2
  have mem (j) : j ∈ t.parties := all ▸ mem_univ j
  choose F k hF sp bd hk using fun j => batchQ_shape t key D₀ told j
  have sh (j) : (F j).lists = true ∧ (F j).echo = t.parties := by
    obtain ⟨F', k', e, u⟩ : ∃ F' k', batchQ t key D₀ told j = .send F' k' ∧ F'.lists = true ∧ F'.echo = t.parties := ⟨_, _, rfl, rfl, rfl⟩
    cases e.symm.trans (hF j); exact u
  have h0 (j) : q 0 j = .send (F j) (k j) := lq_zero_of_fly g _ _ _ _ (hF j)
  obtain ⟨i, hi⟩ := some'
  have s0 : lateSpread (hon t) (q 0) := ⟨i, hi, _, _, h0 i, sp i⟩
  have got (j l) : lateGot t (hon t) own (q 0) j l = codeword t.f (cut (2816, 0) (curve t.f K (G.point l))) (G.point j) := by
    simp only [lateGot, if_pos s0, lateView, honest, formReply, decide_eq_true s0, if_true, h0 l, bd l, line l]
  choose c hc using fun j => fit_of_curve (s := t.parties) fun l _ => (got j l).trans (symbols_curve ..)
  choose k₂ e₂ hk₂ using fun j => spreadRest_fly t j (2816, 0) (c j) (loadTail t key (D₀.reply 4).word told)
  have h1 (j) : q 1 j = .send (listSent t j (2816, 0) (c j)) fun r l => some <$> k₂ j r l := by
    refine (lq_succ_of_fly g _ _ _ _ (h0 j)).trans ?_
    rw [hk j, fitted_some (hc j)]
    show (servedLog g (some <$> (spreadRest t j (2816, 0) 0 (c j) >>= loadTail t key (D₀.reply 4).word told))).2 = _
    rw [e₂]; rfl
  have ent (j) : ((listSent t j (2816, 0) (c j)).body (own j)).entry j = cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
      (codeword t.f (cut (2816, 0) (K 0)) (G.point j)) (curve t.f (fun _ => 0) (G.point j)) := by
    simp only [listSent, mem j, if_true, spread_own inj le (hc j) subset_rfl card _ K _ fun l _ => got j l, curve_zero_vals]
  have s1 : ¬ lateSpread (hon t) (q 1) := by rintro ⟨j, -, f, k, e, s⟩; cases (h1 j).symm.trans e; cases s
  obtain ⟨c₁, hc₁⟩ := fit_of_curve (x := G.point) (s := t.parties) fun j _ => (ent j).trans (by rw [symbols_eq, cat_curve])
  have e₁ := (spread_list inj le hc₁ subset_rfl card (2816, 0) _ _ fun j _ => ent j).1
  have got₁ (j) : lateGot t (hon t) own (q 1) j = fun l => ((listSent t l (2816, 0) (c l)).body (own l)).entry l := by
    funext l; simp only [lateGot, if_neg s1, lateView, honest, formReply, decide_eq_false s1, h1 l, mem l]; simp
  have h2 (j) : q 2 j = .done (some (loaded g t key D₀ told (K 0))) := by
    refine ((lq_succ_of_fly g _ _ _ _ (h1 j)).trans (by rw [hk₂, got₁, fitted_some hc₁]; rfl)).trans
      (congrArg (fun x : ℕ → Moulin.Fp => PartySteps.done (some { loaded g t key D₀ told (K 0) with maskedKey := x })) (funext fun n => ?_))
    refine (congrArg (fun v => (v n).1) e₁).trans ?_
    simp only [loaded, cut]; split_ifs <;> rfl
  have two {n} (u : n < 2) : n = 0 ∨ n = 1 := by omega
  refine ⟨⟨fun n u j _ => ?_, fun n u a _ b _ fa ka fb kb ea eb => ?_, fun n u a _ f' k' e b _ => ?_, fun n u j _ x k' e => ?_⟩, h2⟩
  · rcases two u with rfl | rfl
    exacts [⟨_, _, h0 j, (sh j).2 ▸ hon_union t, iff_of_true (sp j) s0⟩, ⟨_, _, h1 j, hon_union t, iff_of_false Bool.false_ne_true s1⟩]
  · rcases two u with rfl | rfl
    · cases (h0 a).symm.trans ea; cases (h0 b).symm.trans eb; exact (sh a).2.trans (sh b).2.symm
    · cases (h1 a).symm.trans ea; cases (h1 b).symm.trans eb; rfl
  · rcases two u with rfl | rfl
    · cases (h0 a).symm.trans e; rw [bd, got, ← line]; exact if_pos (mem b)
    · cases (h1 a).symm.trans e; exact (congrFun (got₁ b) a).symm
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · cases (h0 j).symm.trans e
    · cases (h1 j).symm.trans e
    · cases (h2 j).symm.trans e

theorem ready_beside (hG : G.Ok) {g : Oracles} {t₀ : Task G} {ρ : ℕ} (h₀ : t₀ = .keygen ρ) {s : Pair} {key : KeyInfo} {xs w st}
    (hp : PathW g Play.init xs (w, (st, false))) (hk : KeyAt g t₀ s key w st) {t : Task G} (htb : t = .batch univ key 4) (ht : t.Ok)
    (hh : hon t = hon t₀) (hne : (hon t).Nonempty) (card : t.f + 1 ≤ #t.parties) (room : #(hon t) + #(hon t) ≤ G.maxRuns) (cap : 0 < G.maxBatches)
    {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {n : ℕ} {κ : PrepResult G}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hn : 1 ≤ n)
    (calm : CalmC t T δ r (n + 1)) (done : ∀ j, after t j (L t T δ r (n + 1)) = .done κ)
    (h0 : ∀ j ∈ hon t, (r 0).nonces j = .inl (numberedC t #(hon t) j) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < #(hon t) + #(hon t))
    {M : ℕ → Vals} (hM : ∀ j, κ.out j (own' t T δ j) .keyMask = curve t.f M (G.point j)) :
    ∃ (ys : List (Move G)) (w' : World G) (s' : State G) (D₀ : Transcript G) (no : ℕ) (own : Party G → OutputShares) (c : ℕ → Vals),
      PathW g Play.init ys (w', (s', false)) ∧ c 0 = keyAndGram t.row s ∧ (∀ j ∈ hon t, (j, key, curve t.f c (G.point j)) ∈ s'.stored) ∧
      (∀ j ∈ hon t, (j, key) ∈ s'.reports) ∧ (∀ j, own j .key = curve t.f c (G.point j) ∧ ∀ x, x ≠ .key → x ≠ .pad → own j x = κ.out j (own' t T δ j) x) ∧
      D₀.task = t ∧ (D t T δ r (n + 1)).past <:+ D₀.past ∧ (∀ j ∈ hon t, runAt t T δ r (n + 1) j ∈ w'.runs) ∧
      w'.tables.lookup (rid₀ t T δ r) = some T ∧ (w'.committed.map (·.1))[no]? = some (rid₀ t T δ r) ∧
      ∀ j ∈ hon t, LoadsAt s' (numberedC t st.runs.length) (fun j => (no, own j))
        (fun _ => loaded g t key (D t T δ r (n + 1)) κ.revealed (c 0 - M 0)) D₀ j := by
  obtain ⟨c, hc0, hin, hall⟩ := hk.line
  have hf : t₀.f = t.f := by rw [htb]; exact congrArg G.f hk.home.symm
  have hrow : t₀.row = t.row := by rw [htb]; exact congrArg (fun x => (G.params x).row) hk.home.symm
  rw [hf] at hin hall
  rw [hrow] at hc0
  rw [← hh] at hin
  obtain ⟨i₀, hi₀⟩ := id hne
  subst htb
  set t : Task G := .batch univ key 4 with htb
  have hsh : ∀ j ∈ hon t, st.share t j = some (curve t.f c (G.point j)) := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin j hj, by simp⟩ : (st.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have h1 := List.find?_some hy
    simp only [decide_eq_true_eq] at h1
    simp only [State.share, t, Task.parties, mem_univ, if_true, hy, Option.map_some, hall y (List.mem_of_find?_eq_some hy), h1.1]
  let own (j) : OutputShares := update (entryAt t T δ r w.committed n j κ).out .key (curve t.f c (G.point j))
  have keep : ∀ j ∈ hon t, keepB T δ r univ key 4 w.committed n (fun _ => κ) st j = own j := fun j hj => by
    rw [keepB, show st.share (.batch univ key { attempts := 4 }) j = _ from hsh j hj]; rfl
  have field (j x) (h1 : x ≠ Output.key) (h2 : x ≠ Output.pad) : own j x = κ.out j (own' t T δ j) x := by
    simp only [own, entryAt, own_ge_twoC t T δ r hT (show 2 ≤ n + 1 by omega) j, passed_zero hk.passed]
    simp [h1, h2]
  have hcount : w.runs.length = #(hon t) := by rw [hk.count, hh]
  obtain ⟨ys, w₂, hp₂, hw₂, -, hpass⟩ := early_pathCN g t T δ r pins hδ ht hne (N := n + 1) (by omega) calm (fun _ => κ) (fun j _ => done j) w st false _
    (fun j hj => by show (st.share t j).isSome = true; rw [hsh j hj]; rfl) (by rw [hcount]; exact room)
    (fun j _ _ => by rw [List.countP_eq_zero.2 fun a ha => by simp [hk.runs a ha, h₀, t, Task.cap]]; exact cap) hk.named
    (lookup_none _ _ fun q hq hqe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp.1 q.1 (List.mem_map_of_mem hq)
      rw [hqe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [rid₀, hk.runs a ha, h₀, t] at this)
    (by rw [hcount]; exact h0) (enters_batch g T δ r univ key 4 w.committed n (fun _ => κ) st (fun _ => rfl) ((hon t).sort (· ≤ ·)) st rfl)
  obtain ⟨hr1, -, hruns1, -, hnew1⟩ := enterAll_facts T δ r univ key 4 w.committed n (fun _ => κ) st ((hon t).sort (· ≤ ·)) st rfl
  obtain ⟨lc, ends⟩ := load_at hG g ht rfl hne card key (D t T δ r (n + 1)) κ.revealed (own := own) (K := fun m => c m - M m) fun j => by
    rw [field j .keyMask nofun nofun, hM, show own j .key = _ from update_self .., curve_less]
  have hdg (j) : (entryAt t T δ r w.committed n j κ).transcript = D t T δ r (n + 1) := rfl
  have hq0 (j) : lq g t (hon t) own (fun j => batchQ t key (D t T δ r (n + 1)) κ.revealed j) 0 j = batchQ t key (D t T δ r (n + 1)) κ.revealed j ∧
      (lateAt g t (hon t) own (fun j => batchQ t key (D t T δ r (n + 1)) κ.revealed j) 0 j).1 = [] := by
    obtain ⟨f, k, hf, -⟩ := batchQ_fly t key (D t T δ r (n + 1)) κ.revealed j
    simp only [lq, lateAt, hf]; exact ⟨rfl, rfl⟩
  let no := (entryAt t T δ r w.committed n i₀ κ).runNo
  have hs0 : LHalf g t (hon t) own (fun _ => no) (D t T δ r (n + 1)) (fun j => batchQ t key (D t T δ r (n + 1)) κ.revealed j)
      (numberedC t st.runs.length) 0 ∅ (enterAll T δ r univ key 4 w.committed n (fun _ => κ) st ((hon t).sort (· ≤ ·)) st) := by
    refine ⟨fun j hj => ?_, fun i hi m hm f k hf hie => ?_, fun i _ m hm key' sh h => ?_, fun i _ m hm key' h => ?_⟩
    · simp only [notMem_empty, if_false, numberedC]
      rw [hruns1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_idxOf ((mem_sort _).2 hj)]
      simp only [Option.map_some, lrun, (hq0 j).1, keep j hj]; rfl
    all_goals simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    · rw [(hq0 i).1] at hf
      apply hnew1 i ((mem_sort _).2 hi)
      rw [keep i hi]
      simp only [batchTags, show (entryAt (.batch univ key { attempts := 4 }) T δ r w.committed n i κ).transcript = _ from hdg i,
        show batchQ (.batch univ key { attempts := 4 }) key (D t T δ r (n + 1)) κ.revealed i = _ from hf, if_pos hie]
      exact List.mem_singleton_self _
    · rw [(hq0 i).2] at h; simp at h
    · rw [(hq0 i).2] at h; simp at h
  obtain ⟨zs, sF, hp₃, hsF, -⟩ := rounds_storedN g t (hon t) own (fun _ => no) (D t T δ r (n + 1)) _ _ (numberedC t st.runs.length)
    (numberedC_inj t _) lc w₂ false 2 0 _ le_rfl hs0 fun x hx => .inl hx
  have hpath := PathW.append g hp₂ hp₃
  refine ⟨_, w₂, sF, Dl g t (hon t) own (D t T δ r (n + 1)) (fun j => batchQ t key (D t T δ r (n + 1)) κ.revealed j) 2, no, own, c,
    PathW.append g hp hpath, hc0, fun j hj => recs_path g hpath.1 _ (hin j hj), fun j hj => reports_path hpath.1 _ (hk.reports j (hh ▸ hj)),
    fun j => ⟨update_self .., field j⟩, by rw [Dl_t]; rfl, Dl_suffix g _ _ _ _ _ 2, fun j hj => ?_, hw₂.table (.inr hne), ?_, fun j hj => ?_⟩
  · exact List.mem_of_getElem? (by simpa [hj] using hw₂.runs j hj)
  · rw [hpass]
    refine List.getElem?_idxOf ?_
    unfold passedAfter; split_ifs with h
    exacts [lookup_isSome_iff.1 h, by simp]
  · have hr := hsF.runs j hj
    simp only [notMem_empty, if_false, zero_add] at hr
    obtain ⟨hseat, hown, hdgl⟩ := lrun_seat g t (hon t) own (fun _ => no) (D t T δ r (n + 1)) (fun j => batchQ t key (D t T δ r (n + 1)) κ.revealed j) 2 j
    exact ⟨_, hr, hseat, hdgl, hown, by simp only [lrun, ends j, settleRun]; rfl⟩
end MoulinMajority.Witness.Keyed.Beside
