import MoulinHelped.Witness.Correct.Full
import MoulinHelped.Witness.Packed.KeyN
import MoulinHelped.Witness.PackedCoordinator.Starts
import MoulinHelped.Witness.PhaseBesideCoordinator.Early
import MoulinHelped.Witness.PhaseBesideCoordinator.Lie
import MoulinHelped.Witness.Spec.PhaseBesideCoordinator
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common MoulinHelped.Packed.CoordinatorWitness
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk Under)
open MoulinHelped.Packed.CoordinatorWitness.Run (cat_symbols)

section
variable {G : Setup} (hG : G.Ok) (g : Oracles) {t : Task G} (ht : t.Ok) (all : t.parties = univ) (some' : (hon t).Nonempty) (card : t.f + 1 ≤ #t.parties) (key : KeyInfo) (D₀ : Transcript G)
  (told : ℕ → Option (ℕ → Moulin.Fp)) {own : Party G → OutputShares} {K : ℕ → Vals}
  (line : ∀ j, cut (2816, 0) (own j .key - own j .keyMask) = cut (2816, 0) (curve t.f K (G.point j)))
include hG ht all some' card line
theorem load_values : let q := lq g t (hon t) own fun j => batchQ t key D₀ told j
    ∃ (F : Party G → Outgoing G OutputShares) (k : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (F' : Party G → Outgoing G OutputShares)
      (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (p : Party G → ReadyBatch) (c₀ c₁ : ℕ → Vals),
      LCalmX g t (hon t) own (fun j => batchQ t key D₀ told j) 2 ∧ lateSpread (hon t) (q 0) ∧ ¬ lateSpread (hon t) (q 1) ∧
      fit G.point t.parties t.f (fun j => ((F j).body (own j)).toCoordinator) = some c₀ ∧ fit G.point t.parties t.f (fun j => ((F' j).body (own j)).entry j) = some c₁ ∧
      ∀ j, q 0 j = .send (F j) (k j) ∧ (F j).spread = true ∧ (F j).lists = true ∧ (F j).echo = t.parties ∧ q 1 j = .send (F' j) (k' j) ∧ (F' j).spread = false ∧
        (F' j).echo = t.parties ∧ ((F' j).body (own j)).entry j = codeword t.f (c₀ 0) (G.point j) ∧ q 2 j = .done (some (p j)) ∧
        ∀ τ, (told τ).isSome → (p j).image τ ≠ none := by
  intro q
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
  have tl (j) : ((F j).body (own j)).toCoordinator = curve t.f (fun n => cut (2816, 0) (K n)) (G.point j) := by
    rw [bd]; exact (line j).trans (map_curve (cutL (2816, 0)) _ K _)
  obtain ⟨c₀, hc₀⟩ := fit_of_curve (s := t.parties) fun j _ => tl j
  have z₀ : c₀ 0 = cut (2816, 0) (K 0) := fit_unique inj le card hc₀ (fun j _ => tl j) 0 (Nat.zero_le _)
  have got (j l) : lateGot t (hon t) own (q 0) j l = codeword t.f (cut (2816, 0) (curve t.f K (G.point l))) (G.point j) := by
    simp only [lateGot, if_pos s0, lateView, honest, formReply, decide_eq_true s0, if_true, h0 l, bd l, line l]
  choose c hc using fun j => fit_of_curve (s := t.parties) fun l _ => (got j l).trans (symbols_curve ..)
  choose k₂ e₂ hk₂ using fun j => spreadRest_fly t j (2816, 0) (c j) (loadTail t key (D₀.reply 4).word told)
  have h1 (j) : q 1 j = .send (listSent t j (2816, 0) (c j)) fun r l => some <$> k₂ j r l := by
    refine (lq_succ_of_fly g _ _ _ _ (h0 j)).trans ?_
    rw [hk j, fitted_some (hc j)]
    show (servedLog g (some <$> (spreadRest t j (2816, 0) 0 (c j) >>= loadTail t key (D₀.reply 4).word told))).2 = _
    rw [e₂]; rfl
  have ent (j) : ((listSent t j (2816, 0) (c j)).body (own j)).entry j = codeword t.f (c₀ 0) (G.point j) := by
    simp only [listSent, mem j, if_true, spread_own inj le (hc j) subset_rfl card _ K _ fun l _ => got j l, z₀]; exact cat_symbols _ _ _
  have s1 : ¬ lateSpread (hon t) (q 1) := by rintro ⟨j, -, f, k, e, s⟩; cases (h1 j).symm.trans e; cases s
  obtain ⟨c₁, hc₁⟩ := fit_of_curve (s := t.parties) (c := groups t.f (c₀ 0)) fun j _ => ent j
  have got₁ (j) : lateGot t (hon t) own (q 1) j = fun l => ((listSent t l (2816, 0) (c l)).body (own l)).entry l := by
    funext l; simp only [lateGot, if_neg s1, lateView, honest, formReply, decide_eq_false s1, h1 l, mem l]; simp
  have h2 (j) : ∃ p, q 2 j = .done (some p) ∧ ∀ τ, (told τ).isSome → p.image τ ≠ none := by
    refine ⟨_, (lq_succ_of_fly g _ _ _ _ (h1 j)).trans (by rw [hk₂, got₁, fitted_some hc₁]; rfl), fun τ u => ?_⟩
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 u
    simp [e]
  choose p hp using h2
  have two {n} (u : n < 2) : n = 0 ∨ n = 1 := by omega
  refine ⟨F, k, _, _, p, c₀, c₁, ⟨fun n u j _ => ?_, fun n u a _ b _ fa ka fb kb ea eb => ?_, fun n u a _ f' k' e b _ => ?_, fun n u j _ x k' e => ?_⟩,
    s0, s1, hc₀, hc₁, fun j => ⟨h0 j, sp j, (sh j).1, (sh j).2, h1 j, rfl, rfl, ent j, hp j⟩⟩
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
    · cases (hp j).1.symm.trans e
end
theorem cut_cut (n : ℕ × ℕ) (x : Vals) : cut n (cut n x) = cut n x := by funext i; simp only [cut]; split_ifs <;> rfl
set_option maxHeartbeats 800000 in
theorem blames : Blames := by
  set g : Oracles := Chain.table
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task four, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact four_on0
  have hok₀ : t₀.Ok := by
    rw [ht₀]
    exact ⟨subset_rfl, ⟨seat0, show seat0 ∈ four.members 0 from four_on0 ▸ mem_univ _⟩, by show 4 ≤ #(four.members 0); rw [four_on0]; decide, trivial⟩
  obtain ⟨T₀, hT₀⟩ := key_table four_ok t₀ hok₀ (by rw [ht₀]; rfl) δ (by rw [ht₀]; rfl)
  obtain ⟨xs₀, n₀, key, w, s, hp, hk⟩ := Wit.keyN_at four_ok t₀ ht₀ hok₀ (card_pos.1 (by rw [four_hon hall₀]; norm_num))
    (by rw [four_hon hall₀]; decide) (by decide) hδ hT₀
  have hkey : key.committee = 0 := by rw [hk.home, ht₀]; rfl
  have hruns : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 := fun a ha => by
    obtain ⟨j, -, rfl⟩ := run_of_mem hk.half hk.count ha
    rw [runAt_dg]; exact ht₀
  let t : Task four := .batch univ key sz4
  have hh : hon t = hon t₀ := by rw [hon, hon, hall₀]; rfl
  have ne : (hon t).Nonempty := card_pos.1 (by rw [four_hon rfl]; norm_num)
  have hf : ∀ t : Task four, t.f = 1 := fun _ => four_f _
  have hok : t.Ok := ⟨by show univ ⊆ four.members key.committee; rw [hkey, four_on0], ⟨seat0, mem_univ _⟩,
    ⟨by show four.minBatch key.committee ≤ _; rw [hkey]; decide, by show _ = four.threshold key.committee; rw [hkey]; rfl, by show ∀ x ∈ ({1, 2, 3, 4} : Finset ℕ), _; decide⟩, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨u, -, hin, hon'⟩ := hk.line
  have hsh : ∀ j ∈ hon t, s.share t j = some (curve t.f u (four.point j)) := fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin j (hh ▸ hj), by simp⟩ : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have h1 := List.find?_some hy
    simp only [decide_eq_true_eq] at h1
    simp only [State.share, t, Task.parties, mem_univ, if_true, hy, Option.map_some, (hon' y (List.mem_of_find?_eq_some hy)).2, h1.1, hf]
  obtain ⟨T, r, N, κ, hF, live, hline⟩ := follows_live four_ok g hok rfl rfl ne hδ (More.slot t w.runs.length)
  obtain ⟨E, hE⟩ := hline fun m => cut (2944, 1280) (u m)
  have long := (Later.stage_length ((member_done (t := t) rfl).1 ((hF (fun k => saying key fun j => .sent (sentAfter t T δ r (k - 2) j))
    fun _ _ => ⟨rfl, rfl, rfl, rfl⟩).done seat0))).2 rfl
  rw [List.length_map, L_length] at long
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let D₀ := D t T δ r (n + 1)
  let own (j) : OutputShares := if j ∈ hon t then keepB T δ r univ key sz4 w.committed n (fun _ => κ) s j else Pi.single .key (curve t.f E (four.point j))
  have P0 : ∀ y ∈ w.committed, y.2 = 0 := fun y hy => by rw [hk.passed, List.mem_singleton] at hy; rw [hy]
  have apart := (hF (fun k => saying key fun j => .sent (sentAfter t T δ r (k - 2) j)) fun _ _ => ⟨rfl, rfl, rfl, rfl⟩).apart
  obtain ⟨F, k, F', k', p, c₀, c₁, calm, s0, s1, hc₀, hc₁, v⟩ := load_values four_ok g hok rfl ne (by rw [hf]; exact (by decide : 1 + 1 ≤ #(univ : Finset (Fin 4)))) key D₀ κ.revealed (own := own) (K := E) fun j => by
    simp only [own]
    split_ifs with hj
    · rw [← hE j hj, cut_cut]
      simp only [keepB, entryAt, passed_zero P0, t]
      simp [show s.share (.batch univ key sz4) j = _ from hsh j hj, cut_line]
      erw [own_ge_twoC t T δ r apart (show 2 ≤ n + 1 by omega) j]
    · simp
  let A : ℕ → CorruptReply four := fun e => { saying key (if e < n + 3 then fun j => .sent (sentAfter t T δ r (e - 2) j)
    else if e = n + 3 then fun j => .sent ((F j).body (own j)) else if e = n + 4 then fun j => .sent ((F' j).body (own j))
    else if e = n + 7 then fun _ => .disclosed 0 0 else fun _ => .quiet) with request := some ([0], []) }
  have Fo := hF A fun e he => ⟨rfl, rfl, rfl, by simp only [A, saying, if_pos (show e + 2 < n + 3 by omega)]; rfl⟩
  let xs := xs₀.filter fun x => !StartsBatch x
  have hpath : Path Task.plan g Play.init xs (w, (s, false)) := path_filter hp.1 fun b hb S key K e => by rw [hruns b hb] at e; cases e
  obtain ⟨h₁, v₁, c', m₁, w₁, g₁, ⟨st, fl⟩, hc', half₁, ps₁⟩ := Fo.early2 xs seat0 w s rfl
    (fun j hj => by show (s.share t j).isSome = true; rw [hsh j hj]; rfl) (by rw [hk.count, four_hon hall₀]; decide)
    (by rw [List.countP_eq_zero.2 fun a ha => by simp [hruns a ha, t, Task.cap]]; exact Nat.one_pos) hk.half.named
    (lookup_none_of fun p hp' hpe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp.1 p.1 (List.mem_map_of_mem hp')
      rw [hpe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [rid₀, hruns a ha, t] at this) {}
  obtain ⟨y₂, a₂, m₂, w₂, s₂, g₂, C₂, H₂, rp₂, mt₂, lh₂⟩ := gather_enterC own xs A (n + 2) rfl rfl hδ hc' (n := n) (by omega) Fo.calm Fo.done half₁ s
    st.view m₁ fun j hj => by rw [ps₁]; exact if_pos hj
  have split (j) : j ∈ four.corrupt ∨ j ∈ hon t := (mem_union.1 (hon_union t (mem_univ j))).symm
  have said (e) : (A e).said = if e < n + 3 then fun j => .sent (sentAfter t T δ r (e - 2) j) else if e = n + 3 then fun j => .sent ((F j).body (own j))
      else if e = n + 4 then fun j => .sent ((F' j).body (own j)) else if e = n + 7 then fun _ => .disclosed 0 0 else fun _ => .quiet := rfl
  have word₀ : h₁.rounds[3]?.elim 0 (·.2.broadcast.word) = (D₀.reply 4).word := by
    obtain ⟨y, a, b⟩ := fl 3 (by omega)
    have e := replies_get t (own' t T δ) r (show 3 < n + 1 by omega)
    simp only [Option.mem_def.1 a, Option.elim_some, b, D₀, Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
  have keeps : ∀ j : Party four, j ∈ t.signers := by show ∀ j : Party four, j ∈ (Task.batch univ ⟨0, 0, 0, 0, 0⟩ sz4 : Task four).signers; decide
  have un : (univ : Finset (Party four)) ≠ ∅ := (univ_nonempty_iff.2 ⟨seat0⟩).ne_empty
  have onw {i f k} (e : lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i seat0 = .send f k) (u : i < 2) {y} (h : y = (servedW g (k
      (lateView t (hon t) own (lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i)).broadcast
      (lateGot t (hon t) own (lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) i) seat0))).2) :
      y = lq g t (hon t) own (fun j => batchQ t key D₀ κ.revealed j) (i + 1) seat0 := by
    have e' := lq_succ_of_fly g t _ own _ e
    rw [h, served_log _ fun x k' c => ?_, e']
    rw [← e'] at c
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · cases (v seat0).2.2.2.2.1.symm.trans c
    · cases (v seat0).2.2.2.2.2.2.2.2.1.symm.trans c
  obtain ⟨_, m₃, _, g₃, c₃, s₃, rfl, rfl, hc₃, lh₃, rp₃, mt₃⟩ : Can g (More.listed xs A) (coordAfterCommit t seat0 univ (openMaskedKey t seat0 key (D₀.reply 4).word κ.revealed) v₁
      (fun j => move (.reply (c' j) v₁.broadcast (v₁.priv j))) true false c' none) m₁ ((n + 3 : ℕ), (w₁, s)) fun y σ => ∃ c s', y = .inr (some (p seat0), c) ∧
        σ = ((n + 6 : ℕ), (w₂, s')) ∧ (∀ j ∈ hon t, c j = More.slot t s.runs.length j) ∧ LHalf g t (hon t) own (fun j => (entryAt t T δ r w₁.committed n j κ).runNo) D₀
          (fun j => batchQ t key D₀ κ.revealed j) (More.slot t s.runs.length) 2 ∅ s' ∧ s₂.reports ⊆ s'.reports ∧ s'.attemptsSpent = s₂.attemptsSpent := by
    refine late_stepC (φ := some) (H := hon t) t seat0 ⟨rfl, rfl⟩ ((congrArg Prod.snd (served_map _ _)).symm.trans rfl) (fun j => (v j).1)
      (fun j => (split j).elim (fun c => (C₂ j c).trans (by rw [said, if_neg (by omega), if_pos rfl])) fun c => (H₂ j c).1.1 _ _ (v j).1)
      (iff_of_true (v _).2.1 s0) ((v _).2.2.2.1 ▸ un) g₂ (fun _ => (if_pos (v seat0).2.1).symm) nofun ((if_pos (v seat0).2.2.1).trans hc₀) fun p₁ v₂ e₁ u₁ => ?_
    rw [if_pos (v seat0).2.1, if_pos rfl]
    obtain ⟨y₃, a₃, m₃, s₃, g₃, lh₃, C₃, H₃, rp₃, mt₃⟩ := gather_nextC t own _ D₀ _ xs A (n + 3) rfl (slot_inj t _) (by omega : 0 < 2) calm lh₂ e₁
      (c := fun j => (a₂ j).2) (fun j hj => (H₂ j hj).2) w₂ m₂
    obtain ⟨G₁, hG₁⟩ : ∃ G₁, (if (F' seat0).lists then fit four.point t.parties t.f (fun j => ((F' j).body (own j)).entry j) else some 0) = some G₁ := by
      split_ifs; exacts [⟨_, hc₁⟩, ⟨_, rfl⟩]
    refine late_stepC (φ := some) (H := hon t) t seat0 ⟨rfl, rfl⟩ (onw (v _).1 (by omega) u₁) (fun j => (v j).2.2.2.2.1)
      (fun j => (split j).elim (fun c => (C₃ j c).trans (by rw [said, if_neg (by omega), if_neg (by omega), if_pos rfl])) fun c => (H₃ j c).1 _ _ (v j).2.2.2.2.1)
      (iff_of_false (by simp [(v seat0).2.2.2.2.2.1]) s1) ((v _).2.2.2.2.2.2.1 ▸ un) g₃ (fun _ => (if_neg (by simp [(v seat0).2.2.2.2.2.1])).symm)
      (fun d hd j => by cases hd; exact (v j).2.2.2.2.2.2.2.1) hG₁ fun p₂ v₃ e₂ u₂ => ?_
    obtain ⟨y₄, a₄, m₄, s₄, g₄, lh₄, C₄, H₄, rp₄, mt₄⟩ := gather_nextC t own _ D₀ _ xs A (n + 4) rfl (slot_inj t _) (by omega : 1 < 2) calm lh₃ e₂
      (c := fun j => (a₂ j).2) (fun j hj => (H₂ j hj).2) w₂ m₃
    refine late_served _ seat0 p₂ ?_
    obtain ⟨p', e', h'⟩ := map_done ((onw (v _).2.2.2.2.1 (by omega) u₂).trans (v _).2.2.2.2.2.2.2.2.1)
    cases h'
    refine ⟨_, m₄, _, e' ▸ Run.late_done _ seat0 _ g₄ (fun j _ i' => ?_) fun j u => ((mem_sdiff.1 u).2 (keeps j)).elim, _, s₄, rfl, rfl, fun j hj => (H₂ j hj).2, lh₄,
      fun _ u => rp₄ (rp₃ u), mt₄.trans mt₃⟩
    rcases split j with c | c
    · rw [C₄ j c, said, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; nofun
    · exact (H₄ j c).2 _ (v j).2.2.2.2.2.2.2.2.1 i'
  obtain ⟨y₅, a₅, m₅, s₅, g₅, C₅, H₅, rp₅, opened⟩ := gather_openC (g := g) t (Dl g t (hon t) own D₀ (fun j => batchQ t key D₀ κ.revealed j) 2) xs A (n + 6) rfl rfl
    (p := p) (c := c₃) (fun a ha b hb e => slot_inj t _ ha hb (by rwa [← hc₃ a ha, ← hc₃ b hb])) [] w₂ s₃
    (by rw [mt₃, mt₂, show s.attemptsSpent = 0 from Wit.PathW.met _ hp]; decide) (fun j => (v j).2.2.2.2.2.2.2.2.2 0 live) (fun j hj => by
      obtain ⟨a, -, c⟩ := lrun_seat g t (hon t) own (fun j => (entryAt t T δ r w₁.committed n j κ).runNo) D₀ (fun j => batchQ t key D₀ κ.revealed j) 2 j
      refine ⟨_, hc₃ j hj ▸ lh₃.runs j hj, a, c, ?_⟩
      rw [lrun, (v j).2.2.2.2.2.2.2.2.1]; rfl) {} m₃
  have w0 (j) (c : j ∈ four.corrupt) : y₅ j = .disclosed 0 0 := by rw [C₅ j c, said, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have lst : t.sortedParties = seats4 := Fin.sort_univ _
  have nm (due : Response four → Prop) (a : ∀ b, due (.sent b)) (b : ¬ due (.disclosed 0 0)) : (sortMessages t y₅ due univ).blamed = [seat0] := by
    rw [show [seat0] = seats4.filter fun j => decide (j.val = 0) by decide, sortMessages, lst]
    refine List.filter_congr fun j _ => ?_
    rcases split j with c | c
    · simp [w0 j c, b, (four_C j).1 c]
    · obtain ⟨b', e⟩ := H₅ j c; simp [e, a, mt (four_C j).2 (mem_sdiff.1 c).2]
  obtain ⟨_, m₆, _, g₆, x, rfl, rfl, xn, xp, xs', xm⟩ : Can g (More.listed xs A) (coordAfterCommit t seat0 univ (signing t seat0 (p seat0) [0] []) {}
      (fun j => move (.online (.sign (c₃ j) [0] []))) true true c₃ none) m₃ ((n + 7 : ℕ), (w₂, s₃)) fun y σ => ∃ x, y = .inl x ∧ σ = ((n + 8 : ℕ), (w₂, s₅)) ∧
        x.blamed = [seat0] ∧ x.disputes = [] ∧ x.silent = [] ∧ x.misfit = none := by
    refine late_served t seat0 _ ?_
    obtain ⟨k₀, hq, hk₀⟩ := signing_start t seat0 (p seat0) [0] []
    obtain ⟨f₀, k₁, e₀, -⟩ := hk₀ (muAt g (p seat0) [])
    obtain ⟨k₂, e, -⟩ := map_fly (φ := fun _ : Unit => (none : Option ReadyBatch)) (p := (servedW g (signing t seat0 (p seat0) [0] [])).2)
      ((congrArg Prod.snd (served_map _ _)).symm.trans (by rw [hq, servedW]; erw [e₀]; rfl))
    rw [e, coordAfterCommit]
    refine ⟨.inl (sortMessages t y₅ ?dd univ), m₅, _, g₅.bind ?gg, _, rfl, rfl, nm _ ?n1 ?n2, List.filterMap_eq_nil_iff.2 fun j _ => ?n3,
      List.filter_eq_nil_iff.2 fun j _ => ?n4, rfl⟩
    case gg =>
      dsimp only
      rw [if_pos (.inl (by rw [nm _ (fun _ => rfl) (by simp)]; simp))]
      exact Goes.pure _ _ _
    case n1 => exact fun _ => rfl
    case n2 => simp
    all_goals rcases split j with c | c; simp [w0 j c]; obtain ⟨b', e⟩ := H₅ j c; simp [e]
  have b₁ : More.Goes g (More.listed xs A) (batch seats4 seat0 key sz4 1) {} ((2 : ℕ), (w, s)) (some x, false) m₆ ((n + 8 : ℕ), (w₂, s₅)) := by
    unfold batch
    rw [seats4_all]
    refine g₁.bind ?_
    dsimp only
    rw [st.last, if_pos (show (Task.batch univ key sz4 : Task four).slots = 0 from rfl), word₀]
    refine g₃.bind ?_
    simp only [signingSessions]
    refine (Goes.hear xs A _ _ (n + 5) _).bind ?_
    rw [show (A (n + 5 + 1)).request = some ([0], []) from rfl, Option.filter_some, if_pos (by simpa using (v seat0).2.2.2.2.2.2.2.2.2 0 live)]
    exact g₆.bind (Goes.pure _ _ _)
  obtain ⟨names, pairs, silent, misfit⟩ := x
  cases xn; cases xp; cases xs'; cases xm
  let P : Selector four := Selector.note 0 { allowed := seats4 } seats4 { blamed := [seat0] }
  have eP : P = { allowed := seats4, blamed := [seat0], failed := true } := by simp [P, Selector.note]
  have l₂ : More.Goes g (More.listed xs A) (lifetime key 4 1 P) m₆ ((n + 8 : ℕ), (w₂, s₅)) (P, []) m₆ ((n + 9 : ℕ), (w₂, s₅)) := by
    rw [lifetime]
    refine (Goes.hear xs A _ _ (n + 7) _).bind ?_
    have := Ablation.Judge.pickNone four 0 P (A (n + 7 + 1)).search (by rw [eP]) (by rw [eP]) (by rw [eP]) (by rw [eP, four_on0]; decide)
    rw [hkey]
    split
    · rename_i e; rw [e] at this; cases this
    · exact Goes.pure _ _ _
  have hU : More.Goes g (More.listed xs A) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 2 {})) {}
      ((0 : ℕ), GameState.init) (key, P, [(seats4, { blamed := [seat0] })]) m₆ ((n + 9 : ℕ), (w₂, s₅)) := by
    refine (Goes.hear0 xs A {} (path_walk _ hpath rfl).2).bind (Goes.bind ?_ (Goes.pure _ _ _))
    show More.Goes g _ (lifetime key 4 (1 + 1) {}) _ _ _ _ _
    rw [lifetime]
    refine (Goes.hear xs A _ _ 0 _).bind ?_
    rw [hkey, pick_four, show seats4 = seat0 :: seats4.tail from rfl]
    simp only [chosen_four]
    exact Goes.bind b₁ (Goes.bind l₂ (Goes.pure _ _ _))
  have hW : Walk g (((More.listed xs A).withCoordinator 2 ()).serve (host (μR (G := four))) GameState.init)
      ((key, P, [(seats4, { blamed := [seat0] })], m₆.missed), (w₂, s₅)) := by
    have ha := walk_nest (More.listed xs A) _ _ _ _ _ _ _ hU
    unfold Cheaters.withCoordinator
    exact Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha
  obtain ⟨j₀, hj₀⟩ := hk.holds.1
  refine ⟨four, More.listed xs A, 2, g, _, _, seats4, _, four_ok, noStarts_listed (filter_starts xs₀), fun x s => ?_,
    ⟨Chain.table_mem, hW, j₀, rp₅ ▸ rp₃ (rp₂ ▸ hk.holds.2.1 j₀ hj₀)⟩, rfl, ⟨seat0, List.mem_finRange _, (four_C _).2 rfl, rfl, congrArg (·.blamed) eP⟩,
    rfl, rfl, rfl, fun j _ hj => ?_⟩
  · simp only [More.listed]
    split
    · refine Law.calls_bind.2 (Law.calls_iff.1 (calls_listed_moves xs fun x u => ?_) |>.imp fun _ _ _ => trivial)
      have := hp.2 x (List.mem_filter.1 u).1
      split; exacts [((this _ _ _).1 rfl).elim, ((this _ _ _).2 _ rfl).elim, rfl]
    · trivial
  · obtain ⟨a, ma, a1, a2⟩ := opened j (mem_sdiff.2 ⟨mem_univ j, hj⟩)
    exact ⟨a, ma, a1, ⟨sz4, by rw [a2, seats4_all]; rfl⟩, _, by rw [a2]; rfl, by simp⟩
end MoulinHelped.Witness.Beside
