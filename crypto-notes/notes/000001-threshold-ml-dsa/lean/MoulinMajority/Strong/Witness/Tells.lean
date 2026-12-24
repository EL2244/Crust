import MoulinMajority.Strong.Witness.Controls
import MoulinMajority.Strong.Witness.Phase
import MoulinMajority.Strong.Witness.Coins
import MoulinMajority.Strong.Proof.Simulated
import MoulinMajority.Strong.Proof.Reads
import Moulin.Proof.Gauss.Live.Base
/-! # The two runs -/
open Common Common.Hop Moulin Moulin.Proof MoulinMajority.Correct MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games MoulinMajority.Strong
open Moulin.Proof.Box (Ora X)

/-- What is known of a state after one phase on attempt 0 has reached the shares of b. -/
structure After (key : KeyInfo) (no : ℕ) (V : Moulin.Fp) (D₀ : Transcript (trio 1)) (z : Play (trio 1)) : Prop where
  reached : Reached Chain.table z
  task : D₀.task = tb key
  stored : ∃ j v, (j, key, v) ∈ z.2.1.stored
  begun : InPhase z.2.1 key.keyNo [] (waveDg D₀ [0] [])
  runs : ∀ a ∈ z.2.1.runs, (∀ e ∈ a.log, ∀ tv, e.1.step ≠ .accept tv) ∨ Top no V (waveDg D₀ [0] []) a
  top : ∃ a ∈ z.2.1.runs, Top no V (waveDg D₀ [0] []) a
  points : ∃ C : ℕ → Vals, (∀ j, (C 0 (1 + j)).1 = hotOf 0 j) ∧ ∀ j, ∃ b ∈ z.2.1.runs, b.party = j ∧ b.own.1 = no ∧
    b.own.2 (.noise 0) = curve 1 C ((trio 1).point j)
variable {key : KeyInfo} {no : ℕ} {V : Moulin.Fp} {D₀ : Transcript (trio 1)} {z : Play (trio 1)}
theorem sum_at (hk : key.committee = 0) {C : ℕ → Vals} (hC : ∀ j, (C 0 (1 + j)).1 = hotOf 0 j) {o : Party (trio 1) → OutputShares}
    (ho : ∀ j, o j (.noise 0) = curve 1 C ((trio 1).point j)) : ∑ j ∈ range 120 with Admitted (tb key).row V j,
      (secretOf (tb key).parties (tb key).f o (.noise 0) (1 + j)).1 = if Accepts (tb key).row V 0 then 1 else 0 := by
  rw [Hand.total_curve (trio_ok 1) (tb_ok key hk) (c := C) fun j _ => by rw [tb_f]; exact ho j, sum_congr rfl fun j _ => hC j, sum_hot]
theorem After.released (hk : key.committee = 0) (h : After key no V D₀ z) {d x} (len : d.past.length = D₀.past.length + 1) :
    Released z.2.1 d x ↔ x = (no, 0) ∧ d = waveDg D₀ [0] [] ∧ Accepts (tb key).row V 0 := by
  obtain ⟨C, hC, hb⟩ := h.points
  constructor
  · rintro ⟨a, ha, e1, ta, sf, e, he, tv, v, st, hv, o, ho, sum⟩
    obtain ⟨n, t, sf', -, top, -⟩ := (h.runs a ha).resolve_left fun n => n e he tv st
    obtain ⟨h0, h1⟩ := top e he tv st
    have x2 : x.2 = 0 := by_contra fun c => by rw [h1 _ c] at hv; cases hv
    have dt : d.task = tb key := ta.symm.trans (t.trans h.task)
    rw [x2] at hv sum
    cases h0.symm.trans hv
    refine ⟨Prod.ext (e1.symm.trans n) x2, ?_, ?_⟩
    · obtain ⟨t', p⟩ := d
      exact congrArg₂ Transcript.mk (ta.symm.trans t) ((List.suffix_of_suffix_length_le sf sf' len.le).eq_of_length len)
    · rw [dt, sum_at hk hC fun j => ?_] at sum
      · by_contra c; rw [if_neg c] at sum; exact zero_ne_one sum
      obtain ⟨b, mb, p, w⟩ := ho j (by rw [dt]; exact mem_sdiff.2 ⟨mem_univ _, notMem_empty _⟩)
      obtain ⟨b', mb', p', n', w'⟩ := hb j
      rw [← w', ← (held (trio_ok 1) h.reached).points mb mb' (p.trans p'.symm) (by rw [w, n', ← n, e1]), w]
  · rintro ⟨rfl, rfl, acc⟩
    obtain ⟨a, ha, n, t, sf, ⟨e, he, tv, st⟩, top, -⟩ := h.top
    choose b mb p n' w using hb
    refine ⟨a, ha, n, t, sf, e, he, tv, V, st, (top e he tv st).1, fun j => (b j).own.2, fun j _ => ⟨b j, mb j, p j, Prod.ext (n' j) rfl⟩, ?_⟩
    show ∑ j ∈ range 120 with Admitted D₀.task.row V j, (secretOf D₀.task.parties D₀.task.f (fun j => (b j).own.2) (.noise 0) (1 + j)).1 = 1
    rw [h.task, sum_at hk hC w, if_pos acc]
theorem After.count (hk : key.committee = 0) (h : After key no V D₀ z) (len : ∀ y ∈ z.2.1.sessions, ∃ ts, y.2.1 = waveDg D₀ ts y.2.2.1)
    (m : Bytes) : releases false z.2.1 key.keyNo m [] = if m = [] ∧ Accepts (tb key).row V 0 then 1 else 0 := by
  have l : ∀ y ∈ z.2.1.sessions, y.2.1.past.length = D₀.past.length + 1 := fun y hy => by obtain ⟨ts, e⟩ := len y hy; rw [e]; rfl
  split_ifs with c
  · rw [← Set.encard_singleton (no, 0)]
    unfold releases
    refine congrArg Set.encard (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨y, hy, _, _, _, r⟩; exact ((h.released hk (l y hy)).1 r).1
    rintro rfl
    obtain ⟨y, hy, k, e, q, sg⟩ := h.begun
    exact ⟨y, hy, k, q.trans c.1.symm, e ▸ sg, (h.released hk (l y hy)).2 ⟨rfl, e, c.2⟩⟩
  · refine Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_)
    rintro x ⟨y, hy, -, q, -, r⟩
    obtain ⟨-, e, acc⟩ := (h.released hk (l y hy)).1 r
    refine c ⟨?_, acc⟩
    obtain ⟨ts, e'⟩ := len y hy
    exact (show y.2.2.1 = m from q).symm.trans (congrArg (fun d : Transcript (trio 1) => (d.past.headD {}).request.2) (e'.symm.trans e))
theorem both {cb : ℕ → Bool} (hcb : ∀ j, 552 ≤ j → cb j = false) : ∃ key no D₀ z, key.committee = 0 ∧ After key no (coinW cb).gn D₀ z ∧
    (∀ y ∈ z.2.1.sessions, ∃ ts, y.2.1 = waveDg D₀ ts y.2.2.1) ∧ InPhase z.2.1 key.keyNo [0] (waveDg D₀ [1] [0]) := by
  obtain ⟨T, δ, r, N, κ, wd, M, key, he, hl⟩ := key_at_table
  obtain ⟨T', N', κ', hbe, hx, hx', X, C, hX, hC, h0, hj⟩ := batch_zeroW hcb key hl.home
  obtain ⟨⟨w, s, b⟩, d, own, p, D₀, hat, hwv, -, -, -, ⟨no, hno, -⟩, -, hown⟩ := ready_tied he hl hbe
  have ok := trio_ok 1
  have hsort : (univ : Finset (Party (trio 1))).sort (· ≤ ·) = List.finRange (trio 1).n := Fin.sort_univ _
  have hL : ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length = 3 := by rw [hsort, List.length_finRange]; rfl
  have hmem : ∀ j : Party (trio 1), j ∈ (univ : Finset (Party (trio 1))).sort (· ≤ ·) := fun j => (mem_sort _).2 (mem_univ _)
  have hold : D₀.task.parties = univ := by rw [hat.task]; rfl
  have hf : D₀.task.f = 1 := by rw [hat.task]; exact tb_f key
  have hCo (j) : (own j).2 (.noise 0) = curve 1 C ((trio 1).point j) := ((hown j).2 0).2.1.trans (hC j)
  have nth' {s s' : State (trio 1)} {p : Party (trio 1) → ReadyBatch} {ts m} (h : ∀ k (hk : k < ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length), ∃ a,
      a.party = ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[k] ∧ a.transcript = D₀ ∧ a.own = own ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[k] ∧
      s'.runs[s.runs.length + k]? = some (waveRun a (p ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[k]) ts m
        (muAt Chain.table (p ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[k]) m))) (j : Party (trio 1)) :
      ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ s'.runs[s.runs.length + j.val]? = some (waveRun a (p j) ts m (muAt Chain.table (p j) m)) := by
    obtain ⟨a, h1, h2, h3, h4⟩ := h j.val (by rw [hL]; exact j.2)
    have hj : ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[j.val]'(by rw [hL]; exact j.2) = j := by simp only [hsort, List.getElem_finRange]; rfl
    rw [hj] at h1 h3 h4
    exact ⟨a, h1, h2, h3, h4⟩
  obtain ⟨xs, s₁, hp₁, len₁, -, -, htag, hses, -, hruns, hsp, hleft⟩ := waves_left Chain.table D₀ d hat.inj own p [0] [] (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact ((hown j).2 0).2.2 hx) w b
    (univ.sort (· ≤ ·)) s (sort_nodup _ _) (fun j _ => hat.loads j) (by rw [hL, show s.attemptsSpent = 0 from hat.met]; decide)
  obtain ⟨ys, s₂, hp₂, hkeep, htop⟩ := wave_five Chain.table (fun _ => rfl) own p D₀ [] hold hno (V := (coinW cb).gn)
    (fun j => h0 ▸ wave_three D₀.task univ (fun j => (own j).2) p (fun j => muAt Chain.table (p j) []) [] (fun _ => rfl) (subset_univ _)
      (by rw [hold]; exact trio_point_inj) (fun a _ => trio_point_le a) (by rw [hold, hf, Finset.card_fin]; simp [trio]) (fun j => (hown j).1)
      (fun j _ => by rw [hf]; exact ((hown j).2 0).1.trans (hX j)) (fun j _ => by rw [hf]; exact hCo j) _ (fun _ => rfl) j)
    w s₁ b s.runs.length (nth' hruns) fun j => htag j (hmem j) (by rw [hold]; exact mem_univ _)
  have i₀ := held ok hat.reached
  have i₁ := held_path ok hp₁ i₀
  have i₂ := held_path ok hp₂.1 i₁
  have f₁ := frame ok hp₁ i₀
  have f₂ := frame ok hp₂.1 i₁
  have loads (j) : LoadsAt s₂ d own (fun j => { p j with image := fun τ => if τ ∈ [0] then none else (p j).image τ }) D₀ j := by
    obtain ⟨a, h1, h2⟩ := hleft j (hmem j)
    obtain ⟨a', h', -, -, -, -, e⟩ := f₂.old _ a h1
    exact ⟨a, e hp₂.2 (i₁.rests a (List.mem_of_getElem? h1) (by rw [h2.2.2.2]; nofun)) ▸ h', h2⟩
  obtain ⟨zs, s₃, hp₃, len₃, tags₃, st₃, htag', hses', same, hruns', -, hleft'⟩ := waves_left Chain.table D₀ d hat.inj own _ [1] [0] (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact ((hown j).2 1).2.2 hx') w b
    (univ.sort (· ≤ ·)) s₂ (sort_nodup _ _) (fun j _ => loads j) (by
      rw [hL] at hsp ⊢
      have e : s₂.attemptsSpent = s₁.attemptsSpent := hp₂.met
      rw [show s.attemptsSpent = 0 from hat.met] at hsp
      exact (Nat.add_le_add_right (e.trans_le hsp) _).trans (by decide))
  have f₃ := frame ok hp₃ i₂
  have ses₂ : s₂.sessions = s₁.sessions := waves_pathN ok hp₂ (inv_path ok hp₁ (inv_reached ok hat.reached))
  have low (i) (hi : i < s.runs.length) : ∃ a, s₃.runs[i]? = some a ∧ Calm a := by
    obtain ⟨a₁, h₁, -, -, k₁, -⟩ := f₁.old i _ (List.getElem?_eq_getElem hi)
    obtain ⟨a₂, h₂, -, -, k₂, -⟩ := f₂.old i _ h₁
    obtain ⟨a₃, h₃, -, -, k₃, -⟩ := f₃.old i _ h₂
    exact ⟨a₃, h₃, k₃ (k₂ (k₁ (i₀.calm hwv _ (List.getElem_mem hi))))⟩
  have dlt (j) : d j < s.runs.length := let ⟨_, h, _⟩ := hat.loads j; (List.getElem?_eq_some_iff.1 h).1
  have top (j : Party (trio 1)) : ∃ a, s₃.runs[s.runs.length + j.val]? = some a ∧ Top no (coinW cb).gn (waveDg D₀ [0] []) a := by
    obtain ⟨a, h, t⟩ := htop j
    exact ⟨a, (same _ (List.getElem?_eq_some_iff.1 h).1 fun j' _ => by have := dlt j'; omega).trans h, t⟩
  have calm {a : OnlineRun (trio 1)} (k : Calm a) : ∀ e ∈ a.log, ∀ tv, e.1.step ≠ .accept tv := fun e he tv q => by rw [k.1 e he] at q; cases q
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨v, hv⟩ := hat.stored j₀ (mem_sdiff.2 ⟨show j₀ ∈ (trio 1).members 0 by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
  have signed {ts m} (h : ∀ j, (j, waveDg D₀ ts m, (0 : Party (trio 1) → Vals)) ∈ s₃.tags) : s₃.Signed (waveDg D₀ ts m) := fun j _ => ⟨_, h j, rfl, rfl⟩
  obtain ⟨xs₀, hp₀⟩ := hat.reached
  refine ⟨key, no, D₀, (w, s₃, b), hl.home, ⟨⟨_, Path.append _ (Path.append _ (Path.append _ hp₀ hp₁) hp₂.1) hp₃⟩, hat.task,
    ⟨j₀, v, recs_path _ hp₃ _ (recs_path _ hp₂.1 _ (recs_path _ hp₁ _ hv))⟩,
    ⟨((p j₀).key.keyNo, waveDg D₀ [0] [], [], muAt Chain.table (p j₀) []), ?_, congrArg (·.keyNo) (hat.pool j₀), rfl, rfl,
      signed fun j => tags₃ _ (hkeep.1 _ (htag j (hmem j) (by rw [hold]; exact mem_univ _)))⟩, fun a ha => ?_,
    let ⟨a, h, t⟩ := top j₀; ⟨a, List.mem_of_getElem? h, t⟩, C, hj, fun j => ?_⟩, fun y hy => ?_,
    ⟨((p j₀).key.keyNo, waveDg D₀ [1] [0], [0], muAt Chain.table (p j₀) [0]), ?_, congrArg (·.keyNo) (hat.pool j₀), rfl, rfl, signed fun j => htag' j (hmem j) (by rw [hold]; exact mem_univ _)⟩⟩
  · show _ ∈ s₃.sessions
    rw [hses', ses₂, hses]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.2 (hmem j₀))))
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    change s₃.runs[i]? = _ at hi
    have lt := (List.getElem?_eq_some_iff.1 hi).1
    rw [hL] at len₁ len₃
    by_cases c₁ : i < s.runs.length
    · obtain ⟨a', h', k⟩ := low i c₁; cases hi.symm.trans h'; exact .inl (calm k)
    by_cases c₂ : i < s₁.runs.length
    · obtain ⟨a', h', t⟩ := top ⟨i - s.runs.length, by show _ < 3 * 1; omega⟩
      rw [show s.runs.length + (i - s.runs.length) = i by omega] at h'
      cases hi.symm.trans h'; exact .inr t
    by_cases c₃ : i < s₂.runs.length
    · obtain ⟨a', h', -, -, k, -⟩ := f₃.old i _ (List.getElem?_eq_getElem c₃)
      cases hi.symm.trans h'
      exact .inl (calm (k ((f₂.fresh i _ (not_lt.1 c₂) (List.getElem?_eq_getElem c₃)).2 hp₂.2)))
    · obtain ⟨a', -, -, -, h'⟩ := nth' (p := fun j => { p j with image := fun τ => if τ ∈ [0] then none else (p j).image τ }) hruns' ⟨i - s₂.runs.length, by show _ < 3 * 1; omega⟩
      rw [show s₂.runs.length + (i - s₂.runs.length) = i by omega] at h'
      cases hi.symm.trans h'
      refine .inl fun e he => ?_
      cases List.mem_singleton.1 he; nofun
  · obtain ⟨a, h, q, -, o, -⟩ := hleft' j (hmem j)
    exact ⟨a, List.mem_of_getElem? h, q, by rw [o]; exact hno j, by rw [o]; exact hCo j⟩
  · change y ∈ s₃.sessions at hy
    rw [hses', ses₂, hses, show s.sessions = [] from hwv, List.append_nil, List.mem_append, List.mem_map, List.mem_map] at hy
    rcases hy with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;> exact ⟨_, rfl⟩
  · show _ ∈ s₃.sessions
    rw [hses']
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.2 (hmem j₀)))
theorem plain3 : Plain3 (trio 1) Chain.table := ⟨trio_ok 1, rfl, rfl, fun _ => rfl, fun _ => Chain.ball_full⟩
theorem row_tb (key : KeyInfo) : (tb key).row = Moulin.Proof.Class.c32.row := rfl
theorem passes (key : KeyInfo) : Accepts (tb key).row (coinW coinBit).gn 0 := by
  rw [show coinW coinBit = coinC from rfl, gn_coinC]; exact Chain.accepts0 _
theorem fails (key : KeyInfo) : ¬ Accepts (tb key).row (coinW fun _ => false).gn 0 := by
  rw [row_tb]; simp only [Accepts, Admitted, Moulin.Proof.Class.row]; decide +kernel
theorem bits_high (j : ℕ) (h : 552 ≤ j) : coinBit j = false := by simp [coinBit, show ¬ j < 552 by omega]
theorem After.sent (h : After key no V D₀ z) : SentBit z.2.1 (waveDg D₀ [0] []) :=
  let ⟨a, ha, _, t, sf, ⟨e, he, tv, st⟩, top, _⟩ := h.top; ⟨a, ha, t, sf, e, he, tv, 0, st, by rw [(top e he tv st).1]; nofun⟩
theorem wins_at {s : State (trio 1)} {n j v} (h : s.stored[n]? = some (j, key, v)) (m : Bytes) (l : List Sig) (hl : ∀ σ ∈ l,
    ∃ z, (z = 0 ∨ z = 1) ∧ σ = ⟨take 48 Chain.full, z, fun _ => false⟩) :
    fixed Chain.table (Strong.wins false (n, m, l) s) = .pure (decide (l.Nodup ∧ releases false s key.keyNo m [] < l.length)) := by
  have r (y) : fixed Chain.table (hash y) = .pure Chain.full := congrArg PMF.pure (Chain.table_h y)
  simp only [Strong.wins, h, Option.elim, Up.fixed_bind, Up.fixed_call, PMF.pure_bind, fixed_outnumber (H := fun _ => Chain.full) r]
  refine congrArg _ (decide_eq_decide.2 (and_iff_right fun σ hσ => ?_))
  obtain ⟨z, hz, rfl⟩ := hl σ hσ
  have small : size (centred z) < 524288 - 196 := by
    refine lt_of_le_of_lt (b := 1) (Finset.sup_le fun p _ => ?_) (by norm_num)
    rcases hz with rfl | rfl
    · show ((0 : Fq).valMinAbs).natAbs ≤ 1; decide +kernel
    · show ((1 : Fq).valMinAbs).natAbs ≤ 1; decide +kernel
  unfold okAt; generalize take 48 Chain.full = c
  exact ⟨⟨small, rfl⟩, by simp [KeyOnly.weight]⟩
theorem countsOnce : CountsOnce := by
  obtain ⟨key, no, D₀, z, hk, h, len, second⟩ := both bits_high
  obtain ⟨j, v, hv⟩ := h.stored
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hv
  have one := (h.count hk len []).trans (if_pos ⟨rfl, passes key⟩)
  have zero := (h.count hk len [0]).trans (if_neg fun c => nomatch c.1)
  have ne : (⟨take 48 Chain.full, 0, fun _ => false⟩ : Sig) ≠ ⟨take 48 Chain.full, 1, fun _ => false⟩ := fun e =>
    zero_ne_one (α := Fq) (congrFun (congrArg Sig.z e) 0)
  refine ⟨_, _, z, n, j, key, v, [], [0], _, _, ⟨take 48 Chain.full, 0, fun _ => false⟩, ⟨take 48 Chain.full, 1, fun _ => false⟩, plain3, h.reached, hn,
    h.begun, second, one, zero, ?_, ?_, ?_⟩
  · rw [wins_at hn _ _ (by simp), one]; simp
  · rw [wins_at hn _ _ (by simp), one, decide_eq_true ⟨List.nodup_cons.2 ⟨fun e => ne (List.mem_singleton.1 e), List.nodup_singleton _⟩, by norm_num⟩]
  · rw [wins_at hn _ _ (by simp), zero]; simp
theorem skipsRejected : SkipsRejected := by
  obtain ⟨key, no, D₀, z, hk, h, len, -⟩ := both (cb := fun _ => false) fun _ _ => rfl
  exact ⟨_, _, z, _, _, _, plain3, h.reached, h.begun, h.sent, (h.count hk len []).trans (if_neg fun c => fails key c.2)⟩

variable {G : Setup} {g : Oracles}
def script : List (Move G) → Prog (Move G) Move.Reply Unit | [] => .ret () | x :: xs => .ask x fun _ => script xs
theorem step_eq (x : Move G) (z : GameState G) : step Task.plan (at' Task.plan g) x (z.1, z.2, false) =
    (fixed g (host (mode realHooks fun _ _ _ => pure 0) x z)).map fun r => (r.1, r.2.1, r.2.2, false) := by
  simp only [at', step, host, Up.fixed_map, StateT.run]
  rw [(fixHom_carries g).answer Task.plan x z.1]
  simp only [fixHom, PMF.map_comp]
  rfl
theorem along {z xs z'} (h : Path Task.plan g z xs z') (hz : z.2.2 = false) (P : State G → Prop) (hP : P z'.2.1) :
    Hop.val (step Task.plan (at' Task.plan g)) (fun a z => paid g (fun (_ : Unit) s => pure (decide (P s))) a z.2) (script xs) z ≠ 0 := by
  induction h with
  | nil z =>
    obtain ⟨w, s, b⟩ := z; cases hz
    refine fun e => one_ne_zero (Eq.trans ?_ ((val_ret ..).symm.trans e))
    have hP' : P s := hP
    simp only [paid, Bool.false_eq_true, if_false, decide_eq_true hP', Up.fixed_pure, PMF.pure_apply_self]
  | cons x z r y xs z' hm _ ih =>
    have hy : y.2.2 = false := by
      obtain ⟨w, s, b⟩ := z; cases hz
      obtain ⟨r', -, e⟩ := (PMF.mem_support_map_iff ..).1 ((step_eq (g := g) x (w, s)) ▸ hm)
      cases e; rfl
    intro e
    rcases mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 ((val_ask ..).symm.trans e) (r, y)) with h | h
    exacts [hm h, ih hy hP h]
theorem chance_pos {z : Play G} (h : Reached g z) (P : State G → Prop) (hP : P z.2.1) :
    ∃ A : Adversary G Unit, 0 < (game fun _ s => pure (@decide (P s) (propDecidable _))).chance A := by
  obtain ⟨xs, p⟩ := h
  refine ⟨fun _ => script xs, ?_⟩
  rw [chance_eq]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Shared.Gauss.Live.mem_lazy _ g
    (fun z => by cases z <;> exact PMF.mem_support_uniformOfFintype _) _ _ ?_)) (PMF.apply_ne_top _ _)
  rw [PMF.mem_support_iff, Strong.ends]
  exact along p rfl P hP
theorem inGame : InGame := by
  obtain ⟨key, no, D₀, z, hk, h, len, second⟩ := both bits_high
  obtain ⟨key', no', D₀', z', hk', h', len', -⟩ := both (cb := fun _ => false) fun _ _ => rfl
  exact ⟨_, [], [0], trio_ok 1, ⟨_, chance_pos h.reached _ ⟨⟨_, second⟩, (h.count hk len []).trans (if_pos ⟨rfl, passes key⟩),
    (h.count hk len [0]).trans (if_neg fun c => nomatch c.1)⟩⟩, _, chance_pos h'.reached _ ⟨⟨_, h'.begun, h'.sent⟩,
      (h'.count hk' len' []).trans (if_neg fun c => fails key' c.2)⟩⟩
end MoulinMajority.Witness.More
