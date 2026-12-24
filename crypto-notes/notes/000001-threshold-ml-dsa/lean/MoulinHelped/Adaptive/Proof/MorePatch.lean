import MoulinHelped.Adaptive.Proof.MorePatchBase
/-! # The patch of the right state gives the left state -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {m : ℕ} {Y : ℕ → OutputShares}

variable (P j tot ω ω' zf nf) in
/-- The draws once the first m sessions are patched. -/
def mix (m k : ℕ) : Coins G := if ∃ no < m, ∃ f, Case P j tot zf nf no k f then ω k else ω' k
variable (P j tot ω ω' zf nf) in
/-- The state once the first m sessions are patched. -/
def stage (z' : Stand G) (n' : Notes G) (m : ℕ) : Stand G × Notes G :=
  (⟨zf.falls, redo zf.w (mix P j ω ω' tot zf nf m), lifted (fun no i => if no < m then gap P j ω' tot zf.w nf no i else 0) z'.s, zf.opened, z'.links⟩,
    { n' with coins := (List.range zf.w.tables.length).map (mix P j ω ω' tot zf nf m) })
theorem lifted_congr {e e' : ℕ → Party G → OutputShares} (h : ∀ no i, e no i = e' no i) : lifted e s = lifted e' s := by
  rw [show e = e' from funext₂ h]
theorem lifted_zero : lifted (fun _ _ => 0) s = s := by simp [lifted]
theorem sid_first {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem gap_last {I y} (hI : zf.w.committed[m]? = some I) (hy : nf.moved[m]? = some y) (e : tot m = y.total + Y m) (i : Party G) :
    gap P j ω' tot zf.w nf m i = role P j I.1.1 y.own (ω' y.k) i + (zeroOn P I.1.1.committee i - zeroOn (insert j P) I.1.1.committee i) • Y m +
      Pi.single .pad (tot.dep m i) := by
  simp [gap, hI, hy, e, add_comm]
theorem zeroOn_far {ρ : ℕ} {i : Party G} (hj : G.committee j ≠ ρ) : zeroOn (insert j P) ρ i = zeroOn P ρ i := by
  simp only [zeroOn, vanishing, corrupt_of]
  rw [inter_insert_of_notMem (by simpa [Setup.members] using hj)]
variable (P j ω' tot) in
/-- The MAC keys on the right draws, and the change of pads as the streams give it. -/
structure Met (z : Stand G) (n : Notes G) : Prop where
  keys : ∀ no : ℕ, ∀ I ∈ z.w.committed[no]?, ∀ y ∈ n.moved[no]?,
    ∀ a ∈ z.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome), ∀ κ ∈ a.result, Patched j I.1.1 →
      ∀ i ∈ I.1.1.holders \ P, tot.mac no i =
        (κ.out i (Patch.holds P ((cold P z).sessionView Task.plan a.transcript) a.transcript (ω' y.k).T (ω' y.k).dith i) +
          zeroOn P I.1.1.committee i • y.first) .macKeys
  pad : ∀ no : ℕ, ∀ I ∈ z.w.committed[no]?, Patched j I.1.1 → ∀ i, padAmong (pads P j I.1.1 (tot.dep no)) I.1.1.holders i = tot.dep no i
theorem later_hidden (inv : Inv g P j Sx ω zf nf lf) {I y} (hI : zf.w.committed[m]? = some I) (hy : nf.moved[m]? = some y)
    (hid : Hidden (mat g I.1.1) (loose Sx I.1.1 m) (Y m)) : Hidden (mat g I.1.1) (fun _ => 0) (y.total - y.first + Y m) :=
  ((inv.fed.first m I hI y hy).2.mono fun _ => Nat.zero_le _).add (hid.mono fun _ => Nat.zero_le _)

theorem stage_step (inv : Inv g P j Sx ω zf nf lf)
    (pact : Pact g P j Sx ω ω' tot zf nf) (back : ∀ no k f, Case P j tot zf nf no k f → f (ω' k) = ω k)
    (made : Made P j ω tot zf nf) (met : Met P j ω' tot zf nf) (sum : ∀ no : ℕ, ∀ y ∈ nf.moved[no]?, tot no = y.total + Y no)
    (hid : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, Hidden (mat g I.1.1) (loose Sx I.1.1 no) (Y no)) (moved : n'.moved = nf.moved) (extra : n'.extra = Y)
    (near : zf.s = lifted (gap P j ω' tot zf.w nf) z'.s) (lt : m < zf.w.committed.length) :
    Stand.patchAt P j (stage P j ω ω' tot zf nf z' n' m) m = stage P j ω ω' tot zf nf z' n' (m + 1) := by
  have tidy := inv.sane.toTidy
  obtain ⟨I, hI⟩ : ∃ I, zf.w.committed[m]? = some I := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨y, hy⟩ : ∃ y, nf.moved[m]? = some y := ⟨_, List.getElem?_eq_getElem (inv.fed.length ▸ lt)⟩
  have klt : y.k < zf.w.tables.length := by simpa using (List.idxOf?_eq_some_iff.1 (inv.fed.moved m I hI y hy).1).1
  obtain ⟨a₀, ha₀, s₀⟩ := ((@World.TidyF.passed G (Bad.of zf.fallen) _ _ tidy.tidy).2 I.1).1 (List.mem_map_of_mem (List.mem_of_getElem? hI))
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome) |>.2
    ⟨a₀, ha₀, decide_eq_true s₀⟩)
  have fits := List.find?_some ha
  obtain ⟨sid, kept⟩ := of_decide_eq_true fits
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 kept
  have task := sid_first sid
  have ok : a.transcript.task.Ok := by
    obtain ⟨c, hc⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some ha)
    exact (@World.FineF.task G (Bad.of zf.fallen) _ _ _ _ (@World.TidyF.runs G (Bad.of zf.fallen) _ _ tidy.tidy c a hc)).1
  have only {k f} (c : Case P j tot zf nf m k f) : k = y.k ∧ Patched j a.transcript.task := by
    obtain ⟨I', hI', y', hy', a', ha', -, -, p, rfl, -⟩ := c
    cases hI.symm.trans hI'; cases hy.symm.trans hy'; cases ha.symm.trans ha'
    exact ⟨rfl, p⟩
  have now : mix P j ω ω' tot zf nf m y.k = ω' y.k := if_neg fun ⟨no, lt', f, I', hI', y', hy', _, _, _, _, _, e, _⟩ =>
    lt'.ne (same_no tidy inv.fed hI hI' hy hy' e.symm)
  have next (k) (h : ¬ ∃ f, Case P j tot zf nf m k f) : mix P j ω ω' tot zf nf (m + 1) k = mix P j ω ω' tot zf nf m k :=
    if_congr ⟨fun ⟨no, lt', c⟩ => ⟨no, lt_of_le_of_ne (Nat.le_of_lt_succ lt') fun e => h (e ▸ c), c⟩,
      fun ⟨no, lt', c⟩ => ⟨no, Nat.lt_succ_of_lt lt', c⟩⟩ rfl rfl
  rw [patchAt_eq (I := I) (y := y) (c := ω' y.k) (a := redoRun zf.w (mix P j ω ω' tot zf nf m) a) (κ := κ) hI (moved ▸ hy)
    (by simp only [stage, List.getElem?_map, List.getElem?_range klt, Option.map_some, now])
    (by rw [stage, find_redo, ha]; rfl) (by rw [redoRun_kept, hκ]), redoRun_dg]
  split_ifs with p
  swap
  · have e : mix P j ω ω' tot zf nf (m + 1) = mix P j ω ω' tot zf nf m := funext fun k => next k fun ⟨f, c⟩ => p (only c).2
    rw [stage, stage, e, lifted_congr fun no i => ?_]
    rcases lt_trichotomy no m with q | rfl | q
    · rw [if_pos q, if_pos (Nat.lt_succ_of_lt q)]
    · have flat : (zeroOn P I.1.1.committee i - zeroOn (insert j P) I.1.1.committee i) • Y no = 0 := by
        by_cases home : G.committee j = I.1.1.committee
        · have new : I.1.1.receivers ≠ ∅ := fun old => p (task ▸ ⟨home, old⟩)
          have h3 := hid no I hI
          have : loose Sx I.1.1 no = fun _ => 3 := by
            generalize I.1.1 = t at new
            cases t <;> first | rfl | exact absurd rfl new
          rw [this] at h3
          rw [h3.eq_zero, smul_zero]
        · rw [zeroOn_far home, sub_self, zero_smul]
      rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), gap_last hI hy (sum _ y hy), flat, add_zero, pact.dep no I hI (.inl (task ▸ p)),
        Pi.zero_apply, Pi.single_zero, add_zero, task, role, if_neg]
      rintro ⟨old, -, lead⟩
      have mem := ok.1 (@Task.holders_subset (Bad.of P) G _ _ (mem_sdiff.1 (Finset.mem_of_min lead)).1)
      exact p ⟨by simpa [Setup.members] using mem, old⟩
    · rw [if_neg (by omega), if_neg (by omega)]
  have case : Case P j tot zf nf m y.k _ := ⟨I, hI, y, hy, a, ha, κ, hκ, p, rfl, rfl⟩
  have rows (k a b) (h : a ∈ P ∨ b ∈ P) : (mix P j ω ω' tot zf nf m k).T a b = (ω k).T a b := by
    unfold mix; split_ifs; exacts [rfl, pact.rows k a b h]
  have view (i) : (((World.frozen (stage P j ω ω' tot zf nf z' n' m).1.w (stage P j ω ω' tot zf nf z' n' m).1.fallen P).sessionView Task.plan a.transcript).own i).1 =
      (((cold P zf).sessionView Task.plan a.transcript).own i).1 := by
    show ((((redo zf.w _).frozen zf.fallen P).peerRun a.transcript i).elim _ _ : Private G × (ℕ → Pair)).1 =
      (((cold P zf).peerRun a.transcript i).elim _ _ : Private G × (ℕ → Pair)).1
    rw [frozen_redo tidy inv.fed.redo rows, redo_mate]
    cases (cold P zf).peerRun a.transcript i with
    | none => rfl
    | some b => simp only [Option.map_some, Option.elim]; rw [redoRun_eq]
  have more : (stage P j ω ω' tot zf nf z' n' m).2.extra m = Y m := congrFun extra m
  have seen : found (stage P j ω ω' tot zf nf z' n' m).1.s m = found zf.s m := by rw [near, found_lifted]; exact found_lifted ..
  have move (key : Party G → Vals) : pads P j a.transcript.task ((found zf.s m).elim 0 fun q => Patch.deposit P j a.transcript.task.afterCommit q (fun i => update
      (κ.out i (Patch.holds P ((cold P zf).sessionView Task.plan a.transcript) a.transcript (ω' y.k).T (ω' y.k).dith i) +
        zeroOn P a.transcript.task.committee i • y.first) .key (key i)) (y.total - y.first + Y m)) = pads P j a.transcript.task (tot.dep m) := by
    refine pads_congr fun i hi => ?_
    rw [made.dep m I hI y hy, if_pos (task ▸ ⟨p, hi⟩), task, sum m y hy, add_sub_right_comm]
    cases found zf.s m with
    | none => rfl
    | some q =>
      refine deposit_diff ((later_hidden inv hI hy (hid m I hI)).smul _) rfl ?_
      dsimp only
      rw [update_of_ne (show Output.macKeys ≠ .key from nofun), Pi.single_eq_same, met.keys m I hI y hy a ha κ hκ (task ▸ p) i (task ▸ hi), task]
  have drawn : padded (Patch.coins P j ((cold P zf).sessionView Task.plan a.transcript) a.transcript κ { y with total := y.total + Y m } (ω' y.k))
      (pads P j a.transcript.task (tot.dep m)) = ω y.k := by
    rw [← sum m y hy, ← back _ _ _ case]
  have e : mix P j ω ω' tot zf nf (m + 1) = update (mix P j ω ω' tot zf nf m) y.k (ω y.k) := funext fun k => by
    by_cases q : k = y.k
    · rw [q, update_self]; exact if_pos ⟨m, Nat.lt_succ_self _, _, case⟩
    · rw [update_of_ne q]; exact next k fun ⟨f, c⟩ => q (only c).1
  have dith : (fun i => if i ∈ P then (ω' y.k).dith i else (ω y.k).dith i) = (ω y.k).dith := funext fun i => by
    split_ifs with h; exacts [(pact.own _ i h).1, rfl]
  dsimp only
  rw [more, seen, coins_congr view, holds_congr view, move, drawn, dith]
  simp only [stage, e, put_redo, set_range, lifted, List.map_map]
  congr 3
  refine List.map_congr_left fun b hb => ?_
  simp only [Function.comp]
  rcases lt_trichotomy b.own.1 m with q | q | q
  · rw [if_neg q.ne, if_pos q, if_pos (Nat.lt_succ_of_lt q)]
  swap
  · rw [if_neg q.ne', if_neg (by omega), if_neg (by omega)]
  rw [if_pos q, if_neg (by omega), if_pos (by omega), add_zero, q, gap_last hI hy (sum _ y hy), ← met.pad m I hI (task ▸ p) b.party, task, ← add_assoc, ← add_assoc,
    handOver_eq p.2 fun none lead h hh => ?_]
  have mem : ({ b with own := (b.own.1, b.own.2 + gap P j ω' tot zf.w nf b.own.1 b.party) } : OnlineRun G) ∈ zf.s.runs := by
    rw [near]; exact List.mem_map_of_mem (f := fun b : OnlineRun G => ({ b with own := (b.own.1, b.own.2 + gap P j ω' tot zf.w nf b.own.1 b.party) } : OnlineRun G)) hb
  obtain ⟨I', hI', -, -, wide⟩ := (inv.live _ mem).home
  simp only [q] at hI' wide
  cases hI.symm.trans hI'
  have make : I.1.1 matches .keygen _ := by
    rw [task]
    have old := p.2
    generalize a.transcript.task = t at ok none old
    rcases t with _ | ⟨S, key, K, k, w, T3⟩ | ⟨S, key, ρ⟩
    · rfl
    · have := ok.2.2.2.1; simp only [Task.attempts] at none; omega
    · exact absurd old ok.2.2.2.2.2.ne_empty
  have wide := wide make y hy
  have bare : Y m .wideMask = 0 := (hid m I hI).other _ nofun nofun
  rw [gap_last hI hy (sum _ y hy), task, ← add_assoc, ← add_assoc, Pi.add_apply, Pi.single_eq_of_ne (show Output.wideMask ≠ .pad from nofun), add_zero, Pi.add_apply, Pi.smul_apply, bare,
    smul_zero, add_zero] at wide
  obtain ⟨a', -, κ', h', sid', -, -, kept', -⟩ := pact.kept m I hI y hy (task ▸ p)
  have task' : a'.transcript.task = a.transcript.task := (sid_first sid').symm.trans task
  have swap := kept'.wide h (by rw [← hh, ← task']; rfl)
  have leads (i) : @Task.IsLeader (Bad.of (insert j P)) G a.transcript.task i ↔ i = h := by
    unfold Task.IsLeader; rw [corrupt_of, hh]; exact ⟨fun e => (WithTop.coe_injective e).symm, fun e => e ▸ rfl⟩
  have ne : j ≠ h := fun e => (mem_sdiff.1 (Finset.mem_of_min hh)).2 (e ▸ mem_insert_self _ _)
  rw [if_pos (show (Later.scene Task.plan (cold P zf) a' κ' h').d.task.attempts = 0 ∧ @Task.IsLeader (Bad.of P) G (Later.scene Task.plan (cold P zf) a' κ' h').d.task j from
    task' ▸ ⟨none, lead⟩)] at swap
  rw [wide, leads]
  exact ⟨fun e => by rw [e, if_neg ne, swap, Function.comp, Equiv.swap_apply_left], fun e => if_pos e⟩

theorem patch_eq (_fit : G.Fit) (_out : j ∉ P) (_bears : G.Bears (insert j P)) (_last : zf.fallen = P) (inv : Inv g P j Sx ω zf nf lf)
    (pact : Pact g P j Sx ω ω' tot zf nf) (back : ∀ no k f, Case P j tot zf nf no k f → f (ω' k) = ω k)
    (rest : ∀ k, (¬ ∃ no f, Case P j tot zf nf no k f) → ω' k = ω k) (made : Made P j ω tot zf nf) (met : Met P j ω' tot zf nf) (sum : ∀ no : ℕ, ∀ y ∈ nf.moved[no]?, tot no = y.total + Y no)
    (hid : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, Hidden (mat g I.1.1) (loose Sx I.1.1 no) (Y no)) (near : Near P j ω' tot zf nf z' n') (extra : n'.extra = Y) :
    patch P j (z', n') = ({ zf with links := z'.links }, { n' with coins := nf.coins }) := by
  have first : (z', n') = stage P j ω ω' tot zf nf z' n' 0 := by
    have e : mix P j ω ω' tot zf nf 0 = ω' := funext fun k => if_neg (by simp)
    simp only [stage, e, Nat.not_lt_zero, if_false, lifted_zero, ← near.falls, ← near.opened, ← near.w, ← near.coins]
  have steps (m) (le : m ≤ zf.w.committed.length) : (List.range m).foldl (Stand.patchAt P j) (z', n') = stage P j ω ω' tot zf nf z' n' m := by
    induction m with
    | zero => exact first
    | succ m ih => rw [List.range_succ, List.foldl_append, ih (by omega)]; exact stage_step inv pact back made met sum hid near.moved extra near.s le
  have e : mix P j ω ω' tot zf nf zf.w.committed.length = ω := funext fun k => by
    unfold mix; split_ifs with h
    · rfl
    · exact rest k fun ⟨no, f, c⟩ => h ⟨no, by obtain ⟨I, hI, -⟩ := c; exact (List.getElem?_eq_some_iff.1 hI).1, f, c⟩
  rw [patch, show (z', n').1.w.committed = zf.w.committed by rw [near.w]; rfl, steps _ le_rfl, stage, e, inv.fed.redo, ← inv.fed.coins,
    lifted_congr (e' := gap P j ω' tot zf.w nf) fun no i => ?_, ← near.s]
  split_ifs with h
  · rfl
  · rw [gap, List.getElem?_eq_none (not_lt.1 h)]; rfl
end MoulinHelped.Adaptive.More
