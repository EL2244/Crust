import MoulinMajority.Sealed.Identify.Proof.RefusePlan
import MoulinMajority.Sealed.Identify.Proof.MissWeights
import MoulinMajority.Live.Proof.Attempt
/-! # The potential for refusals -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Refuse
open Classical Finset Function Common Common.Hop Shared.Games Moulin Moulin.Proof MoulinMajority.Live MoulinMajority.FirstBatch
open MoulinMajority.Sealed.Identify.Miss
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α : Type} {g : Oracles}

/-- An entry with no public part in its values, and the public parts of the commitments. -/
abbrev Item (G : Setup) := Live.Entry G × (ℕ → Mat → Vec 6 Fq)
def Item.of (no : ℕ) (d : Transcript G) (told : ℕ → Option (ℕ → Fp)) (tot : OutputShares) : Item G :=
  (⟨no, d.task, tot .key, fun τ => (told τ).map fun _ => Values.of tot 0 τ, 0⟩, imageBy d.task (wordOf d) told)
def itemAt (z : World G × State G × Bool) (no : ℕ) : Option (Item G) :=
  if h : ∃ D, Pins z.1 z.2.1 no D ∧ IsBatch D.base.task then some (.of no h.choose.base h.choose.told (Up.crowdOf z.1 no h.choose).tot) else none
def itemIf (tag : Dig → Dig → Prop) (z : World G × State G × Bool) (no : ℕ) : Option (Item G) := if TagAt tag z no then itemAt z no else none
def items (tag : Dig → Dig → Prop) (z : World G × State G × Bool) : List (Item G) := (List.range z.1.committed.length).reverse.filterMap (itemIf tag z)
def drawnItem (z : World G × State G × Bool) (_ : World G) (a : PrepRun G) (κ : PrepResult G) (aim : OutputShares) : Item G :=
  .of z.1.committed.length a.transcript κ.revealed (update aim .key (keyTotal z.2.1 a.transcript.task))
def Sound (A : Mat) (k : Pair) : Prop := InRange k ∧ Moulin.Proof.Passes Class.c32.row k ∧ Chain.Good .c32 A
def check (key : KeyInfo) (A : Mat) (m : Bytes) (v : Values) (W : Vec 6 Fq) : X Bool :=
  digest hash (key.pk A) m >>= fun mu => pickOffset Class.c32.row hash A mu (digitsOf A (v.y + (0, W))) >>= fun q =>
    pure (!decide (∃ p ∈ q, Admitted Class.c32.row (v.gv Class.c32.row p.c) v.cell))
def Item.failsAt (m : Bytes) (b : Item G) (A : Mat) : X Bool := match b.1.first.bind fun τ => (b.1.vals τ).map (τ, ·) with
  | some (τ, v) => if Sound A v.k then check b.1.key A m v (b.2 τ A) else pure false
  | none => pure false
def Item.fails (m : Bytes) (b : Item G) : X Bool := call (Ora.a b.1.key.rho) >>= b.failsAt m
def allFail (tag : Dig → Dig → Prop) (m : Bytes) (k : ℕ) (_ : α) (z : World G × State G × Bool) : X Bool :=
  if z.2.2 = false ∧ k ≤ (items tag z).length then listFail (Item.fails m) (items tag z) else pure false
theorem calls_fails (m) (b : Item G) : Law.Calls (fun _ => true) (b.fails m) 35 := by
  refine Hop.calls_add (n := 1) (m := 34) ⟨le_rfl, fun _ => trivial⟩ fun A => ?_
  unfold Item.failsAt
  split
  · split_ifs
    · exact Hop.calls_add (n := 2) (m := 32) (Chain.calls_digest calls_hash ..) fun _ =>
        Hop.calls_add (n := 32) (m := 0) (Chain.calls_steer calls_hash ..) fun _ => trivial
    · trivial
  · trivial
variable {m : Bytes}
theorem failsAt_none {b : Item G} (h : b.1.first = none) (A : Mat) : b.failsAt m A = pure false := by simp only [Item.failsAt, h, Option.bind_none]
theorem failsAt_some {b : Item G} {τ v} (h : b.1.first = some τ) (hv : b.1.vals τ = some v) (A : Mat) :
    b.failsAt m A = if Sound A v.k then check b.1.key A m v (b.2 τ A) else pure false := by
  simp only [Item.failsAt, h, hv, Option.bind_some, Option.map_some]
attribute [local irreducible] Common.sampleInBall in
theorem refused_of {A wt o o' k i z} (n : ¬ ∃ p ∈ pickFrom A wt o o', AcceptedAt k p.c i z) : Refused k i z o' := by
  intro j hj acc
  have hq : (⟨least Class.c32.row A wt j, take 48 (o j), sampleInBall (o' j)⟩ : Moulin.Proof.Pick) ∈ pickFrom A wt o o' := by
    simp only [pickFrom, hj, Option.map_some, Option.mem_def]
  exact n ⟨_, hq, acc⟩
theorem refused_mean (π : Past G) (A : Mat) {k : Pair} (pass : Moulin.Proof.Passes Class.c32.row k) (i : Fin 4) :
    π.mean A i (fun z _ q => ind ¬ ∃ p ∈ q, AcceptedAt k p.c i z) ≤ .ofReal 0.6178 :=
  le_trans (mean_mono _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_mono _ fun _ _ => ind_mono refused_of) (refused_le pass i)
theorem past_step {π : Past G} (row : π.t.row = Class.c32.row) {A : Mat} {k : Pair} (ok : Sound A k) (i : Fin 4) (pk : PK) {T : Tab Ora.Ans} {Q : ℕ} (hT : T.size ≤ Q) :
    mean (unif BlockDraw) (fun z => mean π.t.blurred fun e => let y := π.y (Moulin.Proof.slice (Block.nonce z.1) i) e
      lazy Ora.law (digest hash pk m >>= fun mu => pickOffset Class.c32.row hash A mu (digitsOf A y) >>= fun q =>
        pure (!decide (∃ p ∈ q, AcceptedAt k p.c i z))) T true) ≤ .ofReal 0.6178 + oldPoints (Q + 2) := by
  let D : PMF (BlockDraw × Pair) := (unif BlockDraw).bind fun z => π.t.blurred.map (z, ·)
  let y (a : BlockDraw × Pair) := π.y (Moulin.Proof.slice (Block.nonce a.1.1) i) a.2
  have split (F : BlockDraw × Pair → ℝ≥0∞) : ∑' a, D a * F a = mean (unif BlockDraw) fun z => mean π.t.blurred fun e => F (z, e) := by
    show mean D F = _
    simp only [D, mean_bind, mean_map]
  have := good_step Class.c32.row D (digest hash pk m) A (fun a => digitsOf A (y a)) (fun a q => decide (∃ p ∈ q, AcceptedAt k p.c i a.1)) T
    (.ofReal 0.6178) (oldPoints (Q + 2)) (fun T' => T'.size ≤ (Q + 2 : ℕ))
    (fun u hu => size_add hT (size_calls Ora.law (Chain.calls_digest calls_hash pk m) T u hu))
    (by
      rw [split]
      refine le_trans (le_of_eq ?_) (refused_mean π A ok.2.1 i)
      refine mean_congr _ fun z _ => mean_congr _ fun e _ => mean_congr _ fun o _ => mean_congr _ fun o' _ => ?_
      exact ite_ind _)
    (fun mu T' hT' => by
      rw [split]
      refine mean_le _ fun z _ => ?_
      refine (mean_add ..).trans_le (add_le_add ?_ (mean_le _ fun e _ => ?_))
      · exact points_new ok.2.2 π row (Moulin.Proof.slice (Block.nonce z.1) i) Class.c32.row mu hT'
      · exact seeds_new Class.c32.row A mu (digitsOf A (y (z, e))) hT')
  rw [split] at this
  exact this
section
variable {z : World G × State G × Bool} {w : World G} {a : PrepRun G} {κ : PrepResult G} {S key K}
theorem failsAt_new (hG : G.Ok) {I} (P : z.1.Passing z.2.1.takes w a κ I) (lk : z.1.committed.lookup I = none) (ht : a.transcript.task = .batch S key K)
    (A : Mat) {T : Tab Ora.Ans} {Q : ℕ} (hT : T.size ≤ Q) :
    mean (w.idealOn Task.blurred a κ) (fun aim => lazy Ora.law ((drawnItem z w a κ aim).failsAt m A) T true) ≤ .ofReal 0.6178 + oldPoints (Q + 2) := by
  have sane := P.sane
  rw [lk, if_neg (by simp)] at sane
  obtain ⟨c, hc⟩ := List.getElem?_of_mem P.run.1
  have ok : a.transcript.task.Ok := ((sane 0).runs c a hc).task.1
  have zero : lazy Ora.law (pure false : X Bool) T true = 0 := by rw [lazy_pure, PMF.pure_apply, if_neg (by decide)]
  have first (aim) : (drawnItem z w a κ aim).1.first = (List.range 32).find? fun τ => (κ.revealed τ).isSome := by
    simp only [Live.Entry.first, drawnItem, Item.of, Option.isSome_map]
  have bk (aim) : (drawnItem z w a κ aim).1.key = key := by simp only [drawnItem, Item.of, Live.Entry.key, ht]
  rcases hτ : (List.range 32).find? fun τ => (κ.revealed τ).isSome with _ | τ
  · exact mean_le _ fun aim _ => by rw [failsAt_none ((first aim).trans hτ), zero]; exact zero_le
  have ho : (κ.revealed τ).isSome := by simpa using List.find?_some hτ
  have lt : τ < 32 := List.mem_range.1 (List.mem_of_find?_eq_some hτ)
  obtain ⟨h, hh⟩ := lead_some hG ok
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ho
  have vals (n β e) : (drawnItem z w a κ (aimL w a κ h n β e)).1.vals τ = some ⟨nonceOf β τ, ((β (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)).1.gn + ((β (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)).2,
      ((β (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)).2.val / 2 ^ 37, centredP fun i => (keyTotal z.2.1 a.transcript.task i).1, restQ w a κ h τ - pubOf w a.transcript κ.revealed τ +
        (modq (newPart w a κ h τ (nonceOf β τ) (nth e τ)).1, modq (newPart w a κ h τ (nonceOf β τ) (nth e τ)).2)⟩ := by
    have e₁ := drawn_vals (w := w) (a := a) (h := h) ho z n β e
    simp only [drawnOf, Live.Entry.of, hx, Option.map_some, of_aimL ho, Option.some.injEq, Values.mk.injEq] at e₁
    simp only [drawnItem, Item.of, hx, Option.map_some, of_aimL ho, add_zero]
    rw [eq_sub_of_add_eq e₁.2.2.2.2, add_sub_right_comm]; rfl
  rw [ideal_law ht hh]
  simp only [fun n β e => failsAt_some (m := m) ((first (aimL w a κ h n β e)).trans hτ) (vals n β e) A, bk]
  generalize (centredP fun i => (keyTotal z.2.1 a.transcript.task i).1) = k
  by_cases pr : Sound A k
  swap
  · simp only [if_neg pr, zero, mean_const, zero_le]
  simp only [if_pos pr]
  let π : Past G := ⟨a.transcript.task, restQ w a κ h τ - pubOf w a.transcript κ.revealed τ + (0, imageBy a.transcript.task (wordOf a.transcript) κ.revealed τ A),
    restP w a κ h τ, w.otherDithers a.transcript h (Correct.roundingPair a.transcript τ), 0⟩
  refine mean_le _ fun n _ => le_trans (le_of_eq ?_) (past_step (π := π) (m := m) (task_facts hG ok).1 pr (.ofNat 4 τ) (key.pk A) hT)
  rw [← mean_coord (unif BlockDraw) (Fin.ofNat 8 (τ / 4))]
  refine mean_congr _ fun β _ => ?_
  rw [← mean_coord π.t.blurred (⟨τ, lt⟩ : Fin 32)]
  refine mean_congr _ fun e _ => ?_
  have nthe : nth e τ = e ⟨τ, lt⟩ := by simp [nth_eq, lt]
  simp only [nthe, nonceOf, check, Values.gv, ← add_assoc, drawnItem, Item.of, add_right_comm (restQ w a κ h τ - _) _ (0, _)]
  rfl
end
theorem fails_new (hG : G.Ok) {z : World G × State G × Bool} {x : Move G} {T : Tab Ora.Ans} {Q : ℕ}
    (reach : Reach z T) (un : z.2.2 = false) (hT : T.size ≤ Q) {ξ} (hξ : some ξ ∈ (passes z x).support) :
    ∑' b, (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (drawnItem z ξ.1 ξ.2.1 ξ.2.2) b * lazy Ora.law (b.fails m) T true ≤
      .ofReal 0.6178 + oldPoints (Q + 1 + 2) := by
  obtain ⟨w, a, κ⟩ := ξ
  obtain ⟨g, hg⟩ := exists_agrees Ora.law T
  obtain ⟨I, P, lk, bt, -⟩ := passes_facts hG (reach g hg) un hξ
  dsimp only at P lk bt ⊢
  obtain ⟨S, key, K, ht⟩ := isBatch_iff.1 bt
  have bk (aim) : (drawnItem z w a κ aim).1.key = key := by simp only [drawnItem, Item.of, Live.Entry.key, ht]
  show mean (PMF.map _ _) (fun b : Item G => lazy Ora.law (b.fails m) T true) ≤ _
  rw [mean_map]
  have flip : mean (w.idealOn Task.blurred a κ) (fun aim => lazy Ora.law ((drawnItem z w a κ aim).fails m) T true) =
      mean (lazyT Ora.law (call (Ora.a key.rho) : X Mat) T) fun u => mean (w.idealOn Task.blurred a κ) fun aim =>
        lazy Ora.law ((drawnItem z w a κ aim).failsAt m u.1) u.2 true := by
    rw [mean_comm]
    refine mean_congr _ fun aim _ => ?_
    rw [Item.fails, bk, lazy_bind, PMF.bind_apply]; rfl
  rw [flip]
  exact mean_le _ fun u hu => failsAt_new hG P lk ht u.1
    (size_add hT (size_calls Ora.law (p := (call (Ora.a key.rho) : X Mat)) (n := 1) ⟨le_rfl, fun _ => trivial⟩ T u hu))

variable {tag : Dig → Dig → Prop} {w w' : World G} {s s' : State G} {ds ds' : List (Due G)} {no : ℕ} {D : Due G}
theorem itemAt_eq (hG : G.Ok) {l : Bool} (hw : w.Sane Task.plan) (P : Pins w s no D) (hb : IsBatch D.base.task) :
    itemAt (w, s, l) no = some (.of no D.base D.told (Up.crowdOf w no D).tot) := by
  have h : ∃ D, Pins w s no D ∧ IsBatch D.base.task := ⟨D, P, hb⟩
  obtain ⟨h1, h2, h3⟩ := h.choose_spec.1.unique hG hw P
  rw [itemAt, dif_pos h, h3, h2, h1]
theorem itemAt_none {z : World G × State G × Bool} (h : ∀ y ∈ z.1.committed[no]?, ¬ IsBatch y.1.1) : itemAt z no = none :=
  dif_neg fun ⟨_, u, hb⟩ => let ⟨y, hy, r⟩ := u.rid; h y hy (rid_task r ▸ hb)
theorem itemIf_none {z : World G × State G × Bool} (h : itemAt z no = none) : itemIf tag z no = none := by rw [itemIf, h, ite_self]
theorem itemIf_stays (hG : G.Ok) (W : Well w g s ds) (W' : Well w' g s' (ds ++ ds')) (e : w.Grows w') (hno : no < w.committed.length) (l l' : Bool) :
    itemIf tag (w', s', l') no = itemIf tag (w, s, l) no := by
  have lt : no < ds.length := W.owes.length ▸ hno
  obtain ⟨D, hD⟩ : ∃ D, ds[no]? = some D := ⟨_, List.getElem?_eq_getElem lt⟩
  have hD' : (ds ++ ds')[no]? = some D := by rw [List.getElem?_append_left lt, hD]
  have same : w'.committed[no]? = w.committed[no]? := by obtain ⟨x, hx⟩ := e.passed; rw [← hx, List.getElem?_append_left hno]
  have P := pins_of W hD
  rw [itemIf, itemIf, propext (tagAt_iff hG W hD l), propext (tagAt_iff hG W' hD' l')]
  refine if_congr Iff.rfl ?_ rfl
  by_cases hb : IsBatch D.base.task
  · rw [itemAt_eq hG W.sane P hb, itemAt_eq hG W'.sane (pins_of W' hD') hb, tot_congr same]
  · obtain ⟨y, hy, r⟩ := P.rid
    have n (y') (h : y' ∈ w.committed[no]?) : ¬ IsBatch y'.1.1 := by cases hy.symm.trans h; rwa [rid_task r]
    rw [itemAt_none (z := (w, s, l)) n, itemAt_none (z := (w', s', l')) fun y' h => n y' (same ▸ h)]
theorem items_eq {z z' : World G × State G × Bool} (e : z'.1.committed = z.1.committed)
    (old : ∀ no < z.1.committed.length, itemIf tag z' no = itemIf tag z no) : items tag z' = items tag z := by
  rw [items, e]
  exact List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))
theorem items_snoc {z z' : World G × State G × Bool} {y} (e : z'.1.committed = z.1.committed ++ [y])
    (old : ∀ no < z.1.committed.length, itemIf tag z' no = itemIf tag z no) :
    items tag z' = (itemIf tag z' z.1.committed.length).toList ++ items tag z := by
  rw [items, items, e, List.length_append, List.length_singleton, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.filterMap_append, List.filterMap_congr fun _ h => old _ (List.mem_range.1 (List.mem_reverse.1 h))]
  cases h : itemIf tag z' z.1.committed.length <;> simp [h]
theorem word_upto {d : Transcript G} {n : ℕ} (h : 4 ≤ n) (h' : d.task.slots ≠ 0 → 7 ≤ n) : wordOf (d.upto n) = wordOf d := by
  rw [wordOf, wordOf, Transcript.upto_t, d.reply_upto (by split_ifs with z; omega; have := h' z; omega)]
theorem reads_items (hG : G.Ok) : Live.Reads (items (G := G) tag) fun z w' a κ aim =>
    if tag (a.transcript.reply 1).sid (a.transcript.reply 2).sid then drawnItem z w' a κ aim :: items tag z else items tag z where
  keep g z x h un r hr ur nb := by
    obtain ⟨w, s, l⟩ := z
    obtain rfl : l = false := un
    obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
    have e := grows_step hG (planned G hG) W.sane hr
    have old (no) (m : no < w.committed.length) : itemIf tag r.2 no = itemIf tag (w, s, false) no := by
      rcases step_dues hG W hr ur with ⟨-, W'⟩ | ⟨w', a, κ, I, aim, -, π, u, -, -, -, W'⟩
      · exact itemIf_stays (ds' := []) hG W (by rwa [List.append_nil]) e m _ _
      · exact itemIf_stays hG W W' e m _ _
    rcases nb with e | ⟨I, v, e, n⟩
    · exact items_eq e old
    · refine (items_snoc e old).trans (congrArg (·.toList ++ items tag (w, s, false)) (?_ : _ = none))
      refine itemIf_none (itemAt_none fun y hy => ?_)
      cases (List.getElem?_concat_length ..).symm.trans ((congrArg (·[w.committed.length]?) e).symm.trans hy)
      exact fun b => n (isBatch_iff.2 b)
  adds g z w' a κ I h un P := by
    rintro ⟨x, f, hy⟩ lk bt sound aim - π u r hr ur
    obtain ⟨w, s, l⟩ := z
    obtain rfl : l = false := un
    obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
    have W' := well_new hG W P lk sound r hr
    have pw : w'.committed = w.committed := P.grows.passed
    have hD : (ds ++ [w'.due a κ s])[w.committed.length]? = some (w'.due a κ s) := W.owes.length ▸ List.getElem?_concat_length ..
    have Q := pins_of W' hD
    have hb := isBatch_iff.1 bt
    have four : 4 ≤ (a.transcript.upto (a.transcript.past.length - 1)).past.length := Q.pays.long.2 hb.new
    have more : a.transcript.task.slots ≠ 0 → 7 ≤ (a.transcript.upto (a.transcript.past.length - 1)).past.length := fun z =>
      show 7 ≤ (w'.due a κ s).base.past.length by have := Q.pays.packed z; omega
    rw [Transcript.upto_size] at four more
    refine (items_snoc (z := (w, s, false)) (congrArg (· ++ [(I, _)]) pw) fun no m =>
      itemIf_stays hG W W' (grows_pass hG W.sane P lk hy _) m false r.2.2).trans ?_
    have e : itemIf tag (w'.with I (w'.added a κ aim π + Live.wideOf a u), r.2.1, r.2.2) w.committed.length =
        if tag (a.transcript.reply 1).sid (a.transcript.reply 2).sid then some (drawnItem (w, s, false) w' a κ aim) else none := by
      have tn := tot_new (w' := w') (I := I) (κ := κ) (aim := aim) (π := π) (u := u) (s := s) hG hb Q.pays.ok
      rw [itemIf, itemAt_eq hG W'.sane Q hb, propext (tagAt_iff hG W' hD r.2.2), drawnItem, ← pw]
      simp only [Item.of, Values.of, tn .key nofun, fun τ => tn (.nonce τ) nofun, fun τ => tn (.noise τ) nofun]
      simp only [World.due, a.transcript.reply_upto (k := 1) (by omega : 1 - 1 < a.transcript.past.length - 1),
        a.transcript.reply_upto (k := 2) (by omega : 2 - 1 < a.transcript.past.length - 1), Transcript.upto_t,
        word_upto (d := a.transcript) (n := a.transcript.past.length - 1) (by omega) fun z => by have := more z; omega]
    refine (congrArg (·.toList ++ items tag (w, s, false)) e).trans ?_
    split_ifs <;> rfl
theorem taggedFail (hG : G.Ok) (A : Adversary G α) (tag) (k M) (moves : Law.Calls (fun _ => true) (A ()) M) :
    lazy Ora.law (middleGame A (allFail tag m k)) (fun _ => none) true ≤ (.ofReal 0.6178 + oldPoints ((1024 + 35) * M + 1 + 2)) ^ k := by
  set u : ℝ≥0∞ := .ofReal 0.6178 + oldPoints ((1024 + 35) * M + 1 + 2) with hu
  by_cases big : 1 ≤ u
  · exact (PMF.coe_le_one _ _).trans (one_le_pow₀ big)
  have e : 1 - (1 - u) = u := ENNReal.sub_sub_cancel ENNReal.one_ne_top (not_le.1 big).le
  have pos : u ≠ 0 := fun z => (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 0.6178)).ne' (le_zero_iff.1 (z ▸ hu ▸ le_self_add))
  rw [← e]
  refine live_on hG (reads_items (tag := tag) hG) rfl (Item.fails m) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero pos)
    (calls_fails m) A moves (fun z x T reach un size ξ hξ => e.symm ▸ fails_new hG reach un size hξ) _ fun o z T _ => ?_
  rw [allFail]
  split_ifs
  · exact le_rfl
  · rw [lazy_pure, PMF.pure_apply, if_neg nofun]
end MoulinMajority.Sealed.Identify.Refuse
