import MoulinMajority.Sealed.Identify.Proof.BatchShapeTotals
import MoulinMajority.Sealed.Identify.Proof.BatchClose
/-! # Honest points follow the program of the batch, over ideal channels -/
open Moulin Moulin.Proof MoulinMajority.Packed MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Sealed.Identify.Shape
open Classical Finset Shared.Games Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {c τ : ℕ}
open Common.Hop

/-- The values at 0 of a session that has passed follow the program. -/
def Whole (D : Due G) : Prop := (∃ S key K, D.base.task = .batch S key K) →
  Shaped D.base.task.row (secretOf D.base.afterCommit.task.parties D.base.afterCommit.task.f D.raw) D.told
theorem whole_due (hG : G.Ok) {I} (s : State G) (sane : (w.with I 0).Sane Task.plan) (ha : a ∈ w.runs) (hκ : a.result = some κ)
    (sound : w.Sound Task.plan a.transcript) (P : (w.with I 0).Pays (w.due a κ s)) : Whole (w.due a κ s) := fun ⟨S, key, K, ht⟩ => by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  replace ht : a.transcript.task = .batch S key K := ht
  have ok := (sane.runs c a hc).task.1
  have few (τ) (h : (κ.revealed τ).isSome) : τ < 32 := by
    have lt : τ < a.transcript.task.attempts := P.told τ h
    have := ok.2.2.2
    rw [ht] at lt this
    obtain ⟨K, k, u⟩ := K
    exact lt.trans_le this.2.1
  refine shaped_congr (fun x _ np _ k => ?_) (secrets_shaped (w := w.with I 0) hG sane hc hκ ht sound few)
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have at' : (w.due a κ s).base.afterCommit.task = a.transcript.task.afterCommit := Transcript.after_t _
  have core : a.transcript.task.afterCommit.core true = a.transcript.task.core true := by
    by_cases h0 : a.transcript.task.slots = 0
    · rw [Task.after_plain h0]
    · exact (Packed.core_true ⟨hG, ok, h0⟩).2.1
  have ok' : a.transcript.task.afterCommit.Ok := at' ▸ (Up.pays_after hG P).1
  rw [at', (total_fst hG ok' (by rw [Task.after_new, hn]) _ _ _).1, core, World.secrets, if_neg (by simp [hn]), (total_fst hG ok hn _ _ _).1]
  refine sum_congr rfl fun j _ => ?_
  show _ * (((w.peerRun a.transcript j).elim 0 _ : OutputShares) x k).1 = _ * (((w.peerRun a.transcript j).elim 0 _ : OutputShares) x k).1
  cases w.peerRun a.transcript j with
  | none => rfl
  | some b => simp only [Option.elim, Pi.add_apply, Pi.single_eq_of_ne np, Pi.zero_apply, add_zero]; rfl
def Keeps (g : Oracles) (z : St (later G g)) : Prop := z.2.2 = false → ∃ ds, Well z.1 g z.2.1 ds ∧ ∀ D ∈ ds, Whole D
theorem keeps_steady (hG : G.Ok) : Steady (strict G g) (Keeps g) := by
  rintro x ⟨w, s, l⟩ h r hr kept
  obtain rfl : l = false := (Glob.step_above hr).2 kept
  obtain ⟨ds, W, N⟩ := h rfl
  obtain ⟨k1, k2, k3, k4⟩ := (kept_holds G g hG).2 w s ds W
  replace hr := ((parts G).1 (later G g) _ x w (s, false) strict_plain) ▸ hr
  rw [PMF.mem_support_bind_iff] at hr
  obtain ⟨y, hy, hr⟩ := hr
  have F := (fronts_holds G w s.takes x hG W.sane).2 y hy
  cases y with
  | said b w' =>
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨ds, k1 w' F.1 F.2.1, N⟩
  | late y f =>
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact ⟨ds, k4 y _ v hv, N⟩
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    have R := k2 w' a κ I P
    have sane := P.sane
    have pw := P.grows.passed
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim, pw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨z, hz, u, hu, rfl⟩ := hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    split_ifs at hz R sane with lk
    · cases (PMF.mem_support_pure_iff ..).1 hz
      exact ⟨ds, ((kept_holds G g hG).2 w' s ds R.well).2.2.1 a κ I _ R v hv, N⟩
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
      by_cases sound : w'.Sound Task.plan a.transcript
      · simp only [strict, mode', sound, not_true, and_false, if_false, Nat.not_lt_zero, exists_false] at hq
        cases name_laws_pure.1 hq
        have R' := R sound (w'.secrets a κ) 0 0
        rw [show (w'.added a κ (w'.secrets a κ) 0 + fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from added_zero w' a κ] at R'
        refine ⟨_, ((kept_holds G g hG).2 _ s _ R'.well).2.2.1 a κ I _ R' v hv, fun D hD => ?_⟩
        rcases List.mem_append.1 hD with hD | hD
        · exact N D hD
        · cases List.mem_singleton.1 hD
          exact whole_due hG s (sane 0) P.run.1 P.run.2.1 sound (Up.owes_get R'.well.owes List.getElem?_concat_length)
      · simp only [strict, mode', sound, not_false_eq_true, and_self, if_true] at hq
        cases (PMF.mem_support_pure_iff ..).1 hq
        cases kept
theorem keeps_of (hG : G.Ok) {z : St (later G g)} (h : Reached g z) : Keeps g z :=
  (keeps_steady hG).free h fun _ => ⟨[], (kept_holds G g hG).1, nofun⟩

/-- A later run on the transcript of a session holds the points that the session owes to its party. -/
theorem run_raw (W : Well w g s ds) (zero : ∀ y ∈ w.committed, y.2 = 0) {no : ℕ} {D : Due G} (hD : ds[no]? = some D) {S key K} (bt : D.base.afterCommit.task = .batch S key K)
    {b : OnlineRun G} (hb : b ∈ s.runs) (sid : b.transcript.sid = D.base.afterCommit.sid) {x : Output} (nk : x ≠ .key) (nw : x ≠ .wideMask) :
    b.own.2 x = D.raw b.party x := by
  obtain ⟨C, hC, F⟩ := W.tidy.runs b hb
  have hC' : (w.crowds ds)[no]? = some (Up.crowdOf w no D) := by rw [Up.crowds_get, hD]; rfl
  have e : b.own.1 = no := by
    have h1 : ((w.crowds ds).map (·.base.sid))[b.own.1]? = some b.transcript.sid := by
      rw [List.getElem?_map, Option.mem_def.1 hC, F.under.1.rid (W.tidy.crowds.2 _ _ hC).2.2.1]; rfl
    have h2 : ((w.crowds ds).map (·.base.sid))[no]? = some b.transcript.sid := by rw [List.getElem?_map, hC', sid]; rfl
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 W.tidy.crowds.1).1 (h1.trans h2.symm)
  rw [e] at hC
  cases (Option.mem_def.1 hC).symm.trans hC'
  obtain ⟨u, hu⟩ := F.own
  have z : (w.committed[no]?.elim 0 (·.2 b.party) : OutputShares) = 0 := by
    cases h : w.committed[no]? with
    | none => rfl
    | some y => exact congrFun (zero y (List.mem_of_getElem? h)) _
  rw [hu, Pi.add_apply, Pi.single_eq_of_ne nw, add_zero]
  show fill D.base.afterCommit.task b.party _ (D.raw b.party + w.committed[no]?.elim 0 (·.2 b.party)) _ = _
  rw [bt, z, add_zero]; simp only [fill]; exact Function.update_of_ne nk ..

section
variable (hG : G.Ok) (W : Well w g s ds) (hc : w.runs[c]? = some a) (hκ : a.result = some κ) {S key K} (ht : a.transcript.task = .batch S key K)
include hG W hc hκ ht
/-- The lift of the nonce, in a batch with honest rounding parties. -/
theorem lift_at (Gl : Glob g (w, s, false)) (honest : Disjoint a.transcript.task.rounders G.corrupt) {x} (hx : κ.revealed τ = some x)
    {E : Party G → OutputShares} (raw : ∀ j ∈ a.transcript.task.signers \ G.corrupt, E j (.nonce τ) = κ.out j (w.holds a.transcript j) (.nonce τ)) {u : Pair}
    (hu : ∀ k < 2816, (secretOf a.transcript.task.signers a.transcript.task.f E (.nonce τ) k).1 = flat (modP u) k) :
    let t := a.transcript.task; let tot := secretOf t.signers t.f E; let p := roundingPair a.transcript τ
    let r := rounded t (shownBy t κ.revealed (fun j => (w.holds a.transcript j).received true j) τ) 0
    let e := ∑ i ∈ t.rounders, (w.holds a.transcript i).dither p
    ∃ y : Pair, both (fun k => (tot (.nonce τ) k).2) + (both (fun k => ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (w.holds a.transcript i) (2816 * p + k)).2) + (modq r.1, modq r.2)) =
      (modq y.1, modq y.2) ∧ Close t.row.sc1 (#t.rounders + 1) u.1 e.1 y.1 ∧ Close t.row.sc2 (#t.rounders + 1) u.2 e.2 y.2 := by
  intro t tot p r e
  have ok : t.Ok := (W.sane.runs c a hc).task.1
  have hn : t.receivers = ∅ := by simp only [t, ht]; rfl
  have ok' : t.afterCommit.Ok := ok.after hG
  have old : t.afterCommit.parties = t.signers := Task.after_old _
  have ff : t.afterCommit.f = t.f := Task.after_f _
  have nw : t.afterCommit.receivers = ∅ := by rw [Task.after_new, hn]
  obtain ⟨cc, fit⟩ := cx_fits hG hc ht Gl rfl (by rw [hκ]; rfl)
  have pos : 0 < t.attempts := by have := ok.2.2.2; simp only [t, ht] at this ⊢; show 0 < K.attempts; omega
  have lt (k) (hk : k < 2816) : 2816 * p + k < 2816 * t.candidates := by
    have := live_lt_cands t (a.transcript.reply 3) pos τ; simp only [p, roundingPair]; nlinarith
  have kp {i} (hi : i ∈ t.rounders) : i ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨Find.rounders_keepers hG ok hn hi, disjoint_left.1 honest hi⟩
  have od {i} (hi : i ∈ t.rounders) : i ∈ t.parties \ G.corrupt := sdiff_subset_sdiff (Task.keepers_subset _) (Subset.refl _) (kp hi)
  have swap : ∀ i ∈ t.rounders, ∀ j ∈ t.rounders, i ≠ j → (w.holds a.transcript i).streams j = ((w.holds a.transcript j).streams i).swap :=
    fun i hi j hj _ => keys_swap hG W hc hκ ht (od hi) (od hj)
  let n (k : ℕ) := place t true 6 + (t.slots * (polysPerUnit t * (11 * τ + k / 256) + k % 256 % polysPerUnit t) + k % 256 / polysPerUnit t)
  have at' (k) (hk : k < 2816) (j) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : ∃ δ : Fp, E j (.nonce τ) k = curve t.afterCommit.f cc (G.point j) (2816 * p + k) + (δ, 0) ∧
      (t.slots = 0 → δ = x k) ∧ (t.slots ≠ 0 → δ = ((w.holds a.transcript j).received true j (n k)).1) := by
    obtain ⟨δ, h1, h2, h3⟩ := nx_form hG W.sane hc hκ ht hx hk
    refine ⟨δ j (w.holds a.transcript j), ?_, fun h => h2 h _ _, fun h => h3 h j (mem_sdiff.1 hj).1 _⟩
    rw [raw j (old ▸ hj), h1, ff, ← fit j (old ▸ hj)]
    simp only [cut, if_pos (show _ < 2816 * a.transcript.task.candidates from lt k hk)]; rfl
  have shown (k) (hk : k < 2816) : shownBy t κ.revealed (fun j => (w.holds a.transcript j).received true j) τ k =
      flat (modP u) k - ∑ i ∈ t.rounders, t.plan.additiveShare t i (w.holds a.transcript i) (2816 * p + k) := by
    rw [← hu k hk, sum_share hG ok hn (fun i hi => fit i (kp hi)) swap (lt k hk), shownBy]
    change _ = (secretOf t.signers t.f E (.nonce τ) k).1 - _
    rw [← old, ← ff]
    split_ifs with h0
    · rw [tot_fst hG ok' (E := E) (y := .nonce τ) (k := k) (x := x k) (c := cc) (n := 2816 * p + k) fun j hj => by
        obtain ⟨δ, h1, h2, -⟩ := at' k hk j hj; rw [h1, ← h2 h0]; rfl, hx, Option.getD_some]
      ring
    · let H (j : Party G) : OutputShares := fun _ => (w.holds a.transcript j).received true j
      have z := tot_fst hG ok' (E := fun j _ _ => ((E j (.nonce τ) k).1 - (H j .keyMask (n k)).1, 0)) (y := .keyMask) (k := 0) (x := 0) (c := cc)
        (n := 2816 * p + k) fun j hj => by
          obtain ⟨δ, h1, -, h3⟩ := at' k hk j hj
          simp only [h1, h3 h0, H, Prod.fst_add, add_zero]; exact add_sub_cancel_right ..
      have u := (total_fst hG ok' nw H .keyMask (n k)).1
      rw [(total_fst hG ok' nw _ _ _).1] at z
      simp only [mul_sub, sum_sub_distrib, ← u, add_zero] at z
      rw [(total_fst hG ok' nw E _ _).1, ← z]
      exact (sub_sub_cancel ..).symm
  have sum (k) (hk : k < 2816) : (tot (.nonce τ) k).2 + ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (w.holds a.transcript i) (2816 * p + k)).2 =
      ∑ i ∈ t.rounders, ((flat (t.plan.roundedShare t i (w.holds a.transcript i) p) k : ℤ) : Fq) := by
    have e := tot_snd hG ok' (E := E) (y := .nonce τ) (k := k) (c := cc) (n := 2816 * p + k) fun j hj => by obtain ⟨δ, h1, -⟩ := at' k hk j hj; rw [h1]; exact add_zero _
    rw [old, ff] at e
    rw [show (tot (.nonce τ) k).2 = _ from e,
      sum_field hG ok hn (fun i hi => fit i (kp hi)) swap (lt k hk) (lt k hk), show (2816 * p + k) / 2816 = p by omega, show (2816 * p + k) % 2816 = k by omega]
    ring
  have f1 {α : Type} [Zero α] (u : Both α) (k : Fin (5 * 256)) : flat u k = u.1 k := by rw [flat, if_pos k.2, nth_fin]
  have f2 {α : Type} [Zero α] (u : Both α) (k : Fin (6 * 256)) : flat u (1280 + k) = u.2 k := by
    rw [flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]
  obtain ⟨y₁, a1, b1⟩ := part_close (row_eq t).1 t.rounders (fun i (k : Fin (5 * 256)) => t.plan.additiveShare t i (w.holds a.transcript i) (2816 * p + k))
    (fun i => ((w.holds a.transcript i).dither p).1) u.1
  obtain ⟨y₂, a2, b2⟩ := part_close (row_eq t).2 t.rounders
    (fun i (k : Fin (6 * 256)) => t.plan.additiveShare t i (w.holds a.transcript i) (2816 * p + (1280 + k))) (fun i => ((w.holds a.transcript i).dither p).2) u.2
  refine ⟨(y₁, y₂), Prod.ext (funext fun k => ?_) (funext fun k => ?_), by simp only [e]; rw [Prod.fst_sum]; exact b1, by simp only [e]; rw [Prod.snd_sum]; exact b2⟩
  · have := sum k (by have := k.2; omega)
    have x1 := shown k (by have := k.2; omega)
    simp only [f1] at this x1
    show (tot _ k).2 + (_ + modq r.1 k) = (y₁ k : Fq)
    rw [a1 k, ← add_assoc]
    refine congrArg₂ (· + ·) this ?_
    rw [show ((u.1 k : ℤ) : Fp) - _ = _ from x1.symm]; rfl
  · have := sum (1280 + k) (by have := k.2; omega)
    have x2 := shown (1280 + k) (by have := k.2; omega)
    simp only [f2] at this x2
    show (tot _ (1280 + k)).2 + (_ + modq r.2 k) = (y₂ k : Fq)
    rw [a2 k, ← add_assoc]
    refine congrArg₂ (· + ·) this ?_
    rw [show ((u.2 k : ℤ) : Fp) - _ = _ from x2.symm]; rfl
end

theorem both_flat {x : ℕ → Fp} {u : Pair} (h : ∀ k < 2816, x k = flat (modP u) k) : both x = modP u := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show x k = _
    rw [h k (by have := k.2; omega), flat, if_pos k.2, nth_fin]
  · show x (1280 + k) = _
    rw [h _ (by have := k.2; omega), flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]
theorem follows_at (hG : G.Ok) (W : Well w g s ds) (N : ∀ D ∈ ds, Whole D) (Gl : Glob g (w, s, false)) {d h o} (sits : SitsAt (w, s) d h o) :
    FollowsAt d h (secretOf d.task.signers d.task.f o) := by
  obtain ⟨⟨S, key, K, ht⟩, ok, all⟩ := sits
  obtain ⟨j₀, hd⟩ : ∃ j, (honest d.task.signers).head? = some j := by
    obtain ⟨j, hj⟩ := honest_nonempty hG (ok.after hG)
    rw [Task.after_old] at hj
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have m₀ : j₀ ∈ d.task.signers \ G.corrupt := (mem_sort _).1 (List.mem_of_mem_head? hd)
  obtain ⟨⟨a, ha, rfl, rfl, res, -⟩, -⟩ := all j₀ m₀
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 res
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have told : toldOf a.transcript = κ.revealed := by
    have := ((W.sane.runs c a hc).kept κ).1 hκ
    rw [toldOf, hd, Option.bind_some, show (a.transcript.task.plan.party a.transcript.task a.party).after a.transcript.gots = .done κ from this]; rfl
  have ne : a.transcript.past ≠ [] := fun e => by have := (Glob.kept_spec W.sane.toTidy ha res).2; simp [e] at this
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 ne)
  obtain ⟨no, D, v, hD, -, en, len, up, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes ha hκ hI
  have dt : κ.revealed = D.told := congrArg Entry.revealed en
  have bt : D.base.task = a.transcript.task := by rw [← up]; rfl
  have P := Up.owes_get W.owes hD
  have dI : D.base.sid = some I := by rw [← up, Transcript.rid_upto _ P.long.1, hI]
  obtain ⟨K', aft, -⟩ := Task.after_batch ht
  have at' : D.base.afterCommit.task = a.transcript.task.afterCommit := by rw [Transcript.after_t, bt]
  have ne' : a.transcript.afterCommit.past ≠ [] := Transcript.rid_isSome.1 (by rw [Transcript.after_rid hI]; rfl)
  have raw (j) (hj : j ∈ a.transcript.task.signers \ G.corrupt) {x : Output} (nk : x ≠ .key) (nw : x ≠ .wideMask) : o j x = D.raw j x := by
    obtain ⟨-, b, hb, rfl, own, tk, sf⟩ := all j hj
    rw [← own]
    exact run_raw W Gl.zero hD (at'.trans aft) hb ((Glob.rid_suffix tk sf ne').trans ((Transcript.after_rid hI).trans (Transcript.after_rid dI).symm)) nk nw
  have shaped : Shaped a.transcript.task.row (secretOf a.transcript.task.signers a.transcript.task.f o) (toldOf a.transcript) := by
    have := N D (List.mem_of_getElem? hD) ⟨S, key, K, bt.trans ht⟩
    rw [at', Task.after_old, Task.after_f, bt, ← dt, ← told] at this
    exact shaped_congr (fun x nk _ nw k => by rw [total_congr fun j hj => (raw j hj nk nw).symm]) this
  refine ⟨shaped, fun hon τ live => ?_⟩
  obtain ⟨z, hz⟩ := shaped
  obtain ⟨-, nonce, -⟩ := hz τ live
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 live
  have held' (i) (hi : i ∈ a.transcript.task.signers \ G.corrupt) : h i = w.holds a.transcript i := by
    obtain ⟨⟨b, hb, pb, tb, -, own⟩, -⟩ := all i hi
    rw [World.holds, mate_eq W.sane.toTidy hb pb (by rw [tb, hI]; rfl) (by rw [tb]), ← own]; rfl
  have held (i) (hi : i ∈ a.transcript.task.rounders) : h i = w.holds a.transcript i :=
    held' i (mem_sdiff.2 ⟨Find.rounders_keepers hG ok (by rw [ht]; rfl) hi, disjoint_left.1 hon hi⟩)
  obtain ⟨y, e₁, e₂⟩ := lift_at hG W hc hκ ht Gl hon (told ▸ hx) (E := o)
    (fun j hj => (raw j hj (x := .nonce τ) nofun nofun).trans (raw_eq hG W hc hκ hD len up hj)) nonce
  refine ⟨_, y, both_flat nonce, ⟨_, _, rfl⟩, ?_, ?_⟩
  · rw [partOf, told, shownBy_congr fun j hj => by rw [held' j hj], ← e₁]
    exact congrArg (fun u => _ + (both u + _)) (funext fun k => sum_congr rfl fun i hi => by rw [held i hi])
  · rwa [show ∑ i ∈ a.transcript.task.rounders, (h i).dither (roundingPair a.transcript τ) = _ from sum_congr rfl fun i hi => by rw [held i hi]]
theorem followsBelow : FollowsBelow := fun G α A hG =>
  (chance_le hG (fun _ z => pure (decide (astray z))) A false fun g _ ⟨w, s, l⟩ hz kept _ => by
    cases kept
    obtain ⟨ds, W, N⟩ := keeps_of hG hz rfl
    have no : ¬ astray (drop (g := g) (w, s, false)) := fun ⟨_, _, _, sits, bad⟩ => bad (follows_at hG W N (glob hG (planned G hG) hz) sits)
    rw [decide_eq_false no]; exact PMF.pure_apply_of_ne _ _ nofun).trans_eq (by simp)
end MoulinMajority.Sealed.Identify.Shape
