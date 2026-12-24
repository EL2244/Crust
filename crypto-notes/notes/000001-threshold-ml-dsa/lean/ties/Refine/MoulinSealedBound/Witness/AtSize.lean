import Refine.MoulinSealedBound.WitnessAtSize
import Refine.MoulinSealedBound.Main
import Refine.MoulinSealedBound.Witness.AtSizeKey
import Refine.MoulinSealedBound.Witness.Met
import MoulinMajority.Threshold.Proof.Top
import MoulinMajority.Proof.TopJoinNum
import MoulinMajority.Proof.Forms
import Common.KeyOnly.Proof.BareTables
/-! # The premises at 17 of 25 -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding mine share startsBatch)
open Refine.Moulin (Tables Rest Laid Formed blockAt_flat blockAt_eq)
open Moulin.Proof.Box (Ora)
open Common.Hop MoulinMajority.Linking.Mch
set_option exponentiation.threshold 2100
variable {r : ℕ}

theorem sized_on (ρ) : (sized r).members ρ = if ρ = 0 then univ else ∅ := by
  split_ifs with h
  · exact eq_univ_of_forall fun j => mem_filter.2 ⟨mem_univ _, h.symm⟩
  · exact eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm
theorem sized_all : (sized r).members 0 = univ := by rw [sized_on, if_pos rfl]
theorem sized_eight : #(sized r).corrupt = 8 := show #(univ.filter fun j : Fin 25 => j.val < 8) = 8 by decide
theorem sized_card : #(univ : Finset (Party (sized r))) = 25 := (card_univ.trans (Fintype.card_fin _))
theorem sized_ok : (sized r).Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., by have : j.val < 25 := j.2; show j.val + 1 ≤ 128; omega⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, ?_, ?_⟩⟩
  · exact (card_le_card inter_subset_right).trans (by rw [sized_eight]; exact (by decide : 8 ≤ (17 - 1) / 2))
  · by_cases h : ρ = 0
    · exact .inr ⟨show 3 ≤ 17 by decide, by rw [h, sized_all, sized_card]; exact (by decide : 17 ≤ 25), rfl⟩
    · exact .inl (by rw [sized_on, if_neg h])
theorem sized_laid : Laid (sized r) := ⟨sized_ok, fun ρ => by
  by_cases h : ρ = 0
  · rw [h, sized_all, sized_card]; exact (by decide : (univ : Finset (Fin 25)).image (fun j => j.val + 1) = Icc 1 25)
  · rw [sized_on, if_neg h]; simp⟩
/-- The bytes of the committee. -/
def sizedBytes : Bytes := [17, 25, 97].map (.ofNat 256) ++ (Refine.Moulin.Witness.committeeBytes 25 0).drop 3
theorem sized_formed : Formed 17 25 sizedBytes := by
  obtain ⟨-, b, c⟩ := Refine.Moulin.Witness.committee_formed (n := 25) 0 (by norm_num)
  refine ⟨rfl, by rw [sizedBytes, List.length_append, List.length_drop, b]; rfl, ?_⟩
  have e (p : ℕ) : sizedBytes.drop (3 + 1568 * p) = (Refine.Moulin.Witness.committeeBytes 25 0).drop (3 + 1568 * p) := by
    rw [sizedBytes, ← List.drop_drop, List.drop_left' (i := 3) rfl, List.drop_drop]
  simpa only [e] using c
def sizedSetting (r : ℕ) (z : Search (sized r)) : Setting (sized r) (Known r) := ⟨making r z, fun _ _ => 17, 0, sizedBytes, fun _ => List.ofFn (0 : Dig)⟩

/-- A key that each honest party holds, and that alone is kept, is protected. -/
theorem kept_of {z} (v₀ : Known r) {key : KeyInfo} (home : key.committee = 0) {l : Sessions.Shares (sized r)} (sole : ∀ y ∈ l, y.2.1 = key)
    (all : ∀ j ∈ (sized r).members 0 \ (sized r).corrupt, ∃ v, (j, key, v) ∈ l) (store : Party (sized r) → Store (sized r)) (hs : ∀ j, (store j).1 = mine l j) :
    Kept (sizedSetting r z) (l.map (·.2.1), v₀) store key := by
  set N := sizedSetting r z
  have hon {j : Party (sized r)} (h : j ∉ (sized r).corrupt) : j ∈ (sized r).members 0 \ (sized r).corrupt := mem_sdiff.2 ⟨sized_all ▸ mem_univ _, h⟩
  have mk : key ∈ l.map (·.2.1) := let ⟨v, u⟩ := all (8 : Fin 25) (hon (by decide : (8 : Fin 25) ∉ univ.filter fun j : Fin 25 => j.val < 8))
    List.mem_map.2 ⟨_, u, rfl⟩
  have one (k) (u : k ∈ l.map (·.2.1)) : k = key := by obtain ⟨y, my, rfl⟩ := List.mem_map.1 u; exact sole y my
  refine ⟨mk, rfl, ⟨.inl ⟨key, mk, rfl, fun k u _ => ?_⟩, fun h u => ?_⟩, fun j hj => ?_⟩
  · rw [one k u]; exact ⟨rfl, Nat.le_add_right ..⟩
  · have T : (holding (sized r) (Known r) N.level (l.map (·.2.1)) key).com.T = 17 := rfl
    have bad (c) (u : ¬ (model N.form).Honest ⟨(l.map (·.2.1), v₀), (sized r).corrupt.toList.map .corrupt⟩ (holding (sized r) (Known r) N.level (l.map (·.2.1)) key) c) :
        c ∈ (sized r).corrupt := by
      by_contra n
      exact u ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => n (by cases e; simpa [Threshold.Log.Corrupt] using v)⟩
    obtain rfl : h = holding _ (Known r) N.level (l.map (·.2.1)) key := by
      induction u with
      | first => rfl
      | next _ a ih =>
        subst ih
        obtain ⟨aux, a⟩ := a
        refine absurd (T.symm.trans_le (le_trans a (card_le_card (t := (sized r).corrupt) fun c m => (mem_filter.1 m).2.elim ?_ (bad c)))) (by rw [sized_eight]; decide)
        rintro ⟨i, -, run, _, _, m⟩; simp at m
    exact ⟨(card_le_card (t := (sized r).corrupt) fun c m => bad c (mem_filter.1 m).2).trans_lt (by rw [T, sized_eight]; decide),
      (card_le_card (t := (sized r).corrupt) fun c m => bad c (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T, sized_eight]; decide)⟩
  · obtain ⟨v, u⟩ := all j (hon hj)
    refine ⟨⟨(by show univ ⊆ (sized r).members key.committee; rw [home, sized_all]), ⟨j, mem_univ _⟩, ?_, by norm_num, le_rfl, by norm_num, .inr ⟨by norm_num, ?_, le_rfl, ?_⟩⟩,
      rfl, mem_univ _, ?_⟩
    · show 17 ≤ #(univ : Finset (Party (sized r))); rw [sized_card]; decide
    · show 2 * ((17 - 1) / 2 + 5 - 1) + 1 ≤ #(univ : Finset (Party (sized r))); rw [sized_card]
    · show 17 ≤ #(univ : Finset (Party (sized r))); rw [sized_card]; decide
    · simp only [hs, packed, share, State.share, Task.parties, mem_univ, if_true, Option.isSome_map]
      exact List.find?_isSome.2 ⟨(j, key, v), List.mem_map.2 ⟨_, u, if_pos rfl⟩, by simp⟩

theorem head_sized : (((sized r).members 0).sort (· ≤ ·)).head? = some (⟨0, by decide⟩ : Fin 25) := by
  rw [sized_all, show (univ : Finset (Party (sized r))).sort (· ≤ ·) = List.finRange 25 from Fin.sort_univ 25]; rfl
/-- The set-up fails no more often than key generation. -/
theorem fails_le {z} {ε : ℝ} (h : Live.KeyEnds (Live.oneSession (G := sized r) 0 r 32 z [] ∅) 0 ε) : let N := sizedSetting r z
    (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law _)) (sized r).corrupt
      (fun _ g => pure (¬ ∃ key, Kept N g.log.pub (fun j => (g.state j).1) key)) (fun _ => pure ()) ≤ ε + checkError (sized r) := by
  intro N
  have : ∀ z, Countable (Octet.Ans (sized r) z) := fun z => by
    rcases z with z | f | x
    · cases z <;> infer_instance
    · cases f <;> infer_instance
    · cases x with
      | keyed _ u => cases u <;> infer_instance
      | _ => infer_instance
  refine le_trans ?_ (Live.keyed_holds sized_ok _ head_sized h)
  rw [Model.adv, MoulinMajority.Threshold.pr_lazy, game, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let P : Moulin.Proof.Box.X Bool := Hop.play (pure ((), GameState.init)) Sessions.core (fun (s : Known r) w => pure (decide ¬ Live.Holds 0 s.key w.2))
    fun _ => Live.FaithfulState.keygenRuns (G := sized r) (Live.oneSession 0 r 32 z [] ∅) (⟨0, by decide⟩ : Fin 25) r { left := 1 }
  have e := KeyOnly.relabel (ν := Ora.law) (ν' := Octet.law (sized r)) (e := Sum.inl) (m := fun _ => id) Sum.inl_injective (fun _ => PMF.map_id _) P
    (fun _ => none) (fun _ => none) fun _ => rfl
  refine le_of_le_of_eq ?_ (congrArg (· true) e)
  have := lazy_le (Octet.law (sized r)) ((fun b => decide b) <$> (Model.static fun c => c.T - 1 : Model (onBytes N)).game (sized r).corrupt
      (fun (_ : Unit) g => pure (¬ ∃ key, Kept N g.log.pub (fun j => (g.state j).1) key)) fun _ => pure ())
    (P.via fun z => id <$> call (Sum.inl z)) (pure false) 1 0 fun g => by
      rw [fixed_via _ (fun z => g (.inl z)) g fun _ => rfl, fixed_map, Model.game, fixed_bind, Model.play, fixed_bind, fixed_setup, setupOn, one_mul, add_zero]
      refine le_trans ?_ le_self_add
      rw [show N.form.driver = (fun s => (s, fun k => decide (k = s.key) && decide (k.committee = 0))) <$>
        Live.FaithfulState.keygenRuns (G := sized r) (Live.oneSession 0 r 32 z [] ∅) (⟨0, by decide⟩ : Fin 25) r { left := 1 } from Functor.map_map (f := Prog _ _) ..,
        MoulinMajority.Threshold.serve_map', bind_map_left, fixed_bind, show P = _ >>= fun y : Known r × GameState (sized r) => pure (decide ¬ Live.Holds 0 y.1.key y.2.2) from rfl, fixed_bind,
        PMF.bind_bind, PMF.bind_bind, PMF.map_bind, bind_true, bind_true]
      refine avg_le_avg fun y _ => ?_
      by_cases u : Live.Holds 0 y.1.key y.2.2
      swap
      · rw [decide_eq_true u]; exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self _).symm
      refine le_of_eq_of_le ((PMF.apply_eq_zero_iff _ _).2 fun m => ?_) zero_le
      obtain ⟨b, m, eb⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨w, mw, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨c, mc, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨K, -, mw⟩ := (PMF.mem_support_bind_iff ..).1 mw
      obtain ⟨hedge, -, mw⟩ := (PMF.mem_support_bind_iff ..).1 mw
      cases (PMF.mem_support_pure_iff ..).1 mw
      cases (PMF.mem_support_pure_iff ..).1 mc
      cases (PMF.mem_support_pure_iff ..).1 m
      refine @of_decide_eq_true _ (propDecidable _) eb ⟨y.1.key, kept_of y.1 u.1 (fun x mx => of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 mx).2).1) (fun j hj => ?_) _ fun _ => rfl⟩
      obtain ⟨v, mv⟩ := u.2 j hj
      exact ⟨v, List.mem_filter.2 ⟨mv, by simp [u.1]⟩⟩
  simpa [lazy_pure] using this

/-- On a kept key the code of each honest party starts the packed batch. -/
theorem starts_sized (wide : System.Platform.numBits = 64) {z} (suits : Suits (sizedSetting r z)) (X : Refine.Moulin.Tables) (hK : Refine.Moulin.Sized X.K) : let N := sizedSetting r z
    ∀ y ∈ (fixed (table X) (onBytes N).setup).support, ∀ key, Kept N y.1 (fun j => (y.2.1 j).1) key →
    ∃ task, ∀ j ∉ (sized r).corrupt, ∀ period seed, ∃ u d, step N X j (y.2.1 j).1 {} (.inr (.open 0 task period seed)) = some ((.nonce u, none), d) ∧
      ∃ s x, d.procs 0 = some s ∧ s.t = packed r key ∧ s.stands = .batch x := by
  intro N y my key kept
  obtain ⟨mk, -, -, admits⟩ := kept
  rw [fixed_setup] at my
  have good := setup_good (N := N) _ y my
  obtain ⟨sole, pub⟩ : (∀ k ∈ y.1.1, k = key) ∧ ∀ j, (y.2.1 j).1.1.map (·.2.1) = y.1.1 := by
    rw [setupOn, show N.form.driver = (fun s => (s, fun k => decide (k = s.key) && decide (k.committee = 0))) <$>
        Live.FaithfulState.keygenRuns (G := sized r) (Live.oneSession 0 r 32 z [] ∅) (⟨0, by decide⟩ : Fin 25) r { left := 1 } from Functor.map_map (f := Prog _ _) ..,
      MoulinMajority.Threshold.serve_map', bind_map_left, fixed_bind] at my
    obtain ⟨w, -, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    obtain ⟨K, -, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    obtain ⟨hedge, -, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    cases (PMF.mem_support_pure_iff ..).1 my
    have one (k) (u : k ∈ (w.2.2.stored.filter fun x => decide (x.2.1 = w.1.key) && decide (x.2.1.committee = 0)).map (·.2.1)) : k = w.1.key := by
      obtain ⟨x, mx, rfl⟩ := List.mem_map.1 u
      exact of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 mx).2).1
    exact ⟨fun k u => (one k u).trans (one key mk).symm, fun j => Guard.mine_pub _ j⟩
  let e : (x : Point (sized r)) → x.Ans := fun x => x.law.support_nonempty.some
  let F (j) : Fixed (sized r) (Known r) := ⟨N, X, e, j, (y.2.1 j).1⟩
  let o := table (G := sized r) X
  have same (j) : (F j).octet = o := by funext z; rcases z with z | f | x <;> rfl
  let zero : Bytes := List.ofFn (0 : Dig)
  let cohort : Dig := X.fn (hashIn "cohort" [N.committee])
  obtain ⟨named, hn⟩ : ∃ d : Dig, Hop.eval o (Sealed.OnBytes.keyHash key) = List.ofFn d := ⟨_, by simp only [Sealed.OnBytes.keyHash, Hop.eval_bind]; rfl⟩
  let listed : Bytes := counted ((List.range 25).map (· + 1))
  let parts : List Bytes := [text "moulin-m-1", [4], [32], List.ofFn cohort, listed, zero, [5, 17], List.ofFn named, text "sealed"]
  have task : N.task y.1.1 parts = some (packed r key) := by
    obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mk, decide_eq_true rfl⟩ : (y.1.1.find? (N.name · = zero)).isSome)
    cases sole k (List.mem_of_find?_eq_some ek)
    have S : (((sized r).members 0).filter fun i => listed.tail.contains (.ofNat 256 ((sized r).point i))) = univ := by
      rw [sized_all]; exact (by decide : ((univ : Finset (Fin 25)).filter fun i => (counted ((List.range 25).map (· + 1))).tail.contains (.ofNat 256 (i.val + 1))) = univ)
    simp only [Setting.task, parts, ek, show N.home = 0 from rfl, S, Option.bind_some]
    rw [if_pos ⟨trivial, by rw [show (univ : Finset (Party (sized r))).sort (· ≤ ·) = List.finRange 25 from Fin.sort_univ 25]; rfl⟩]
    rfl
  have short : (encode parts).length < 2 ^ 10 := by
    simp only [encode_form, parts, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons, List.length_reverse, MoulinMajority.le, List.length_map,
      List.length_range, List.length_ofFn, List.length_nil, zero]
    decide +kernel
  have dec : decodeParts (encode parts) = some parts := Byte.decode_encode _ (lt_of_lt_of_le short (by norm_num))
  refine ⟨encode parts, fun j hj period seed => ?_⟩
  have hF : (F j).Good := ⟨suits, hK, (good j).2.1, (good j).2.2⟩
  obtain ⟨R, hR, -⟩ := onlinePart _ _ (F j) hF
  obtain ⟨B, hO, -⟩ := batch_holds _ _ (F j) hF R hR
  have ord : Hop.eval (F j).octet ((F j).N.order ((F j).store.1.map (·.2.1)) (.open 0 (encode parts) period seed)) =
      .start 0 (packed r key) (period + 2 ^ 64 * 4, seed) parts := by
    rw [same, show (F j).store.1.map (·.2.1) = y.1.1 from pub j]
    simp only [F, Setting.order, dec, Option.bind_some, task, Option.map_some, packed]
    simp only [Hop.eval_bind, Hop.eval_pure, hn]
    rw [if_pos ⟨rfl, rfl⟩]; rfl
  obtain ⟨w, e₁, e₂, -, e₃⟩ := hO {} {} 0 (encode parts) period seed (short.trans (by norm_num)) ⟨rfl, fun _ => .none⟩
  rw [ord, Desk.step, if_pos ⟨rfl, admits j hj, (pub j).symm ▸ task⟩] at e₂ e₃
  refine ⟨_, w.2, e₁.trans (congrArg some (Prod.ext e₂ rfl)), ?_⟩
  have at0 := e₃ 0
  simp only [Fixed.runs, Hop.eval_map, update_self] at at0
  generalize hs : w.2.procs 0 = q at at0
  cases at0 with
  | some u =>
    rename_i s
    obtain ⟨x, hx⟩ := opens_batch e₁ hs
    exact ⟨s, x, rfl, u.1, hx⟩

theorem calls_all {Q β : Type} {R : Q → Type} (c : Q → Bool) {p : Prog Q R β} : ∀ {n}, Law.Calls (fun _ => true) p n → Law.Calls c p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih => exact fun h => ⟨(Bool.toNat_le _).trans h.1, fun y => Law.calls_mono (ih y (h.2 y)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem atSize_of (hr : 1 ≤ r ∧ r ≤ 2048) {ε ε' : ℝ} (h : ∀ z, Live.KeyEnds (Live.oneSession (G := sized r) 0 r 32 z [] ∅) 0 ε') (e : ε' + checkError (sized r) ≤ ε) :
    AtSize r ε := fun wide z => by
  let N := sizedSetting r z
  have suits : Suits N := ⟨sized_laid, by rw [show N.home = 0 from rfl, sized_all, sized_card]; exact sized_formed, fun _ => List.length_ofFn, wide⟩
  have lift {c : Move (sized r) → Bool} {n} (u : Law.Calls c (Live.FaithfulState.keygenRuns (G := sized r) (Live.oneSession 0 r 32 z [] ∅) (⟨0, by decide⟩ : Fin 25) r { left := 1 }) n) :
      Law.Calls c N.form.driver n :=
    Law.calls_map (p := N.driver) (f := fun r => (r.1, fun k => r.2 k && decide (k.committee = N.home))) |>.2 (Law.calls_map.2 u)
  have all := (Live.cost_keyed (Live.oneSession (G := sized r) 0 r 32 z [] ∅) (⟨0, by decide⟩ : Fin 25) r { left := 1 } ⟨trivial, fun _ => trivial⟩).calls
  have calls (c : Move (sized r) → Bool) : Law.Calls c N.form.driver (2 ^ 39) :=
    lift (Law.calls_mono (calls_all c all) (by show r * ((150 * 25 + 4150) * (1024 * (25 + 1))) ≤ _; omega))
  have fits : Fits N.form (2 ^ 39) (2 ^ 39) (2 ^ 39) (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) :=
    ⟨sized_ok, ⟨lift (Live.batchless_keyed ..), calls _, calls _, calls _, by norm_num [sized], by norm_num [sized], by norm_num [sized]⟩,
      ⟨by show r ≤ _; omega, by norm_num [sized], by norm_num [sized], by norm_num [Sealed.OnBytes.moves]⟩, by norm_num [own, sized]⟩
  refine ⟨N, _, _, _, rfl, suits, fits, (fails_le (h z)).trans e, starts_sized wide suits, fun K rest level A Y hK a m hY => ?_⟩
  refine (unforgeable _ _ N K rest _ _ _ _ _ level A suits hK fits a m).trans ?_
  have s : ∑ κ ∈ range r, (1.07 * (World.rom.nma65 true (forger _ κ ((unlayer N.form).run ((relay N _).run (lifted N A)))) +
      fixedPoint (2 ^ 128 + 4 * 2 ^ 59 + 2 ^ 39 + own (sized r) (2 ^ 59)) (Sealed.OnBytes.moves (2 ^ 39) (2 ^ 59))) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) ≤
      r * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) := by
    refine (sum_le_card_nsmul _ _ _ fun κ mκ => ?_).trans_eq (by rw [card_range, nsmul_eq_mul])
    have : fixedPoint (2 ^ 128 + 4 * 2 ^ 59 + 2 ^ 39 + own (sized r) (2 ^ 59)) (Sealed.OnBytes.moves (2 ^ 39) (2 ^ 59)) ≤ 1 / 2 ^ 383 := by
      norm_num [fixedPoint, own, sized, Sealed.OnBytes.moves]
    have y := hY κ (mem_range.1 mκ)
    gcongr
    exact add_nonneg (nma_nonneg _) (by unfold fixedPoint; positivity)
  have t : ((sized r).maxRuns : ℝ) / 2 ^ 329 + MoulinMajority.collision (2 ^ 128 + 4 * 2 ^ 59 + 2 ^ 39 + own (sized r) (2 ^ 59)) (Sealed.OnBytes.moves (2 ^ 39) (2 ^ 59)) +
      addedTerm (.counted (2 ^ 128 + 4 * 2 ^ 59)) (sized r) (2 ^ 39 + own (sized r) (2 ^ 59)) (2 ^ 59) + 1 / 2 ^ 2000 ≤ 1 / 2 ^ 190 := by
    unfold MoulinMajority.collision addedTerm own secrets Sealed.OnBytes.moves
    dsimp only [Gains.counted, sized]
    norm_num
  unfold loss
  show _ + ∑ κ ∈ range r, _ + _ + _ + _ ≤ _
  linarith
theorem sized_room (h : r ≤ 2048) (z) : Live.Room (sized r) (Live.oneSession (G := sized r) 0 r 32 z [] ∅).committee (Live.oneSession (G := sized r) 0 r 32 z [] ∅).runs 0 :=
  ⟨by show (r + 0) * #((sized r).members 0) ≤ 2 ^ 70; rw [sized_all, sized_card]; omega, le_rfl, Nat.zero_le _, Nat.zero_le _⟩
theorem sized_ne : ((sized r).members 0).Nonempty := card_pos.1 (by rw [sized_all, sized_card]; decide)
namespace Witness
/-- With up to 2,048 runs of key generation. -/
theorem at_size : AtSizeMany := by
  refine atSize_of (by decide) (fun z => Live.keygen_figure _ _ 0 sized_ok (sized_room le_rfl z) sized_ne rfl) ?_
  have := ratio_le (G := sized 2048) (by norm_num [sized]) (by norm_num [sized])
  have c : checkError (sized 2048) = 1 / 2 ^ 259 := by norm_num [checkError, sized]
  rw [c, add_div]
  have : samplerFactor (sized 2048) / 2 ^ 90 ≤ 1.001 / 2 ^ 90 := by gcongr
  norm_num at this ⊢; linarith
/-- With one run, and so one key. -/
theorem at_size_one_key : AtSizeOne := by
  refine atSize_of (ε' := checkError (sized 1) + (1 + ((1024 : ℕ) - 1) * (1 / 2 ^ 17)) ^ 1 / (1024 : ℕ) ^ (0 + 1) + (1 + ((1024 : ℕ) - 1) * (1 / 2 ^ 11)) ^ 1 / (1024 : ℕ) ^ (0 + 1) +
    samplerFactor (sized 1) * (((1 + 12 * (1024 : ℕ)) / 13) ^ 1 / (1024 : ℕ) ^ (1 - 0 - 0))) (by decide)
    (fun z => Live.keygen_bound _ _ 0 0 0 1024 1024 1024 sized_ok (sized_room (by decide) z) sized_ne (by decide) (by decide) (by decide)) ?_
  have := ratio_le (G := sized 1) (by norm_num [sized]) (by norm_num [sized])
  have c : checkError (sized 1) = 1 / 2 ^ 259 := by norm_num [checkError, sized]
  rw [c]
  norm_num at this ⊢; linarith
end Witness
end Refine.MoulinSealedBound
