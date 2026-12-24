import MoulinHelped.Sealed.Keys.Witness.Again
import MoulinHelped.Sealed.Keys.Layer
import MoulinHelped.Sealed.Witness.Signs
/-! # The batch, the deposit and the four-round phase of Sealed/Witness on given shares -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Sealed.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinHelped.Sessions (types pairOf share holding mine asked)
open MoulinHelped.Witness hiding honest Keys Ready Signs
open MoulinHelped.Fast.Witness (duo0 duo0_ok batch_data zeroPick shares_zero steer_const)
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

attribute [local irreducible] pickOffset least
theorem Again.signs {key : KeyInfo} {cy : ℕ → Vals} (home : key.committee = 0) {W dec} (hW : Wire.Undoes W dec) :
    ∃ (T : Table duo0) (N : ℕ) (rr : _) (p : ReadyBatch), ∀ o : Tables duo0, ora o = Chain.table → (∀ x y z i c, ditherAt i (o (.inr (.dither x y z i c))) = 0) →
      (∀ k u p a b, o (.inr (.streams (o (.inr (.keyed k (.run (o (.inr (.hash (.rid (task key) u)))) p)))) a b)) = T a b) →
      let F := Keys.formOf W; let st (i : Party duo0) : Store duo0 := ([(i, key, curve 1 cy (duo0.point i))], 0, 0)
      let z : Request (types duo0 Unit) := ⟨holding duo0 Unit F.level [key] key, (task key).signers, [], .attempts [0]⟩
      ∃ σ c a, ran o (network F dec key ⟨4, 0, 0, {1, 2}⟩ N rr j₀ p z none none) ⟨⟨([], ()), []⟩, fun i => (st i, {}), ()⟩ = (some σ, c) ∧ At c st [z] (task key) a ∧
        (∀ i ∈ (task key).signers, ∃ b ∈ (a i).memory.phases 1, b.log.length = 4) ∧ ∀ msg, fixed Chain.table (KeyOnly.accepts hash 55 (key.pk 0) msg σ) = .pure True := by
  let s : State duo0 := ⟨[], [], (List.finRange 3).map fun i => (i, key, curve 1 cy (duo0.point i)), [], [], 0, {}⟩
  obtain ⟨T, rr, N, κ, p, hN, calm, bare, done, hL, hpd, hpk, hpA, him, zero⟩ := batch_data (s₀ := s) (u := cy) Chain.table duo0_ok rfl j₀ (task_ok home)
    (fun j => ⟨_, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩) fun x m _ => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; rfl
  obtain ⟨-, nar⟩ := decodes duo0 duo0_ok (by decide)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by omega⟩
  refine ⟨T, n + 1 + 1, rr, p, fun o' ho hδ hT => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : (x : Point duo0) → x.Ans, o' = fun z => match z with | .inl z => Chain.table z | .inr x => g x :=
    ⟨fun x => o' (.inr x), funext fun z => by cases z; exacts [congrFun ho _, rfl]⟩
  set o : Tables duo0 := fun z => match z with | .inl z => Chain.table z | .inr x => g x
  intro F st z
  let t := task key
  let u (j : Party duo0) := update (κ.out j (own' t T (fun _ => 0) j)) .key (cut (2944, 1280) ((s.share t j).getD 0))
  let q₀ (j) := batchQ t key (D t T (fun _ => 0) rr (n + 1 + 1)) κ.revealed j
  have hs (i) : share (st i).1 (whole duo0 key (4, {1, 2})) i = some (curve 1 cy (duo0.point i)) := by simp [st, Sessions.share, State.share, Task.parties]
  have hs' (i) : s.share t i = some (curve 1 cy (duo0.point i)) := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, by simp⟩ :
      (s.stored.find? fun y => y.1 = i ∧ y.2.1 = key).isSome)
    have e : x.1 = i := by have := List.find?_some hx; exact (of_decide_eq_true this).1
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hx)
    cases e
    simp only [State.share, t, Task.parties, mem_univ, if_true, hx, Option.map_some]
  have hH : ∀ y, ora o (Ora.h y) = Chain.full := fun _ => rfl
  have sg : t.signers = {j₀, ⟨1, by decide⟩} := signers_eq key
  have fair : Again.Fair F o (fun _ => 0) st dec key (4, {1, 2}) T rr (n + 1 + 1) := ⟨fun _ _ => rfl, rfl, hδ, hT, calm,
    bare, hW, fun i => (nar _ _ _ i (task_ok home) rfl).1, fun i => (nar _ _ _ i (task_ok home) rfl).2.1,
    fun i => ⟨task_ok home, rfl, mem_univ _, by rw [hs]; rfl⟩⟩
  obtain ⟨th, nn, y, c₀, w₁, c₁, e₀, e₁, b₁⟩ := Again.before_one fair ([], ())
  obtain ⟨x₂, c₂, e₂, b₂⟩ := Again.before_steps fair n 1 one_ne_zero (by omega) b₁
  rw [Nat.add_comm 1 n] at b₂
  obtain ⟨x₃, c₃, e₃, b₃⟩ := Again.commit_round (u := u) (q₀ := q₀) (κ := fun _ => κ) fair (Nat.succ_ne_zero _) done (fun j => by simp only [u, hs, hs']; rfl) (fun _ => rfl) b₂
  have hq : ∀ j, EveryL (Calm1L t) Served (q₀ j) := fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hk (n j) := kinds_lqQ t Chain.table univ u q₀ _ hq (fun j => Kinds.map _ (kinds_loading _ j _ _ _)) n j
  have fly (n) (hn : n < 2) (j) : ∃ s k, lq Chain.table t univ u q₀ n j = .send s k := let ⟨s, k, e, _⟩ := hL.fly n hn j (mem_univ _); ⟨s, k, e⟩
  obtain ⟨x₄, c₄, e₄, b₄⟩ := (load_round (o := o) (key := key) (n₀ := (4, {1, 2})) (u := u) (q₀ := q₀) (N := 2) (n := 0) fair.keyed hW hL (by decide) hq (spread_of (q := lq Chain.table t univ u q₀ 0) j₀ (fly 0 (by decide)) (hk 0)) b₃).1 fun j => by
    obtain ⟨s₀, k₀, e₀⟩ := fly 0 (by decide) j
    obtain ⟨s₁, k₁, e⟩ := fly 1 (by decide) j
    have ev := (lateAt_everyQ t Chain.table univ u q₀ hq 0 j).1
    have en : Each Narrow (lq Chain.table t univ u q₀ 0 j) := by
      rw [lq, lateAt, served_same _ (hq j)]; exact each_served _ (Each.bind (fair.load j _ _) fun _ => trivial)
    rw [e₀] at ev en
    have := each_served Chain.table (en.2 (lateView t univ u (lq Chain.table t univ u q₀ 0)).broadcast (lateGot t univ u (lq Chain.table t univ u q₀ 0) j))
    rw [← served_same _ (ev.2 _ _), ← lq_succ_of_fly _ _ _ _ _ e₀, e] at this
    exact ⟨s₁, k₁, e, this.1 _⟩
  obtain ⟨N₀, tj⟩ : ∃ N₀, ∀ δ j, termOf key (4, {1, 2}) u p δ j = cutL N₀ (δ j) := ⟨_, fun δ j => by
    have : depositProducts t p (update (u j) .pad (δ j)) = 0 := deposited_zero p (by rw [update_of_ne (show Output.macKeys ≠ .pad from nofun)]; exact (zero j).1)
    simp only [termOf, depositShare, update_self]
    rw [show depositProducts (whole duo0 key (4, {1, 2})) p (update (u j) .pad (δ j)) = 0 from this, smul_zero, zero_add]; rfl⟩
  have nar0 : Narrow ({} : Message duo0) := by
    have : Narrow { sum := termOf key (4, {1, 2}) u p 0 j₀ } := (nar _ _ _ j₀ (task_ok home) rfl).2.2 p _
    rwa [(tj 0 j₀).trans (map_zero _)] at this
  obtain ⟨x₅, c₅, a₅, rid, δ, hδ₀, e₅, p₅, ⟨at₅, s₅⟩, car₅⟩ := (load_round (o := o) (key := key) (n₀ := (4, {1, 2})) (u := u) (q₀ := q₀) (N := 2) (n := 1) fair.keyed hW hL (by decide) hq
    (spread_of (q := lq Chain.table t univ u q₀ 1) j₀ (fly 1 (by decide)) (hk 1)) b₄).2 p hpd (fun δ j => (nar _ _ _ j (task_ok home) rfl).2.2 p _) nar0
  let τ := termOf key (4, {1, 2}) u p δ
  let tm := ∑ i ∈ t.holders \ t.signers, τ i
  have whole₀ : ∑ i ∈ t.signers, τ i + tm = 0 := by
    rw [add_comm, show tm = ∑ i ∈ univ \ t.signers, τ i from rfl, sum_sdiff (subset_univ _)]
    simp only [τ, tj]; rw [← map_sum, hδ₀, map_zero]
  obtain ⟨sd, sd', op⟩ := car₅.opened (D := F) c₅
  obtain ⟨w₆, c₆, e₆, p₆, at₆⟩ := at₅.approve (o := o) z
  let x (j : Party duo0) : OutputShares := update (u j) .part (τ j)
  have xm (j) : additiveShares t j (x j) .macKeys = 0 := shares_zero t j (by rw [show x j .macKeys = u j .macKeys from update_of_ne (show Output.macKeys ≠ .part from nofun) ..]; exact (zero j).1)
  have xp (j) : additiveShares t j (x j) .part = τ j := (if_pos rfl).trans (update_self ..)
  have xn (j) : additiveShares t j (x j) (.nonce 0) = 0 := shares_zero t j (by rw [show x j (.nonce 0) = u j (.nonce 0) from update_of_ne (show Output.nonce 0 ≠ .part from nofun) ..]; exact (zero j).2)
  choose mu emu using fun j => asked_first (t := t) (i := j) (ora o) p []
  choose a₀ b₀ hb hp h1 ow ht res using fun j => (s₅ j).2
  have rd (j) : ready (a₅ j).memory = true := by simp [ready, hp, res]
  have : Nonempty (Proc duo0) := ⟨a₅ j₀⟩
  choose! b₇ eb₇ fb₇ using fun i (v : i ∈ t.signers) => take_fast (F := F) (o := o) (l := (st i).1) (ar := [z]) (r := z) (x := x i) (p := p) fair.keyed
    (s₅ i).1.th (s₅ i).1.task (s₅ i).1.live (depth_pos (hb i)) (b := b₀ i) (by simp [pool, hp, res]) (ow i) (ht i) v (.head _) rfl
    ⟨h1 i, by rw [hpk]; rfl,
      rfl, nofun, by decide, by simp, fun τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact him⟩ (emu i)
  obtain ⟨c₇, e₇, p₇, at₇, -⟩ := at₆.toSome o t.signers (fun _ => .fast 0 z) _ b₇ eb₇ (fun i v => ⟨(fb₇ i v).1.1, (fb₇ i v).1.2.2.1⟩)
    fun i v => refuses_fast (by rw [(s₅ i).1.task]; exact v)
  have gath {f : Outgoing duo0 OutputShares} {w : Party duo0 → Word duo0} {g : Party duo0 → Vals} (hw : ∀ i ∈ t.signers, (w i).sum = g i) :
      gathered t tm f w = ∑ i ∈ t.signers, g i + (f.body (Pi.single .part tm)).sum := by rw [gathered, sum_congr rfl hw]
  have pads {m : Party duo0 → Vals} {y : Vals} (v) (h : ∑ i ∈ t.signers, m i + y = 0) : ∑ i ∈ t.signers, (m i + padAt o (fun _ => 0) v t.signers i) + y = 0 := by
    rw [sum_add_distrib, pads_cancel, add_zero, h]
  have cr (l n x) : cut (n.1 * l.length, n.2 * l.length) (Brief.rows l n x) = Brief.rows l n x := by rw [Brief.rows, cut_cut, min_self, min_self]
  generalize hw₇ : (fun i => if i ∈ t.signers then _ else Word.nothing) = w₇ at e₇
  have y₁ : gathered t tm (sentW p.A [0] (p.on [0])) w₇ = 0 := by
    have b : ((sentW (G := duo0) p.A [0] (p.on [0])).body (Pi.single .part tm)).sum = 0 := Fast.Witness.sentW_zero (G := duo0) _ _ _ _ fun _ _ => by simp
    refine (gath fun i v => by rw [← hw₇]; simp only [if_pos v, Word.sum]; rfl).trans (sum_true (pads _ ?_) (by rw [b]; exact cut_zero _))
    rw [b, add_zero]
    exact sum_eq_zero fun i _ => Fast.Witness.sentW_zero (G := duo0) _ _ _ _ fun τ hτ => by rw [List.mem_singleton.1 hτ]; exact xn i
  have v₀ : j₀ ∈ t.signers := by rw [sg]; exact mem_insert_self ..
  obtain ⟨w₈, c₈, a₈, v₈, e₈, p₈, at₈, f₈, o₈, -⟩ := onward_ran (t := t) (term := tm) (f₀ := sentW p.A [0] (p.on [0])) (k₀ := fun r _ => shortGv t j₀ p [0] (mu j₀) r.sum)
    (w := w₇) fair.keyed at₇ (fun i (v : i ∈ t.signers) => by rw [if_pos v]; exact (fb₇ i v).1.aged _) (fun i (v : i ∉ t.signers) => by rw [if_neg v]; exact ⟨h1 i, rd i⟩)
    (fun _ => rfl) (f' := fun _ => sentGv t p.maskedKey zeroPick [0] [0] _) (fun _ => rfl) (fun i => asked_second hH p _ _) (fun _ _ h => by cases h) (asked_second hH p _ _)
  rw [y₁] at e₈
  have c₂ : cut (sizeOf t [0] (.testValue zeroPick)) (gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈) = gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈ := by
    rw [gath fun i v => (f₈ i v).2]; exact cut_gathered _ (cr [0] (1, 8) _)
  obtain ⟨w₉, c₉, a₉, v₉, e₉, p₉, at₉, f₉, o₉, -⟩ := onward_ran (t := t) (term := tm) (f₀ := sentGv t p.maskedKey zeroPick [0] [0] 0) (k₀ := fun r _ => shortAcc t j₀ zeroPick [0] r.sum)
    (w := w₈) fair.keyed at₈ (fun i v => (f₈ i v).1) o₈ (s := .testValue zeroPick) (fun _ => rfl)
    (f' := fun i => sentAcc t i zeroPick [0] (gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈))
    (k' := fun i r _ => shortShut t i zeroPick [0] (gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈) r.sum) (fun _ => rfl) (fun i => by rw [c₂]; rfl) (fun _ _ h => by cases h) rfl
  generalize gathered t tm (sentGv t p.maskedKey zeroPick [0] [0] 0) w₈ = rx at e₉ f₉
  have m₃ : ∑ i ∈ t.signers, (((sentAcc t i zeroPick [0] rx).body (additiveShares t i (x i))).sum + padAt o (fun _ => 0) v₉ t.signers i) +
      ((sentAcc t j₀ zeroPick [0] rx).body (Pi.single .part tm)).sum = 0 := pads _ (by
    simp only [fun i => acc_part (t := t) (i := i) j₀ zeroPick [0] rx (xm i), xp]; exact parts_cancel (lin_sentAcc t j₀ zeroPick [0] rx) whole₀)
  have g₃ := gath (f := sentAcc t j₀ zeroPick [0] rx) fun i v => (f₉ i v).2
  have pass (i) (v : i ∈ t.signers) (k) (own : Owns t.signers (sizeOf t [0] (.accept (gvOf [0] rx))) i k) :
      (cut (sizeOf t [0] (.accept (gvOf [0] rx))) (gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉) k).2 +
        ((((sentAcc t i zeroPick [0] rx).body (additiveShares t i (x i))).sum + padAt o (fun _ => 0) v₉ t.signers i) k).2 = 0 := by
    rw [g₃]; exact verdict_true m₃ v k own
  have c₃' : cut (sizeOf t [0] (.accept (gvOf [0] rx))) (gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉) = gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉ := by
    rw [g₃]; exact cut_gathered _ (cr [0] (4, 8 * #t.signers) _)
  obtain ⟨wc, cc, ac, vc, ec, pc, atc, fc, oc, ag⟩ := onward_ran (t := t) (term := tm) (f₀ := sentAcc t j₀ zeroPick [0] rx) (k₀ := fun r _ => shortShut t j₀ zeroPick [0] rx r.sum)
    (w := w₉) fair.keyed at₉ (fun i v => (f₉ i v).1) o₉ (s := .accept (gvOf [0] rx)) (fun _ => rfl)
    (f' := fun i => sentShut t i zeroPick [0] rx (gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉)) (k' := fun _ _ _ => .fail) (fun _ => rfl)
    (fun i => by rw [c₃']; rfl) (fun i v _ => pass i v) rfl
  generalize gathered t tm (sentAcc t j₀ zeroPick [0] rx) w₉ = ry at ec fc
  have y₄ : gathered t tm (sentShut t j₀ zeroPick [0] rx ry) wc = 0 := by
    refine (gath fun i v => (fc i v).2).trans (sum_true (pads _ ?_) (cr [0] (1280, 0) _))
    simp only [fun i => shut_part (t := t) (i := i) rx ry (xm i) (xn i), xp]
    rw [shut_part (x := Pi.single .part tm) rx ry (by simp) (by simp), Pi.single_eq_same]
    exact parts_cancel (Lin.rows [0] (1280, 0) (lin_shutter t [0] ry)) whole₀
  let σ := Correct.assemble (key.pk 0) (enc' 14 0) ⟨least t.row 0 (enc' 14 0) 0, take 48 Chain.full, 0⟩ (Correct.offset (least t.row 0 (enc' 14 0) 0))
  have fin : eval (ora o) (finish t key [] tm 0 (.send (sentShut t j₀ zeroPick [0] rx ry) fun _ _ => .fail, wc)) = some σ := by
    unfold finish
    simp only [eval_bind, eval_pure, y₄, steer_const (ora o) hH, Option.map_some]
    refine congrArg (fun v => some (Correct.assemble _ _ _ v)) (funext fun k => ?_)
    simp only [Pi.add_apply, Pi.zero_apply, Prod.fst_zero, ZMod.val_zero, Nat.cast_zero, zero_add]; rfl
  have all : ran o (network F dec key ⟨4, 0, 0, {1, 2}⟩ (n + 1 + 1) rr j₀ p z none none) ⟨⟨([], ()), []⟩, fun i => (st i, {}), ()⟩ = (some σ, cc) := by
    refine (ran_then o e₀).trans ((ran_then o (ran_pure o () c₀)).trans ((ran_then o e₁).trans ?_))
    rw [Nat.add_sub_cancel, relays_succ, Nat.add_comm 1 n]
    refine (ran_then o ((ran_then o e₂).trans e₃)).trans ((ran_then o ((ran_then o e₄).trans e₅)).trans ((ran_then o (ran_each o op)).trans ?_))
    have e : ∑ i ∈ t.holders \ t.signers, (if i ∈ t.signers then ({} : Message duo0) else { sum := τ i }).sum = tm :=
      sum_congr rfl fun i v => by rw [if_neg (mem_sdiff.1 v).2]
    dsimp only
    rw [show ∑ i ∈ _, _ = tm from e]
    refine (ran_then o e₆).trans ((ran_then o ((ran_lift o ..).trans (congrArg (·, c₆) (emu j₀)))).trans ((ran_then o e₇).trans
      ((ran_then o (show ran o _ c₇ = ((), c₇) from rfl)).trans ((ran_then o e₈).trans ((ran_then o e₉).trans ((ran_then o (show ran o _ c₉ = ((), c₉) from rfl)).trans ((ran_then o ec).trans ?_)))))))
    exact (ran_lift o ..).trans (congrArg (·, cc) fin)
  exact ⟨σ, cc, ac, all, atc, fun i v => let ⟨_, _, _, _, _, _, b, hb, _, _, ln, _⟩ := (fc i v).1; ⟨b, hb, ln⟩,
    fun msg => More.accepted_zero key _ msg _ fun _ => rfl⟩
end MoulinHelped.Sealed.Seen
