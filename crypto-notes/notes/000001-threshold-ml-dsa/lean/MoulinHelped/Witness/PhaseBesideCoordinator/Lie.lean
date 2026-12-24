import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Simulation.LinkPlan
import MoulinHelped.Witness.PhaseBesideCoordinator.Gather
import MoulinHelped.Witness.Runs.BatchNfRun
import MoulinHelped.Witness.Runs.MoreSigCoin
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Beside
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Packed.CoordinatorWitness.Run (walk_afterH cat_symbols)
variable {G : Setup}

attribute [local irreducible] batchProgram in
theorem run_four (S : Finset (Party G)) (key : KeyInfo) (W : Finset ℕ) (e : ℕ → Affine) (l : ℕ → ℕ) :
    (Task.batch S key ⟨4, 0, 0, W⟩ : Task G).plan.program e l = batchProgram (Task.batch S key ⟨4, 0, 0, W⟩ : Task G).row (cell true) e 4 l := rfl
theorem follows_live (hG : G.Ok) (g : Oracles) {t : Task G} (ht : t.Ok) (hall : t.parties = univ) {S : Finset (Party G)}
    {key : KeyInfo} {W : Finset ℕ} (htb : t = .batch S key ⟨4, 0, 0, W⟩) (hne : (hon t).Nonempty) {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) (c : Party G → ℕ) :
    ∃ T r N κ, (∀ A : ℕ → CorruptReply G, (∀ n < N, (A (n + 2)).mute = ∅ ∧ (A (n + 2)).streams = 0 ∧ (A (n + 2)).spoil = (fun _ => ∅) ∧
        (A (n + 2)).said = fun j => .sent (sentAfter t T δ r n j)) → Follows g t key T δ r c A N κ) ∧
      (κ.revealed 0).isSome ∧ ∀ u : ℕ → Vals, ∃ e : ℕ → Vals, ∀ j ∈ hon t,
        MoulinMajority.cut (2816, 0) (curve t.f u (G.point j) - κ.out j (own' t T δ j) .keyMask) = curve t.f e (G.point j) := by
  have hn : t.receivers = ∅ := by rw [htb]; rfl
  have hk : t.slots = 0 := by rw [htb]; rfl
  have hK : 4 ≤ t.attempts ∧ t.attempts ≤ 32 := by subst htb; exact ⟨ht.2.2.2.1, ht.2.2.2.2.1⟩
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htb; show _ ≤ _ + _ + 32 + _ + _; omega
  have hF := planned G hG t ht hk
  obtain ⟨T, hT, -, htot⟩ := exists_totalsC shifts hG t ht hn hF δ fun n => if n < t.plan.signs then zeroSign n else 0
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := not_bad_of t ht _
    (fun n hn => by rw [htot n (by omega), if_pos hn]; exact zeroSign_ne n) fun c hc => by rw [htot _ (by omega), if_neg (by omega)]
  let u : Finset (Fin 64) := Iio ⟨t.attempts, by omega⟩
  have hu : #u = t.attempts ∧ ∀ c ∈ u, c.val < 2 * t.attempts :=
    ⟨by simp [u], fun c hc => by have : c.val < t.attempts := Fin.lt_def.1 (mem_Iio.1 hc); omega⟩
  let r₀ := hubFields t c u 0
  let r := hubFields t c u (wordOf t (g (Ora.a key.rho)) (V t T δ r₀ 2).broadcast fun n =>
    ∑ i ∈ t.rounders, ((sentAfter t T δ r₀ 2 i).toCoordinator n).2)
  have hL : L t T δ r 2 = L t T δ r₀ 2 := by
    simp only [L, replies]; rfl
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := ⟨by
    show #(u.image (·.val)) = _; rw [card_image_of_injective _ Fin.val_injective, hu.1], fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (show x ∈ u.image (·.val) from hx); exact mem_range.2 (hu.2 y hy)⟩
  obtain ⟨N, κ, -, hd, hmin⟩ := batch_first planned hG t ht (by omega) T δ r haud hb
  have hin : ∀ j, j ∈ t.parties := fun j => hall ▸ mem_univ j
  obtain ⟨i, hi⟩ := id hne
  have h1 : 1 < N := by
    by_contra h
    have hd₀ := hd i (hin i)
    interval_cases N
    · obtain ⟨k, hk1⟩ := after_zero t T δ r i; rw [hk1] at hd₀; cases hd₀
    · obtain ⟨k, hk1⟩ := after_one t T δ r i; rw [hk1] at hd₀; cases hd₀
  refine ⟨T, r, N, κ, fun A hA => ⟨⟨hG, ht⟩, hall, ⟨S, _, rfl, htb⟩, hne, hδ, hT, rfl, rfl, ⟨u, hu, rfl⟩, ?_, fun _ => rfl, h1,
    calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j _ => hd j (hin j)) fun n h j _ => hmin n h j (hin j),
    fun n h j => after_fly_of t T δ r h (hd j (hin j)) (hmin n h j (hin j)), fun j => hd j (hin j), hA⟩, ?_, fun v => ?_⟩
  · simp only [sentAfter, V, hL]; rfl
  · obtain ⟨r₂, out, -, hκ, hsq, -, -, hsem⟩ := pass_sem planned hG ht hn (agree_ownOf t T (dithOf t δ))
      (replies_true t _ r (N := N) fun _ => haud) (hd i (hin i))
    have hz : ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = zeroSign n := fun n hn => by rw [htot n (by omega), if_pos hn]
    have e4 : t.plan.signs = 62716 * 4 := by rw [htb]; rfl
    have hy : ∀ n, n < 62716 * 4 → (r₂.sum n).1 = Find.totals t (own' t T δ) false n ^ 2 ∧ Find.totals t (own' t T δ) false n = zeroSign n :=
      fun n hn => have hn' : n < t.plan.signs := by omega
        ⟨(hsq n hn').1, hz n hn'⟩
    have lv (i) := live_lt t r₂ (by omega) i hk
    subst htb
    rw [run_four] at hsem
    rw [hκ]
    exact (More.zero_out (r := (Task.batch S key ⟨4, 0, 0, W⟩ : Task G).row) lv hy hsem).1
  · obtain ⟨out, r₃, hκ, hout⟩ := done_ended hF hn ((member_done hk).1 (hd i (hin i)))
    obtain ⟨a, ha⟩ := Find.points_onCurve hG ht hn (agree_ownOf t T (dithOf t δ))
    obtain ⟨b, hb⟩ := lined_entry hout r₃ (o := own' t T δ) ⟨a true, fun j _ => ha true j (by simp [Task.dealtTo, hn, hin])⟩ 0 v
    refine ⟨fun m => cutL (2816, 0) (v m - b m .keyMask), fun j hj => ?_⟩
    have hm := congrFun (hb j hj) .keyMask
    simp only [update_of_ne (show Output.keyMask ≠ Output.pad by simp), update_of_ne (show Output.keyMask ≠ Output.key by simp),
      Pi.single_zero, Pi.zero_apply, add_zero] at hm
    rw [hκ, hm, ← map_curve]
    show cutL (2816, 0) _ = _
    congr 1
    simp only [curve, Finset.sum_apply, Pi.smul_apply, smul_sub, ← Finset.sum_sub_distrib]

variable {g : Oracles} {B : Cheaters G} {β : Type} (t : Task G) (i : Party G) {S H : Finset (Party G)} {v : View G} {x : Party G → Coordinator G (Response G)}
  {new opens : Bool} {c : Party G → ℕ} {due : Option Vals} {m m₁ : CoordRuns G} {σ σ₁ : B.σ × GameState G}
  {Φ : Finding G ⊕ Option β × (Party G → ℕ) → B.σ × GameState G → Prop} {φ : β → Option ReadyBatch} {p : PostCommit G β} {q : Party G → PostCommit G (Option ReadyBatch)}
  {own : Party G → OutputShares} {a : CorruptReply G} {w : Party G → Response G} {at' : Party G → ℕ × ℕ} {f : Party G → Outgoing G OutputShares}
  {k : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
theorem late_stepC (ha : a.streams = 0 ∧ a.spoil = fun _ => ∅) (hp : φ <$> (servedW g p).2 = q i) (hq : ∀ j, q j = .send (f j) (k j))
    (hw : ∀ j, w j = .sent ((f j).body (own j))) (sp : (f i).spread = true ↔ lateSpread H q) (he : (f i).echo ≠ ∅)
    (hg : Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) {pts : Party G → Vals}
    (hpts : ∀ j, pts j = if (f i).spread then ((f j).body (own j)).toCoordinator else ((f j).body (own j)).entry j)
    (hdue : ∀ d ∈ due, ∀ j, pts j = codeword t.f d (G.point j)) {F : ℕ → Vals}
    (hf : (if (f i).lists then fit G.point t.parties t.f pts else some 0) = some F)
    (next : ∀ (p' : PostCommit G β) (v' : View G), v' = lateView t H own q →
      φ <$> (servedW g p').2 = (servedW g (k i (lateView t H own q).broadcast (lateGot t H own q i))).2 →
      Can g B (coordAfterCommit t i S p' v' (fun j => move (.online (.next ((if new then fun j => (at' j).2 else c) j) v'.broadcast (v'.priv j)))) false false
        (if new then fun j => (at' j).2 else c) (if (f i).spread then F 0 else none)) m₁ σ₁ Φ) :
    Can g B (coordAfterCommit t i S p v x new opens c due) m σ Φ := by
  refine late_served t i p ?_
  obtain ⟨k', e, hk⟩ := map_fly (hp.trans (hq i))
  have hv : formReply t (f i).spread a (fun j => (w j).body) {} = lateView t H own q := by
    rw [show (f i).spread = decide (lateSpread H q) by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact sp]
    simp only [lateView, honest, formReply, ha.1, ha.2, hq, hw, Response.body]
  have hp' (j) : (if (f i).spread ∨ (f i).echo = ∅ then (w j).body.toCoordinator else (w j).body.entry j) = pts j := by
    simp only [hpts, hw, he, or_false, Response.body]
  obtain ⟨y, m₂, σ₂, go, fin⟩ := next (k' (lateView t H own q).broadcast (lateGot t H own q i)) _ hv (by rw [hk, served_map])
  refine ⟨y, m₂, σ₂, e ▸ Packed.CoordinatorWitness.Run.late_fly t i hg (fun j _ => ⟨_, hw j⟩) (fun j _ d hd => (hp' j).trans (hdue d hd j)) (f := F)
    (by rw [funext hp', ← hf]; simp only [he, or_false]) he ?_, fin⟩
  rw [← got_eq t H own sp i, ← hv] at go
  exact go
variable (own) (no : Party G → ℕ) (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch)) (xs : List (Move G)) (A : ℕ → CorruptReply G) (e : ℕ)
theorem logged_keeps (a : OnlineRun G) : ∀ (l : List Ask) (s : State G), (logged s a l).attemptsSpent = s.attemptsSpent ∧ s.reports ⊆ (logged s a l).reports
  | [], _ => ⟨rfl, fun _ => id⟩
  | x :: l, s => let ⟨u, v⟩ := logged_keeps a l (afterAsk s a x)
    ⟨u.trans (by cases x <;> rfl), fun y m => v (by cases x <;> first | exact m | exact List.mem_cons_of_mem _ m)⟩
def Tells (g : Oracles) (n : ℕ) (j : Party G) (y : Response G) : Prop :=
  (∀ f k, lq g t (hon t) own q₀ n j = .send f k → y = .sent (f.body (own j))) ∧ ∀ b, lq g t (hon t) own q₀ n j = .done b → ∀ i, y ≠ .complaint i
theorem gather_nextC (hA : (A (e + 1)).mute = ∅) {d : Party G → ℕ} (hdi : Set.InjOn d (hon t)) {N n : ℕ} (hn : n < N)
    (hcalm : LCalmX g t (hon t) own q₀ N) {s : State G} (hs : LHalf g t (hon t) own no D₀ q₀ d n ∅ s) {v : View G}
    (hv : v = lateView t (hon t) own (lq g t (hon t) own q₀ n)) {c : Party G → ℕ} (hc : ∀ j ∈ hon t, c j = d j) (w₀ : World G) (m : CoordRuns G) :
    ∃ w at' m' s', Goes g (listed xs A) (gather t v false fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) m
      ((e + 1 : ℕ), (w₀, s)) (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ LHalf g t (hon t) own no D₀ q₀ d (n + 1) ∅ s' ∧
      (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∈ hon t, Tells t own q₀ g (n + 1) j (w j)) ∧ s.reports ⊆ s'.reports ∧ s'.attemptsSpent = s.attemptsSpent := by
  subst hv
  obtain ⟨w, a, m', ⟨w₁, s₁⟩, hg, hC, hQ, -, rfl, hz2, hz3⟩ := Goes.gather2 (g := g) xs A e hA t _ false
    (fun j => move (.online (.next (c j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast ((lateView t (hon t) own (lq g t (hon t) own q₀ n)).priv j))))
    (fun k z => z.1 = w₀ ∧ LHalf g t (hon t) own no D₀ q₀ d n (More.below t k) z.2 ∧ s.reports ⊆ z.2.reports ∧ z.2.attemptsSpent = s.attemptsSpent)
    (fun j y _ => Tells t own q₀ g (n + 1) j y)
    (fun j hj z ⟨h1, h2, h3, h4⟩ => by
      obtain ⟨said, s', hfix, hs'⟩ := late_halfX g t (hon t) own no D₀ q₀ d hdi hn hcalm h2 hj (not_below t j)
      have e := hfix
      have hc' := h2.runs j hj; rw [if_neg (not_below t j)] at hc'
      obtain ⟨f, k, hf, -, -⟩ := hcalm.fly n hn j hj
      rw [late_one g z.2 (d j) _ hc' _ _ (late_takeX g t (hon t) own no D₀ q₀ hn hcalm d h2 hj hf), ← lq_succ_of_fly g t _ own q₀ hf] at e
      have lt := (List.getElem?_eq_some_iff.1 hc').1
      have lk := (logged_keeps (lateHeard (lrun g t (hon t) own no D₀ q₀ n j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast)
        (servedLog g (k (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast (lateGot t (hon t) own (lq g t (hon t) own q₀ n) j))).1
        { z.2 with runs := z.2.runs.set (d j) (lateHeard (lrun g t (hon t) own no D₀ q₀ n j) (lateView t (hon t) own (lq g t (hon t) own q₀ n)).broadcast) }).symm
      have fin : (z.2.reports ⊆ s'.reports ∧ s'.attemptsSpent = z.2.attemptsSpent) ∧ Tells t own q₀ g (n + 1) j said := by
        unfold Tells
        cases hq : lq g t (hon t) own q₀ (n + 1) j with
        | send f' k' =>
          rw [hq, late_fly g _ (d j) _ ((congrArg (·[d j]?) (logged_runs ..).1).trans (List.getElem?_set_self lt)) f' k'] at e
          cases pure_inj e
          refine ⟨lk, fun _ _ e => ?_, nofun⟩
          cases e
          exact congrArg (fun o : ℕ × OutputShares => Response.sent (f'.body o.2)) (lrun_own g t (hon t) own no D₀ q₀ hf)
        | done b => rw [hq, late_done] at e; cases pure_inj e
                    refine ⟨lk, nofun, fun _ _ i => ?_⟩
                    generalize (logged _ _ _).runs[d j]? = x
                    rcases x with _ | x; · nofun
                    simp only [Option.elim, OnlineRun.deposit]; split_ifs <;> nofun
        | fail => rw [hq] at e; cases pure_inj e; exact ⟨lk, nofun, nofun⟩
        | ask x k => exact absurd hq (hcalm.noask (n + 1) hn j hj x k)
      refine ⟨said, (z.1, s'), fun m σ => Goes.move _ m σ ?_, fin.2, h1, by rwa [below_in t hj], fun _ u => fin.1.1 (h3 u), fin.1.2.trans h4⟩
      rw [hc j hj]
      exact walk_afterH g _ z.1 z.2 s' said hfix)
    (fun j hj z ⟨h1, h2, h3⟩ => ⟨h1, by rwa [below_out t hj], h3⟩) m (w₀, s) ⟨rfl, by rwa [below_zero], fun _ => id, rfl⟩
  rw [below_all] at hz2
  exact ⟨w, a, m', s₁, hg, LHalf.nextC g t _ own no D₀ q₀ hz2, hC, hQ, hz3⟩
theorem slot_inj (b : ℕ) : Set.InjOn (More.slot t b) (hon t) := by
  have lt {i j : Party G} (hi : i ∈ hon t) (h : i.val < j.val) : #(More.below t i) < #(More.below t j) :=
    card_lt_card ⟨fun x u => mem_filter.2 ⟨(mem_filter.1 u).1, (mem_filter.1 u).2.trans h⟩, fun u => not_below t i (u (mem_filter.2 ⟨hi, h⟩))⟩
  intro i hi j hj e
  simp only [More.slot, Nat.add_left_cancel_iff] at e
  rcases lt_trichotomy i.val j.val with h | h | h
  exacts [absurd e (lt hi h).ne, Fin.ext h, absurd e (lt hj h).ne']
theorem gather_enterC (hA : (A (e + 1)).mute = ∅) {key : KeyInfo} {K : Size} (hK : K.slots = 0) {T δ r}
    (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support) {c c' : Party G → ℕ}
    (hc : ∀ j ∈ hon (.batch univ key K), c' j = c j) {n : ℕ} (hn : 1 ≤ n) (hcalm : CalmC (.batch univ key K) T δ r (n + 1)) {κ : PrepResult G}
    (hd : ∀ j, after (.batch univ key K) j (L (.batch univ key K) T δ r (n + 1)) = .done κ) {w₀ : World G}
    (hw : HalfC (.batch univ key K) T δ r c n ∅ w₀) (s : State G) {v : View G}
    (hv : v.broadcast = (V (.batch univ key K) T δ r n).broadcast ∧ v.priv = (V (.batch univ key K) T δ r n).priv) (m : CoordRuns G)
    (ho : ∀ j ∈ hon (.batch univ key K), own j = keepB T δ r univ key K w₀.committed n (fun _ => κ) s j) :
    let t : Task G := .batch univ key K; let q₀ := fun j => batchQ t key (D t T δ r (n + 1)) κ.revealed j
    ∃ w at' m' w' s', Goes g (listed xs A) (gather t v false fun j => move (.reply (c' j) v.broadcast (v.priv j))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w', s')) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧
      (∀ j ∈ hon t, Tells t own q₀ g 0 j (w j) ∧ (at' j).2 = More.slot t s.runs.length j) ∧ s'.reports = s.reports ∧ s'.attemptsSpent = s.attemptsSpent ∧
      LHalf g t (hon t) own (fun j => (entryAt t T δ r w₀.committed n j κ).runNo) (D t T δ r (n + 1)) q₀ (More.slot t s.runs.length) 0 ∅ s' := by
  intro t q₀
  choose f k hq he using fun j => batchQ_fly t key (D t T δ r (n + 1)) κ.revealed j
  have dg (P j) : (entryAt t T δ r P n j κ).transcript = D t T δ r (n + 1) := Transcript.after_plain (d := D t T δ r (n + 1)) hK
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, -, -, -, -, h4, h5, -, h6⟩ := Goes.gather2 (g := g) xs A e hA t v false
    (fun j => move (.reply (c' j) v.broadcast (v.priv j)))
    (fun i z => HalfC t T δ r c n (More.below t i) z.1 ∧ (z.1.committed = w₀.committed ∨ z.1.committed = passedAfter w₀.committed (rid₀ t T δ r)) ∧
      z.2.stored = s.stored ∧ z.2.reports = s.reports ∧ z.2.attemptsSpent = s.attemptsSpent ∧ z.2.runs.length = s.runs.length + #(More.below t i) ∧ ∀ j ∈ More.below t i,
        z.2.runs[More.slot t s.runs.length j]? = some (settleRun ⟨j, D t T δ r (n + 1), ((entryAt t T δ r w₀.committed n j κ).runNo, own j), [], none, none⟩ (q₀ j)) ∧
        (j, D t T δ r (n + 1), ((f j).body (own j)).entry) ∈ z.2.tags)
    (fun j y c => y = .sent ((f j).body (own j)) ∧ c.2 = More.slot t s.runs.length j)
    (fun j hj ⟨w, s'⟩ ⟨hw₁, hpa, hrec, hrep, hmet, len, had⟩ => by
      have en : entryAt t T δ r w.committed n j κ = entryAt t T δ r w₀.committed n j κ := by
        rcases hpa with e | e <;> rw [show w.committed = _ from e]; exact entryAt_idem ..
      have hy := enter_says (g := g) (entryAt t T δ r w₀.committed n j κ) key K (by rw [dg]; rfl) s' (f := f j) (k := k j) (by rw [dg]; exact hq j)
      have ow : update (entryAt t T δ r w₀.committed n j κ).out .key (MoulinMajority.cut (2944, 1280) ((s'.share t (entryAt t T δ r w₀.committed n j κ).party).getD 0)) = own j := by
        simp only [ho j hj, keepB, State.share, t, show s'.stored = s.stored from hrec]; rfl
      dsimp only at hy
      rw [ow] at hy
      obtain ⟨w', hst, hw', -, hp, -⟩ := step_passC g t T δ r (s', false) c (half_inj t T δ r hw) (Nat.lt_succ_self n) hcalm hw₁
        hj (not_below t j) (fun h => absurd h (by omega)) (hd j)
        (.sent ((f j).body (own j)), enteredBatch univ key K (entryAt t T δ r w₀.committed n j κ) (own j) s') (by rw [show (w, s').1.committed = w.committed from rfl, en]; exact hy)
      have tg : s'.tags ⊆ (enteredBatch univ key K (entryAt t T δ r w₀.committed n j κ) (own j) s').tags := fun x u => by
        simp only [enteredBatch, batchTags]; split; split_ifs; exacts [List.mem_cons_of_mem _ u, u, u]
      refine ⟨_, (w', enteredBatch univ key K (entryAt t T δ r w₀.committed n j κ) (own j) s'), fun m σ => Goes.move _ m σ ?_, ⟨rfl, len⟩,
        by rwa [below_in t hj], .inr ?_, hrec, hrep, hmet, ?_, fun i hi => ?_⟩
      · rw [hc j hj, hv.1, hv.2]; exact walk_of_mem g T δ hδ hst
      · rcases hpa with e | e <;> rw [hp, show w.committed = _ from e]; exact passedAfter_idem ..
      · rw [below_in t hj, card_insert_of_notMem (not_below t j), ← add_assoc, ← len]; exact List.length_append
      · rcases mem_insert.1 (below_in t hj ▸ hi) with rfl | hi
        · refine ⟨?_, ?_⟩
          · rw [More.slot, ← len]; simp only [enteredBatch, batchRun0, dg]; exact List.getElem?_concat_length
          · have : batchQ t key (D t T δ r (n + 1)) κ.revealed i = _ := hq i
            simp only [enteredBatch, batchTags, dg, entryAt_fields, t] at this ⊢
            simp only [this, he i]; split_ifs with u; exacts [List.mem_cons_self, (u (mem_univ i)).elim]
        · exact ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.1 (had i hi).1).1).trans (had i hi).1, tg (had i hi).2⟩)
    (fun j hj z h => by rwa [below_out t hj]) m (w₀, s) ⟨by rwa [below_zero], .inl rfl, rfl, rfl, rfl, by simp [below_zero], by simp [below_zero]⟩
  rw [below_all] at h6
  have q0 (j) : lateAt g t (hon t) own q₀ 0 j = ([], .send (f j) (k j)) := by simp only [lateAt, q₀, hq j]; rfl
  refine ⟨w, a, m', w', s', hg, hC, fun j hj => ⟨⟨fun f' k' u => ?_, fun b u => ?_⟩, (hQ j hj).2⟩, h4, h5,
    fun j hj => ?_, fun i hi m hm f' k' hf _ => ?_, fun i _ m hm key sh u => ?_, fun i _ m hm key u => ?_⟩
  · rw [lq, q0] at u; cases u; exact (hQ j hj).1
  · rw [lq, q0] at u; cases u
  · rw [if_neg (notMem_empty j), (h6 j hj).1, lrun, lq, q0]; exact congrArg _ (congrArg _ (hq j))
  all_goals obtain rfl : m = 0 := by simpa using hm
  · rw [lq, q0] at hf; cases hf; exact (h6 i hi).2
  all_goals rw [q0] at u; cases u
theorem gather_openC (hA : (A (e + 1)).mute = ∅) (hD : D₀.task = t) {p : Party G → ReadyBatch} {c : Party G → ℕ} (inj : Set.InjOn c (hon t)) (msg : Bytes)
    (w₀ : World G) (s : State G) (met : s.attemptsSpent + G.n ≤ G.maxAttempts) (img : ∀ j, (p j).image 0 ≠ none)
    (runs : ∀ j ∈ hon t, ∃ a ∈ s.runs[c j]?, a.party = j ∧ a.transcript = D₀ ∧ a.result = some (some (p j))) (v : View G) (m : CoordRuns G) :
    ∃ w at' m' s', Goes g (listed xs A) (gather t v true fun j => move (.online (.sign (c j) [0] msg))) m ((e + 1 : ℕ), (w₀, s))
      (A (e + 1), w, at') m' ((e + 2 : ℕ), (w₀, s')) ∧ (∀ j ∈ G.corrupt, w j = (A (e + 1)).said j) ∧ (∀ j ∈ hon t, ∃ b, w j = .sent b) ∧
      s'.reports = s.reports ∧ ∀ j ∈ hon t, ∃ a ∈ s'.runs, a.party = j ∧ a.transcript = waveDg D₀ [0] msg := by
  subst hD
  obtain ⟨w, a, m', ⟨w', s'⟩, hg, hC, hQ, -, rfl, h2, -, -, -, h5⟩ := Goes.gather2 (g := g) xs A e hA D₀.task v true
    (fun j => move (.online (.sign (c j) [0] msg)))
    (fun i z => z.1 = w₀ ∧ z.2.reports = s.reports ∧ z.2.attemptsSpent ≤ s.attemptsSpent + i ∧ (∀ j ∈ hon D₀.task, i ≤ j.val → z.2.runs[c j]? = s.runs[c j]?) ∧
      s.runs.length ≤ z.2.runs.length ∧ ∀ j ∈ More.below D₀.task i, ∃ x, s.runs.length ≤ x ∧ ∃ a ∈ z.2.runs[x]?, a.party = j ∧ a.transcript = waveDg D₀ [0] msg)
    (fun j y _ => ∃ b, y = .sent b)
    (fun j hj ⟨w, s'⟩ ⟨h1, hrep, hmet, hold', le, had⟩ => by
      obtain ⟨x, hx, x1, x2, x4⟩ := runs j hj
      have hx' : s'.runs[c j]? = some x := (hold' j hj le_rfl).trans hx
      have hts : [0] ≠ [] ∧ [0].Pairwise (· < ·) ∧ (∀ τ ∈ [0], (p j).image τ ≠ none) ∧
          s'.attemptsSpent + (if x.transcript.task.IsSpender x.party then [0].length else 0) ≤ G.maxAttempts := ⟨by simp, by simp, by simpa using img j, by
        have : j.val < G.n := j.2
        dsimp only at hmet; split_ifs <;> simp <;> omega⟩
      obtain ⟨y, s₂, hfix, len, -, -, -, rp, -, -, mt, oth, new⟩ := wave_step g s' (c j) x hx' (p j) x4 [0] msg hts
      obtain ⟨k₀, hq, hk⟩ := signing_start x.transcript.task x.party (p j) [0] msg
      obtain ⟨f, k, hf, -⟩ := hk (muAt g (p j) msg)
      have sy := wave_says s' (c j) x hx' (p j) x4 [0] msg hts hfix (f := f) (k := k) (by simp only [waveQ, hq]; exact hf)
      have lt (i) (hi : i ∈ hon D₀.task) : c i < s.runs.length := let ⟨_, u, _⟩ := runs i hi; (List.getElem?_eq_some_iff.1 u).1
      dsimp only at le
      refine ⟨y, (w, s₂), fun m σ => Goes.move _ m σ (walk_afterH g _ w s' s₂ y hfix), ⟨_, sy⟩, h1, rp.trans hrep, ?_, fun i hi u => ?_,
        by dsimp only; omega, fun i hi => ?_⟩
      · dsimp only at hmet ⊢; rw [mt]; split_ifs <;> simp <;> omega
      · exact (oth _ (fun e => by have := inj hi hj e; subst this; omega) (by have := lt i hi; omega)).trans (hold' i hi (by omega))
      · rcases mem_insert.1 (below_in D₀.task hj ▸ hi) with rfl | hi
        · exact ⟨_, le, _, new, (settleRun_fields _ _).1.trans x1, (settleRun_fields _ _).2.2.trans (by rw [x2]; rfl)⟩
        · obtain ⟨y, a, b, u, v⟩ := had i hi
          exact ⟨y, a, b, (oth y (by have := lt j hj; omega) (List.getElem?_eq_some_iff.1 u).1).trans u, v⟩)
    (fun j hj z ⟨a, b, c, d, e, f⟩ => ⟨a, b, by omega, fun i hi u => d i hi (by omega), e, by rwa [below_out _ hj]⟩) m (w₀, s)
    ⟨rfl, rfl, le_rfl, fun _ _ _ => rfl, le_rfl, by simp [below_zero]⟩
  rw [below_all] at h5
  exact ⟨w, a, m', s', hg, hC, hQ, h2, fun j hj => let ⟨_, _, a, u, v⟩ := h5 j hj; ⟨a, List.mem_of_getElem? u, v⟩⟩
end MoulinHelped.Witness.Beside
