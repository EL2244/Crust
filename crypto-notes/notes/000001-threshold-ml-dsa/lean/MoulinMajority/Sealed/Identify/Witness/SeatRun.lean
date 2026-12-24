import MoulinMajority.Sealed.Identify.Proof.CheckedBelow
import MoulinMajority.Sealed.Identify.Witness.EndsRun
import MoulinMajority.Sealed.Identify.Witness.SeatDull
import MoulinMajority.Sealed.Identify.Witness.SeatRound
import MoulinMajority.Sealed.Identify.Witness.SeatValues
import MoulinMajority.Sealed.Identify.Witness.SeatStatement
/-! # The run of Witness/EndsRun, with what its processes hold at the end -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Seen
open MoulinMajority.Sessions (types pairOf share holding mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs
open MoulinMajority.Witness.More hiding Goes
open MoulinMajority.Witness.Beside hiding first
open MoulinMajority.Linking.Mch hiding At
open Shared.Games Shared.Gauss Moulin Moulin.Proof Moulin.Engine
open Moulin.Proof.Box (Ora X)

/-- The table of Sealed/Witness with all hashes 0. -/
def flatTable {G : Setup} (g : Oracles) (T : MoulinMajority.Table G) : Tables G
  | .inr (.hash _) => 0
  | z => table g T z
theorem valid_eq {G : Setup} (t : Task G) (c p part ts m got τ) : (Outcome.phase t c p part ts m got).valid τ =
    (fun y => y.elim False fun y => y.2.2.2.1 ∧ y.2.2.2.2) <$> formed t p part ts m got τ := by
  simp only [Outcome.valid, formed, _root_.map_bind]
  refine bind_congr fun A => bind_congr fun mu => bind_congr fun pick => ?_
  generalize pick τ = x
  generalize Option.map _ (ts.idxOf? τ) = y
  cases x <;> cases y <;> rfl
theorem follows_of {V : Type} {key : KeyInfo} (hkey : key.committee = 0) {T : MoulinMajority.Table (trio 1)} {N κ} (hplain : More.Plain T)
    (hbe : BatchEarly key T (fun _ => 0) batchReplies N (fun _ => κ)) {q : Party (trio 1) → Desk (trio 1) V} {d : Party (trio 1) → Transcript (trio 1)}
    (hd : ∀ j, ((tb key).plan.party (tb key) j).after (d j).gots = .done κ)
    (firm : ∀ j, ∃ a, (q j).procs 0 = some a ∧ Sure.Lasting.Firm (own' (tb key) T (fun _ => 0) j) (d j) a.memory) {u : Party (trio 1) → OutputShares}
    (hu : ∀ j y, y ≠ .key → y ≠ .pad → u j y = κ.out j (own' (tb key) T (fun _ => 0) j) y)
    (wh : Identify.whole q (tb key) (fun _ => 0) = secretOf (tb key).parties (tb key).f u) :
    toldAt q (tb key) (fun _ => 0) = κ.revealed ∧
    (∀ τ, truePart q (tb key) (fun _ => 0) τ = (modq (rounded (tb key) ((κ.revealed τ).getD 0) 0).1, modq (rounded (tb key) ((κ.revealed τ).getD 0) 0).2)) ∧
    Follows q (tb key) fun _ => 0 := by
  have e (j) : ∃ b, early' q (fun _ => 0) j = some b ∧ b.own = own' (tb key) T (fun _ => 0) j ∧ b.transcript = d j :=
    let ⟨a, ha, ⟨b, hb, u⟩, _⟩ := firm j; ⟨b, by simp only [early', ha, Option.bind_some, hb], u⟩
  have told : toldAt q (tb key) (fun _ => 0) = κ.revealed := by
    obtain ⟨j, hj⟩ : ∃ j, (Sealed.honest (tb key).signers).head? = some j := Option.isSome_iff_exists.1 (List.isSome_head?.2
      (List.ne_nil_of_mem (a := ⟨0, by decide⟩) ((mem_sort _).2 (mem_sdiff.2 ⟨mem_univ _, notMem_empty _⟩))))
    obtain ⟨b, hb, -, tr⟩ := e j
    simp only [toldAt, hj, hb, tr, hd, Option.bind_some, Option.getD_some]
  have none₀ {β : Type} [AddCommMonoid β] (τ) (f : Party (trio 1) → PartyState (trio 1) → ℕ → β) (h : ∀ i p, f i (own' (tb key) T (fun _ => 0) i) p = 0) :
      overRounders q (tb key) (fun _ => 0) τ f = 0 := sum_eq_zero fun i _ => by obtain ⟨b, hb, ow, -⟩ := e i; rw [hb, Option.elim_some, ow, h]
  have part (τ) : truePart q (tb key) (fun _ => 0) τ =
      (modq (rounded (tb key) ((κ.revealed τ).getD 0) 0).1, modq (rounded (tb key) ((κ.revealed τ).getD 0) 0).2) := by
    have z (k) := none₀ τ (fun i o p => ((tb key).plan.roundingMessage (tb key) i o (2816 * p + k)).2) fun i p => by rw [hplain.field (t := tb key) i rfl]; rfl
    simp only [truePart, told, z]; exact zero_add _
  obtain ⟨sh, nx⟩ := shaped_of hkey hplain hbe hu
  refine ⟨told, part, by rw [told, wh]; exact sh, fun _ τ hτ => ?_⟩
  rw [told] at hτ
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hτ
  obtain ⟨z, hz⟩ := sh
  obtain ⟨-, hn, -⟩ := hz τ hτ
  set x := Proof.slice (z (.ofNat 8 (τ / 4))).1.nonce (.ofNat 4 τ)
  have two {γ : Type} {f f' : ℕ → γ} (h : ∀ g < 2816, f g = f' g) : both f = both f' :=
    Prod.ext (funext fun k => h _ (by have := k.2; omega)) (funext fun k => h _ (by have := k.2; omega))
  have bx : both (flat (modP x)) = modP x := Prod.ext (funext fun k => by simp only [both, flat, if_pos k.2, nth_fin]) (funext fun k => by
    simp only [both, flat, if_neg (show ¬ 1280 + k.1 < 1280 by omega), Nat.add_sub_cancel_left, nth_fin])
  obtain ⟨w, hw, n₁, n₂⟩ := lift_plain (tb key) (y := y) (x := x) ((two fun g hg => ((congrArg Prod.fst (nx τ y hy g hg)).symm.trans (hn g hg))).trans bx)
    (Nat.le_add_left 1 #(tb key).rounders)
  rw [wh, none₀ τ (fun _ o p => o.dither p) fun i p => by simp [own', ownOf, dithOf]]
  refine ⟨x, w, (two hn).trans bx, ⟨_, _, rfl⟩, ?_, n₁, n₂⟩
  rw [part, hy, Option.getD_some, hw, two (f' := fun _ => 0) fun g hg => congrArg Prod.snd (nx τ y hy g hg)]
  exact zero_add _
attribute [local irreducible] batchProgram Block.nonce in
theorem checked_of {V : Type} {key : KeyInfo} (hkey : key.committee = 0) {T : MoulinMajority.Table (trio 1)} {N κ}
    (hbe : BatchEarly key T (fun _ => 0) batchReplies N (fun _ => κ)) {q : Party (trio 1) → Desk (trio 1) V} {d : Party (trio 1) → Transcript (trio 1)}
    (hd : ∀ j, ((tb key).plan.party (tb key) j).after (d j).gots = .done κ)
    (tl : ∀ j, (d j).task = tb key ∧ (d j).past.reverse.tail = (L (tb key) T (fun _ => 0) batchReplies N).tail)
    (firm : ∀ j, ∃ a, (q j).procs 0 = some a ∧ Sure.Lasting.Firm (own' (tb key) T (fun _ => 0) j) (d j) a.memory) {u : Party (trio 1) → OutputShares}
    (hu : ∀ j y, y ≠ .key → y ≠ .pad → u j y = κ.out j (own' (tb key) T (fun _ => 0) j) y)
    (wh : Identify.whole q (tb key) (fun _ => 0) = secretOf (tb key).parties (tb key).f u) : Checked q (tb key) fun _ => 0 := by
  have e (j) : ∃ b, early' q (fun _ => 0) j = some b ∧ b.own = own' (tb key) T (fun _ => 0) j ∧ b.transcript = d j :=
    let ⟨a, ha, ⟨b, hb, u⟩, _⟩ := firm j; ⟨b, by simp only [early', ha, Option.bind_some, hb], u⟩
  have hok := tb_ok key hkey
  obtain ⟨j, -, hj⟩ := Sure.head_honest (trio_ok 1) hok
  obtain ⟨b, hb, -, tr⟩ := e j
  have own : (fun i => (early' q (fun _ => 0) i).elim ⟨0, 0, 0⟩ (·.own)) = own' (tb key) T (fun _ => 0) := funext fun i => by obtain ⟨b, hb, ow, -⟩ := e i; rw [hb]; exact ow
  have told : toldAt q (tb key) (fun _ => 0) = κ.revealed := by simp only [toldAt, hj, hb, tr, hd, Option.bind_some, Option.getD_some]
  have haud : #(batchReplies 2).audited = (tb key).attempts ∧ (batchReplies 2).audited ⊆ range (2 * (tb key).attempts) := by
    refine ⟨by simp [batchReplies, Task.attempts], ?_⟩
    simp only [batchReplies, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
    exact range_subset.2 (by simp [Task.attempts]; omega)
  have hA := agree_ownOf (tb key) T (dithOf (tb key) fun _ => 0)
  obtain ⟨r₂, out, seen, γ, h2, hκ, -, hw, hm⟩ := pass_walk _ _ _ _ _ _ (trio_ok 1) hok rfl rfl hA (replies_true (tb key) _ batchReplies (N := N) fun _ => haud) (hbe.done ⟨0, by decide⟩)
  unfold Checked
  simp only [hj, Option.bind_some, hb, Option.elim_some, tr, own, told, wh]
  obtain ⟨tk, tl⟩ := tl j
  have done := hd j
  generalize d j = dj at tk tl done
  obtain ⟨t, past⟩ := dj
  obtain rfl : t = tb key := tk
  refine ⟨?_, Check.tested_of (d := ⟨tb key, past⟩) (trio_ok 1) hok rfl done⟩
  change past.reverse.tail = (replies (tb key) (ownOf (tb key) T (dithOf (tb key) fun _ => 0)) batchReplies N).tail at tl
  generalize replies (tb key) _ batchReplies N = l at tl h2 hw
  have two : past.reverse[2]? = some r₂ := by rw [← h2, ← List.getElem?_tail (i := 1), ← List.getElem?_tail (i := 1), tl]
  have rep : Transcript.reply ⟨tb key, past⟩ 3 = r₂ := by simp only [Transcript.reply, List.getD_eq_getElem?_getD, show 3 - 1 = 2 from rfl, two, Option.getD_some]
  have len : 3 ≤ past.length := by have := (List.getElem?_eq_some_iff.1 two).1; rw [List.length_reverse] at this; omega
  have drop : past.reverse.drop 3 = l.drop 3 := by rw [← List.drop_tail (i := 2), ← List.drop_tail (i := 2), tl]
  unfold CheckedOn
  rw [if_pos (show Task.slots (tb key) = 0 from rfl)]
  refine ⟨fun b => (Find.points_curve (trio_ok 1) hok rfl hA b).imp fun _ v i hi _ => v i hi, (out, seen, γ), ?_, hm, fun y h1 h2 _ k => ?_⟩
  · rw [Option.mem_def, Plan.trace, if_pos len, rep, drop]; exact hw
  · subst hκ
    obtain ⟨α, hα, hα0⟩ := held_curve_at (tb key) (own' (tb key) T fun _ => 0) (trio_ok 1) hok rfl hA (tb_seats key) (out.shared y k)
    have := Correct.tot_fst (trio_ok 1) hok (E := u) (y := y) (k := k) (n := 0) (x := 0) (c := fun m _ => (α m, 0)) fun j hj => by
      rw [hu j y h1 h2, add_zero, vals_curve_fst]; exact hα j (mem_univ _)
    rw [add_zero] at this
    exact this.trans hα0
theorem unshaped : Unshaped := fun r ⟨z, h⟩ => by
  obtain ⟨-, -, -, -, h⟩ := h 0 (by simp)
  set gr := ((z (.ofNat 8 (0 / 4))).2 (.ofNat 4 0)).2
  have lt : gr.val / 2 ^ 37 < 120 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le (ZMod.val_lt gr) (by norm_num [Moulin.P]))
  have := h _ lt
  rw [hotOf, if_pos ⟨lt, rfl⟩] at this
  exact zero_ne_one this
attribute [local irreducible] pickOffset least Goes
theorem seat_run {g : Oracles} (hA : ∀ rho, g (.a rho) = 0) {R : List Vals → Prop} (phase : Phased g R) : ∃ (F : Form (trio 1) Unit) (rd : Reader (trio 1)) (a : Answer (trio 1))
    (z : Request (types (trio 1) Unit)) (o : Tables (trio 1)), ora o = g ∧ Law.Calls startsBatch F.driver 0 ∧ Reads F rd ∧ Reported F ∧
    ∃ y ∈ (fixed o ((model F).play (trio 1).corrupt ((Identify.calm F a z).kept rd 2))).support, Budget y.2.log ∧ let q (i : Party (trio 1)) := (y.2.state i).2
      ∃ t c p part got, let e := Outcome.phase t c p part [0] [] got
        y.1.1.2 = [.load t c p.key (some p), e] ∧ e.Formed y.2.log.pub.1 q ∧ Rounds t ∧ firstLive q t c = some 0 ∧
        R got ∧ p.key.t = 0 ∧ (p.image 0).getD 0 = 0 ∧ (part 0).1 = 0 ∧ e.Checked q y.2.log.pub.1 := by
  obtain ⟨key, xs, l, w, s, cy, home, hT0, hp, hfit, no, m, c0, rep, sh, every⟩ := keyed_all g fun _ _ _ _ => by rw [hA]; rfl
  obtain ⟨T, N, κ, x, hplain, hbe, hN, hx, hx0, ⟨K, hK, hu0, hn0, h0, hj⟩, hq0⟩ := batch_full key home
  obtain ⟨⟨W, dec, hW⟩, nar⟩ := decodes (trio 1) (trio_ok 1) (by decide)
  have hbl := batch_late_of (batch_nofail' g key xs w s hp hfit T _ N _ hbe)
  choose p hpd using hbl.ends
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by omega⟩
  let o : Tables (trio 1) := flatTable g T
  let F : Form (trio 1) Unit := ⟨watching key l, fun _ _ => 3, W⟩
  let u := keepB T (fun _ => 0) batchReplies univ key 4 w.committed (n + 1 + 1 - 1) (fun _ => κ) s
  let q₀ (j) := batchQ (tb key) key (D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)) κ.revealed j
  let z : Request (types (trio 1) Unit) := ⟨holding (trio 1) Unit F.level (pubOf s key).1 key, univ, [], .attempts [0]⟩
  have fair : Fair F o (fun _ => 0) (stores s key) dec key 4 T batchReplies (n + 1 + 1) := ⟨fun _ _ => rfl, rfl,
    fun _ _ _ i _ => (ditherAt_onto i (Moulin.Proof.Chain.zero_dither _)).choose_spec, fun _ _ _ => rfl, hbe.calm,
    fun k => by unfold batchReplies; split_ifs <;> rfl, hW, fun i => (nar _ _ _ i (tb_ok key home)).1, fun i => (nar _ _ _ i (tb_ok key home)).2,
    fun i => admits home (sh i)⟩
  let a : Answer (trio 1) := ⟨fun _ => .nothing, ∅, fun _ => 0, fun _ => (0, 0), key, 4, some ([0], []), true, textSearch, 0⟩
  have long := (Later.stage_length ((member_done (t := tb key) rfl).1 (hbe.done first))).2 rfl
  rw [List.length_map, L_length] at long
  have fl (k) (v : k < n + 1 + 1) (j) : ∃ m k', Witness.after (tb key) j (L (tb key) T (fun _ => 0) batchReplies k) = .send m k' := let ⟨m, k', e, _⟩ := hbe.calm.fly k v j (mem_univ j); ⟨m, k', e⟩
  have J : Judge o key 4 T batchReplies (o (.inr (.bindSeed 0 0 first 0))) := by
    refine ⟨rfl, rfl, fun _ => rfl, hA _, fun _ _ _ _ => rfl, ⟨Iio 4, (show #(Iio (4 : Fin 64)) = 4 ∧ ∀ c ∈ Iio (4 : Fin 64), c.val < 4 + 4 by decide),
      by rw [show (Iio (4 : Fin 64)).image (·.val) = range 4 by decide]; rfl⟩, fun i => ?_, fun lg b hb => ?_, fun i hi k hk => ?_⟩
    · obtain ⟨m, k, e⟩ := fl 2 (by omega) i
      obtain ⟨s, a, b⟩ := third_told (t := tb key) rfl i ((V (tb key) T (fun _ => 0) batchReplies 0).broadcast, (V (tb key) T (fun _ => 0) batchReplies 0).broadcast.list)
        ((V (tb key) T (fun _ => 0) batchReplies 1).broadcast, (V (tb key) T (fun _ => 0) batchReplies 1).broadcast.list) []
      cases (sent_after _ _ e).symm.trans a
      simp only [Seen.bodies, nextBody, e, b]; exact hplain.field (t := tb key) i rfl
    · obtain ⟨c, hc, v⟩ := (audit_passes (trio_ok 1) (tb_ok key home) rfl T (fun _ => 0) batchReplies rfl (fl 3 (by omega)) { lg with dither := fun _ => 0 } rfl).2
      refine ⟨c, by rw [funext hb]; exact hc, fun g hg => ?_⟩
      have hr : (V (tb key) T (fun _ => 0) batchReplies 2).broadcast.rows = fun _ _ => false := rfl
      simpa only [hr, Bool.false_eq_true, filter_false, sum_empty] using v g hg
    · obtain ⟨m, k', e⟩ := fl 3 (by omega) i
      have := (after_three univ key 4 le_rfl i _ _ _ e (own' (tb key) T (fun _ => 0) i)).2
      simp only [Seen.bodies, nextBody, e, this, Plan.audit]
      rw [if_pos ⟨hi, hk⟩]; rfl
  obtain ⟨c₀, w₁, c₁, e₀, e₁, b₁, deal⟩ := first_round fair J.bind (pubOf s key)
  obtain ⟨cN, x₃, c₃, b₃, ⟨dd, hdd, htl, firm⟩, ih⟩ := early_settled (a := a) (z := z) (σ := false) (i := first) (u := u) (q₀ := q₀) rfl fair J hbe.done (fun j => by
    simp only [u, keepB, entryAt, Nat.add_sub_cancel, own_ge_two (tb key) T _ batchReplies rfl hbe.long j, passed_zero hfit.2.2.2, share_stores, Pi.zero_apply, add_zero]; rfl)
    (fun _ => rfl) n 1 (by omega) one_ne_zero b₁
  have hq : ∀ j, EveryL (Calm1L (tb key)) MoulinMajority.Witness.Served (q₀ j) := fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hk (n j) := kinds_lqQ (tb key) g univ u q₀ _ hq (fun j => Kinds.map _ (kinds_loading _ j _ _ _)) n j
  have fly (n) (hn : n < 2) (j) : ∃ s k, lq g (tb key) univ u q₀ n j = .send s k := let ⟨s, k, e, _⟩ := hbl.calm.fly n hn j (mem_univ _); ⟨s, k, e⟩
  obtain ⟨x₄, c₄, e₄, b₄⟩ := (load_round (o := o) (u := u) (n := 0) fair.keyed hW hbl.calm (by decide) hq (spread_of (q := lq g (tb key) univ u q₀ 0) ⟨0, by decide⟩ (fly 0 (by decide)) (hk 0)) b₃).1 fun j => by
    obtain ⟨s₀, k₀, e₀⟩ := fly 0 (by decide) j
    obtain ⟨s₁, k₁, e⟩ := fly 1 (by decide) j
    have ev := (lateAt_everyQ (tb key) g univ u q₀ hq 0 j).1
    have en : Each Narrow (lq g (tb key) univ u q₀ 0 j) := by
      rw [lq, lateAt, served_same _ (hq j)]; exact each_served _ (Each.bind (fair.load j _ _) fun _ => trivial)
    rw [e₀] at ev en
    have := each_served g (en.2 (lateView (tb key) univ u (lq g (tb key) univ u q₀ 0)).broadcast (lateGot (tb key) univ u (lq g (tb key) univ u q₀ 0) j))
    rw [← served_same _ (ev.2 _ _), ← lq_succ_of_fly _ _ _ _ _ e₀, e] at this
    exact ⟨s₁, k₁, e, this.1 _⟩
  obtain ⟨x₅, c₅, a₅, rid, e₅, p₅, qu, at₅, s₅⟩ := (load_round (o := o) (u := u) (n := 1) fair.keyed hW hbl.calm (by decide) hq (spread_of (q := lq g (tb key) univ u q₀ 1) ⟨0, by decide⟩ (fly 1 (by decide)) (hk 1)) b₄).2 p hpd
  obtain ⟨w₆, c₆, e₆, p₆, at₆⟩ := at₅.approve (o := o) z
  have fld (j x) (h1 : x ≠ .key) (h2 : x ≠ .pad) : u j x = κ.out j (own' (tb key) T (fun _ => 0) j) x := keepB_field hbe hfit.2.2.2 s j x h1 h2
  let qW := waveQ₀ g p ⟨tb key, []⟩ [0] []
  obtain ⟨w₇, c₇, e₇, b₇⟩ := sign_round (o := o) (q₀ := qW) fair.keyed (l := (pubOf s key).1) (fun i => by
      simp only [stores, pubOf, mine, List.map_map]; refine List.map_congr_left fun y _ => ?_; dsimp only [Function.comp]; split_ifs <;> rfl) rfl at₆ s₅
    (fun j => ⟨nofun, by decide, by simp, fun τ hτ => by
      obtain rfl := List.mem_singleton.1 hτ; exact (pool_shown g hfit hbe j (hpd j)).2 0 (by rw [hx]; rfl)⟩) fun j => by
    obtain ⟨s₀, k₀, e, -⟩ := open_lists g (tb key) j (p j) [0] [] (muAt g (p j) [])
    replace e : lqW g (tb key) univ u qW 0 j = _ := (lqW_walk ..).trans e
    refine ⟨s₀, k₀, e, Eq.trans ?_ e⟩
    obtain ⟨k, e', -⟩ := signing_start (tb key) j (p j) [0] []
    simp only [lqW, lateAtW, qW, waveQ₀, waveQ, e']; rfl
  have shown (j) := pool_shown g hfit hbe j (hpd j)
  let rd : Reader (trio 1) := fun _ _ _ m => some (dec m)
  obtain ⟨cc, ac, pc, atc, sc, keep, hub⟩ := phase key u p (fun m => withKey (K m) (cy m)) (fun j x hx => by
      simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (fld j (.cross 0) nofun nofun).trans (hK j _ (.inl rfl))
      · exact (fld j (.nonce 0) nofun nofun).trans (hK j _ (.inr (.inl rfl)))
      · exact (fld j (.noise 0) nofun nofun).trans (hK j _ (.inr (.inr rfl)))
      · simp only [u, keepB, update_self]; rw [sh j]; rfl)
    (fun j => (shown j).1.trans (hA _)) (fun i j => pool_d g hfit hbe i j (hpd i) (hpd j))
    (fun d => (gv_at _ _ _ hu0 hn0 c0).trans h0) hj (fun j k => by rw [fld j (.nonce 0) nofun nofun]; exact hq0 j k) c0 F o _ a z rd first _ _ _ _ _ rfl fair.keyed rfl e₇ b₇
  obtain ⟨cd, ed, pd, atd⟩ := refused (o := o) atc (tb key) (0, 0)
  have su : (first :: seats.tail).toFinset = univ := by decide
  have one : ∃ H, ∃ part : ℕ → Both Fq, ∃ got, (∀ τ, part τ = (modq (rounded (tb key) ((κ.revealed τ).getD 0) 0).1, modq (rounded (tb key) ((κ.revealed τ).getD 0) 0).2)) ∧ R got ∧ Goes o (Identify.calm F a z) (batchKept rd (pubOf s key).1 (first :: seats.tail) first key 4 1) {}
      (false, ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩)
      ((none, true), [.load (tb key) (fun _ => 0) key (some (p first)), .phase (tb key) (fun _ => 0) (p first) part [0] [] got]) H (true, cc) := by
    let H₀ : Held (trio 1) := { procs := (first :: seats.tail).map (·, 0) }
    obtain ⟨H₁, g₁, q₁⟩ := ends_gather (a := a) (z := z) (h := H₀) (σ := false) rfl rfl (v := { task := some (tb key) }) (.inl nofun) rfl true e₀
    obtain ⟨_, ⟨h₂, x₂, rfl, nt, t₂, r₂⟩, H₂, g₂, q₂⟩ := ih c₀ 
      { log := { rounds := [(fun _ => {}, {})] }, nonces := fun j => (Seen.fresh o (stores s key) (tb key) j).nonce, th := _,
        rid := o (.inr (.hash (.rid (tb key) fun j => (Seen.fresh o (stores s key) (tb key) j).nonce))) } _ H₁ rfl
      ⟨rfl, fun v => absurd v (by omega), fun k v v' => absurd v' (by omega)⟩ e₁ fun _ => deal
    obtain ⟨-, _, _, -, ca₃⟩ := b₃
    obtain ⟨-, _, _, -, ca₄⟩ := b₄
    obtain ⟨_, ⟨p₀, h₃, rfl, hp₀⟩, H₃, g₃, q₃⟩ := load_hub (a := a) (z := z) (H := H₂) (σ := false) (i := first) rfl fair.dith hfit hbe hbl (by omega) t₂ r₂ ca₃ e₄ ca₄ e₅ qu
    obtain rfl : p₀ = p first := by cases hp₀.symm.trans (hpd first); rfl
    obtain ⟨got, acc, H₄, g₄, q₄⟩ := hub h₃ H₃ true
    have word : h₂.log.rounds[3]?.elim 0 (·.2.broadcast.word) = ((D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)).reply 4).word := by
      obtain ⟨y, a, b, -⟩ := nt.2.2 3 (by omega) (by omega)
      have e := replies_get (tb key) (own' (tb key) T fun _ => 0) batchReplies (show 3 < n + 1 + 1 by omega)
      simp only [Option.mem_def.1 a, Option.elim_some, b, Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
    refine ⟨H₄, publicNonce (tb key) h₂.log κ.revealed, got, ?_, acc, ?_⟩
    · obtain ⟨y, a, -, b⟩ := nt.2.2 2 (by omega) (by omega)
      have rs (k) : h₂.log.roundingSum (tb key) k = 0 := sum_eq_zero fun i _ => by rw [Option.mem_def.1 a, Option.elim_some, b, J.zero]; rfl
      intro τ
      simp only [publicNonce, rs, show (tb key).slots = 0 from rfl, if_true, add_zero]
      exact zero_add _
    unfold batchKept
    rw [su]
    refine (ask_calm (fun v => by cases v.2.2.1) rfl).bind ((Goes.modify _).bind (g₁.bind ?_))
    dsimp only
    rw [if_neg (sorted_empty fun j => by exact ⟨rfl, nofun, nofun⟩)]
    simp only [show (Task.batch univ key 4 : Task (trio 1)).parties = univ from rfl, only_univ]
    refine (Finds.point _ _ _).bind ((Finds.point _ _ _).bind ((Finds.point _ _ _).bind (Goes.bind g₂ ?_)))
    dsimp only
    rw [if_pos (show (Task.batch univ key 4 : Task (trio 1)).slots = 0 from rfl), word]
    refine g₃.bind (Goes.bind (a := ((none, true), [.phase (tb key) (fun _ => 0) (p first) (publicNonce (tb key) h₂.log κ.revealed) [0] [] got])) ?_ (.pure _))
    simp only [phasesKept]
    refine (ask_approve (by rw [q₃, q₂, q₁]; nofun) e₆).bind ?_
    rw [show a.request = some ([0], []) from rfl, Option.filter_some, if_pos (by simpa using (shown first).2 0 (by rw [hx]; rfl))]
    dsimp only
    rw [pool_key g hfit hbe first (hpd first)]
    exact g₄.bind ((ask_calm (fun v => by cases v.1) rfl).bind ((Goes.pure _).bind (.pure _)))
  obtain ⟨H₄, part, got, pa, acc, g₄⟩ := one
  have p0 : part 0 = 0 := by
    rw [pa, hx, Option.getD_some, rounded_zero _ hx0]; refine Prod.ext ?_ ?_ <;> funext k <;> simp [modq]
  have two : ∃ y H, Goes o (Identify.calm F a z) (batchKept rd (pubOf s key).1 (first :: seats.tail) first key 4 0) H₄ (true, cc) ((some y, false), []) H (true, cd) := by
    obtain ⟨H₁, g₁, -⟩ := ends_gather (a := a) (z := z) (h := { H₄ with procs := H₄.procs ++ (first :: seats.tail).map (·, 0) }) (σ := true) rfl rfl
      (v := { task := some (tb key) }) (.inl nofun) rfl true ed
    refine ⟨sorted univ univ (fun _ => .nothing) fun _ x => x matches .nonce _, H₁, ?_⟩
    unfold batchKept
    rw [su]
    refine (ask_calm (fun v => by cases v.1) rfl).bind ((Goes.modify _).bind (g₁.bind ?_))
    dsimp only
    rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 (mem_univ first), rfl⟩)))))]
    exact .pure _
  obtain ⟨y, H₅, g₅⟩ := two
  let E : List (Outcome (trio 1)) := [.load (tb key) (fun _ => 0) key (some (p first)), .phase (tb key) (fun _ => 0) (p first) part [0] [] got]
  obtain ⟨P, S, all⟩ : ∃ P S, Goes o (Identify.calm F a z) (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept rd (pubOf s key).1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 2 {})) {}
      (false, ⟨⟨pubOf s key, []⟩, fun i => (stores s key i, {}), ()⟩) (key, (P, [(S, y)]), E) H₅ (true, cd) := by
    refine ⟨Selector.note 0 { allowed := seats } (first :: seats.tail) y, if y.misfit.isSome then first :: seats.tail else
      (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, (ask_calm (fun v => v.2.1 rfl) rfl).bind (Goes.bind ?_ (.pure _))⟩
    show Goes o _ (lifetimeKept rd _ key 4 (1 + 1) {}) _ _ _ _ _
    rw [lifetimeKept]
    refine (ask_calm (fun v => v.2.1 rfl) rfl).bind ?_
    rw [home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
    have l₂ : Goes o (Identify.calm F a z) (lifetimeKept rd (pubOf s key).1 key 4 1 { allowed := seats }) H₄ (true, cc) ((Selector.note 0 { allowed := seats } (first :: seats.tail) y,
        [(if y.misfit.isSome then first :: seats.tail else (Selector.widen 0 { allowed := seats } (first :: seats.tail)).1, y)]), []) H₅ (true, cd) := by
      simp only [lifetimeKept]
      refine (ask_calm (fun v => by cases v.1) rfl).bind ?_
      rw [home, pick_three _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩]
      exact Goes.bind g₅ ((Goes.pure _).bind (.pure _))
    exact Goes.bind g₄ (Goes.bind l₂ (.pure _))
  have pub : cd.log.pub = pubOf s key := pd.trans (pc.trans (p₆.trans p₅))
  have reads : Reads F rd := reads_of_narrow (trio_ok 1) (by decide) hW (plain_of_small fun ρ => (card_le_univ _).trans_lt (by
    show Fintype.card (Fin 3) < 2 * ((3 - 1) / 2) + 3; decide))
  have told : Reported F := told_sound rfl
  have play := play_kept (o := o) (z := (w, s)) (told_path m ⟨_, rep⟩) (Identify.calm F a z) rd 2 all
  have kept : key ∈ cd.log.pub.1 := by
    obtain ⟨v, hv⟩ := hfit.2.2.1 first (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    rw [pub]; exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hv, by simp⟩, rfl⟩
  have pk := pool_key g hfit hbe first (hpd first)
  have img : ((p first).image 0).getD 0 = 0 := by
    have word : ((D (tb key) T (fun _ => 0) batchReplies (n + 1 + 1)).reply 4).word = 0 := by
      have e := replies_get (tb key) (own' (tb key) T fun _ => 0) batchReplies (show 3 < n + 1 + 1 by omega)
      simp only [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
    rw [pool_image g hfit hbe first (hpd first)]
    funext k
    simp only [word, hx, Option.map_some, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq, hA]
  have quiet : Law.Calls startsBatch F.driver 0 := Law.calls_map.2 (by
    have := telling_calls (key := key) startsBatch 0 le_rfl l [] false
    rwa [no, Nat.mul_zero, Nat.zero_mul] at this)
  have own : Sure.Owns (D := F) (tb key) (fun _ => 0) u (cd, []) := owns_ran _ ed (keep (fun c => Sure.Owns (D := F) (tb key) (fun _ => 0) u (c, []))
    (fun q _ _ _ => owns_ran q) (owns_ran _ e₇ fun j _ => let ⟨_, b, _, h₀, _, ow, _⟩ := (s₅ j).2; ⟨_, (at₆.state j).2.2, b, h₀, ow⟩))
  have fm := Sure.Lasting.firms_steady (D := F) (g := o) (c := fun _ => 0) (o := own' (tb key) T none') (d := dd)
  replace firm := Sure.Lasting.steady_ran fm _ ed (keep (fun c => Sure.Lasting.Firms (D := F) (fun _ => 0) (own' (tb key) T none') dd (c, [])) (fun q _ _ _ => Sure.Lasting.steady_ran fm q)
    (Sure.Lasting.steady_ran fm _ e₇ (Sure.Lasting.steady_ran fm _ e₆ (Sure.Lasting.steady_ran fm _ e₅ (Sure.Lasting.steady_ran fm _ e₄ firm)))))
  have zero := Sure.Lasting.zero_play (D := F) (o := o) (fun _ => rfl) _ _ play
  have fine := follows_of home hplain hbe (q := fun i => (cd.state i).2) hdd firm fld own.whole
  have stands : Stands cd.log.pub.1 (fun i => (cd.state i).2) (tb key) fun _ => 0 := ⟨⟨_, _, _, rfl, kept⟩, tb_ok key home, 0, 0, fun j _ => by
    obtain ⟨b, hb, -, h₀⟩ := firm j
    obtain rfl : ac j = b := Option.some.inj ((atd.state j).2.2.symm.trans hb)
    exact ⟨_, hb, (sc j).2, (sc j).1, (zero j 0 _ hb).1, (zero j 0 _ hb).2, h₀⟩⟩
  refine ⟨F, rd, a, z, o, rfl, quiet, reads, told, _, play, atd.budget (g := ⟨1, by decide⟩) (mem_univ _) one_ne_zero,
    tb key, fun _ => 0, p first, part, got, by rw [pk], ⟨⟨stands, ?_, fun τ hτ => ?_, fun _ τ _ => ?_⟩, fine.2.2⟩,
    disjoint_empty_right _, ?_, acc, pk ▸ hT0, img, by rw [p0]; rfl, stands, fun j hj => ((mem_sdiff.1 (mem_sdiff.1 hj).1).2 (mem_univ j)).elim,
    checked_of home hbe (q := fun i => (cd.state i).2) hdd htl firm fld own.whole⟩
  · intro τ hτ
    rw [List.mem_singleton.1 hτ, fine.1, hx]; nofun
  · rw [pool_image g hfit hbe first (hpd first)] at hτ
    rw [fine.1]; exact fun e => hτ (by simp only [e, Option.map_none])
  · rw [pa, fine.2.1]
  · rw [firstLive, fine.1]; exact List.find?_cons_of_pos (by simp [hx])
theorem seats' : Seats := by
  obtain ⟨F, rd, a, z, o, ho, quiet, reads, told, y, play, bud, t, c, p, part, got, lg, fm, ro, fl, ⟨v₂, v₃, v₄, v₅, acc, z0, rfl⟩, hT, img, p0, -⟩ := seat_run (fun _ => rfl) phased_fine
  refine ⟨trio 1, F, rd, a, z, o, trio_ok 1, rfl, rfl, quiet, reads, told, y, play, bud, t, c, p, part, [], _, lg, fm, ro, fl, ?_⟩
  rw [valid_eq, fixed_map, show (fun z => o (.inl z)) = fineTable from ho]
  erw [formed_fine t hT img p0 acc z0 rfl]
  simp [PMF.pure_map]
theorem misses' : Misses := by
  obtain ⟨F, rd, a, z, o, ho, quiet, reads, told, y, play, bud, t, c, p, part, got, lg, fm, ro, fl, -⟩ := seat_run (fun _ => rfl) (phased_none pick_dull)
  have nd (x : Ask) : fixed dullTable (Sessions.answered x) = .pure (x.at dullTable) := by
    rw [show Sessions.answered x = x.code by cases x <;> rfl]; exact fixed_eval _ (noDraw_code x)
  have miss : fixed (fun z => o (.inl z)) ((Outcome.phase t c p part [0] [] got).misses (fun i => (y.2.state i).2) []) = .pure True := by
    rw [show (fun z => o (.inl z)) = dullTable from ho, Outcome.misses, fl, Option.elim_some, fixed_map, Outcome.valid, Hop.fixed_bind,
      show fixed dullTable (call (Box.Ora.a p.key.rho)) = .pure 0 from rfl, PMF.pure_bind, Hop.fixed_bind, nd, PMF.pure_bind, Hop.fixed_bind, nd, PMF.pure_bind]
    simp only [pick_dull]
    exact (PMF.pure_map ..).trans (by simp [ro])
  refine ⟨trio 1, F, rd, a, z, o, trio_ok 1, rfl, rfl, quiet, reads, told, y, play, bud, t, c, p, part, [], _, lg, fm, miss, ?_⟩
  rw [missing, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o) (walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, Hop.fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨y, play, ?_⟩, by simp⟩
  rw [fixed_map, Sure.fixed_left, lg, List.mapM_cons, List.mapM_cons, Hop.fixed_bind, Outcome.misses, Hop.fixed_pure, PMF.pure_bind, Hop.fixed_bind, Hop.fixed_bind, miss,
    PMF.pure_bind]
  exact (PMF.mem_support_map_iff ..).2 ⟨[False, True], (PMF.mem_support_bind_iff ..).2 ⟨[True], (PMF.mem_support_pure_iff ..).2 rfl,
    (PMF.mem_support_pure_iff ..).2 rfl⟩, by simp [bud]⟩
end MoulinMajority.Sealed.Identify
