import MoulinMajority.Sealed.Identify.Witness.StandStatement
import MoulinMajority.Sealed.Identify.Witness.SeatValues
import MoulinMajority.Sealed.Witness.Beside
import MoulinMajority.Witness.NonzeroKeyBeside.DealerValues
/-! # The batch up to its commit point, beside a corrupt party -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Standing
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sealed.Seen hiding Early Before Fair Stands ownAt bodies echoes early_inner before_steps before_one commit_round
open MoulinMajority.Sealed.Seen.Wide
open MoulinMajority.Sessions (types share mine drive drive_calls startsBatch)
open MoulinMajority.Witness hiding honest Keys Ready Signs tq
open MoulinMajority.Linking.Mch (fixed_via)
open Moulin.Engine (nth)
variable {G : Setup} {F : Form G Unit} {o : Tables G} {K : Party G × Party G → Dig} {st : Party G → Store G} {dec : Bytes → Inner G}
  {key : KeyInfo} {T : MoulinMajority.Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {n : ℕ} {u : Party G → OutputShares}

theorem after_tail' (t : Task G) (j : Party G) {l l' : List (Broadcast G)} (e : l.tail = l'.tail) (h : l ≠ []) (h' : l' ≠ []) : Witness.after t j l = Witness.after t j l' := by
  rcases l with _ | ⟨x, l⟩
  · exact (h rfl).elim
  rcases l' with _ | ⟨x', l'⟩
  · exact (h' rfl).elim
  cases e; rfl
/-- The process has passed the commit point on the replies of the run, with its true state and points. -/
def Passed' (t : Task G) (h : PartyState G) (l : List (Broadcast G)) (κ : PrepResult G) (x : OutputShares) (j : Party G) (m : Sessions.Memory G) : Prop :=
  (∃ b, m.batch = some b ∧ b.own = h ∧ (t.plan.party t j).after b.transcript.gots = .done κ ∧ b.transcript.task = t ∧ b.transcript.reply 3 = l.getD 2 {}) ∧
    ∃ e, m.phases 0 = some e ∧ e.own = x
theorem commit_passed {c : Config (layered F)} {pub x} (h : Fair F o K st dec key 4 T δ r (n + 1)) (h0 : n ≠ 0) {κ : PrepResult G}
    (done : ∀ j, Witness.after (Seen.whole G key 4) j (L (Seen.whole G key 4) T δ r (n + 1)) = .done κ)
    (hu : ∀ j, u j = update (κ.out j (own' (Seen.whole G key 4) T δ j) + Pi.single .pad (padOver j univ (own' (Seen.whole G key 4) T δ j).streams .online)) .key
      ((share (st j).1 (Seen.whole G key 4) j).getD 0)) (b : Before o K st dec key 4 T δ r n pub c x) :
    ∃ x' c' a rid, ran o (relay F dec (Seen.whole G key 4) false (r n) x) c = (x', c') ∧ c'.log.pub = pub ∧ Seen.At c' st [] (Seen.whole G key 4) a ∧ ∀ j,
      Stand (Seen.whole G key 4) rid x'.1 (n + 1) (a j) ∧
        Passed' (Seen.whole G key 4) (own' (Seen.whole G key 4) T δ j) (L (Seen.whole G key 4) T δ r (n + 1)) κ (u j) j (a j).memory := by
  let q₀ (j) := batchQ (Seen.whole G key 4) key (D (Seen.whole G key 4) T δ r (n + 1)) κ.revealed j
  obtain ⟨p, a, rid, ⟨at', sa⟩, car⟩ := b
  choose s k e _ using fun j => Witness.batchQ_fly (Seen.whole G key 4) key (D (Seen.whole G key 4) T δ r (n + 1)) κ.revealed j
  have e₀ (j) : lq (ora o) (Seen.whole G key 4) univ u q₀ 0 j = .send (s j) (k j) := by simp only [lq, Witness.lateAt, q₀, e]; rfl
  choose a' hi ht tl len ow ph z using fun i th' => early_inner (F := F) (rid := rid) (th := x.1) h.keyed h.dith h.calm h.bare h0 (by omega) ⟨(sa i).1.task, (sa i).1.depth⟩ (sa i).2 th'
  have word (i th') : (a' i th').transcript.reply 4 = (D (Seen.whole G key 4) T δ r (n + 1)).reply 4 := by
    have (l : List (Broadcast G)) : l.getD 3 {} = l.tail.getD 2 {} := by cases l <;> rfl
    simp only [Transcript.reply, D, List.reverse_reverse]; rw [this, this, tl]
  have three (i th') : (a' i th').transcript.reply 3 = (L (Seen.whole G key 4) T δ r (n + 1)).getD 2 {} := by
    have (l : List (Broadcast G)) : l.getD 2 {} = l.tail.getD 1 {} := by cases l <;> rfl
    simp only [Transcript.reply]; rw [this, this (L ..), tl]
  obtain ⟨th', w', c', b', r', p', at'', st', -⟩ := relay_ran (rid := rid) h.keyed rfl rfl h.wire at' (fun j => ⟨(sa j).1, (sa j).2.waits⟩) car false (h.bare n)
    (z := fun i => .sent (Seen.bodyOf (lq (ora o) (Seen.whole G key 4) univ u q₀ 0 i) (u i)))
    (y' := fun th' => tagsAt o K th' (fun j => Seen.echoOf (lq (ora o) (Seen.whole G key 4) univ u q₀ 0 j)) fun j => Seen.bodyOf (lq (ora o) (Seen.whole G key 4) univ u q₀ 0 j) (u j))
    (m := fun th' i => ⟨some (a' i th'), update (a i).memory.phases 0 (some ⟨i, (a' i th').transcript, u i, [(s i, (s i).body (u i))], some (k i), none⟩)⟩)
    (fun th' i => ((z i th').2 _ (done i)).trans (commit_step h.keyed (ht i th') (w := u i)
      (E := fun j => Seen.echoOf (lq (ora o) (Seen.whole G key 4) univ u q₀ 0 j)) (b := fun j => Seen.bodyOf (lq (ora o) (Seen.whole G key 4) univ u q₀ 0 j) (u j))
      (by rw [hu, ow]) (by rw [word]; exact e i) (by simp only [e₀, Seen.echoOf]) (by simp only [e₀, Seen.bodyOf])))
    (fun _ _ => rfl) (.inl fun i => ⟨rfl, by
      have : Each Narrow (PartySteps.send (s i) (k i)) := e i ▸ Each.bind (h.load i _ _) fun _ => trivial
      simp only [e₀, Seen.bodyOf]; exact this.1 _⟩)
  refine ⟨_, c', b', rid, r', p'.trans p, at'', fun j => ⟨(st' j).1, ?_⟩⟩
  rw [(st' j).2.1]
  refine ⟨⟨_, rfl, ow j th', Eq.trans (after_tail' _ j (tl j th') (fun v => ?_) fun v => ?_) (done j), ht j th', three j th'⟩,
    ⟨j, (a' j th').transcript, u j, [(s j, (s j).body (u j))], some (k j), none⟩, put_at .., rfl⟩
  · have := congrArg List.length v; rw [List.length_reverse, len] at this; cases this
  · have := congrArg List.length v; rw [Witness.L_length] at this; cases this
attribute [local irreducible] batchProgram in
theorem whole_run (key : KeyInfo) (e : ℕ → Affine) (l : ℕ → ℕ) : (Seen.whole G key 4).plan.program e l = batchProgram (Seen.whole G key 4).row (MoulinMajority.cell true) e 4 l := rfl
attribute [local irreducible] batchProgram Block.nonce in
/-- The values of a run in which all parties follow the code. -/
theorem shaped_run (hG : G.Ok) (ok : (Seen.whole G key 4).Ok) {N κ} (aud : (r 2).audited = range 4) {i : Party G}
    (done : Witness.after (Seen.whole G key 4) i (L (Seen.whole G key 4) T δ r N) = .done κ)
    (hu : ∀ j y, y ≠ .key → y ≠ .pad → u j y = κ.out j (own' (Seen.whole G key 4) T δ j) y) : let t := Seen.whole G key 4
    Shaped t.row (secretOf t.parties t.f u) κ.revealed ∧ ∀ τ y, κ.revealed τ = some y → ∀ g < 2816, ∀ j, u j (.nonce τ) g =
      t.plan.points t j (own' t T δ j) true (2816 * candidateOf t ((L t T δ r N).getD 2 {}) τ + g) + (y g, 0) := by
  intro t
  set v := secretOf t.parties t.f u
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by
    rw [aud]; exact ⟨card_range 4, range_subset_range.2 (by show 4 ≤ 2 * 4; norm_num)⟩
  have hA := agree_ownOf t T (dithOf t δ)
  obtain ⟨r₂, out, h2, rfl, hsq, hbl, hgives, hsem⟩ := pass_sem planned hG ok rfl hA (replies_true t _ r (N := N) fun _ => haud) done
  rw [whole_run] at hsem hgives
  set w := Find.totals t (ownOf t T (dithOf t δ)) with hw
  obtain ⟨ys, P, hP, hl⟩ := hsem _ (Prog.semBatch_of Prog.semCoins' _ r₂.sum 4 _ w le_rfl (by norm_num) dvd_rfl (live_lt t r₂ (by show 0 < 4; norm_num)))
  obtain ⟨-, htold, -, hval⟩ := hl fun n hn => Prog.progSignAt_unit (by rw [(hsq n hn).1]; exact pow_ne_zero 2 (hsq n hn).2) (by rw [(hsq n hn).1, sq])
  have val (y k) (h1 : y ≠ .key) (h2 : y ≠ .pad) : (v y k).1 = MoulinMajority.read w (out.shared y k) := by
    obtain ⟨C, hC, hC0⟩ := ended_on_curve hG ok rfl hA r₂ hbl y
    have := Correct.tot_fst hG ok (E := u) (y := y) (k := k) (n := k) (x := 0) (c := C) fun j hj => by
      rw [hu j y h1 h2, add_zero]; exact congrArg (fun z : Vals => (z k).1) (hC j (mem_univ _))
    rw [add_zero] at this
    exact this.trans (hC0 k)
  refine ⟨⟨zOf 4 ys (progSignAt r₂.sum w), fun τ hτ => ?_⟩, fun τ y hy g hg j => ?_⟩
  · have t := (htold τ).1 (Option.isSome_iff_ne_none.2 hτ)
    have nx (k) := (val (.nonce τ) k nofun nofun).trans ((hval hP _ k).trans (if_pos t))
    have km (k) : (v .keyMask k).1 = mOf 4 w k := (val .keyMask k nofun nofun).trans (hval hP _ k)
    refine ⟨t.1.trans (by norm_num), fun k _ => nx k, fun k hk => ?_, (val (.noise τ) 0 nofun nofun).trans ((hval hP _ 0).trans (if_pos t)), fun j _ => ?_⟩
    · rw [val (.cross τ) k nofun nofun, hval hP, funext nx, funext km]; exact (if_pos t).trans (if_pos hk)
    · rw [val (.noise τ) _ nofun nofun, hval hP, Nat.add_comm]; exact if_pos t
  · have e : (L t T δ r N).getD 2 {} = r₂ := by rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD {}) h2
    have hy' : out.revealed τ = some y := hy
    rw [hu j (.nonce τ) nofun nofun, e]
    simp only [Plan.ended, Plan.eval, hgives _ (Correct.batching_nx _ _ _ _) τ y hy' g hg, hy', Option.isSome_some, hg, and_self, if_true]
    exact Prod.ext rfl (add_zero _).symm
theorem follows_run (hG : G.Ok) (ok : (Seen.whole G key 4).Ok) {N κ} (aud : (r 2).audited = range 4) {i : Party G}
    (done : Witness.after (Seen.whole G key 4) i (L (Seen.whole G key 4) T δ r N) = .done κ)
    (hu : ∀ j y, y ≠ .key → y ≠ .pad → u j y = κ.out j (own' (Seen.whole G key 4) T δ j) y) {q : Party G → Desk G Unit}
    (held : ∀ j ∉ G.corrupt, ∃ a, (q j).procs 0 = some a ∧
      Passed' (Seen.whole G key 4) (own' (Seen.whole G key 4) T δ j) (L (Seen.whole G key 4) T δ r N) κ (u j) j a.memory) :
    toldAt q (Seen.whole G key 4) (fun _ => 0) = κ.revealed ∧ Follows q (Seen.whole G key 4) fun _ => 0 := by
  obtain ⟨sh, nx⟩ := shaped_run hG ok aud done hu
  set t := Seen.whole G key 4 with ht
  have hn : t.receivers = ∅ := rfl
  have e (j) (hj : j ∉ G.corrupt) : ∃ b, early' q (fun _ => 0) j = some b ∧ b.own = own' t T δ j ∧ (t.plan.party t j).after b.transcript.gots = .done κ ∧
      ∀ τ, Correct.roundingPair b.transcript τ = candidateOf t ((L t T δ r N).getD 2 {}) τ :=
    let ⟨a, ha, ⟨b, hb, ow, af, tk, rp⟩, _⟩ := held j hj; ⟨b, by simp only [early', ha, Option.bind_some, hb], ow, af, fun τ => by rw [Correct.roundingPair, tk, rp]⟩
  have told : toldAt q t (fun _ => 0) = κ.revealed := by
    obtain ⟨j₀, m₀⟩ := honest_nonempty hG ok
    obtain ⟨j, hj⟩ : ∃ j, (Sealed.honest t.signers).head? = some j := Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem (a := j₀) ((mem_sort _).2 m₀)))
    obtain ⟨b, hb, -, af, -⟩ := e j (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hj))).2
    simp only [toldAt, hj, hb, af, Option.bind_some, Option.getD_some]
  have wh : Identify.whole q t (fun _ => 0) = secretOf t.parties t.f u := funext fun x => total_congr fun j hj => by
    obtain ⟨a, ha, -, b, hb, ow⟩ := held j (mem_sdiff.1 hj).2
    simp only [ha, Option.bind_some, hb, Option.elim_some, ow]
  refine ⟨told, by rw [told, wh]; exact sh, fun honest τ hτ => ?_⟩
  rw [told] at hτ
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hτ
  obtain ⟨z, hz⟩ := sh
  obtain ⟨-, hx, -⟩ := hz τ hτ
  set x := Proof.slice (z (.ofNat 8 (τ / 4))).1.nonce (.ofNat 4 τ)
  set p := candidateOf t ((L t T δ r N).getD 2 {}) τ
  have spread' {β : Type} [AddCommMonoid β] (f : Party G → PartyState G → ℕ → β) : overRounders q t (fun _ => 0) τ f = ∑ i ∈ t.rounders, f i (own' t T δ i) p :=
    sum_congr rfl fun i hi => by obtain ⟨b, hb, ow, -, rp⟩ := e i (disjoint_left.1 honest hi); rw [hb, Option.elim_some, ow, rp]
  have lt (k) (hk : k < 2816) : 2816 * p + k < 2816 * t.candidates := by
    have := MoulinMajority.live_lt_cands t ((L t T δ r N).getD 2 {}) (show 0 < 4 by norm_num) τ; simp only [p]; nlinarith
  obtain ⟨cp, hcp⟩ := Find.points_onCurve hG ok hn (agree_ownOf t T (dithOf t δ))
  have pts (j) : t.plan.points t j (own' t T δ j) true = curve t.f (cp true) (G.point j) := hcp true j ((mem_sort _).2 (mem_univ j))
  let M := 2816 * t.candidates
  have fit (j) (_ : j ∈ t.rounders) : cut (M, M) (t.plan.nonceMask t j (own' t T δ j)) = curve t.f (fun m => cutL (M, M) (cp true m)) (G.point j) := by
    rw [← map_curve, Plan.cx_plain rfl, pts]; rfl
  have swap : ∀ i ∈ t.rounders, ∀ j ∈ t.rounders, i ≠ j → (own' t T δ i).streams j = ((own' t T δ j).streams i).swap := fun _ _ _ _ _ => rfl
  have low (k) (hk : k < 2816) : cutL (M, M) (cp true 0) (2816 * p + k) = cp true 0 (2816 * p + k) := by
    show cut _ _ _ = _; simp only [cut, if_pos (lt k hk), M]
  have shown (k) (hk : k < 2816) : y k = flat (modP x) k - ∑ i ∈ t.rounders, t.plan.additiveShare t i (own' t T δ i) (2816 * p + k) := by
    rw [← hx k hk, Correct.sum_share hG ok hn fit swap (lt k hk), low k hk, Correct.tot_fst hG ok (E := u) (y := .nonce τ) (k := k) (x := y k) (c := cp true)
      (n := 2816 * p + k) fun j _ => by rw [nx τ y hy k hk j, pts]; rfl]
    ring
  have sum (k) (hk : k < 2816) : (secretOf t.parties t.f u (.nonce τ) k).2 + ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (own' t T δ i) (2816 * p + k)).2 =
      ∑ i ∈ t.rounders, ((flat (t.plan.roundedShare t i (own' t T δ i) p) k : ℤ) : Fq) := by
    rw [Correct.tot_snd hG ok (E := u) (y := .nonce τ) (k := k) (c := cp true) (n := 2816 * p + k) fun j _ => by rw [nx τ y hy k hk j, pts]; exact add_zero _,
      Correct.sum_field hG ok hn fit swap (lt k hk) (lt k hk), low k hk, show (2816 * p + k) / 2816 = p by omega, show (2816 * p + k) % 2816 = k by omega]
    ring
  have f1 {α : Type} [Zero α] (u : Both α) (k : Fin (5 * 256)) : flat u k = u.1 k := by rw [flat, if_pos k.2, nth_fin]
  have f2 {α : Type} [Zero α] (u : Both α) (k : Fin (6 * 256)) : flat u (1280 + k) = u.2 k := by
    rw [flat, if_neg (by omega), Nat.add_sub_cancel_left, nth_fin]
  obtain ⟨y₁, a1, b1⟩ := Shape.part_close (Correct.row_eq t).1 t.rounders (fun i (k : Fin (5 * 256)) => t.plan.additiveShare t i (own' t T δ i) (2816 * p + k))
    (fun i => ((own' t T δ i).dither p).1) x.1
  obtain ⟨y₂, a2, b2⟩ := Shape.part_close (Correct.row_eq t).2 t.rounders
    (fun i (k : Fin (6 * 256)) => t.plan.additiveShare t i (own' t T δ i) (2816 * p + (1280 + k))) (fun i => ((own' t T δ i).dither p).2) x.2
  have part : truePart q t (fun _ => 0) τ = both (fun k => ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (own' t T δ i) (2816 * p + k)).2) +
      (modq (rounded t y 0).1, modq (rounded t y 0).2) := by
    have : shownBy t (toldAt q t fun _ => 0) (fun j => (early' q (fun _ => 0) j).elim 0 (·.own.received true j)) τ = y := funext fun k => by
      rw [shownBy, if_pos (show t.slots = 0 from rfl), told, hy, Option.getD_some]
    simp only [truePart, this, spread']
  rw [wh, spread', part]
  refine ⟨x, (y₁, y₂), Prod.ext (funext fun k => (hx k (by have := k.2; omega)).trans (f1 _ k)) (funext fun k => (hx (1280 + k) (by have := k.2; omega)).trans (f2 _ k)), ⟨_, _, rfl⟩, Prod.ext (funext fun k => ?_) (funext fun k => ?_), by rw [Prod.fst_sum]; exact b1, by rw [Prod.snd_sum]; exact b2⟩
  · have := sum k (by have := k.2; omega)
    have x1 := shown k (by have := k.2; omega)
    simp only [f1] at this x1
    show (secretOf t.parties t.f u _ k).2 + (_ + modq (rounded t y 0).1 k) = (y₁ k : Fq)
    rw [a1 k, ← add_assoc]
    refine congrArg₂ (· + ·) this ?_
    rw [show ((x.1 k : ℤ) : Fp) - _ = _ from x1.symm]; rfl
  · have := sum (1280 + k) (by have := k.2; omega)
    have x2 := shown (1280 + k) (by have := k.2; omega)
    simp only [f2] at this x2
    show (secretOf t.parties t.f u _ (1280 + k)).2 + (_ + modq (rounded t y 0).2 k) = (y₂ k : Fq)
    rw [a2 k, ← add_assoc]
    refine congrArg₂ (· + ·) this ?_
    rw [show ((x.2 k : ℤ) : Fp) - _ = _ from x2.symm]; rfl
/-- The table of the run. -/
def tableOf (g : Oracles) (T : MoulinMajority.Table G) {d : Row → Pair} (hd : ∀ r, d r ∈ (Moulin.Proof.dither r).support) : Tables G
  | .inl z => g z
  | .inr (.streams _ a b) => T a b
  | .inr (.dither _ _ _ i _) => (ditherAt_onto i (hd _)).choose
  | .inr x => x.law.support_nonempty.some
open MoulinMajority.Witness.Keyed.Beside in
theorem stands_of {P : (G : Setup) → Task G → Party G → Prop} (hG : G.Ok) (small : G.n ≤ 128) {c j₀ j₁ : Party G} (hc : G.corrupt = {c}) (all₀ : G.members 0 = univ)
    (h₀ : j₀ ≠ c) (h₁ : j₁ ≠ c) (h₁' : j₁.val ≠ 0) {g : Oracles} {xs₀ s} {w₀ : MoulinMajority.World G} {s₀ : MoulinMajority.State G}
    (hk₀ : Packed.Wit.PathW g Play.init xs₀ (w₀, (s₀, false))) (hk : KeyAt g (.keygen 0 : Task G) s key w₀ s₀) (ok : (Seen.whole G key 4).Ok) (f : (Seen.whole G key 4).f = 1)
    (hP : P G (Seen.whole G key 4) c) {d : Row → Pair} (hd : ∀ r, d r ∈ (Moulin.Proof.dither r).support) (hδ : ∀ r (k : Fin 64), δ r k = d r)
    (hδ' : ∀ r, nth (fun k : Fin 64 => δ r k) = δ r) (apart : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0)
    {κ} (calm : CalmC (Seen.whole G key 4) T δ r (n + 1 + 1)) (done : ∀ j, Witness.after (Seen.whole G key 4) j (L (Seen.whole G key 4) T δ r (n + 1 + 1)) = .done κ)
    (aud : (r 2).audited = range 4) (bare : ∀ k, (r k).request.1 = []) (live : κ.revealed 0 ≠ none) : StandsBeside G.n P := by
  have home : key.committee = 0 := hk.home
  have home₀ (j : Party G) : G.committee j = 0 := (mem_filter.1 (show j ∈ G.members 0 from all₀ ▸ mem_univ j)).2
  obtain ⟨Ky, -, hin, -⟩ := hk.line
  obtain ⟨-, l, no, -, m⟩ := Sessions.driven_path hG hk₀.1 Lineage.inv_init.duty fun a m => by
    obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m; exact ⟨_, hk.runs b mb⟩
  obtain ⟨⟨W, dec, hW⟩, nar⟩ := decodes G hG small
  let F := form l key W
  let given : Sessions.Shares G := [(c, key, 0)]
  let sv := update (stores s₀ key) c (given, fun _ => 0, 0)
  have cor (j) : j ∈ G.corrupt ↔ j = c := by rw [hc, mem_singleton]
  have hon' (j) (u : j ≠ c) : j ∈ hon (Task.keygen 0 : Task G) := mem_sdiff.2 ⟨by show j ∈ G.members 0; rw [all₀]; exact mem_univ _, fun v => u ((cor j).1 v)⟩
  have sh (j) : (share (sv j).1 (Seen.whole G key 4) j).isSome := by
    by_cases u : j = c
    · subst u; simp [sv, given, share, State.share, Task.parties]
    simp only [sv, update_of_ne u, share_stores]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin j (hon' j u), by simp⟩ : (s₀.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    simp only [State.share, Task.parties, mem_univ, if_true, hx, Option.map_some, Option.isSome_some]
  have mk : key ∈ (pubOf s₀ key).1 := List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hin j₀ (hon' j₀ h₀), by simp⟩, rfl⟩
  let own (j) : OutputShares := update (κ.out j (own' (Seen.whole G key 4) T δ j) + Pi.single .pad (padOver j univ (own' (Seen.whole G key 4) T δ j).streams .online)) .key
    ((share (sv j).1 (Seen.whole G key 4) j).getD 0)
  let o := tableOf g T hd
  have fair : Fair F o (fun _ => 0) sv dec key 4 T δ r (n + 1 + 1) := ⟨fun i j => by
      by_cases u : i = c
      · subst u; simp only [sv, update_self]
      · simp only [sv, update_of_ne u]; rfl,
    ⟨apart, fun _ _ _ i k => ((ditherAt_onto i (hd _)).choose_spec.trans (by
      rw [hδ, Task.roundingRow, show (Seen.whole G key 4).committee = 0 from home, home₀])), hδ' _⟩, fun _ _ _ => rfl,
    calm_all apart rfl rfl (i := j₀) (mem_sdiff.2 ⟨mem_univ _, fun v => h₀ ((cor _).1 v)⟩) calm done, bare, hW, fun i => (nar _ _ _ i ok).1, fun i => (nar _ _ _ i ok).2,
    fun i => ⟨ok, rfl, mem_univ _, sh i⟩⟩
  obtain ⟨th, nn, y, c₀, c₀', w₁, c₁, e₀, e₀', e₁, b₁, -⟩ := before_one fair (pubOf s₀ key) none nofun
  obtain rfl : c₀ = c₀' := congrArg Prod.snd e₀'
  obtain ⟨x₂, c₂, e₂, b₂⟩ := before_steps fair n 1 one_ne_zero (by omega) b₁
  rw [Nat.add_comm 1 n] at b₂
  obtain ⟨x₃, cc, a, rid, e₃, pub, atc, sa⟩ := commit_passed (u := own) fair (Nat.succ_ne_zero _) done (fun _ => rfl) b₂
  have all : ran o (toCommit F dec key (n + 1 + 1) r) ⟨⟨pubOf s₀ key, []⟩, fun i => (sv i, {}), ()⟩ = ((), cc) := by
    refine (ran_then o e₀).trans ((ran_then o e₁).trans ?_)
    rw [Nat.add_sub_cancel, relays_succ, Nat.add_comm 1 n]
    exact (ran_then o ((ran_then o e₂).trans e₃)).trans rfl
  let start : Config (layered F) := ⟨⟨pubOf s₀ key, G.corrupt.toList.map .corrupt⟩, fun i => (stores s₀ key i, {}), ()⟩
  obtain ⟨-, H⟩ := acted o (c := c) (s := (given, fun _ => 0, 0)) (toCommit F dec key (n + 1 + 1) r) (w := start)
    (v := ⟨⟨pubOf s₀ key, []⟩, fun i => (sv i, {}), ()⟩) (d := ({}, [])) ⟨rfl, by simp [start, hc], nofun, fun i u => by simp only [start, sv, update_of_ne u],
      by simp only [sv, update_self], fun run => by simp [Log.Started]⟩
  rw [all] at H
  generalize hr : ran o _ start = res at H
  have pub' : res.2.log.pub = pubOf s₀ key := H.pub.trans pub
  have held (j) (hj : j ∉ G.corrupt) : (res.2.state j).2.procs 0 = some (a j) := by rw [H.others j fun v => hj ((cor j).2 v)]; exact (atc.state j).2.2
  obtain ⟨told, fol⟩ := follows_run (u := own) hG ok aud (done j₀) (fun j x a b => by simp only [own, update_of_ne a, Pi.add_apply, Pi.single_eq_of_ne b, add_zero])
    (q := fun i => (res.2.state i).2) fun j hj => ⟨a j, held j hj, (sa j).2⟩
  refine ⟨G, F, dec, o, key, n + 1 + 1, r, c, given, hG, rfl, hc, f, mem_univ _, hP, Law.calls_map.2 (no ▸ drive_calls startsBatch l), hW, ((), res.2), ?_,
    fun i run x y t rid n l m => ?_, ⟨⟨_, _, _, rfl, pub' ▸ mk⟩, ok, rid, x₃.1, fun j hj => ?_⟩, fun v => live ((congrFun told 0).symm.trans v), fol⟩
  · rw [Model.play, fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨(pubOf s₀ key, fun i => (stores s₀ key i, {}), ()), ?_, ?_⟩
    · show _ ∈ (fixed o (_ >>= _)).support
      rw [fixed_bind, fixed_via _ g o fun _ => rfl]
      erw [Threshold.serve_map', fixed_map]
      refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
      refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
      exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
    · dsimp only
      rw [if_pos ((cor c).2 rfl), Option.elim_some]
      have := Seen.eval_mem o ((Prod.fst <$> (toCommit F dec key (n + 1 + 1) r).serve (acting F c (given, fun _ => 0, 0)) ({}, [])).serve (model F).answer start)
      rwa [show Hop.eval o _ = _ from (ran_map o ..).trans (by rw [hr])] at this
  · rw [H.events, List.mem_append] at m
    refine ⟨j₁, atc.marks _ _ _ _ _ _ _ _ (List.mem_filter.1 (m.resolve_right (by simp))).1 ▸ mem_univ _, fun v => h₁ ((H.corrupt _).1 v), ?_⟩
    rw [H.ages h₁]; exact (atc.line j₁ h₁' rid).1
  · obtain ⟨s, -, e, he, -⟩ := sa j
    exact ⟨a j, held j (mem_sdiff.1 hj).2, s.live, s.task, s.rid, s.th, by rw [he]; rfl⟩
open MoulinMajority.Witness.Keyed MoulinMajority.Witness.Keyed.Beside in
theorem besideSigner : StandsBesideSigner := by
  obtain ⟨rng, -, hbits, -⟩ := key_facts
  have all₀ : (Task.keygen 0 : Task fourth).parties = univ := fourth_on
  obtain ⟨xs₀, key, w₀, st, hk₀, hk⟩ := key_beside fourth_ok (.keygen 0) rfl
    ⟨subset_rfl, ⟨⟨0, by decide⟩, all₀ ▸ mem_univ _⟩, by rw [all₀]; decide, trivial⟩ (card_pos.1 (by rw [hon_card all₀]; norm_num))
    (by rw [hon_card all₀]; decide) (by decide) More.fineTable rng hbits
  obtain ⟨T', n, κ', apart, long, calm, done, ⟨u, hu, -⟩, -⟩ := batch_beside key hk.home
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact stands_of (c := ⟨3, by decide⟩) (j₀ := ⟨0, by decide⟩) (j₁ := ⟨1, by decide⟩) fourth_ok (by decide) rfl fourth_on (by decide) (by decide) one_ne_zero
    hk₀ hk (tq_ok key hk.home) (tq_f key) (show Disjoint (tq key).rounders _ by rw [tq_rounders]; exact sdiff_disjoint) dith_mem (fun _ _ => by rw [δ₁, nth_fin])
    (fun _ => by simp only [δ₁, nth_fin]) apart calm done rfl (fun k => by unfold repliesQ; split_ifs <;> rfl) (by rw [hu]; nofun)
open MoulinMajority.Witness.Keyed MoulinMajority.Witness.Keyed.Beside.Dealer in
theorem besideDealer : StandsBesideDealer := by
  obtain ⟨rng, -, hbits, -⟩ := key_facts
  have all₀ : (Task.keygen 0 : Task third).parties = univ := third_on
  obtain ⟨xs₀, key, w₀, st, hk₀, hk⟩ := Beside.key_beside third_ok (.keygen 0) rfl
    ⟨subset_rfl, ⟨⟨0, by decide⟩, all₀ ▸ mem_univ _⟩, by rw [all₀]; decide, trivial⟩ (card_pos.1 (by rw [hon_card all₀]; norm_num))
    (by rw [hon_card all₀]; decide) (by decide) More.fineTable rng hbits
  obtain ⟨T', n, κ', apart, long, calm, done, ⟨u, hu, -⟩, -⟩ := batch_beside key hk.home
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have rd : (⟨2, by decide⟩ : Party third) ∈ (tq key).rounders := by rw [tq_rounders]; exact mem_univ _
  exact stands_of (c := ⟨2, by decide⟩) (j₀ := ⟨0, by decide⟩) (j₁ := ⟨1, by decide⟩) (d := fun _ => 0) third_ok (by decide) rfl third_on (by decide) (by decide) one_ne_zero
    hk₀ hk (tq_ok key hk.home) (tq_f key) ⟨List.mem_toFinset.1 rd, rd⟩ (fun _ => Moulin.Proof.Chain.zero_dither _) (fun _ _ => rfl)
    (fun _ => funext fun k => by unfold nth; split <;> rfl) apart calm done rfl (fun k => by unfold repliesQ; split_ifs <;> rfl) (by rw [hu]; nofun)
end MoulinMajority.Sealed.Identify.Standing
