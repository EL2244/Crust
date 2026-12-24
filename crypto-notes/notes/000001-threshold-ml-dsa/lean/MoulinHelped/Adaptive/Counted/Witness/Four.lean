import MoulinHelped.Adaptive.Counted.Witness.Near
import MoulinHelped.Adaptive.Counted.Witness.Reads
import MoulinHelped.Adaptive.Witness.Carry
import MoulinHelped.Adaptive.Witness.RoundAcross
import MoulinHelped.Adaptive.Witness.RoundReplies
/-! # Tidy calls sign in four rounds across a fall -/
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 1100
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Front MoulinHelped.Adaptive.Witness MoulinHelped.Adaptive.Witness.Round MoulinHelped.Fast.Witness
open MoulinHelped.Witness.Keyed (msg₁)

theorem written_sum {G : Setup} {v : Vals} (h : Short v) : ∃ c : Cast G, c.Tidy (2 ^ 16) ∧ c.read = { sum := v } := by
  obtain ⟨c, t, -, -, e⟩ := (writes G ∅ (Nat.zero_le _)).1 (2 ^ 16) { sum := v } [] h past_zero (fun _ => ⟨past_zero, fun _ => rfl⟩)
    (fun _ => ⟨fun _ => rfl, Nat.two_pow_pos _⟩) (empty_subset _) ⟨Nat.zero_le _, nofun⟩ (show (code ([] : Bytes)).size ≤ _ by decide) rfl (by decide)
  exact ⟨c, t, e fun _ _ => rfl⟩
attribute [local irreducible] pickOffset least in
theorem signs_in_four : SignsInFour := by
  obtain ⟨g, w, s, key, sk, Ky, D, pool, o, c, ci, u, P, σ, h⟩ : ∃ g, ∃ (w : MoulinHelped.World (duo.static ∅)) (s : MoulinHelped.State (duo.static ∅)), ∃ key sk Ky,
    ∃ D : MoulinHelped.Transcript (duo.static ∅), ∃ pool, ∃ o : Party duo → MoulinHelped.OutputShares, ∃ c, ∃ ci : Party duo → ℕ, ∃ u P σ,
      Poised g w s key sk Ky D pool o c ci u P σ := ready_duo
  have hG : Given duo MoulinHelped.Counted.Witness.sampler ⟨0, 0, 1 / 2 ^ 1000⟩ [] := ⟨duo_fit, le_rfl, MoulinHelped.Counted.Witness.samples, by norm_num,
    fun _ => Nat.two_pow_pos _, fun _ => show 2 < _ by norm_num, Nat.zero_le _⟩
  obtain ⟨xs, hp, told, len⟩ := h.road
  have shut (x) (m : x ∈ xs.map (MoulinHelped.Move.up (G := duo) (C := ∅))) (c ts msg) := let ⟨_, m', e⟩ := List.mem_map.1 m; e ▸ noWave_up (hp.2 _ m') c ts msg
  obtain ⟨ys, z₀, sub, p₀, f₀, st, calm, l₀, d₀, o₀⟩ := path_of_still duo_alone (calm_start []) rfl (g := g) (fun x m c ts msg => (shut x m c ts msg).2)
    (still_of_path (G := duo) (C := ∅) hp.1)
  replace o₀ := o₀ fun x m c ts msg => (shut x m c ts msg).1
  have few : (ys.map Act.move).length ≤ 256 := (List.length_map _).le.trans ((sub.length_le.trans (List.length_map _).le).trans len)
  obtain ⟨zs, n₀, tidy, q₀, reach, hn₀⟩ := near_path (B := 2 ^ 16) hG p₀ .init (by omega) fun a m => by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 (sub.subset my)
    exact near_told duo_fit (by decide) (by norm_num) (by norm_num) (told x mx).2
  let t : Task duo := helped key.up
  let T := t.signers
  have all : duo.members 0 = univ := by decide
  have tt : T = {0, 1} := by simp only [T, t, Task.signers]; decide
  have two (j) : (T.erase j).Nonempty := by rw [tt]; revert j; decide
  let D' : Transcript duo := MoulinHelped.Transcript.up (G := duo) (C := ∅) D
  let o' (i : Party duo) := upShares (o i)
  have ew : z₀.w = MoulinHelped.World.up (G := duo) (C := ∅) w := congrArg (·.1) st
  have er : z₀.s.runs = s.runs.map (upOnline (G := duo) (C := ∅)) := congrArg (·.2.runs) st
  have dt : D'.task = t := congrArg (MoulinHelped.Task.up (G := duo) (C := ∅)) h.task
  have pub (i : ℕ) : Adaptive.Witness.told z₀.w D' (2816 * candidateOf t (D'.reply 3) 0 + i) + (flat (rounded t u 0) i : ℤ) = pubOf w key D u i := by
    rw [ew, told_up, up_reply]; rfl
  have pA : pool.up.A = g (Box.Ora.a key.up.rho) := h.pA
  have acc : Correct.Accepted g (key.up.pk (g (Box.Ora.a key.up.rho))) msg₁ σ := pA ▸ h.accepted
  have quiet : z₀.s.sessions = [] := (congrArg (·.2.sessions) st).trans (congrArg (List.map _) h.quiet)
  have mem (i : Party duo) : (i, key.up, curve 1 Ky (duo.point i)) ∈ z₀.s.stored :=
    (congrArg (·.2.stored) st : z₀.s.stored = _) ▸ List.mem_map.2 ⟨_, (h.kept i).2, rfl⟩
  have nonce : through duo.point (duo.members 0) (fun i => o' i (.nonce 0)) 0 = c 0 (.nonce 0) := by
    rw [all, show (fun i => o' i (.nonce 0)) = fun i => curve 1 (c · (.nonce 0)) (duo.point i) from funext fun i =>
        (h.lined i (.nonce 0) nofun nofun).trans (by simp only [curve, Finset.sum_apply]; rfl),
      through_curve (x := duo.point) (fun a _ b _ e => Fin.ext (Nat.succ_injective e)) (fun a _ => (duo_fit.1 a).2) (by decide)]
    simp [curve, sum_range_succ]
  obtain ⟨im, img, -⟩ := h.image
  refine ⟨duo, g, zs, z₀, duo.members 0, key.up, sk, ⟨4, 0, 0, {1, 2}⟩, 0, msg₁, D', o', u, P, σ, ⟨duo_fit, rfl, all, by show #T = _; rw [tt]; rfl, rfl⟩,
    tidy, q₀, f₀, quiet, ⟨Ky, h.finds, ⟨h.zero, h.tags⟩, fun i _ => ⟨(congrArg (·.2.reports) st : z₀.s.reports = _) ▸ List.mem_map.2 ⟨_, (h.kept i).1, rfl⟩,
      by rw [duo_f]; exact mem i⟩⟩, h.real, dt, rfl, fun i _ => ?_, ?_, h.ct, ?_, acc, ?_, fun j _ n hn B hB π => ?_⟩
  · obtain ⟨a, ma, κ, mκ, r⟩ := h.shown i
    exact ⟨upPrep (G := duo) (C := ∅) a, by rw [ew, up_peerRun]; exact congrArg (Option.map _) ma,
      MoulinHelped.PrepResult.up (G := duo) (C := ∅) κ, by simp only [upPrep, MoulinHelped.Run.up, Option.mem_def.1 mκ]; rfl, r⟩
  iterate 3 simp only [t, helped] at pub; simp only [nonce, pub, ← pA]; rotate_left
  rotate_left
  · have := h.picked
    simp only [Correct.Picked] at this ⊢; exact this
  · exact h.response
  · have := h.less _ List.mem_cons_self
    rwa [h.response, add_sub_cancel_left] at this
  obtain ⟨r₁, r₂, r₃, a⟩ := replies h (fun k => padAt true π T j n B k) (fun k _ => padAt_sum k (.inl rfl)) j
  obtain ⟨c0, test, sums, -, -, last⟩ := a ci 0
  let b : Session duo := ⟨D', pool.up, 0, msg₁, ci, 0, { sum := r₁.sum }, { sum := r₂.sum }, { sum := r₃.sum }⟩
  have bt : b.batch.task = t := dt
  let v (k i) := term t i (b.out g k i) (o' i) + padAt true π T j n B k i
  replace sums : ∀ k < 3, ((b.replies 3).getD k {}).sum = ∑ i ∈ T, (b.out g k i).shown (v k i) + coordinatorTerm t o' (b.out g k j) := fun k hk => by
    have := sums k hk
    interval_cases k <;> exact this
  obtain ⟨R, z₁, z, ac, hw, hs, ses, mk, spent, -, -, -, -, -, seen, us, vs, short, p₁, p₂, sends⟩ := across (g := g) (b := b) (o := o') (π := π) (z₀ := z₀) (j := j) (n := n) (B := B)
    (names := true) (v := v) (by rw [show b.pool.image b.τ = some im from img]; nofun) (by rw [show b.ch g b.τ = some P.c from c0]; nofun) f₀ l₀
    (congrArg (·.marks) d₀) o₀ quiet (fun i _ => by
      obtain ⟨a, r₁, r₂, r₃, r₄, r₅⟩ := h.runs i
      exact ⟨upOnline (G := duo) (C := ∅) a, by rw [er, List.getElem?_map, show s.runs[b.ready i]? = _ from r₁]; rfl, r₂,
        congrArg (MoulinHelped.Transcript.up (G := duo) (C := ∅)) r₃, congrArg upShares r₄, by simp only [upOnline, MoulinHelped.Run.up, r₅]; rfl⟩)
    (mem_union_right _ (by rw [bt]; exact mem_filter.2 ⟨mem_univ _, rfl⟩)) (fun ρ => (card_le_card inter_subset_right).trans (by rw [duo_f]; rfl)) hn
    (by rw [bt]; exact hB) (fun k i => by rw [bt]) (by rw [bt]; exact test) (by rw [bt]; exact sums) (by rw [bt]; exact two j)
  have brief (k) (hk : k < 3) : ∃ c : Cast duo, c.Tidy (2 ^ 16) ∧ c.read = { sum := ((b.replies 3).getD k {}).sum } := written_sum (by
    rw [sums k hk]
    refine .add (.sum fun i _ => ?_) ?_ <;> interval_cases k <;> refine past_cut _ ?_ ?_ <;>
      simp only [List.length_singleton, mul_one] <;> first | decide | exact (Nat.mul_le_mul_left 8 (card_le_univ _)).trans (by decide))
  have near (a) (m : a ∈ us ++ vs) : Near (2 ^ 16) a := by
    obtain ⟨i, k, S, keys, rfl⟩ := sends a m
    have e := short_padOver i S keys .online
    rcases k with _ | _ | _ | k
    exacts [⟨⟨by simp [b], by simp [b]⟩, show (code msg₁).size ≤ _ by decide, e⟩, ⟨brief 0 (by omega), e⟩, ⟨brief 1 (by omega), e⟩, ⟨brief 2 (by omega), e⟩]
  have three : duo.n = 3 := rfl
  have may : z₁.May j := by
    obtain ⟨_, _, _, -, -, -, e, -⟩ := ac.path
    by_contra c
    simp [Stand.answer, c, pure] at e
  obtain ⟨ys₁, n₁, t₁, q₁, reach₁, hn₁⟩ := near_path hG p₁ reach (by omega) fun a m => near a (List.mem_append_left _ m)
  obtain ⟨ys₂, -, t₂, q₂, -⟩ := near_path hG p₂ (Front.Reached.step (.fall j) (some (z₁.history j), _) reach₁ trivial
    ⟨g, (congrArg (fun p => (fixed g p).support) (answer_fall may)).ge ((PMF.mem_support_pure_iff _ _).2 rfl)⟩) (by simp only [Call.isOra, Call.kind]; norm_num; omega)
    fun a m => near a (List.mem_append_right _ m)
  refine ⟨_, z₁, z, _, _, ys₁, ys₂, rfl, rfl, rfl, ac, t₁, t₂, q₁, q₂, ?_, ?_, fun hj k => ?_⟩
  · simp only [t, helped] at pub
    simp only [pub]
    refine h.response.trans (congrArg (· + _) (funext fun k => (last k).1.symm.trans (congrArg (fun y : Moulin.Fp => (y.val : Fq)) ?_)))
    show ((∑ i ∈ T, term t i (b.out g 3 i) (o' i) + coordinatorTerm t o' (b.out g 3 j)) k).1 =
      ((∑ i ∈ T, (b.out g 3 i).shown (v 3 i) + coordinatorTerm t o' (b.out g 3 j)) k).1
    have sh (i y) : ((b.out g 3 i).shown y k).1 = (y k).1 := by simp [Session.out, sentShut, briefSent, MoulinMajority.cut, b, k.2]
    have zero := congrArg (fun y : Vals => (y k).1) (padAt_sum (π := π) (S := T) (B := B) (j := j) (n := n) (names := true) 3 (.inl rfl))
    simp only [Finset.sum_apply, Pi.add_apply, Prod.fst_add, Prod.fst_sum, sh, v, sum_add_distrib] at zero ⊢
    rw [zero]; simp only [Pi.zero_apply, Prod.fst_zero, add_zero]
  · obtain ⟨i, mi⟩ := two j
    obtain ⟨no, hno⟩ := List.getElem?_of_mem (hs ▸ mem i)
    have fz : z.fallen = {j} := congrArg List.toFinset ac.falls
    have counts : z.Counts (.forged no msg₁ σ) := ⟨capped_duo (fun y m => ?_) (fun i κ => ?_) (spent.trans (by decide)), fun y my => by
      obtain rfl := Option.some.inj (hno.symm.trans my)
      rw [fz]; simpa using (mem_erase.1 mi).1⟩
    · refine ⟨no, ⟨_, hno, rfl⟩, counts, ?_, ?_⟩
      · refine (forged_at hno counts acc _).trans (congrArg PMF.pure (decide_eq_false fun u => u _ ses (congrArg (·.keyNo) h.pK) (fun i mi => .inr (mk i ?_)) rfl))
        exact mem_erase.2 ⟨by simpa [corrupt_at, fz] using (mem_sdiff.1 mi).2, (mem_sdiff.1 mi).1⟩
      · exact (forged_at (z := { z with s := { z.s with sessions := [] } }) hno counts acc _).trans (congrArg PMF.pure (decide_eq_true nofun))
    · obtain ⟨a, ma, rfl⟩ := List.mem_map.1 (show y ∈ heads z₀.w from hw ▸ m); exact (calm.prep a ma).2
    · have := h.heads i κ
      rw [hw, heads, ew, up_prepRuns, List.map_map, List.countP_map]
      refine le_of_eq_of_le (List.countP_congr fun a _ => ?_) this
      simp only [comp_apply, upPrep, MoulinHelped.Run.up, up_task, up_cap, decide_eq_true_eq]
      rfl
  obtain ⟨y, e, pads, formed⟩ := shows_pads duo z₁ j (Front.begun z₁) may
  obtain rfl : y = some (z₁.history j) := (Prod.mk.inj (Prog.ret.inj (e.symm.trans (answer_fall may)))).1
  have mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a y} (e : l.lookup a = some y) : (a, y) ∈ l := by
    obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp
  replace hj : j ∈ b.batch.task.signers := bt ▸ hj
  exact ⟨fun u => pads _ _ (mem (u.elim (fun u => (seen j hj k (.inl u)).1) fun ⟨u, i, m⟩ => (seen i (bt ▸ hB m) k (.inr ⟨u, m⟩)).1)) hj,
    fun u => ⟨_, formed _ _ (mem (seen j hj k u).2), rfl⟩⟩
end MoulinHelped.Adaptive.Counted.Witness
