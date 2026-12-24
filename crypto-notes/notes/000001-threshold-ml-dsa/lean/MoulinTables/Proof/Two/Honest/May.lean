import MoulinTables.Proof.Two.Honest.Run
import MoulinTables.Proof.Two.Honest.Reach
import MoulinTables.Proof.Honest.May

/-! # One end of the run in two rounds at which both lists sign -/
noncomputable section
namespace MoulinTables.Two
namespace Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
open MoulinTables.Honest (mapM_inv quiet)
variable {p : Profile} {α : Type}

/-- Draws exist that give zero masks, quiet sums and the wanted verdicts. -/
theorem exists_draws (hv : Verdict) (hk : KnownErrors) (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (v : Choices p)
    (c : Name → Chal) (pass : Name → Prop) (hc : ∀ a, Fit (c a) ∧ ShortShift (shift (c a) key.2)) :
    ∃ g : Draws p, Possible key g ∧ ∀ H G, ∀ r ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support,
      ∀ n < v.stock, (r.2.attempts n).mask = 0 ∧ r.1.getD n 0 = quiet key.1.2 0 ∧
        ((r.2.attempts n).Passes (arc p.row p.digit ((r.2.attempts n).value (c n))) ↔ pass n) := by
  choose e t hm h0 hp using fun a known V => attempt_reaches hv hk ok key (hc a).1 (hc a).2 a known V (pass a)
  choose s hs hq using fun n sp V => commit_quiet ok hC key n sp V (v.help n)
  let g : Draws p
    | .attempt a known, V => pure (e a known V, { V with attempts := update V.attempts a (t a known V) })
    | .commit n C₀ sp, V => if C₀ = C then pure (s n sp V, V) else Vault.answer key (.commit n C₀ sp) V
    | x, V => Vault.answer key x V
  refine ⟨g, fun x V r hr => ?_, fun H G r hr => ?_⟩
  · cases x <;> first | exact hr | skip
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hm _ _ _
    · simp only [g] at hr
      split_ifs at hr with x
      · rw [(PMF.mem_support_pure_iff _ _).1 hr, x]; exact hs _ _ _
      · exact hr
  obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
  have := mapM_inv (Inv := fun d o V => o.length = d.length ∧ ∀ n ∈ d, (V.attempts n).mask = 0 ∧ o.getD n 0 = quiet key.1.2 0 ∧
      ((V.attempts n).Passes (arc p.row p.digit ((V.attempts n).value (c n))) ↔ pass n))
    _ [] [] (fun d j rest o u e' ⟨len, i⟩ r hr => by
      obtain ⟨rfl, -⟩ := split_range e'
      obtain ⟨z, hu, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at hu hw
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
      simp only [steered, g, if_true] at hw
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw
      rw [List.length_range] at len
      refine ⟨by simp [len], fun n hn => ?_⟩
      rcases List.mem_append.1 hn with hn | hn
      · have lt : n < j := List.mem_range.1 hn
        simp only [update_of_ne lt.ne]
        exact ⟨(i n hn).1, by
          rw [← (i n hn).2.1]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (len ▸ lt : n < o.length)], (i n hn).2.2⟩
      · obtain rfl := List.mem_singleton.1 hn
        simp only [update_self]
        refine ⟨h0 .., ?_, hp ..⟩
        simp only [List.getD_eq_getElem?_getD, ← len, List.getElem?_concat_length, Option.getD_some, hq, update_self, h0]) ⟨rfl, by simp⟩ r hr
  exact fun n hn => by simpa using this.2 n (by simpa using hn)

end Honest
open Honest Common Common.KeyOnly Classical
open MoulinCores (Chal commitment Valid)
open MoulinTables.Honest (still quiet quiet_rank quiet_chal quiet_formed)

theorem maySign_at (hv : Verdict) (hk : KnownErrors) (hs : Shifts) (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key)
    (msg msg' : Bytes) (i : ℕ) (h : Runs C Q v key) (hp : p.rank = Moulin.ranked) (hr : 11 ≤ v.digits) (hT : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (hc : ∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) (hi : i + 1 < v.stock) :
    ∃ r ∈ (honestRun C C' Q v H key msg msg').support, (∃ G g V, Possible key g ∧
      (r.1.1.sums, V) ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support ∧ r.2.attempts = V.attempts ∧
      ∀ n < v.stock, (r.2.attempts n).mask = 0 ∧ r.1.1.sums.getD n 0 = quiet key.1.2 0) ∧ let o := r.1.1; let err := digitError v.digits p.T₂
    ∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2 (v.from key.1.2 o.sums v.signers msg 0 0) err o.sums x ∧
      Met H key r.2 (v.from key.1.2 o.sums v.signers' msg' 1 (i + 1)) err o.sums x' := by
  let c (m : Bytes) := sampleInBall (H (commitment H key.pub.pk m 0))
  have fit (m) (hm : m ∈ [msg, msg']) : Fit (c m) ∧ ShortShift (shift (c m) key.2) :=
    ⟨fit_sampleInBall _ (hc m hm), hs _ _ h1 h2 h.2.2.2.2.2.2.2.2 (fit_sampleInBall _ (hc m hm))⟩
  obtain ⟨g, hg, st⟩ := exists_draws hv hk h.1 h.2.1 key v (fun a => c (if a ≤ i then msg else msg')) (fun a => i ≤ a)
    fun a => fit _ (by split_ifs <;> simp)
  let G : Guide p := fun _ => still
  obtain ⟨⟨o, B, W⟩, hr'⟩ := (lawWith (host H key C C' Q G g) (coordinate C v msg msg') ({}, {})).support_nonempty
  obtain ⟨⟨V, mem, en⟩, ⟨e, tidy⟩, -, a, b⟩ := run_all hg h msg msg' _ hr'
  have s1 := st H G _ mem
  dsimp only at en a b s1
  rw [← en] at s1
  refine ⟨_, mem_honestRun_of C C' Q hg hr', ⟨G, g, V, hg, mem, en, fun n hn => ⟨(s1 n hn).1, (s1 n hn).2.1⟩⟩, ?_⟩
  -- each position of a list on the stock has the pick of rank 0 and the format
  have at' (l : Listing p) (hm : l.msg ∈ [msg, msg']) (x : Position) (hx : x.attempt < v.stock)
      (w : x.commit = v.commit key.1.2 x.attempt (o.sums.getD x.attempt 0)) : firstRank (chalAt H key l x still) = some 0 ∧
      chalAt H key l x still 0 = c l.msg ∧ Valid H key.pub.pk l.msg (sigAt H key W.masks l x still 0 (o.sums.getD x.attempt 0)) ∧
      Formed key W.masks (digitError v.digits p.T₂) x (chalAt H key l x still 0) (o.sums.getD x.attempt 0)
        (sigAt H key W.masks l x still 0 (o.sums.getD x.attempt 0)) := by
    obtain ⟨d, len, sum, f⟩ := forms h x.attempt (o.sums.getD x.attempt 0)
    have q : o.sums.getD x.attempt 0 = quiet key.1.2 (W.masks.nonces x.attempt).mask := by
      rw [(s1 _ hx).2.1, show (W.masks.nonces x.attempt).mask = 0 from (s1 _ hx).1]
    rw [f, q] at w; rw [q] at sum ⊢
    exact ⟨quiet_rank hp hr (len ▸ hT) sum w (hc _ hm), quiet_chal hp hr (len ▸ hT) sum w,
      completes p.toProfile H key W.masks l x still 0 _ _ d sum w (quiet_formed hp hr (len ▸ hT) sum w h1 h2),
      len ▸ quiet_formed hp hr (len ▸ hT) sum w h1 h2⟩
  have told (l : Listing p) (hm : l.msg ∈ [msg, msg']) (hl : ∀ x ∈ l.positions, x.attempt < v.stock ∧
      x.commit = v.commit key.1.2 x.attempt (o.sums.getD x.attempt 0)) {r} (t : Told H key G W W l o.sums r) (n : ℕ) (hn : n < l.positions.length)
      (pa : ∀ n' ≤ n, ∀ x ∈ l.positions[n']?, W.Passes x (c l.msg) ↔ n' = n) :
      ¬ Bad H key G W l W ∧ ∃ x ∈ r, x.position = n ∧ Met H key W l (digitError v.digits p.T₂) o.sums x := by
    have ch (k) (hk : k < l.positions.length) : Chosen H key G W l k l.positions[k] 0 :=
      ⟨List.getElem?_eq_getElem hk, (at' l hm _ (hl _ (List.getElem_mem hk)).1 (hl _ (List.getElem_mem hk)).2).1⟩
    have ps (k) (hk : k ≤ n) : PassAt H key G W l k ↔ k = n := by
      have hk' : k < l.positions.length := by omega
      rw [(ch k hk').pass, ← pa k hk _ (List.getElem?_eq_getElem hk')]
      exact iff_of_eq (congrArg _ (at' l hm _ (hl _ (List.getElem_mem hk')).1 (hl _ (List.getElem_mem hk')).2).2.1)
    have nb : ¬ Bad H key G W l W := fun ⟨k, hk, _, x⟩ => by simp [pickAt, (ch k hk).1, firstAdmitted_eq, (ch k hk).2] at x
    refine ⟨nb, ?_⟩
    rcases t with t | ⟨-, t⟩ | ⟨k, x, j, a, b, d, dr, rfl⟩
    · exact absurd t nb
    · exact absurd ((ps n le_rfl).2 rfl) (t n hn).1
    · obtain rfl : k = n := (ps k (not_lt.1 fun lt => d n lt ((ps n le_rfl).2 rfl))).1 b
      have m := hl x (List.mem_of_getElem? a.1)
      obtain ⟨r0, -, val, fm⟩ := at' l hm x m.1 m.2
      obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans r0)
      refine ⟨_, rfl, rfl, fun i y hy => ?_, fun i hi x' y j pk pa' => ?_, x, _, 0, (picked_iff e).2 ⟨(dr k le_rfl).1, rfl, a⟩, a.pass.1 b, fm,
        if_pos val, val⟩
      · have d : Drawn W l W i := fun x => by rw [show W.masks.shift l i = none from x] at hy; cases hy
        exact ⟨_, 0, (picked_iff e).2 ⟨d, (e _ y hy).symm, ch i (tidy _ _ _ d)⟩⟩
      · obtain ⟨-, rfl, c'⟩ := (picked_iff e).1 pk
        exact d i hi (c'.pass.2 pa')
  have hl {S m n j} : ∀ x ∈ (v.from key.1.2 o.sums S m n j).positions, x.attempt < v.stock ∧
      x.commit = v.commit key.1.2 x.attempt (o.sums.getD x.attempt 0) := fun x hx => by obtain ⟨a, -, b, rfl⟩ := mem_from hx; exact ⟨b, rfl⟩
  obtain ⟨nb, x, hx, px, sx⟩ := told (v.from key.1.2 o.sums v.signers msg 0 0) (by simp [Choices.from]) hl a i (by simp [Choices.from]; omega)
    fun n hn x hx => by
      have lt : n < v.stock := by omega
      obtain rfl : (⟨n, v.commit key.1.2 n (o.sums.getD n 0), n⟩ : Position) = x := by simpa [Choices.from, lt] using hx
      have := (s1 n lt).2.2
      simp only [if_pos hn] at this
      simp only [Vault.Passes, Choices.from, this]; omega
  obtain ⟨-, t⟩ := b x hx (px ▸ hi) nb
  rw [px] at t
  obtain ⟨-, x', hx', -, sx'⟩ := told (v.from key.1.2 o.sums v.signers' msg' 1 (i + 1)) (by simp [Choices.from]) hl t 0
    (by simp [Choices.from]; omega) fun n hn y hy => by
      obtain rfl : n = 0 := by omega
      obtain rfl : (⟨i + 1, v.commit key.1.2 (i + 1) (o.sums.getD (i + 1) 0), i + 1⟩ : Position) = y := by simpa [Choices.from, hi] using hy
      have := (s1 (i + 1) hi).2.2
      simp only [if_neg (Nat.not_succ_le_self i)] at this
      simp only [Vault.Passes, Choices.from, this]; simp
  exact ⟨x, hx, x', hx', px, sx, sx'⟩
theorem maySign (hv : Verdict) (hk : KnownErrors) (hs : Shifts) : MaySign := fun p C C' Q v H key msg msg' i h hp hr hT h1 h2 hc hi =>
  (maySign_at hv hk hs p C C' Q v H key msg msg' i h hp hr hT h1 h2 hc hi).imp fun _ x => ⟨x.1, x.2.2⟩

end MoulinTables.Two
