import MoulinTables.Proof.Honest.Run
import MoulinTables.Proof.Honest.Reach
import MoulinTables.Proof.Shifts

/-! # One end of the run at which both lists sign -/
noncomputable section
namespace MoulinTables
namespace Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
variable {p : Profile} {α : Type}

section Loops
variable {σ X ι : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)}
theorem mapM_inv {f : ι → Prog X Y α} {Inv : List ι → List α → σ → Prop} (l done : List ι) (out : List α) {s : σ}
    (step : ∀ d j rest o t, done ++ l = d ++ j :: rest → Inv d o t → ∀ r ∈ (lawWith h (f j) t).support, Inv (d ++ [j]) (o ++ [r.1]) r.2)
    (i : Inv done out s) : ∀ r ∈ (lawWith h (l.mapM f) s).support, Inv (done ++ l) (out ++ r.1) r.2 := by
  induction l generalizing done out s with
  | nil => intro r hr; rw [List.mapM_nil] at hr; rw [mem_lawWith_pure.1 hr]; simpa using i
  | cons j l ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    simpa using ih (done ++ [j]) (out ++ [y.1]) (fun d j' rest o t e => step d j' rest o t (by simpa using e)) (step done j l out s rfl i y hy) z hz
theorem forM_inv {f : ι → Prog X Y Unit} {Inv : List ι → σ → Prop} (l done : List ι) {s : σ}
    (step : ∀ d j rest t, done ++ l = d ++ j :: rest → Inv d t → ∀ r ∈ (lawWith h (f j) t).support, Inv (d ++ [j]) r.2)
    (i : Inv done s) : ∀ r ∈ (lawWith h (l.forM f) s).support, Inv (done ++ l) r.2 := by
  induction l generalizing done s with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; simpa using i
  | cons j l ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    simpa using ih (done ++ [j]) (fun d j' rest t e => step d j' rest t (by simpa using e)) (step done j l s rfl i y hy) r hr
end Loops

/-- Draws exist that give zero nonces, quiet sums and kits with the wanted verdicts. -/
theorem exists_draws (hv : Verdict) (hk : KnownErrors) (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (v : Choices p)
    (a : Name → Name) (c : Name → Chal) (pass : Name → Prop) (hc : ∀ κ, Fit (c κ) ∧ ShortShift (shift (c κ) key.2)) :
    ∃ g : Draws p, Possible key g ∧ ∀ H G, ∀ r ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support,
      (∀ n < v.stock, r.2.nonces n = calm key (v.cover n) ∧ r.1.getD n 0 = quiet key.1.2 0) ∧ ∀ κ < 2 * v.stock,
        ((r.2.kits κ).Passes .three (index p.seeds (statistic key.2 (calm key (v.cover (a κ))) (c κ) + (r.2.kits κ).mask)) ↔ pass κ) := by
  choose e k hm hp using fun κ known V => kit_reaches hv hk ok key (hc κ).1 (hc κ).2 (calm key (v.cover (a κ))) rfl rfl κ known V (pass κ)
  choose s hs hq using fun n sp V => commit_quiet ok hC key n sp V (v.help n)
  let g : Draws p
    | .nonce n known, V => pure ((calm key known).reply, { V with nonces := update V.nonces n (calm key known) })
    | .kit κ known, V => pure (e κ known V, { V with kits := update V.kits κ (k κ known V) })
    | .commit n C₀ sp, V => if C₀ = C then pure (s n sp V, V) else Vault.answer key (.commit n C₀ sp) V
    | x, V => Vault.answer key x V
  refine ⟨g, fun x V r hr => ?_, fun H G r hr => ?_⟩
  · cases x <;> first | exact hr | skip
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nonce_reaches _ _ _ _
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hm _ _ _
    · simp only [g] at hr
      split_ifs at hr with x
      · rw [(PMF.mem_support_pure_iff _ _).1 hr, x]; exact hs _ _ _
      · exact hr
  let K (V : Vault p) (κ : Name) := (V.kits κ).Passes .three (index p.seeds (statistic key.2 (calm key (v.cover (a κ))) (c κ) + (V.kits κ).mask)) ↔ pass κ
  obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  have kits := forM_inv (Inv := fun d V => ∀ κ ∈ d, K V κ) _ [] (fun d j rest t e i r hr => by
    obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at hu
    rw [mem_lawWith_pure.1 hr, (PMF.mem_support_pure_iff _ _).1 hu]
    intro κ hκ
    by_cases x : κ = j
    · subst x; simpa only [K, update_self] using hp κ _ t
    · simpa only [K, update_of_ne x] using i κ (by simpa [x] using hκ)) (by simp) z hz
  have := mapM_inv (Inv := fun d o V => o.length = d.length ∧ V.kits = z.2.kits ∧ ∀ n ∈ d, V.nonces n = calm key (v.cover n) ∧ o.getD n 0 = quiet key.1.2 0)
    _ [] [] (fun d j rest o t e ⟨len, ki, i⟩ r hr => by
      obtain ⟨rfl, -⟩ := split_range e
      obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at hu hw
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
      simp only [steered, g, if_true] at hw
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw
      rw [List.length_range] at len
      refine ⟨by simp [len], ki, fun n hn => ?_⟩
      rcases List.mem_append.1 hn with hn | hn
      · have lt : n < j := List.mem_range.1 hn
        exact ⟨(update_of_ne lt.ne ..).trans (i n hn).1, by
          rw [← (i n hn).2]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (len ▸ lt : n < o.length)]⟩
      · obtain rfl := List.mem_singleton.1 hn
        refine ⟨update_self .., ?_⟩
        simp only [List.getD_eq_getElem?_getD, ← len, List.getElem?_concat_length, Option.getD_some, hq, update_self]; rfl) ⟨rfl, rfl, by simp⟩ r hr
  exact ⟨fun n hn => by simpa using this.2.2 n (by simpa using hn), fun κ hκ => by simpa only [K, this.2.1] using kits κ (by simpa using hκ)⟩

end Honest
open Honest Common Common.KeyOnly Classical
open MoulinCores (Chal commitment Valid)

/-- The end of `MaySign`, with its stock. -/
theorem maySign_at (hv : Verdict) (hk : KnownErrors) (hs : Shifts) (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key)
    (msg msg' : Bytes) (i : ℕ) (h : Runs C Q v key) (hp : p.rank = Moulin.ranked) (hr : 11 ≤ v.digits) (hT : p.T₂ ≤ 25) (h1 : size key.2.1 ≤ 4)
    (h2 : size key.2.2 ≤ 4) (hc : ∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) (hi : i + 1 < v.stock) :
    ∃ r ∈ (honestRun C C' Q v H key msg msg').support, (∃ G g V, Possible key g ∧
      (r.1.1.sums, V) ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support ∧ r.2.nonces = V.nonces ∧
      ∀ n < v.stock, r.2.nonces n = calm key (v.cover n) ∧ r.1.1.sums.getD n 0 = quiet key.1.2 0) ∧ let o := r.1.1; let err := digitError v.digits p.T₂
    ∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2 (v.first key.1.2 o.sums msg) err o.sums x ∧
      Met H key r.2 (v.second key.1.2 o.sums x msg') err o.sums x' := by
  let c (m : Bytes) := sampleInBall (H (commitment H key.pub.pk m 0))
  have fit (m) (hm : m ∈ [msg, msg']) : Fit (c m) ∧ ShortShift (shift (c m) key.2) :=
    ⟨fit_sampleInBall _ (hc m hm), hs _ _ h1 h2 h.2.2.2.2.2.2.2.2 (fit_sampleInBall _ (hc m hm))⟩
  obtain ⟨g, hg, st⟩ := exists_draws hv hk h.1 h.2.1 key v (fun κ => if κ ≤ i then κ else i + 1) (fun κ => c (if κ ≤ i then msg else msg'))
    (fun κ => i ≤ κ) fun κ => fit _ (by split_ifs <;> simp)
  let G : Guide p := fun _ => still
  obtain ⟨⟨o, B, W⟩, hr'⟩ := (lawWith (host H key C C' Q G g) (coordinate C v msg msg') ({}, {})).support_nonempty
  obtain ⟨⟨V, mem, en, ek⟩, ⟨e, tidy⟩, -, a, b⟩ := run_all hg h msg msg' _ hr'
  obtain ⟨s1, s2⟩ := st H G _ mem
  dsimp only at en ek a b s1 s2
  rw [← en] at s1; rw [← ek] at s2
  refine ⟨_, mem_honestRun_of C C' Q hg hr', ⟨G, g, V, hg, mem, en, s1⟩, ?_⟩
  -- each position of a list on the stock has the pick of rank 0 and the format
  have at' (l : Listing p) (hm : l.msg ∈ [msg, msg']) (x : Position) (hx : x.attempt < v.stock)
      (w : x.commit = v.commit key.1.2 x.attempt (o.sums.getD x.attempt 0)) : firstRank (chalAt H key l x still) = some 0 ∧
      chalAt H key l x still 0 = c l.msg ∧ Valid H key.pub.pk l.msg (sigAt H key W l x still 0 (o.sums.getD x.attempt 0)) ∧
      Formed key W (digitError v.digits p.T₂) x (chalAt H key l x still 0) (o.sums.getD x.attempt 0) (sigAt H key W l x still 0 (o.sums.getD x.attempt 0)) := by
    obtain ⟨d, len, sum, f⟩ := forms h x.attempt (o.sums.getD x.attempt 0)
    have q : o.sums.getD x.attempt 0 = quiet key.1.2 (W.nonces x.attempt).mask := by rw [(s1 _ hx).1, (s1 _ hx).2]; rfl
    rw [f, q] at w; rw [q] at sum ⊢
    exact ⟨quiet_rank hp hr (len ▸ hT) sum w (hc _ hm), quiet_chal hp hr (len ▸ hT) sum w,
      completes p H key W l x still 0 _ _ d sum w (quiet_formed hp hr (len ▸ hT) sum w h1 h2), len ▸ quiet_formed hp hr (len ▸ hT) sum w h1 h2⟩
  have told (l : Listing p) (hm : l.msg ∈ [msg, msg']) (hl : ∀ x ∈ l.positions, x.attempt < v.stock ∧
      x.commit = v.commit key.1.2 x.attempt (o.sums.getD x.attempt 0)) {r} (t : Told H key G W W l o.sums r) (n : ℕ) (hn : n < l.positions.length)
      (pa : ∀ n' ≤ n, ∀ x ∈ l.positions[n']?, W.Passes key x (c l.msg) ↔ n' = n) :
      ¬ Bad H key G W l W ∧ ∃ x ∈ r, x.position = n ∧ Met H key W l (digitError v.digits p.T₂) o.sums x := by
    have ch (k) (hk : k < l.positions.length) : Chosen H key G W l k l.positions[k] 0 :=
      ⟨List.getElem?_eq_getElem hk, (at' l hm _ (hl _ (List.getElem_mem hk)).1 (hl _ (List.getElem_mem hk)).2).1⟩
    have ps (k) (hk : k ≤ n) : PassAt H key G W l k ↔ k = n := by
      have hk' : k < l.positions.length := by omega
      rw [(ch k hk').pass, ← pa k hk _ (List.getElem?_eq_getElem hk')]
      exact iff_of_eq (congrArg _ (at' l hm _ (hl _ (List.getElem_mem hk')).1 (hl _ (List.getElem_mem hk')).2).2.1)
    have nb : ¬ Bad H key G W l W := fun ⟨k, hk, _, x⟩ => by simp [pickAt, (ch k hk).1, firstAdmitted_eq, (ch k hk).2] at x
    refine ⟨nb, ?_⟩
    rcases t with t | ⟨-, t⟩ | ⟨k, done, x, j, a, b, d, lt, dr, rfl⟩
    · exact absurd t nb
    · exact absurd ((ps n le_rfl).2 rfl) (t n hn).1
    · obtain rfl : k = n := (ps k (not_lt.1 fun lt => d n lt ((ps n le_rfl).2 rfl))).1 b
      have m := hl x (List.mem_of_getElem? a.1)
      obtain ⟨r0, -, val, fm⟩ := at' l hm x m.1 m.2
      obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans r0)
      refine ⟨_, rfl, rfl, fun i y hy => ?_, fun i hi x' y j pk pa' => ?_, x, _, 0, (picked_iff e).2 ⟨(dr k lt).1, rfl, a⟩, a.pass.1 b, fm, if_pos val, val⟩
      · have d : Drawn W l W i := fun x => by simp [Vault.shift, x] at hy
        exact ⟨_, 0, (picked_iff e).2 ⟨d, (e _ y hy).symm, ch i (tidy _ _ _ d)⟩⟩
      · obtain ⟨-, rfl, c'⟩ := (picked_iff e).1 pk
        exact d i hi (c'.pass.2 pa')
  obtain ⟨nb, x, hx, px, sx⟩ := told (v.first key.1.2 o.sums msg) (by simp [Choices.first]) (fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx; exact ⟨List.mem_range.1 hn, rfl⟩) a i (by simp [Choices.first]; omega) fun n hn x hx => by
    have lt : n < v.stock := by omega
    obtain rfl : (⟨n, v.commit key.1.2 n (o.sums.getD n 0), n⟩ : Position) = x := by simpa [Choices.first, lt] using hx
    have := s2 n (by omega)
    simp only [if_pos hn] at this
    simp only [Vault.Passes, (s1 n lt).1, Choices.first, this]; omega
  obtain ⟨-, t⟩ := b x hx (px ▸ hi) nb
  obtain ⟨-, x', hx', -, sx'⟩ := told (v.second key.1.2 o.sums x msg') (by simp [Choices.second]) (fun y hy => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy; simp only [List.mem_range'_1] at hn; exact ⟨show @LT.lt ℕ _ n v.stock by have := px ▸ hi; omega, rfl⟩) t 0
    (by simp [Choices.second]; omega) fun n hn y hy => by
    obtain rfl : n = 0 := by omega
    obtain rfl : (⟨i + 1, v.commit key.1.2 (i + 1) (o.sums.getD (i + 1) 0), if i + 1 < x.masked then v.stock + (i + 1) else i + 1⟩ : Position) = y := by
      simpa [Choices.second, px, hi] using hy
    have big : ¬ (if i + 1 < x.masked then v.stock + (i + 1) else i + 1 : ℕ) ≤ i := by split_ifs <;> omega
    have := s2 (if i + 1 < x.masked then v.stock + (i + 1) else i + 1 : ℕ) (by split_ifs <;> omega)
    simp only [if_neg big] at this
    simp only [Vault.Passes, (s1 (i + 1) hi).1, Choices.second, this]; simp; omega
  exact ⟨x, hx, x', hx', px, sx, sx'⟩
theorem maySign (hv : Verdict) (hk : KnownErrors) (hs : Shifts) : MaySign := fun p C C' Q v H key msg msg' i h hp hr hT h1 h2 hc hi =>
  (maySign_at hv hk hs p C C' Q v H key msg msg' i h hp hr hT h1 h2 hc hi).imp fun _ x => ⟨x.1, x.2.2⟩

end MoulinTables
