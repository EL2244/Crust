import LargeTables.Proof.Signer.Honest.Reach
import MoulinTables.Proof.Shifts

/-! # One end of the run at which both lists sign -/
noncomputable section
namespace LargeTables.Signer
namespace Honest
open MoulinTables
open MoulinTables.Honest (still quiet)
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
theorem exists_draws (hv : Verdict) (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (v : Choices p)
    (c : Name → Chal) (pass : Name → Prop) (hc : ∀ κ, Fit (c κ) ∧ ShortShift (shift (c κ) key.2)) :
    ∃ g : Draws p, Possible key g ∧ ∀ H G, ∀ r ∈ (lawWith (fun x => steered H key G g (.inr x)) (stockCalls C v) {}).support,
      (∀ n < v.stock, r.2.nonces n = 0 ∧ r.2.masks n = 0 ∧ r.1.getD n 0 = quiet key.1.2 0) ∧ ∀ κ < 2 * v.stock,
        ((r.2.kits κ).Passes (index (statistic key.2 0 (c κ) + (r.2.kits κ).mask)) ↔ pass κ) := by
  choose k hm hp using fun κ (V : Vault p) => kit_reaches hv key (hc κ).1 (hc κ).2 κ V (pass κ)
  choose s hs hq using fun n sp V => commit_quiet ok hC key n sp V (v.help n)
  let g : Draws p
    | .nonce n, V => pure ((), { V with nonces := update V.nonces n 0, masks := update V.masks n 0 })
    | .kit κ, V => pure ((), { V with kits := update V.kits κ (k κ V) })
    | .commit n C₀ sp, V => if C₀ = C then pure (s n sp V, V) else Vault.answer key (.commit n C₀ sp) V
    | x, V => Vault.answer key x V
  refine ⟨g, fun x V r hr => ?_, fun H G r hr => ?_⟩
  · cases x <;> first | exact hr | skip
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nonce_reaches _ _ _
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hm _ _
    · simp only [g] at hr
      split_ifs at hr with x
      · rw [(PMF.mem_support_pure_iff _ _).1 hr, x]; exact hs _ _ _
      · exact hr
  let K (V : Vault p) (κ : Name) := (V.kits κ).Passes (index (statistic key.2 0 (c κ) + (V.kits κ).mask)) ↔ pass κ
  obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  have kits := forM_inv (Inv := fun d V => ∀ κ ∈ d, K V κ) _ [] (fun d j rest t e i r hr => by
    rw [lawWith_call] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    intro κ hκ
    by_cases x : κ = j
    · subst x; simpa only [K, update_self] using hp κ t
    · simpa only [K, update_of_ne x] using i κ (by simpa [x] using hκ)) (by simp) z hz
  have := mapM_inv (Inv := fun d o V => o.length = d.length ∧ V.kits = z.2.kits ∧ ∀ n ∈ d, V.nonces n = 0 ∧ V.masks n = 0 ∧ o.getD n 0 = quiet key.1.2 0)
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
        exact ⟨(update_of_ne lt.ne ..).trans (i n hn).1, (update_of_ne lt.ne ..).trans (i n hn).2.1, by
          rw [← (i n hn).2.2]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (len ▸ lt : n < o.length)]⟩
      · obtain rfl := List.mem_singleton.1 hn
        refine ⟨update_self .., update_self .., ?_⟩
        simp only [List.getD_eq_getElem?_getD, ← len, List.getElem?_concat_length, Option.getD_some, hq, update_self]) ⟨rfl, rfl, by simp⟩ r hr
  exact ⟨fun n hn => by simpa using this.2.2 n (by simpa using hn), fun κ hκ => by simpa only [K, this.2.1] using kits κ (by simpa using hκ)⟩

variable {H : Bytes → Out} {key : Key} {G : Guide p} {W : Vault p} {C : Finset p.Party} {Q : ℕ} {v : Choices p} {msg msg' : Bytes} {sums : List Sums}
/-- At the point, a served list signs at its first pass. -/
theorem Told.met (h : Runs C Q v key) (easy : Easy v H key msg msg') (hG : ∀ x, G x = still) (e : Ext G W)
    (s1 : ∀ n < v.stock, W.masks n = 0 ∧ sums.getD n 0 = quiet key.1.2 0) (l : Listing p) (hm : l.msg ∈ [msg, msg'])
    (hl : ∀ x ∈ l.positions, x.attempt < v.stock ∧ x.commit = v.commit key.1.2 x.attempt (sums.getD x.attempt 0)) {r}
    (t : Told H key G W W l sums r) (n : ℕ) (hn : n < l.positions.length)
    (pa : ∀ n' ≤ n, ∀ x ∈ l.positions[n']?, W.Passes key x (sampleInBall (H (commitment H key.pub.pk l.msg 0))) ↔ n' = n) :
    ∃ x ∈ r, x.position = n ∧ Met H key W W.shifts l (digitError v.digits p.T₂) sums x := by
  obtain ⟨hp, hT, h1, h2, hc⟩ := easy
  have st (i) : plusAt G W l i = still := hG _
  have at' (x : Position) (hx : x ∈ l.positions) : firstRank (chalAt H key l x still) = some 0 ∧
      chalAt H key l x still 0 = sampleInBall (H (commitment H key.pub.pk l.msg 0)) ∧
      Valid H key.pub.pk l.msg (sigAt H key W l x still 0 (sums.getD x.attempt 0)) ∧
      Formed key W (digitError v.digits p.T₂) x (chalAt H key l x still 0) (sums.getD x.attempt 0) (sigAt H key W l x still 0 (sums.getD x.attempt 0)) := by
    obtain ⟨hx, w⟩ := hl x hx
    obtain ⟨d, len, sum, f⟩ := forms h x.attempt (sums.getD x.attempt 0)
    have q : sums.getD x.attempt 0 = quiet key.1.2 (W.masks x.attempt) := by rw [(s1 _ hx).1, (s1 _ hx).2]
    rw [f, q] at w; rw [q] at sum ⊢
    exact ⟨quiet_rank hp (len ▸ hT) sum w (hc _ hm), quiet_chal hp (len ▸ hT) sum w,
      completes' x still 0 _ _ d sum w (quiet_formed hp (len ▸ hT) sum w h1 h2), len ▸ quiet_formed hp (len ▸ hT) sum w h1 h2⟩
  have ch (k) (hk : k < l.positions.length) : Chosen H key G W l k l.positions[k] 0 :=
    ⟨List.getElem?_eq_getElem hk, st k ▸ (at' _ (List.getElem_mem hk)).1⟩
  have ps (k) (hk : k ≤ n) : PassAt H key G W l k ↔ k = n := by
    have hk' : k < l.positions.length := by omega
    rw [(ch k hk').pass, ← pa k hk _ (List.getElem?_eq_getElem hk'), st, (at' _ (List.getElem_mem hk')).2.1]
  rcases t with t | ⟨-, dr, ⟨-, t⟩ | ⟨k, x, j, a, b, d, rfl⟩⟩
  · exact absurd (fun k hk x => by simp [pickAt, (ch k hk).1, firstAdmitted_eq, (ch k hk).2] at x) t.1
  · exact absurd ((ps n le_rfl).2 rfl) (t n hn)
  · obtain rfl : k = n := (ps k (not_lt.1 fun lt => d n lt ((ps n le_rfl).2 rfl))).1 b
    obtain ⟨r0, -, val, fm⟩ := at' x (List.mem_of_getElem? a.1)
    rw [← st k] at r0 val fm
    obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans r0)
    refine ⟨_, rfl, rfl, fun i hi => ⟨_, _, 0, (picks_iff e).2 ⟨dr i hi, rfl, ch i hi⟩⟩, x, _, 0,
      ⟨fun i hi x' y j pk pa' => ?_, (picks_iff e).2 ⟨dr k hn, rfl, a⟩, a.pass.1 b⟩, fm, if_pos val, val⟩
    obtain ⟨-, rfl, c'⟩ := (picks_iff e).1 pk
    exact d i hi (c'.pass.2 pa')

end Honest
open Honest Common Common.KeyOnly Classical MoulinTables
open MoulinCores (Chal commitment Valid)

theorem maySign (hv : Verdict) (hs : Shifts) : MaySign := by
  intro p C Q v H key msg msg' i h easy hi
  let c (m : Bytes) := sampleInBall (H (commitment H key.pub.pk m 0))
  have fit (m) (hm : m ∈ [msg, msg']) : Fit (c m) ∧ ShortShift (shift (c m) key.2) :=
    ⟨fit_sampleInBall _ (easy.2.2.2.2 m hm), hs _ _ easy.2.2.1 easy.2.2.2.1 h.2.2.2.2.2.2.2.2.2 (fit_sampleInBall _ (easy.2.2.2.2 m hm))⟩
  obtain ⟨g, hg, st⟩ := exists_draws hv h.1 h.2.1 key v (fun κ => c (if @LT.lt ℕ _ κ v.stock then msg else msg'))
    (fun κ => i ≤ κ) fun κ => fit _ (by split_ifs <;> simp)
  let G : Guide p := fun _ => MoulinTables.Honest.still
  obtain ⟨⟨o, B, W⟩, hr'⟩ := (lawWith (host H key C Q G g) (coordinate C v msg msg') ({}, {})).support_nonempty
  obtain ⟨⟨V, mem, en, em, ek⟩, e, -, a, b⟩ := run_all hg h msg msg' _ hr'
  obtain ⟨s1, s2⟩ := st H G _ mem
  dsimp only at en em ek a b s1 s2
  rw [← en, ← em] at s1; rw [← ek] at s2
  refine ⟨_, mem_honestRun_of C Q hg hr', ?_⟩
  have on (S m n k) : ∀ x ∈ (v.listing key.1.2 o.sums S m n k).positions, x.attempt < v.stock ∧ x.commit = v.commit key.1.2 x.attempt (o.sums.getD x.attempt 0) :=
    fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range'_1.1 hn
      exact ⟨show @LT.lt ℕ _ n v.stock by omega, rfl⟩
  obtain ⟨x, hx, px, sx⟩ := Told.met h easy (fun _ => rfl) e (fun n hn => (s1 n hn).2) (v.listing key.1.2 o.sums v.signers msg 0 0)
    (by simp [Choices.listing]) (on _ _ _ _) a i (by simp [Choices.listing]; omega) fun n hn x hx => by
      have lt : n < v.stock := by omega
      obtain rfl : (⟨n, v.commit key.1.2 n (o.sums.getD n 0), n⟩ : Position) = x := by simpa [Choices.listing, lt] using hx
      have := s2 n (by omega)
      simp only [if_pos lt, c] at this
      simp only [Vault.Passes, (s1 n lt).1, Choices.listing, this]; omega
  refine ⟨x, hx, px, sx, fun hi' => ?_⟩
  obtain ⟨-, t⟩ := b x hx (px ▸ hi')
  rw [px] at t
  obtain ⟨x', hx', -, sx'⟩ := Told.met h easy (fun _ => rfl) e (fun n hn => (s1 n hn).2) (v.listing key.1.2 o.sums v.signers' msg' 1 (i + 1))
    (by simp [Choices.listing]) (on _ _ _ _) t 0 (by simp [Choices.listing]; omega) fun n hn y hy => by
      obtain rfl : n = 0 := by omega
      obtain rfl : (⟨i + 1, v.commit key.1.2 (i + 1) (o.sums.getD (i + 1) 0), v.stock + (i + 1)⟩ : Position) = y := by
        simpa [Choices.listing, hi'] using hy
      have := s2 (v.stock + (i + 1)) (by omega)
      simp only [if_neg (show ¬ @LT.lt ℕ _ (v.stock + (i + 1)) v.stock by omega), c] at this
      simp only [Vault.Passes, (s1 (i + 1) hi').1, Choices.listing, this]; simp; omega
  exact ⟨x', hx', sx'⟩

end LargeTables.Signer
