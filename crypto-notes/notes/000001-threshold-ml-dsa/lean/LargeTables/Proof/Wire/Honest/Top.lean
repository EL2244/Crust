import LargeTables.Proof.Wire.Honest.Serve
import LargeTables.Proof.Wire.Honest.Stock
import LargeTables.Proof.Signer.Verdict
import MoulinTables.Proof.Honest.Often

/-! # Lists sign on messages, and all tests can pass together -/
noncomputable section
namespace LargeTables.Wire
namespace Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open Common.LowBits (fixed_bind fixed_map)
open MoulinTables (Name Item Sums Plus Position)
open MoulinCores (Chal Valid commitment)
open LargeTables.Signer.Honest (Guide Late cAt pickAt zAt Told serve_late ready_first ready_second sum_cut forms firstAdmitted_eq only_bind only_call
  next_zero asks_late releases_late serveList_eq rest_late finish_late leaves_bind leaves_all)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {named : Item → Named R}
  {G : Guide p} {sealed : Prop} {sums : List Sums} {b : Name → Fin p.T → R.K} {v : Choices p} {s : St R} {msg msg' : Bytes}

theorem fits_of (h : Runs C Q v key) (w : Wired C C' named key) (o : Opened C C' key v b sums s) {S : Finset p.Party} (hS : #S = p.T) (x : Bytes) {k i : ℕ}
    (hk : k < 2) (hi : i < v.stock) : Fits C C' key v.stock s.2.vault b s.2.desk.mine (v.listing key.1.2 sums S x k i) := by
  have most : v.stock ≤ 16 := h.2.2.2.2.2.1.trans (by unfold Profile.most; split_ifs <;> omega)
  refine ⟨w.1, w.2.1, w.2.2.1, o.shared, hS, hk, ⟨by simp [Choices.listing]; omega, by simp [Choices.listing]; omega⟩, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range'_1.1 ha
  have : k * v.stock ≤ 1 * v.stock := Nat.mul_le_mul_right _ (by omega)
  exact ⟨show @LT.lt ℕ _ a v.stock by omega, show @LT.lt ℕ _ (k * v.stock + a) _ by omega⟩
theorem after_late (k : Public) : Only Late (afterStock C v k sums msg msg') :=
  only_bind (serve_late ..) fun o => by split; exacts [only_bind (serve_late ..) fun _ => trivial, trivial]
theorem told_whole {V l o} {t u : St R} (h : Told H key G V (whole t) l sums o) (e : t.2.vault = V) (k : Keeps t u) : Told H key G (whole u) (whole u) l sums o := by
  have : Told H key G V (whole u) l sums o := by
    have d (i) (b : Signer.Honest.Drawn V l (whole t) i) : Signer.Honest.Drawn V l (whole u) i := by
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 b
      exact fun x => by simp [whole, k.grows _ _ hw] at x
    exact h.imp (fun ⟨a, b, c⟩ => ⟨a, b, fun i hi => d i (c i hi)⟩) fun ⟨a, b, c⟩ => ⟨a, fun i hi => d i (b i hi), c⟩
  have e' := k.vault.trans e
  exact this.move (e' ▸ rfl) (e' ▸ rfl) (e' ▸ rfl) (e' ▸ rfl)
/-- A list with no position opens nothing. -/
theorem serve_empty (k : Public) (l : Listing p) {plan : List ℕ} (hp : plan.sum = 0) :
    All H g C C' Q key named G sealed sums (serveList C k sums l plan) s fun _ t => t.1.log = s.1.log := by
  have idle (D i) (plan : List ℕ) (hp : plan.sum = 0) (s : St R) :
      All H g C C' Q key named G sealed sums (releases (l.signers \ C).toList l.coin D plan i) s fun o t => o = none ∧ t = s := by
    induction plan generalizing i with
    | nil => exact .pure ⟨rfl, rfl⟩
    | cons c plan ih =>
      obtain ⟨rfl, hq⟩ : c = 0 ∧ plan.sum = 0 := by rw [List.sum_cons] at hp; omega
      rw [releases]
      refine (release_idle fun j _ => next_zero ..).bind (fun _ => only_bind (asks_late ..) fun _ => by split; exacts [trivial, releases_late ..]) fun _ t e => ?_
      subst e
      exact ih _ hq
  rw [serveList_eq]
  refine (All.mapM (fun j => show Only Late (ask (.list j l)) from only_call trivial) (Inv := fun _ _ t => t.1.log = s.1.log) _ [] []
    (fun _ j _ _ t _ i => .ask fun r hr _ => Eq.trans (lawWith_leaves (P := fun r => r.2.log = t.1.log) ?_ _ r hr) i) rfl).bind (fun _ => rest_late ..) fun o t e => ?_
  · exact fun o => by cases o <;> exact rfl
  refine (All.mapM (fun j => show Only Late (ask (.number j l.coin _)) from only_call trivial) (Inv := fun _ _ t => t.1.log = s.1.log) _ [] []
    (fun _ j _ _ t _ i => .ask fun r hr _ => Eq.trans (lawWith_leaves (P := fun r => r.2.log = t.1.log) ?_ _ r hr) i) e).bind
    (fun _ => only_bind (releases_late ..) (finish_late _ _ _ _)) fun o t e => (idle _ _ _ hp t).bind (finish_late _ _ _ _) fun _ _ ⟨a, b⟩ => ?_
  · refine (leaves_bind _ _).2 (leaves_all _ fun o => ?_)
    split
    · dsimp only; split_ifs
      · exact (leaves_bind _ _).2 ((leaves_bind _ _).2 (leaves_all _ fun _ => rfl))
      · exact rfl
    · exact rfl
  · subst a b; exact .pure e
/-- Each good end of the part after the stock. -/
theorem after_all (h : Runs C Q v key) (w : Wired C C' named key) (o : Opened C C' key v b sums s)
    (sz : ∀ S x k i, #S = p.T → k < 2 → i < v.stock → Sizes H g C key G sums s.2.vault b (v.listing key.1.2 sums S x k i) sealed) :
    All H g C C' Q key named G sealed sums (afterStock C v key.pub sums msg msg') s fun r t => r.sums = sums ∧ (sealed → Shut sums s.2.vault t.1.log) ∧
      msg ∈ t.2.desk.book.signed ∧ Told H key G (whole t) (whole t) (v.listing key.1.2 sums v.signers msg 0 0) sums r.first ∧
      ∀ x ∈ r.first, x.position + 1 < v.stock → msg' ∈ t.2.desk.book.signed ∧
        Told H key G (whole t) (whole t) (v.listing key.1.2 sums v.signers' msg' 1 (x.position + 1)) sums r.second := by
  have len : v.plan.sum = (v.listing key.1.2 sums v.signers msg 0 0).positions.length := by simp [Choices.listing, h.2.2.2.2.2.2.2.1]
  have blank (k) : Blank s.1 k := by rw [o.tally]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  have one := h.2.2.2.2.1
  rw [afterStock]
  refine ((serve_run (fits_of h w o h.2.2.1 msg two_pos one) (sz _ _ _ _ h.2.2.1 two_pos one) (ready_first h o.book msg)
    ⟨rfl, rfl, .refl _ _, fun _ _ x => x, fun _ => by rw [o.tally]; exact nofun⟩ (blank _) v.plan len).and (.late (serve_late ..) _)).bind
    (fun o => by split; exacts [only_bind (serve_late ..) fun _ => trivial, trivial]) fun r t ⟨⟨sg, sf, told, more⟩, kp⟩ => ?_
  rcases r with _ | r
  · exact .pure ⟨rfl, sf, sg, told_whole told kp.vault (.refl _), nofun⟩
  obtain ⟨ba, mr⟩ := more r rfl
  refine All.bind (M := fun r' u => Keeps t u ∧ (sealed → Shut sums s.2.vault u.1.log) ∧ (r.position + 1 < v.stock → msg' ∈ u.2.desk.book.signed ∧
    Told H key G (whole u) (whole u) (v.listing key.1.2 sums v.signers' msg' 1 (r.position + 1)) sums r')) ((All.late (serve_late ..) _).and ?_) (fun _ => trivial)
    fun r' u ⟨k, sf', x⟩ => .pure ⟨rfl, sf', k.signed sg, told_whole told kp.vault k, fun y hy hi => Option.some.inj hy ▸ x (Option.some.inj hy ▸ hi)⟩
  by_cases hi : r.position + 1 < v.stock
  swap
  · exact (serve_empty _ _ (by rw [sum_cut]; simp [Choices.listing]; omega)).mono fun _ u e => ⟨e ▸ sf, fun x => absurd x hi⟩
  have ch : p.chain := by
    have := h.2.2.2.2.2.1
    by_contra no
    simp only [Profile.most, no] at this
    simp at this; omega
  exact ((serve_run (fits_of h w o h.2.2.2.1 msg' one_lt_two hi) (sz _ _ _ _ h.2.2.2.1 one_lt_two hi) (ready_second h o.book msg' hi ba.frame (mr ch))
    ⟨ba.vault, ba.mine, .refl _ _, fun _ _ x => x, ba.safe⟩ (ba.other 1 one_ne_zero (blank _)) _ (sum_cut ..)).and (.late (serve_late ..) _)).mono
    fun r' u ⟨⟨sg', sf', told', _⟩, k⟩ => ⟨sf', fun _ => ⟨sg', told_whole told' (k.vault.trans ba.vault) (.refl _)⟩⟩

theorem law_serve {α : Type} {e} (m : Adversary p α) (T : Tally R) (K : Stock R) : lawWith (below H g C Q C' key) (m.serve (clerk C named e) T) K =
    (lawWith (host H g C Q C' key named e) m (T, K)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve ..
theorem mem_wireRun (first : ∀ r ∈ (lawWith (host H g C Q C' key named 0) (ask .key) ({}, {})).support, r.1 = some key.pub) {r} :
    r ∈ (wireRun C Q C' named H g v key msg msg').support ↔ ∃ o ∈ (opening H g C Q C' key named v).support,
      ∃ z ∈ (lawWith (host H g C Q C' key named fun a => (o.1.getD a 0).1) (afterStock C v key.pub o.1 msg msg') o.2).support, r = ((z.1, z.2.1.log), z.2.2) := by
  have e : wireRun C Q C' named H g v key msg msg' = lawWith (below H g C Q C' key) (onMessages C named v msg msg') {} := by
    rw [wireRun, fixed_serve]
    congr 1
    funext x s
    rcases x with z | x
    · rw [fixed_map]; exact PMF.pure_map _ _
    · rfl
  have tail (T : Tally R) (K : Stock R) : r ∈ (lawWith (below H g C Q C' key) (do
        let (sums, T) ← (stock C v key.pub).serve (clerk C named 0) T
        Prod.map id (·.log) <$> (afterStock C v key.pub sums msg msg').serve (clerk C named fun a => (sums.getD a 0).1) T) K).support ↔
      ∃ o ∈ (lawWith (host H g C Q C' key named 0) (stock C v key.pub) (T, K)).support,
        ∃ z ∈ (lawWith (host H g C Q C' key named fun a => (o.1.getD a 0).1) (afterStock C v key.pub o.1 msg msg') o.2).support, r = ((z.1, z.2.1.log), z.2.2) := by
    simp only [mem_lawWith_seq, mem_lawWith_map, law_serve, PMF.mem_support_map_iff]
    exact ⟨fun ⟨_, ⟨o, ho, rfl⟩, _, ⟨z, hz, rfl⟩, e⟩ => ⟨o, ho, z, hz, e.symm⟩, fun ⟨o, ho, z, hz, e⟩ => ⟨_, ⟨o, ho, rfl⟩, _, ⟨z, hz, rfl⟩, e.symm⟩⟩
  rw [e, onMessages, mem_lawWith_seq, law_serve]
  simp only [opening, bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨_, ⟨⟨k, T, K⟩, hy, rfl⟩, hr⟩
    obtain rfl := first _ hy
    obtain ⟨o, ho, z⟩ := (tail T K).1 hr
    exact ⟨o, ⟨_, hy, by rw [if_pos rfl]; exact ho⟩, z⟩
  · rintro ⟨o, ⟨⟨k, T, K⟩, hy, ho⟩, z⟩
    obtain rfl := first _ hy
    rw [if_pos rfl] at ho
    exact ⟨_, ⟨_, hy, rfl⟩, (tail T K).2 ⟨o, ho, z⟩⟩
theorem z_small {V : Vault p} {l : Listing p} (h1 : size key.2.1 ≤ 4) {i : ℕ} {x : Position} (hx : l.positions[i]? = some x) (e : Vec 5 Fq) :
    size (centred (zAt H key G V l i + e)) ≤ size (centred (e + V.masks x.attempt)) + 196 := by
  have c : size (scale (cAt H key G V l i) key.2.1) ≤ 49 * 4 := by
    simp only [cAt, pickAt, hx, Option.bind_some, firstAdmitted_eq]
    cases MoulinTables.firstRank _ with
    | none => exact (size_scale_le (w := 49) (by simp) _).trans (Nat.mul_le_mul_left _ h1)
    | some j => exact size_scale_challenge_int _ h1
  rw [zAt, hx, Option.elim_some, add_right_comm, add_comm _ e]
  exact (size_add _ _).trans (add_le_add le_rfl ((size_centred_modq _).trans c))
theorem after_sums (k : Public) : Leaves (fun r => r.sums = sums) (afterStock C v k sums msg msg') :=
  (leaves_bind _ _).2 (leaves_all _ fun o => by split; exacts [(leaves_bind _ _).2 (leaves_all _ fun _ => rfl), rfl])
/-- Zero keys and streams, and locks that a key other than zero opens to a large value. -/
def apart (R : Rings p) (C' : Finset p.Party) : Tables R
  | .hash (.lock _ _ j k) => if k = 0 then 0 else -bundled (R := R) C' (fun _ => 2 ^ 21) 0 j
  | .hash (.wrap ..) | .hash (.body ..) | .pads _ | .key .. | .mac .. => 0
end Calm
open Calm Clerk Common Common.KeyOnly Finset Classical
open LargeTables.Signer.Honest (forms)

theorem signsOnMessages : SignsOnMessages := by
  intro p R C C' Q named v H g key msg msg' h w r hr tame shut
  obtain ⟨first, all, -⟩ := partStock p R H g C C' Q key named v h w
  obtain ⟨o, ho, z, hz, rfl⟩ := (mem_wireRun first).1 hr
  obtain ⟨b, op⟩ := all o ho
  have kp := late_keeps (after_late _) _ z hz
  have e : Calm.Agrees (fun x => (z.2.2.desk.shifts x).getD 0) z.2.2.desk.shifts := fun x y e => by simp [e]
  have so : z.1.sums = o.1 := lawWith_leaves (after_sums ..) _ z hz
  dsimp only at tame shut ⊢
  rw [so] at tame shut
  obtain ⟨-, -, sg, a, c⟩ := after_all (sealed := False) h w op (fun S x k i _ _ _ n y hy => ⟨(z_small w.2.2.2.2 hy _).trans_lt (by
    have := tame y.attempt; rw [kp.vault] at this; omega), nofun⟩) z hz ⟨e, .inr shut⟩
  rw [← so] at a c
  refine ⟨a.serves e sg fun x hx => ?_, fun x hx hi => ?_⟩
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; exact forms h ..
  · obtain ⟨sg', c⟩ := c x hx hi
    exact c.serves e sg' fun x hx => by obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx; exact forms h ..
open MoulinTables (Fit ShortShift shift fit_sampleInBall Position) in
open MoulinCores (commitment) in
theorem maySignOnMessages : MaySignOnMessages := by
  intro p R C C' Q named v H key msg msg' i h w easy hi
  let c (m : Bytes) := sampleInBall (H (commitment H key.pub.pk m 0))
  have fit (m) (hm : m ∈ [msg, msg']) : Fit (c m) ∧ ShortShift (shift (c m) key.2) := ⟨fit_sampleInBall _ (easy.2.2.2.2 m hm),
    MoulinTables.shifts _ _ easy.2.2.1 easy.2.2.2.1 h.2.2.2.2.2.2.2.2.2 (fit_sampleInBall _ (easy.2.2.2.2 m hm))⟩
  obtain ⟨first, -, point⟩ := partStock p R H (apart R C') C C' Q key named v h w
  obtain ⟨o, ho, op, s1, s2⟩ := point (fun κ => c (if @LT.lt ℕ _ κ v.stock then msg else msg')) (fun κ => i ≤ κ) Signer.verdict fun κ => fit _ (by split_ifs <;> simp)
  obtain ⟨z, hz, e⟩ := late_some (H := H) (g := apart R C') (C := C) (C' := C') (Q := Q) (key := key) (named := named) (e := fun a => (o.1.getD a 0).1)
    (after_late (C := C) (v := v) (sums := o.1) (msg := msg) (msg' := msg') key.pub) (s := o.2) (G := fun _ => MoulinTables.Honest.still)
    (by rw [op.shifts]; exact nofun)
  have kp := late_keeps (after_late _) _ z hz
  have low (a) : size (centred ((o.1.getD a 0).1 + o.2.2.vault.masks a)) ≤ 512 := by
    by_cases x : a < v.stock
    · rw [(s1 a x).2.1, (s1 a x).2.2, show (MoulinTables.Honest.quiet key.1.2 0).1 + 0 = -MoulinTables.offset 0 by simp [MoulinTables.Honest.quiet], size_neg]
      exact MoulinTables.Rate.size_offset 0
    · rw [op.beyond.2 a (by omega), List.getD_eq_default _ _ (by have := op.beyond.1; omega)]
      simp [centred_zero, size_zero]
  obtain ⟨so, sf, -, a, b⟩ := after_all (sealed := True) h w op (fun S x k i hS hk hi n y hy => by
    have z := (z_small (H := H) (G := fun _ => MoulinTables.Honest.still) (V := o.2.2.vault) w.2.2.2.2 hy (o.1.getD y.attempt 0).1).trans
      (add_le_add (low _) le_rfl)
    refine ⟨z.trans_lt (by norm_num), fun _ u κ hκ short => ?_⟩
    have f := fits_of h w op hS x hk hi
    rw [sum_congr rfl (g := fun j => weighted (R := R) (v.listing key.1.2 o.1 S x k i).signers j (0 - -bundled (R := R) C' (fun _ => 2 ^ 21) 0 j)) fun j hj => by
      rw [hκ j hj, show (1 : MoulinTables.Name → Fin p.T → R.K) y.attempt = 1 from rfl, f.ranked_one (mem_sdiff.1 hj).1]
      simp only [lockAt, keyAt, apart, if_true, add_zero, one_ne_zero, if_false], f.wide, add_right_comm, IsShort] at short
    generalize _ + (o.1.getD y.attempt 0).1 = t at z short
    have := size_add (t + fun _ => 2 ^ 21) (-t)
    rw [add_neg_cancel_comm, size_neg] at this
    have big : 2 ^ 21 ≤ size (centred (fun _ => 2 ^ 21 : Vec 5 Fq)) := le_trans (by decide +kernel) (natAbs_le_size _ 0)
    omega) z hz ⟨e, .inl trivial⟩
  refine ⟨apart R C', _, (mem_wireRun first).2 ⟨o, ho, z, hz, rfl⟩, fun a => ?_, by dsimp only; rw [so, kp.vault]; exact sf trivial, ?_⟩
  · dsimp only; rw [so, kp.vault]; exact (low a).trans_lt (by norm_num)
  rw [← kp.vault] at s1 s2
  rw [← so] at a b s1
  have on (S m n k) : ∀ x ∈ (v.listing key.1.2 z.1.sums S m n k).positions, x.attempt < v.stock ∧ x.commit = v.commit key.1.2 x.attempt (z.1.sums.getD x.attempt 0) :=
    fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range'_1.1 hn
      exact ⟨show @LT.lt ℕ _ n v.stock by omega, rfl⟩
  obtain ⟨x, hx, px, sx⟩ := Signer.Honest.Told.met (W := whole z.2) h easy (fun _ => rfl) e (fun n hn => (s1 n hn).2) (v.listing key.1.2 z.1.sums v.signers msg 0 0)
    (by simp [Choices.listing]) (on _ _ _ _) a i (by simp [Choices.listing]; omega)
    fun n hn x hx => by
      have lt : n < v.stock := by omega
      obtain rfl : (⟨n, v.commit key.1.2 n (z.1.sums.getD n 0), n⟩ : Position) = x := by simpa [Choices.listing, lt] using hx
      have := s2 n (by omega)
      simp only [if_pos lt, c] at this
      simp only [Vault.Passes, whole, (s1 n lt).1, Choices.listing, this]; omega
  refine ⟨x, hx, px, sx, fun hi' => ?_⟩
  obtain ⟨-, t⟩ := b x hx (px ▸ hi')
  rw [px] at t
  obtain ⟨x', hx', -, sx'⟩ := Signer.Honest.Told.met (W := whole z.2) h easy (fun _ => rfl) e (fun n hn => (s1 n hn).2)
    (v.listing key.1.2 z.1.sums v.signers' msg' 1 (i + 1)) (by simp [Choices.listing]) (on _ _ _ _) t 0 (by simp [Choices.listing]; omega)
    fun n hn y hy => by
      obtain rfl : n = 0 := by omega
      obtain rfl : (⟨i + 1, v.commit key.1.2 (i + 1) (z.1.sums.getD (i + 1) 0), v.stock + (i + 1)⟩ : Position) = y := by
        simpa [Choices.listing, hi'] using hy
      have := s2 (v.stock + (i + 1)) (by omega)
      simp only [if_neg (show ¬ @LT.lt ℕ _ (v.stock + (i + 1)) v.stock by omega), c] at this
      simp only [Vault.Passes, whole, (s1 (i + 1) hi').1, Choices.listing, this]; simp; omega
  exact ⟨x', hx', sx'⟩

end LargeTables.Wire
