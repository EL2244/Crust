import Flurry.Proof.EndTwin
import Flurry.Proof.Base.EndCheck
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Oracle
import Common.Prog
/-! # The last step: what a good state of the invariant shows, and the forgery's solution -/
noncomputable section
open Common
namespace Flurry.Ending
open Classical Finset Function
open End (w1Of)
open scoped ENNReal
variable {G : Setting} {g : Fn G} {rho : Rho} {A : Mat} {n₀ : ℕ} {t : Vec 6 Fq} {make : Maker} {K K' : Kept G} {m : Mem G}

/-! ## Facts on a good state -/
theorem honest_party (few : #G.C < G.T) {S : Finset (Party G)} (h : G.T ≤ #S) : ∃ i, i ∈ S \ G.C :=
  (sdiff_nonempty.2 fun s => by have := card_le_card s; omega).exists_mem
/-- A party opens a key id with one sum. -/
theorem sum_unique (hI : m.Inv) {j kid x x'} (h : (j, kid, x) ∈ m.sums) (h' : (j, kid, x') ∈ m.sums) : x = x' :=
  (Prod.mk.inj (Prod.mk.inj (List.inj_on_of_nodup_map (hI.sums ▸ hI.opened.2.1) h h' rfl)).2).2
theorem opened_of_sum (hI : m.Inv) {j kid x} (h : (j, kid, x) ∈ m.sums) : m.Opened kid j := by
  have : (j, kid) ∈ m.opened.map fun e => (e.1, e.2.1) := hI.sums ▸ List.mem_map.2 ⟨_, h, rfl⟩
  obtain ⟨⟨_, _, e⟩, he, c⟩ := List.mem_map.1 this
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
  exact ⟨e, he⟩
/-- The key id of a vouched string has a plant. On a good run its pk is the high part of t if the plant's number is n₀. -/
theorem backed_key (h : Held g rho A n₀ t m K) (hI : m.Inv) {r} (b : m.Backs r) : ∃ p, K.plant r.kid = some p ∧ p.1 < G.U ∧
    (K.Good → ∃ v, r.pk = PK.encode ⟨rho, A, high v⟩ ∧ (p.1 = n₀ → v = t)) := by
  obtain ⟨i, hv⟩ := b
  obtain ⟨grp, ds, hf⟩ := hI.vouched i r hv
  obtain ⟨x, hx⟩ := hI.backed i r hv
  obtain ⟨e, pad, x', he, hs, hp, pk⟩ := h.fin i grp r ds hf
  obtain ⟨e', he', -, eD, -⟩ := hI.finished i grp r ds hf
  obtain rfl : e = e' := hI.opened.2.2.1 _ he _ he' rfl
  rw [← eD] at hx
  have at' {j e'} (o : (j, r.kid, e') ∈ m.opened) : e = e' ∧ (j, r.kid, x) ∈ m.sums := by
    obtain rfl : e = e' := hI.opened.2.2.1 _ he _ o rfl
    exact ⟨rfl, hx j (mem_sdiff.2 ⟨(hI.opened.2.2.2 _ o).2.1, (hI.opened.2.2.2 _ o).1⟩)⟩
  obtain rfl := sum_unique hI (at' he).2 hs
  obtain ⟨p, pl⟩ := Option.ne_none_iff_exists'.1 (h.whole i _ e he fun j hj => opened_of_sum hI (hx j hj))
  obtain ⟨lt, j, e', x', o, s, -, aim⟩ := h.plant _ p pl
  obtain ⟨rfl, s'⟩ := at' o
  obtain rfl := sum_unique hI s' s
  refine ⟨p, pl, lt.trans_le (h.count.trans hI.opened.1), fun good => ⟨_, pk, fun c => Eq.trans ?_ (aim c)⟩⟩
  refine congrArg (fun y => plain (x - y)) (sum_congr rfl fun j hj => congrArg _ ?_)
  obtain ⟨a1, sd, a2, a3⟩ := hp j hj
  dsimp only
  split
  · rename_i hc; exact a1 hc
  · rename_i hc
    obtain ⟨e', he'⟩ := opened_of_sum hI (hx j (mem_sdiff.2 ⟨hj, hc⟩))
    obtain rfl := (at' he').1
    obtain ⟨sd', b1, b2⟩ := h.cell j _ e he'
    obtain rfl : sd = sd' := (GIn.commit.inj (Sum.inl.inj (good.1 _ a2 _ b1 rfl))).2
    exact (a3 good _ (b2 good)).symm
theorem head_eq {a b : Out} (h : take 64 a = take 64 b) : head a = head b := by
  rw [take_head, take_head] at h; exact List.ofFn_injective h
theorem told_unique (good : K.Good) {pk msg pk' msg' mu} (h : Told K pk msg mu) (h' : Told K pk' msg' mu) :
    pk = pk' ∧ msg = msg' := by
  obtain ⟨b, c, h1, h2, h3⟩ := h
  obtain ⟨b', c', h1', h2', h3'⟩ := h'
  have len := encodings.2.2.2.2.1 64
  obtain ⟨x, y⟩ := List.append_inj (Sum.inr.inj (good.1 _ h2 _ h2' (head_eq (h3.symm.trans h3'))))
    (by rw [len _ (by norm_num), len _ (by norm_num)])
  exact ⟨Sum.inr.inj (good.1 _ h1 _ h1' (head_eq x)), y⟩
/-- On a good run, a finished string whose honest makers all opened holds the high part of the key's vector on its party's sum. -/
theorem finished_key (h : Held g rho A n₀ t m K) (hI : m.Inv) (good : K.Good) {i grp r ds} (hf : (i, grp, r, ds) ∈ m.finished)
    (all : ∀ j ∈ r.D \ G.C, m.Opened r.kid j) : ∃ e x p, (i, r.kid, e) ∈ m.opened ∧ (i, r.kid, x) ∈ m.sums ∧
      K.plant r.kid = some p ∧ r.pk = PK.encode ⟨rho, A, high (keyOf g K.opens r.kid e x)⟩ := by
  obtain ⟨e, pad, x, he, hs, hp, pk⟩ := h.fin i grp r ds hf
  obtain ⟨e', he', -, eD, -⟩ := hI.finished i grp r ds hf
  obtain rfl : e = e' := hI.opened.2.2.1 _ he _ he' rfl
  rw [← eD] at all
  obtain ⟨p, pl⟩ := Option.ne_none_iff_exists'.1 (h.whole i _ e he all)
  refine ⟨e, x, p, he, hs, pl, pk.trans (congrArg (fun v => PK.encode ⟨rho, A, high v⟩) ?_)⟩
  refine congrArg (fun y => plain (x - y)) (sum_congr rfl fun j hj => congrArg _ ?_)
  obtain ⟨a1, sd, a2, a3⟩ := hp j hj
  dsimp only
  split
  · rename_i hc; exact a1 hc
  · rename_i hc
    obtain ⟨e', he'⟩ := all j (mem_sdiff.2 ⟨hj, hc⟩)
    obtain rfl : e = e' := hI.opened.2.2.1 _ he _ he' rfl
    obtain ⟨sd', b1, b2⟩ := h.cell j _ e he'
    obtain rfl : sd = sd' := (GIn.commit.inj (Sum.inl.inj (good.1 _ a2 _ b1 rfl))).2
    exact (a3 good _ (b2 good)).symm
/-- If no other key meets the target, a complete request whose mu is the digest of a message under the target's key was bound
under the vouched string. -/
theorem complete_on (h : Held g rho A n₀ t m K) (hI : m.Inv) (few : #G.C < G.T) (good : K.Good) (tw : ¬ Twin g n₀ t m K)
    {r msg ct} (b : m.Backs r) (at' : (K.plant r.kid).map Prod.fst = some n₀) (pk : r.pk = PK.encode ⟨rho, A, high t⟩)
    (c : Complete m ct) (told : Told K r.pk msg ct.mu) : ct ∈ complete m r msg := ⟨c.1, honest_party few c.1, fun i hi => by
  obtain ⟨r', msg', hr⟩ := c.2 i hi
  obtain ⟨e, rfl⟩ := told_unique good told (h.told i r' msg' ct hr)
  obtain ⟨-, -, -, -, -, ⟨grp', ds', hf'⟩, all⟩ := hI.revealed.2 i r' msg ct hr
  obtain ⟨o', x, p', ho', hs, pl', pk'⟩ := finished_key h hI good hf' all
  obtain ⟨p, pl, n⟩ := Option.map_eq_some_iff.1 at'
  have kid : r.kid = r'.kid := h.apart _ _ _ _ pl pl' (n.trans (by_contra fun d =>
    tw ⟨_, i, o', x, p', ho', hs, pl', fun c => d c.symm, (encodings.2.2.2.1 _ _ (pk'.symm.trans (e.symm.trans pk))).2⟩))
  obtain ⟨j, hv⟩ := b
  obtain ⟨grp, ds, hf⟩ := hI.vouched j r hv
  obtain ⟨o, ho, -, eD, eT, -⟩ := hI.finished j grp r ds hf
  obtain ⟨o'', ho'', -, eD', eT', -⟩ := hI.finished i grp' r' ds' hf'
  obtain rfl : o = o'' := hI.opened.2.2.1 _ ho _ ho'' kid
  obtain rfl : r = r' := by
    cases r; cases r'
    simp only [Vouch.mk.injEq]
    exact ⟨eD.symm.trans eD', kid, e, eT.symm.trans eT'⟩
  exact hr⟩
theorem complete_mu (h : Held g rho A n₀ t m K) (few : #G.C < G.T) {ct} (c : Complete m ct) : ct.mu.length = 64 := by
  obtain ⟨i, hi⟩ := honest_party few c.1
  obtain ⟨r, msg, hr⟩ := c.2 i hi
  obtain ⟨-, b, -, -, e⟩ := h.told i r msg ct hr
  rw [e, encodings.2.2.2.2.1 64 _ (by norm_num)]
/-- Each set point has 832 bytes and begins with the mu of a complete request, and no request has two set points. -/
theorem set_points (h : Held g rho A n₀ t m K) (few : #G.C < G.T) : ∃ owner : Bytes → Request G,
    Set.InjOn owner {y | K.set y ≠ none} ∧ ∀ y, K.set y ≠ none →
      Complete m (owner y) ∧ y.length = 832 ∧ y.take 64 = (owner y).mu := by
  obtain ⟨own, inj, ho⟩ := h.set
  refine ⟨own, inj, fun y hy => ?_⟩
  obtain ⟨c, w1, e⟩ := ho y hy
  have l := complete_mu h few c
  exact ⟨c, by rw [e, List.length_append, l, encodings.1], by rw [e]; exact (List.take_left' l).trans (by rw [← e])⟩

/-! ## The verifier's calls -/
def muAt (g : Fn G) (K : Kept G) (k : PK) (msg : Bytes) : Bytes := take 64 (hashAt g K (take 64 (hashAt g K k.encode) ++ msg))
def pointAt (g : Fn G) (K : Kept G) (k : PK) (msg : Bytes) (sg : Sig) : Bytes :=
  muAt g K k msg ++ w1Encode (w1Of k sg (hashAt g K sg.ct))
def OkAt (g : Fn G) (K : Kept G) (k : PK) (msg : Bytes) (sg : Sig) : Prop :=
  size (centred sg.z) < 524288 - 196 ∧ sg.ct = take 48 (hashAt g K (pointAt g K k msg sg))
def readAt (g : Fn G) (K : Kept G) (k : PK) (msg : Bytes) (sg : Sig) : Read :=
  (muAt g K k msg, w1Of k sg (hashAt g K sg.ct), sampleInBall (hashAt g K sg.ct))
theorem hash_note (K : Kept G) (x d) : hashAt g (Kept.note K x d) = hashAt g K := rfl
/-- A party's call of H reads hashAt and adds one entry to the log. -/
def Notes (g : Fn G) (h : Bytes → StateT (Kept G) (Prog (Bytes ⊕ Own G) (Plain G)) Out) : Prop :=
  ∀ y K, Common.fixed g (h y K) = PMF.pure (hashAt g K y, Kept.note K (.inr y) (head (hashAt g K y)))
variable {h : Bytes → StateT (Kept G) (Prog (Bytes ⊕ Own G) (Plain G)) Out}
theorem fx_recompute (hh : Notes g h) (k msg sg) (K : Kept G) : ∃ K', More K K' ∧ Told K' k.encode msg (muAt g K k msg) ∧
    Common.fixed g (recompute h k msg sg K) = .pure (readAt g K k msg sg, K') := by
  refine ⟨Kept.note (Kept.note (Kept.note K (.inr k.encode) (head (hashAt g K k.encode)))
      (.inr (take 64 (hashAt g K k.encode) ++ msg)) (head (hashAt g K (take 64 (hashAt g K k.encode) ++ msg))))
      (.inr sg.ct) (head (hashAt g K sg.ct)), ((More.note ..).trans (.note ..)).trans (.note ..),
    ⟨_, _, by simp [Kept.note], List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩, ?_⟩
  show Common.fixed g ((h k.encode K >>= fun r => h (take 64 r.1 ++ msg) r.2 >>=
    fun r' => Pure.pure (take 64 r'.1, r'.2)) >>= fun r => h sg.ct r.2 >>= fun r' => Pure.pure (_, r'.2)) = _
  simp only [fx_bind, hh _ _, PMF.pure_bind, fx_pure, hash_note]
  rfl
theorem fx_verify (hh : Notes g h) (k msg sg) (K : Kept G) : ∃ K', More K K' ∧
    Common.fixed g (verify h k msg sg K) = .pure (OkAt g K k msg sg, K') := by
  obtain ⟨K1, c, -, e⟩ := fx_recompute hh k msg sg K
  refine ⟨Kept.note K1 (.inr (pointAt g K k msg sg)) (head (hashAt g K (pointAt g K k msg sg))), c.trans (.note ..), ?_⟩
  have : ∀ (x : Read) K', (match x with
      | (mu, w1, _) => (do pure (size (centred sg.z) < 524288 - 196 ∧ sg.ct = take 48 (← h (mu ++ w1Encode w1))) :
        StateT _ _ Prop)) K' = h (x.1 ++ w1Encode x.2.1) K' >>= fun r =>
      Pure.pure (size (centred sg.z) < 524288 - 196 ∧ sg.ct = take 48 r.1, r.2) := fun ⟨_, _, _⟩ _ => rfl
  refine Eq.trans (congrArg (Common.fixed g) (congrArg (recompute h k msg sg K >>= ·) (funext fun r => this r.1 r.2))) ?_
  simp only [fx_bind, e, hh _ _, PMF.pure_bind, fx_pure, c.hash]
  rfl
/-- The last check reads these values, and only adds to the log. -/
theorem fx_reading {α : Type} (E : Forgery G → Prop → Read → Mem G → Kept G → α) (f : Forgery G) (K : Kept G) :
    ∃ K', More K K' ∧ Told K' f.pk.encode f.msg (muAt g K f.pk f.msg) ∧
      Common.fixed g (reading (code A make) A E rho f K) = .pure (E f (OkAt g K f.pk f.msg f.sig ∧ f.r.pk = f.pk.encode ∧
        (f.pk.rho = rho → f.pk.A = A)) (readAt g K f.pk f.msg f.sig), K') := by
  have hh : Notes g (code A make).callH := fx_fips
  unfold reading
  generalize (code (G := G) A make).callH = h at hh ⊢
  obtain ⟨K1, c1, e1⟩ := fx_verify hh f.pk f.msg f.sig K
  obtain ⟨K2, c2, told, e2⟩ := fx_recompute hh f.pk f.msg f.sig K1
  have r : readAt g K1 = readAt g K := by unfold readAt muAt; rw [c1.hash]
  have u : muAt g K1 = muAt g K := by unfold muAt; rw [c1.hash]
  refine ⟨K2, c1.trans c2, u ▸ told, ?_⟩
  show Common.fixed g (verify h f.pk f.msg f.sig K >>= fun r =>
    recompute h f.pk f.msg f.sig r.2 >>= fun r' => Pure.pure (_, r'.2)) = _
  simp only [fx_bind, e1, e2, PMF.pure_bind, fx_pure, r]

/-! ## The solution -/
/-- The candidate passes the problem's test at the hash as it is. -/
def Solved (g : Fn G) (A : Mat) (t : Vec 6 Fq) (x : Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) : Prop :=
  x.1.length = 64 ∧ size (centred x.2.2) ≤ 724481 ∧ size (centred ((fun k => (523776 * (x.2.1 k).val : Fq)) -
    (A.app x.2.2 - scale (sampleInBall (g (.inl (take 48 (g (.inl (x.1 ++ w1Encode x.2.1))))))) t))) ≤ 724481
/-- A valid signature under the high part of t, at a point that is not set, solves the problem. -/
theorem solved_at (h : Held g rho A n₀ t m K) (few : #G.C < G.T) {pk msg sg} (ok : OkAt g K pk msg sg)
    (epk : pk.encode = PK.encode ⟨rho, A, high t⟩) (eA : pk.rho = rho → pk.A = A)
    (free : K.set (pointAt g K pk msg sg) = none) : let x := readAt g K pk msg sg
    Solved g A t (x.1, x.2.1, sg.z) := by
  obtain ⟨e1, e2⟩ := encodings.2.2.2.1 _ _ epk
  obtain rfl : pk = ⟨rho, A, high t⟩ := by
    have := eA e1; cases pk; simp_all
  have k1 := ok.2
  rw [hashAt, free, Option.getD_none] at k1
  have k2 : hashAt g K sg.ct = g (.inl sg.ct) := by
    obtain ⟨own, -, ho⟩ := set_points h few
    have : K.set sg.ct = none := by
      by_contra x
      have := (ho _ x).2.1
      rw [k1, encodings.2.2.2.2.1 48 _ (by norm_num)] at this
      omega
    rw [hashAt, this]; rfl
  dsimp only [Solved, readAt]
  refine ⟨encodings.2.2.2.2.1 64 _ (by norm_num), by have := ok.1; omega, ?_⟩
  show size (centred (_ - (_ - scale (sampleInBall (g (.inl (take 48 (g (.inl (pointAt g K _ msg sg))))))) t))) ≤ _
  rw [← k1, ← k2]
  exact solves A t sg.z sg.h (hashAt g K sg.ct)
end Flurry.Ending
