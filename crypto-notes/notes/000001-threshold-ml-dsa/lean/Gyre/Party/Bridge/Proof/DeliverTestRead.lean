import Gyre.Party.Bridge.Proof.DeliverTestRun
/-! # A well formed test, read by the member on bytes and by its typed process -/
noncomputable section
namespace Gyre.Party.Bridge.Test
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Head Parcel Hellos)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table}
  {z : Seeds p.N (prims κ)} {H : Bytes → Out} {E : Rho → Mat} {sign : Seed → Seed32} {bk : Book p.N (prims κ)} {t : TProc p κ} {B : TBatch p κ}
  {x : Member} {c : Committee} {c₀ : Record p (prims κ)} {v : Drawn.Vault p} {wl : Drawn.Wallet p}
open Gyre.Keyed.Typed (signed opened coefficients rows)

theorem range_rising (G : Finset (Party p)) : List.range #G = (rising G).map fun i => (Party.rising G).idxOf (num i) :=
  List.ext_getElem (by simp [rising]) fun k h h' => by
    have hk : k < (Party.rising G).length := by simpa using h
    have := (rising_nodup G).idxOf_getElem k hk
    rw [List.getElem_range, List.getElem_map]
    exact this.symm.trans (congrArg (List.idxOf · _) (List.getElem_map _))
theorem mapM_ite {γ δ : Type} {l : List γ} {f : γ → Option δ} {C : γ → Prop} [DecidablePred C] {V : γ → δ} (h : ∀ a ∈ l, f a = if C a then some (V a) else none) :
    l.mapM f = if ∀ a ∈ l, C a then some (l.map V) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    by_cases q : C a
    · by_cases q' : ∀ b ∈ l, C b
      · rw [if_pos q, if_pos q', if_pos (List.forall_mem_cons.2 ⟨q, q'⟩)]; rfl
      · rw [if_pos q, if_neg q', if_neg fun k => q' (List.forall_mem_cons.1 k).2]; rfl
    · rw [if_neg q, if_neg fun k => q (List.forall_mem_cons.1 k).1]; rfl
theorem listed_members (B : TBatch p κ) : Party.listed (Gyre.Keyed.Typed.listed B.M) = members B := by
  ext; simp [Party.listed, Gyre.Keyed.Typed.listed, members]
theorem ora_seen : let O := ora κ gt gp c v x wl sign; O.digest = (seen κ gt gp).digest ∧ O.challenge = (seen κ gt gp).challenge ∧
    O.keyName = (seen κ gt gp).keyName ∧ O.keyMask = (seen κ gt gp).keyMask ∧ O.points = (seen κ gt gp).points ∧ O.decapsulate = κ.decapsulate :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
variable (x) (D : List ℕ) (b : Bytes)
def hd (i : Party p) : Bytes := (x.signedHeader D b (D.idxOf (num i))).take x.batch.headerLen
def pb (i : Party p) : Bytes := x.parcel D b (D.idxOf (num i))
def headsOf (i : Party p) : Option (Head p) := if num i ∈ D then some (headOf x.batch (hd x D b i)) else none
def parcelsOf (κ : Fixed) (i : Party p) : Option (Parcel (prims κ)) :=
  if num i ∈ D ∧ num i ≠ x.me then some (parcelIn κ x.batch (num i) x.me (pb x D b i)) else none
def sigsOf (κ : Fixed) : Gyre.Keyed.Sigs p (prims κ) := fun i =>
  if num i ∈ D then some (show (prims κ).sig.Sig from (x.signedHeader D b (D.idxOf (num i))).drop x.batch.headerLen) else none
variable {x}
theorem testOf_eq {y : Shade p} (e₁ : y.batch = x.batch) (e₂ : y.me = x.me) :
    testOf κ y D b = (setOf D, headsOf x D b, parcelsOf x D b κ, sigsOf x D b κ) := by simp only [testOf, e₁, e₂]; rfl
variable (gt gp z sign bk t B x c c₀ v wl) in
/-- A member that waits for its test, and a test that is well formed. -/
structure Ready (header : Bytes) (own : List Fq) (req : Request) : Prop where
  ok : p.Ok
  sizes : Sizes κ
  ground : Ground gt gp z v c c₀ bk
  base : Base gt gp c x t
  dealt : Dealt gt x wl t B
  waits : Waits gt x t B header own
  formed : x.wellFormed (ora κ gt gp c v x wl sign) header b = some (D, req)
  short : b.length < 2 ^ 62
namespace Ready
variable {D b} {header : Bytes} {own : List Fq} {req : Request} (A : Ready gt gp z sign bk t B x c c₀ v wl D b header own req)
include A
theorem small : p.N < 256 := A.ok.1.trans_lt (by norm_num)
theorem parsed : parties b 0 x.batch.listed = some D ∧ request b (x.parcelAt D D.length) D x.batch.f = some req ∧ p.T ≤ D.length ∧ x.me ∈ D ∧
    (x.task.kind = .sign → x.task.fit ((x.batch.len - 16) * (D.length - x.batch.f)) ≠ 0) ∧ ∀ i : Party p, num i ∈ D →
      (if num i = x.me then hd x D b i = header else x.batch.Fits (ora κ gt gp c v x wl sign) (num i) x.me (hd x D b i) (pb x D b i)) ∧
      c.signed (ora κ gt gp c v x wl sign) (num i) "gyre/header" (x.batch.named (ora κ gt gp c v x wl sign) 14 (num i) (hd x D b i))
        ((x.signedHeader D b (D.idxOf (num i))).drop x.batch.headerLen) := by
  obtain ⟨D', h₁, e⟩ := Option.bind_eq_some_iff.1 A.formed
  obtain ⟨req', h₂, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨k₁, k₂, k₃, k₄⟩, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  rw [A.base.task.1] at k₁ k₄
  refine ⟨h₁, h₂, A.ground.sizes.2.1 ▸ k₁, k₂, k₃, fun i hi => ?_⟩
  have := k₄ _ (List.idxOf_lt_length_of_mem hi)
  dsimp only at this
  rwa [getD_idxOf hi] at this
theorem set : Party.rising (setOf (p := p) D) = D ∧ setOf D ⊆ members B ∧ t.party ∈ setOf (p := p) D ∧ p.T ≤ #(setOf (p := p) D) := by
  obtain ⟨h₁, -, h₃, h₄, -⟩ := A.parsed
  obtain ⟨a₁, a₂⟩ := parties_rising (A.dealt.listed.1 ▸ h₁)
  exact ⟨a₁, a₂, mem_setOf.2 (show num _ ∈ D from A.base.me.1 ▸ h₄), by rwa [← a₁, length_rising] at h₃⟩
theorem many : p.f + 2 ≤ #(Party.listed (Gyre.Keyed.Typed.listed B.M)) := by
  have := A.dealt.listed.2.2.1; have := A.ok.2.1; have := A.ground.sizes.2.2.2
  rw [listed_members]; omega
theorem listed : x.batch.listed = Party.rising (Party.listed (Gyre.Keyed.Typed.listed B.M)) := by rw [listed_members, A.dealt.listed.1]
theorem head {i : Party p} (hi : num i ∈ D) : (hd x D b i).length = x.batch.headerLen ∧
    (unpack (hd x D b i) (64 * x.batch.listed.length) (16 * (x.batch.f + 1))).isSome := by
  have := (A.parsed.2.2.2.2.2 i hi).1
  split_ifs at this
  · obtain ⟨⟨h, _, -, e, len, -⟩, -⟩ := A.waits
    rw [this, e]; exact head_parses A.dealt.size.1 (by rw [len, A.dealt.listed.1, length_rising])
  · exact ⟨this.1, this.2.1⟩
theorem bytes {i : Party p} (hi : num i ∈ D) : Head.bytes (headOf (p := p) x.batch (hd x D b i)) = hd x D b i :=
  (bytes_head A.dealt.size.1 (A.head hi).1 (A.head hi).2).2
theorem fits {i : Party p} (hi : num i ∈ D) (ne : i ≠ t.party) :
    x.batch.Fits (ora κ gt gp c v x wl sign) (num i) (num t.party) (hd x D b i) (pb x D b i) := by
  have := (A.parsed.2.2.2.2.2 i hi).1
  rwa [A.base.me.1, if_neg fun e => ne (num_inj.1 e)] at this
theorem parcel {i : Party p} (hi : num i ∈ D) (ne : i ≠ t.party) :
    parcelsOf x D b κ i = some (parcelIn κ x.batch (num i) (num t.party) (pb x D b i)) := by
  rw [parcelsOf, A.base.me.1, if_pos ⟨hi, fun e => ne (num_inj.1 e)⟩]
theorem no_parcel {i : Party p} (h : num i ∉ D ∨ i = t.party) : parcelsOf x D b κ i = none :=
  if_neg fun q => h.elim (· q.1) fun e => q.2 (e ▸ A.base.me.1.symm)
theorem long {i : Party p} (hi : num i ∈ D) (ne : i ≠ t.party) : parcelHead ≤ (pb x D b i).length :=
  (bytes_parcel (κ := κ) (fun e => ne (num_inj.1 e)) (A.fits hi ne).2.2.1 (A.fits hi ne).2.2.2.2).2.1
theorem own_head : headsOf x D b t.party = t.own.map (·.1) := by
  obtain ⟨⟨h, _, e₁, e₂, -⟩, -⟩ := A.waits
  have hi : num t.party ∈ D := mem_setOf.1 A.set.2.2.1
  have := (A.parsed.2.2.2.2.2 _ hi).1
  rw [if_pos A.base.me.1.symm] at this
  rw [headsOf, if_pos hi, e₁]
  exact congrArg some (head_inj.1 ((A.bytes hi).trans (this.trans e₂)))
theorem signs : evC gt z bk (signed enc B.sid (headsOf x D b) (sigsOf x D b κ)) := by
  simp only [signed, evC_map, evC_each]
  intro i
  unfold headsOf sigsOf
  split_ifs with hi
  · have := (A.parsed.2.2.2.2.2 i hi).2
    have len : (hd x D b i).length ≤ b.length := by simp only [hd, Member.signedHeader, cut, List.length_take, List.length_drop]; omega
    rw [← A.bytes hi, named_head A.small ora_seen A.dealt.sid i _ (by rw [A.bytes hi]; exact len.trans_lt A.short)] at this
    exact (A.ground.signed i .header _ _).1 this
  · trivial
theorem opens : (evC gt z bk (opened t.party (rows t.job B.M) B (setOf D) (headsOf x D b) (parcelsOf x D b κ))).1 := by
  simp only [opened, evC_bind, evC_each, evC_pure, evC_hash]
  refine ⟨A.set.2.2.1, A.set.2.2.2, A.no_parcel (.inr rfl), fun i => ?_⟩
  unfold headsOf
  by_cases hi : num i ∈ D
  swap
  · rw [if_neg hi]; exact ⟨fun q => hi (mem_setOf.1 q), A.no_parcel (.inl hi)⟩
  rw [if_pos hi]
  have mem : (Gyre.Keyed.Typed.listed B.M i).isSome := by
    have := A.set.2.1 (mem_setOf.2 hi); simpa [members, Gyre.Keyed.Typed.listed] using this
  refine ⟨mem_setOf.2 hi, mem, (eq_or_ne i t.party).imp id fun ne => ⟨_, A.parcel hi ne, ?_, ?_⟩⟩
  · rw [(bytes_parcel (κ := κ) (fun e => ne (num_inj.1 e)) (A.fits hi ne).2.2.1 (A.fits hi ne).2.2.2.2).2.2, A.dealt.size.2.1]
    exact if_congr (seeded_iff A.listed A.dealt.size.1 mem A.many _) rfl rfl
  · obtain ⟨-, -, f₃, f₄, f₅⟩ := A.fits hi ne
    obtain ⟨e, big, -⟩ := bytes_parcel (κ := κ) (fun e => ne (num_inj.1 e)) f₃ f₅
    have len : (pb x D b i).length ≤ b.length := by simp only [pb, Member.parcel, cut, List.length_take, List.length_drop]; omega
    have idx : (Gyre.Keyed.Typed.roll (Gyre.Keyed.Typed.listed B.M)).idxOf t.party = x.batch.listed.idxOf (num t.party) := by
      rw [A.listed, rising_listed]; exact (idxOf_num _ _).symm
    have lt : x.batch.listed.idxOf (num t.party) < x.batch.listed.length :=
      List.idxOf_lt_length_of_mem (A.dealt.listed.1 ▸ rising_mem.2 A.dealt.listed.2.1)
    rw [A.parcel hi ne, idx, headOf, List.getElem?_map, List.getElem?_range lt, Option.map_some, ← f₄]
    refine congrArg some (Eq.trans (congrArg digestOf ?_) (digest_bytes _))
    refine ((congrArg _ e.symm).trans (seen_digest A.small rfl ?_ (by rw [show List.length _ = _ from congrArg _ e]; have := A.short; omega)))
    exact (List.length_take.trans (min_eq_left (le_trans (by norm_num [kemBytes, parcelHead]) big)))
/-- The first view. -/
theorem first : x.task.firstView (ora κ gt gp c v x wl sign) E x.batch D.length b =
    digestBytes (gt (.hash (.first B.sid (setOf D) (headsOf x D b) (matrixOf gt E t)))) := by
  obtain ⟨e₁, l₁, few, -⟩ := parties_some A.parsed.1
  have card : D.length = #(setOf (p := p) D) := by rw [← length_rising, A.set.1]
  have hs : heads b (1 + D.length) D.length x.batch.headerLen (x.batch.headerLen + sigBytes) =
      ((rising (setOf D)).map fun i => (headsOf (p := p) x D b i).elim [] Head.bytes).flatten := by
    rw [heads, List.flatMap_def]
    conv_lhs => rw [card, range_rising, A.set.1, List.map_map, ← card]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have hi : num i ∈ D := mem_setOf.1 ((mem_sort _).1 hi)
    rw [headsOf, if_pos hi, Option.elim_some, A.bytes hi, hd, Member.signedHeader]
    simp only [Function.comp_apply, cut, List.take_take]
    rw [min_eq_left (by omega)]
  have m : (x.task.sharing.elim [] fun s => (ora κ gt gp c v x wl sign).digest 8 (pack (mat E s.rho s.t))) = (matrixOf gt E t).elim [] digestBytes := by
    obtain ⟨k₁, k₂⟩ := A.base.key
    rw [matrixOf, A.base.task.2.2.2.2.1, typedJob]
    rcases hs : x.task.sharing with _ | s
    · cases x.task.kind <;> rfl
    · rw [k₁.1 (by rw [hs]; rfl), ← (k₂ s hs).1, ← (k₂ s hs).2.1]
      refine seen_digest A.small rfl trivial ?_
      simp only [pack_length, packedLen, mat, List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, Vector.length_toList, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      norm_num
  have size : ((matrixOf gt E t).elim [] digestBytes).length ≤ 64 := by cases matrixOf gt E t <;> simp
  have hl : (heads b (1 + D.length) D.length x.batch.headerLen (x.batch.headerLen + sigBytes)).length ≤ 256 * 2 ^ 15 := by
    have : x.batch.headerLen ≤ 2 ^ 15 := by
      have := A.ok.1; have := A.ok.2.1; have := A.ok.2.2.1; have := card_le_univ (members B)
      simp only [Batch.headerLen, A.dealt.listed.1, length_rising, packedLen, A.dealt.size.1, Fintype.card_fin] at *; omega
    rw [heads, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ (2 ^ 15) fun n hn => ?_).trans (by simp; omega)
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hn
    exact (List.length_take_le _ _).trans this
  rw [Task.firstView, A.dealt.sid]
  refine (congrArg (fun u => (seen κ gt gp).view _ 2 (_ ++ u)) m).trans (seen_view A.small ?_
    ⟨by have := A.set.2.2.2; have := A.ok.2.1; have := A.ground.sizes.2.2.2; omega, x.batch.listed.length, ?_, fun i k hk => ?_⟩ ?_)
  · simp only [raw]
    rw [if_pos fun i => by unfold headsOf; split_ifs with q <;> simp [setOf, q], ← cut_zero, e₁, hs, putParties, card,
      show D.map byte = (rising (setOf (p := p) D)).map (byte ∘ num) from (congrArg _ A.set.1.symm).trans List.map_map]
    simp only [List.cons_append, List.append_assoc]
  · rw [A.dealt.listed.1, length_rising]; exact (card_le_univ _).trans_lt (by simpa using A.small)
  · rw [headsOf, Option.mem_def, Option.ite_none_right_eq_some] at hk
    cases hk.2; simp [headOf]
  · simp only [List.length_append, List.length_cons, length_digestBytes, List.length_take]; omega
/-- A key that a process accepts has the name in its parcel. -/
theorem key_name {a i k} (h : keysOf gt z bk t B (parcelsOf x D b κ) a i = some k) :
    num i ∈ D ∧ i ≠ t.party ∧ gt (.kappa k B.sid i t.party) = digestOf (cut (pb x D b i) sealBytes 64) := by
  by_cases q : num i ∈ D ∧ i ≠ t.party
  · rw [keysOf, A.parcel q.1 q.2, Option.elim_some, evC_unmask A.base.me.2] at h
    obtain ⟨e, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; exact ⟨q.1, q.2, e⟩
  · rw [keysOf, A.no_parcel (by tauto)] at h; cases h
/-- The key of a dealer to whom the process has not objected. -/
theorem key_at {a i} (hi : num i ∈ D) (ne : i ≠ t.party) (h : i ∉ t.objected) :
    (keysAt (ora κ gt gp c v x wl sign) x D b).getD (D.idxOf (num i)) none = (keysOf gt z bk t B (parcelsOf x D b κ) a i).map bytesOf := by
  have lt := List.idxOf_lt_length_of_mem hi
  have big := A.long hi ne
  rw [keysAt, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_mapIdx, List.getElem_idxOf, keysOf, A.parcel hi ne, Option.elim_some,
    evC_unmask A.base.me.2, A.base.me.1, if_neg fun e => ne (num_inj.1 e), show x.parcel D b (D.idxOf (num i)) = pb x D b i from rfl,
    unseal_eq A.small ora_seen A.dealt.sid A.sizes _ _ _ _ (by split_ifs; exacts [A.base.hello.2.2.2, List.length_ofFn])
      (List.length_take.trans (min_eq_left (le_trans (by norm_num [sealBytes, parcelHead]) big)))
      (length_cut (by simpa [sealBytes, parcelHead] using big)), List.take_take, cut_take (m := sealBytes) le_rfl, min_eq_left (by decide)]
  simp only [h, if_false, false_and, or_false, A.dealt.objections, A.base.hello.2.1, A.ground.kem _ A.base.me.2, decide_eq_true_eq]
  congr 3
  show List.ofFn ((Drawn.party p x.me).elim 0 v.kem) = _
  rw [A.base.me.1, party_num]; rfl
/-- With the keys of the typed process, the member begins the program of the typed process, or stops if it halts. -/
theorem program {a} {got : List Bytes} {failed : Bool}
    (hg : ∀ i, num i ∈ D → i ≠ t.party → got.getD (D.idxOf (num i)) [] = (keysOf gt z bk t B (parcelsOf x D b κ) a i).elim (zeros 32) bytesOf)
    (hf : failed ↔ ∃ i, num i ∈ D ∧ i ≠ t.party ∧ keysOf gt z bk t B (parcelsOf x D b κ) a i = none) :
    (((List.range D.length).mapM fun k => if D.getD k 0 = x.me then some own else x.batch.receive (ora κ gt gp c v x wl sign) (D.getD k 0) x.me
        ((x.signedHeader D b k).take x.batch.headerLen) (x.parcel D b k) (got.getD k [])).elim .stop fun u => if failed then .stop else
        x.task.program H E ((x.batch.len - 16) * (D.length - x.batch.f)) x.s1 (tape D u x.batch.f)) =
      if Passes gt z bk t B (setOf D) (headsOf x D b) (parcelsOf x D b κ) a then Engine.program su H E (rows t.job B.M * (#(setOf (p := p) D) - p.f))
        t.s1 (Engine.tape (setOf D) (pointsOf gt z bk t B (parcelsOf x D b κ) a)) (t.job.task (p := p) t.key.1 t.key.2.1) else .stop := by
  cases failed
  swap
  · obtain ⟨i, hi, ne, e⟩ := hf.1 rfl
    rw [if_neg fun q : Passes gt z bk t B (setOf D) (headsOf x D b) (parcelsOf x D b κ) a => by simpa [e, ne] using (q i (mem_setOf.2 hi)).1]
    generalize List.mapM (m := Option) _ _ = o
    cases o <;> rfl
  have keys (i) (hi : num i ∈ D) (ne : i ≠ t.party) : ∃ k, keysOf gt z bk t B (parcelsOf x D b κ) a i = some k :=
    Option.ne_none_iff_exists'.1 fun e => absurd (hf.2 ⟨i, hi, ne, e⟩) nofun
  have card : D.length = #(setOf (p := p) D) := by rw [← length_rising, A.set.1]
  obtain ⟨s₁, s₂, s₃, s₄⟩ := A.dealt.size
  let C (i : Party p) : Prop := ∑ e, point t.party ^ e.val • coefficients (Gyre.Keyed.Typed.listed B.M) i (headOf (p := p) x.batch (hd x D b i)).sums e =
    Engine.total (gt (.coin (gt (.hash (.gamma B.sid i (headOf (p := p) x.batch (hd x D b i)).digests))))) (pointsOf gt z bk t B (parcelsOf x D b κ) a i)
  have one (i : Party p) : ∃ u : List Fq, num i ∈ D → embed (rows t.job B.M) u = pointsOf gt z bk t B (parcelsOf x D b κ) a i ∧
      (if num i = x.me then some own else x.batch.receive (ora κ gt gp c v x wl sign) (num i) x.me (hd x D b i) (pb x D b i)
        (got.getD (D.idxOf (num i)) [])) = if C i then some u else none := by
    by_cases hi : num i ∈ D
    swap
    · exact ⟨[], fun q => absurd q hi⟩
    rcases eq_or_ne i t.party with rfl | ne
    · obtain ⟨⟨h, _, e₁, -, -, sum⟩, -, mine, -⟩ := A.waits
      have pts : pointsOf gt z bk t B (parcelsOf x D b κ) a t.party = t.mine := by
        rw [pointsOf, keysOf, A.no_parcel (.inr rfl)]; exact if_pos rfl
      have := A.own_head
      rw [headsOf, if_pos hi, e₁] at this
      exact ⟨own, fun _ => ⟨by rw [pts, ← mine, typed_embed], by
        rw [if_pos A.base.me.1.symm, if_pos (by simp only [C]; rw [pts, Option.some.inj this]; exact sum)]⟩⟩
    · obtain ⟨k, hk⟩ := keys i hi ne
      have mem : (Gyre.Keyed.Typed.listed B.M i).isSome := by
        have := A.set.2.1 (mem_setOf.2 hi); simpa [members, Gyre.Keyed.Typed.listed] using this
      obtain ⟨u, -, e₁, e₂⟩ := receive_eq A.small ora_seen A.dealt.sid A.ok A.listed s₁ A.many s₂ s₄ mem ne (A.fits hi ne)
        (A.key_name hk).2.2
      have pts : pointsOf gt z bk t B (parcelsOf x D b κ) a i = Gyre.Keyed.spread (rows t.job B.M) (gt (.stream k B.sid i t.party)) +
          Gyre.Keyed.Typed.embed (rows t.job B.M) (parcelIn κ x.batch (num i) (num t.party) (pb x D b i)).item := by
        rw [pointsOf, hk, A.parcel hi ne]
      refine ⟨u, fun _ => ⟨e₁.trans pts.symm, ?_⟩⟩
      rw [A.base.me.1, if_neg fun e => ne (num_inj.1 e), hg i hi ne, hk, Option.elim_some, e₂]
      simp only [C, pts]
  obtain ⟨U, hU⟩ := axiomOfChoice one
  have all : Passes gt z bk t B (setOf D) (headsOf x D b) (parcelsOf x D b κ) a ↔ ∀ i ∈ rising (setOf D), C i := by
    simp only [rising, mem_sort]
    refine forall₂_congr fun i hi => ?_
    have hi : num i ∈ D := mem_setOf.1 hi
    rw [headsOf, if_pos hi, and_iff_right ((eq_or_ne i t.party).symm.imp_left fun ne => by obtain ⟨k, e⟩ := keys i hi ne; rw [e]; rfl)]
    simp [C]
  conv_lhs => rw [card, range_rising, A.set.1, List.mapM_map]
  rw [mapM_ite (C := C) (V := U) fun i hi => by
    have hi : num i ∈ D := mem_setOf.1 ((mem_sort _).1 hi)
    rw [Function.comp_apply, getD_idxOf hi]; exact (hU i hi).2, if_congr all rfl rfl]
  by_cases q : ∀ i ∈ rising (setOf (p := p) D), C i
  swap
  · rw [if_neg q, if_neg q]; rfl
  rw [if_pos q, if_pos q, Option.elim_some, if_neg nofun]
  have fit := A.parsed.2.2.2.2.1
  have few : x.task.who.f < x.task.who.T := by rw [A.base.task.1, A.ground.sizes.2.1, A.ground.sizes.2.2.1]; have := A.ok.2.1; omega
  rw [s₂, Nat.add_sub_cancel, s₁, card, ← s₃] at fit
  have := program_tape H E A.base.task.2.2.2.2.2 (by rw [A.base.task.1]; exact A.ground.sizes.2.2.1) few (s₃ ▸ s₄) (D := setOf D)
    (by rw [A.base.task.1, A.ground.sizes.2.1]; exact A.set.2.2.2) fit x.s1 (v := (rising (setOf D)).map U) (by simp [rising])
  rw [A.set.1, show x.task.suite = su by rw [Task.suite, A.base.task.2.2.2.1]; rfl, s₃] at this
  rw [s₂, Nat.add_sub_cancel, s₁, this, A.base.share]
  congr 1
  funext n
  refine sum_congr rfl fun i hi => ?_
  have hi' : num i ∈ D := mem_setOf.1 hi
  have e : entry D ((rising (setOf D)).map U) (num i) = U i := by
    have k : D.idxOf (num i) = (rising (setOf D)).idxOf i := (congrArg (List.idxOf _) A.set.1.symm).trans (idxOf_num _ _)
    have lt := List.idxOf_lt_length_of_mem (show i ∈ rising (setOf D) from (mem_sort _).2 hi)
    rw [entry, k, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
  rw [← (hU i hi').1, ← e]; rfl
end Ready
end Gyre.Party.Bridge.Test
