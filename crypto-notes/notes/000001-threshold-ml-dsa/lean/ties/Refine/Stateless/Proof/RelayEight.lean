import Refine.Stateless.Proof.RelayRead7
/-! # The reply of step 8 -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf ctOf dither signature)
open Refine.Nunatak (H sigBytes bitsAt Accepts)
open nunatak_stateless (Abort)

variable {C : Ctx} {N : Notes} {b : Book}

/-! ## Messages with the same values -/

/-- The two messages claim the same values on the same polynomials. -/
def Alike (m m' : Claims) : Prop := ∀ i, (m i).map (fun c => (c.ps, c.val)) = (m' i).map fun c => (c.ps, c.val)
theorem Alike.some {m m' : Claims} (h : Alike m m') {i : Item} {c : Claim} (hc : m' i = some c) :
    ∃ τ, m i = some ⟨c.ps, c.val, τ⟩ := by
  have := h i
  rw [hc, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨⟨ps, v, τ⟩, h1, h2⟩ := this
  cases h2; exact ⟨τ, h1⟩
theorem Alike.symm {m m' : Claims} (h : Alike m m') : Alike m' m := fun i => (h i).symm
theorem Alike.opens {m m' : Claims} (h : Alike m m') : Opens m = Opens m' := funext fun _ => propext
  ⟨fun ⟨_, hc, e⟩ => let ⟨_, x⟩ := h.symm.some hc; ⟨_, x, e⟩, fun ⟨_, hc, e⟩ => let ⟨_, x⟩ := h.some hc; ⟨_, x, e⟩⟩
theorem Alike.fails {m m' : Claims} (h : Alike m m') (V : Values) (S : Session) : Fails8 V S m = Fails8 V S m' :=
  funext fun _ => propext
    ⟨fun ⟨_, hc, e⟩ => let ⟨_, x⟩ := h.symm.some hc; ⟨_, x, e⟩, fun ⟨_, hc, e⟩ => let ⟨_, x⟩ := h.some hc; ⟨_, x, e⟩⟩
theorem Alike.resp {m m' : Claims} (h : Alike m m') (V : Values) (S : Session) : resp8 V S m = resp8 V S m' := by
  funext i
  cases hc : m' i with
  | none =>
    have := h i
    rw [hc, Option.map_none, Option.map_eq_none_iff] at this
    rw [resp8, resp8, hc, this]
  | some c => obtain ⟨τ, x⟩ := h.some hc; rw [resp8, resp8, hc, x]; rfl
theorem Alike.send8 {m m' : Claims} (h : Alike m m') (V : Values) (S : Session) : send8 V S m = send8 V S m' := by
  funext i; rw [Sessions.send8, Sessions.send8, h.opens, h.fails, h.resp]
theorem Alike.facts8 {m m' : Claims} (h : Alike m m') (V : Values) (S : Session) :
    Sessions.facts8 V S m = Sessions.facts8 V S m' := by
  rw [Sessions.facts8, Sessions.facts8, h.opens, h.fails]

/-! ## Values -/

theorem split_index {n : ℕ} (k : Fin (n * 256)) : finProdFinEquiv (k.divNat, k.modNat) = k := finProdFinEquiv.apply_symm_apply k
theorem divNat_pair {n : ℕ} (r : Fin n) (k : Fin 256) : (finProdFinEquiv (r, k)).divNat = r :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, k))
theorem firstLow_none {v : Vec 6 Fq} : firstLow v = none ↔ ∀ k, InLowWindow (v k) := by
  simp only [firstLow, List.find?_eq_none, List.mem_finRange, true_implies, decide_eq_true_eq, not_exists, not_not]
  exact ⟨fun h k => split_index k ▸ h _ _, fun h _ _ => h _⟩
theorem firstResp_none {v : Vec 5 Fq} : firstResp v = none ↔ ∀ k, InResponseWindow (v k) := by
  simp only [firstResp, List.find?_eq_none, List.mem_finRange, true_implies, decide_eq_true_eq, not_exists, not_not]
  exact ⟨fun h k => split_index k ▸ h _ _, fun h _ _ => h _⟩
theorem firstLow_some {v : Vec 6 Fq} {r : Fin 6} (h : firstLow v = some r) : ∃ k, ¬ InLowWindow (v (finProdFinEquiv (r, k))) := by
  simpa using List.find?_some h
theorem firstResp_some {v : Vec 5 Fq} {r : Fin 5} (h : firstResp v = some r) :
    ∃ k, ¬ InResponseWindow (v (finProdFinEquiv (r, k))) := by
  simpa using List.find?_some h
theorem low_congr {v w : Polys} (h : ∀ r, v (.inr r) = w (.inr r)) : v.low = w.low := funext fun _ => congrFun (h _) _
theorem resp_congr {v w : Polys} (h : ∀ r, v (.inl r) = w (.inl r)) : v.resp = w.resp := funext fun _ => congrFun (h _) _
theorem must_none {P : Prop} [Decidable P] {e : Abort} : (if P then none else some e) = none ↔ P := by
  split_ifs with h <;> simp [h]
theorem seen_pair_low (V : Values) (W : Party) (i : Item) {cl cl' : Claim} (h : On cl' respPolys) (τ : Tag) :
    (seen V W i ⟨univ, cl.val + cl'.val, τ⟩).low = (seen V W i cl).low :=
  low_congr fun r => by simp only [seen, Pi.add_apply, h.2 (.inr r) (by simp [respPolys]), add_zero]
theorem seen_pair_resp (V : Values) (W : Party) (i : Item) {cl cl' : Claim} (h : On cl lowPolys) (τ : Tag) :
    (seen V W i ⟨univ, cl.val + cl'.val, τ⟩).resp = (seen V W i cl').resp :=
  resp_congr fun r => by simp only [seen, Pi.add_apply, h.2 (.inl r) (by simp [lowPolys]), zero_add]
theorem ok_pair {P W : Party} {i : Item} {cl cl' : Claim} (h : On cl lowPolys) (h' : On cl' respPolys)
    (o : C.V.ok P W i cl) (o' : C.V.ok P W i cl') : C.V.ok P W i ⟨univ, cl.val + cl'.val, cl.tag + cl'.tag⟩ := by
  have e : (univ : Finset Sessions.Poly) = lowPolys ∪ respPolys := by decide
  have d : Disjoint lowPolys respPolys := by decide
  show cl.tag + cl'.tag = expectedTag _ _ _ _ univ _
  rw [e, expectedTag, Finset.sum_union d]
  refine congrArg₂ (· + ·) (o.trans ?_) (o'.trans ?_)
  · rw [h.1]
    exact expectedTag_congr fun r hr => by dsimp only; rw [Pi.add_apply, h'.2 r (Finset.disjoint_left.mp d hr), add_zero]
  · rw [h'.1]
    exact expectedTag_congr fun r hr => by dsimp only; rw [Pi.add_apply, h.2 r (Finset.disjoint_right.mp d hr), zero_add]
theorem mem_of_filter {es l : List Entry} {i : Item} (h : es.filter (·.i = i) = l) {e : Entry} (he : e ∈ l) : e ∈ es :=
  (List.mem_filter.mp (h ▸ he)).1
theorem find_unique {α : Type} {l : List α} {P : α → Bool} {x : α} (hx : x ∈ l) (hp : P x = true)
    (h : ∀ y ∈ l, P y = true → y = x) : l.find? P = some x := by
  cases hf : l.find? P with
  | none => exact absurd hp (List.find?_eq_none.mp hf x hx)
  | some y => rw [h y (List.mem_of_find?_eq_some hf) (List.find?_some hf)]

/-! ## The model takes a message that E₂ takes -/

theorem takes7 (T : C.Named) (G : C.Good N b) {es : List Entry} (h : Read7 C.items [] es)
    (ht : ∀ e ∈ es, C.L₂.tests e = none) {m : Claims} (hm : Alike m (claimsOf es))
    (ok : ∀ i, ∀ cl ∈ m i, C.V.ok C.S.E₁ C.S.E₂ i cl) : Takes7 H C.pk C.t C.V C.S m := by
  intro i hu
  rw [hm.opens] at hu
  rcases h.upTo (lays_of_valid G.valid.1) i with ⟨x, -⟩ | ⟨-, ⟨cl, r, hf, hc⟩ | ⟨cl, hf, hc⟩ | ⟨cl, cl', hf, hc, hc'⟩⟩
  · exact absurd hu x
  · obtain ⟨τ, hi⟩ := hm.some (claimsOf_single hf)
    have := ht _ (mem_of_filter hf (List.mem_singleton_self _))
    simp only [Setting.tests, Entry.claims, Option.or_none, must_none, seen_eq T, hc.1, Finset.mem_singleton, exists_eq_left] at this
    obtain ⟨k, hk⟩ := this
    refine ⟨_, hi, ok i _ hi, ?_⟩
    dsimp only
    rw [hc.1, if_neg (inr_ne r).1]
    exact .inl ⟨finProdFinEquiv (r, k), by rw [divNat_pair]; simp, by rw [low_apply]; exact hk⟩
  · obtain ⟨τ, hi⟩ := hm.some (claimsOf_single hf)
    have := ht _ (mem_of_filter hf (List.mem_singleton_self _))
    simp only [Setting.tests, Entry.claims, Option.or_none, must_none, seen_eq T, PassesLow, not_and_or, not_forall] at this
    refine ⟨_, hi, ok i _ hi, ?_⟩
    dsimp only
    rw [hc.1, if_neg low_ne_univ]
    exact this.imp (fun ⟨k, hk⟩ => ⟨k, by simp [lowPolys], hk⟩) fun x => ⟨Finset.Subset.refl _, x⟩
  · obtain ⟨τ, hi⟩ := hm.some (claimsOf_pair hf hc hc')
    have := ht _ (mem_of_filter hf (List.mem_cons_self ..))
    simp only [Setting.tests, Entry.claims, Option.or_none, must_none, seen_eq T] at this
    refine ⟨_, hi, ok i _ hi, ?_⟩
    dsimp only
    rw [if_pos rfl, seen_pair_low _ _ _ hc']
    exact this
theorem claims_ok (G : C.Good N b) {es : List Entry} (h : Read7 C.items [] es) (hh : ∀ e ∈ es, C.L₂.Holds e) :
    ∀ i, ∀ cl ∈ claimsOf es i, C.V.ok C.S.E₁ C.S.E₂ i cl := by
  have ok : ∀ e ∈ es, C.V.ok C.S.E₁ C.S.E₂ e.i e.claim := fun e he => by
    have := (holds_iff _ e).mp (hh e he)
    rwa [other_E₂ G.valid.1] at this
  intro i c hi
  rcases h.upTo (lays_of_valid G.valid.1) i with ⟨-, hf⟩ | ⟨-, ⟨cl, r, hf, hc⟩ | ⟨cl, hf, hc⟩ | ⟨cl, cl', hf, hc, hc'⟩⟩
  · rw [claimsOf_nil hf] at hi; cases hi
  · rw [claimsOf_single hf] at hi; cases hi; exact ok _ (mem_of_filter hf (List.mem_singleton_self _))
  · rw [claimsOf_single hf] at hi; cases hi; exact ok _ (mem_of_filter hf (List.mem_singleton_self _))
  · rw [claimsOf_pair hf hc hc'] at hi; cases hi
    exact ok_pair hc hc' (ok _ (mem_of_filter hf (List.mem_cons_self ..))) (ok ⟨i, cl', .none⟩ (mem_of_filter hf (by simp)))

/-! ## The reply -/

/-- The bytes and the facts that the relay writes for one nonce. -/
def piece8 (a : Rho × Mat) (t : Vec 6 Fq) (J : Party) (n : Named) (p : Passed) (m : Finals) (ν : Index) : Bytes :=
  let w := written a t J n p p.s.model.E₂ p.s.model.E₁
  match (p.s.listed.filter (·.1 = ν)).findSome? fun i => (m i).map (i, ·) with
  | none => [0]
  | some (i, cl, none) => ((List.finRange 5).find? (.inl · ∈ cl.ps)).elim [] fun r =>
      1 :: (le 4 i.2 ++ r.castLE (by norm_num) :: w i [.inl r] cl.val)
  | some (i, cl, some (u, k)) => 2 :: (le 4 i.2 ++ w i highs cl.val ++ bitPack 3 (fun j => (u j).val) ++
      bitPack 8 fun j => (k j + 126).toNat)
def told8 (es : List Entry) (m : Finals) (ν : Index) : List Told :=
  Setting.lowFacts es ν ++ if ∃ i : Item, i.1 = ν ∧ ∃ x ∈ m i, x.2 = none then [.high ν] else []
theorem bytes8_eq (m : Finals) :
    bytes8 C.a C.t C.J C.n C.p m = (C.items.map (·.1)).dedup.flatMap (piece8 C.a C.t C.J C.n C.p m) := rfl
theorem facts8_eq (es : List Entry) (m : Finals) : facts8 C.p es m = (C.items.map (·.1)).dedup.flatMap (told8 es m) := rfl
section Pieces
variable {V : Values} {S : Session} {m : Claims} {ν a : Index}
theorem send8_off {i : Item} (h : ¬ (UpTo S (Opens m) i ∧ Opens m i)) : send8 V S m i = none := if_neg h
theorem send8_other (hu : UpTo S (Opens m) (ν, a)) (ho : Opens m (ν, a)) {a' : Index} (h : a' ≠ a) :
    send8 V S m (ν, a') = none := send8_off fun x => h (upTo_unique x.1 x.2 hu ho)
theorem fails8_iff {i : Item} (ho : Opens m i) : Fails8 V S m i ↔ firstResp (resp8 V S m i) ≠ none := by
  obtain ⟨cl, hc, -⟩ := ho
  rw [Ne, firstResp_none, resp8, Fails8, hc]
  simp
theorem send8_fails {i : Item} (hu : UpTo S (Opens m) i) (ho : Opens m i) {r : Fin 5}
    (h : firstResp (resp8 V S m i) = some r) : send8 V S m i = some (claimOf V S.E₂ S.E₁ i {.inl r}, none) := by
  rw [send8, if_pos ⟨hu, ho⟩, if_pos ((fails8_iff ho).mpr (by simp [h])), h]; rfl
theorem send8_passes {i : Item} (hu : UpTo S (Opens m) i) (ho : Opens m i) (h : firstResp (resp8 V S m i) = none) :
    send8 V S m i = if LowerFailed S (Opens m) (Fails8 V S m) i.1 then
      some (claimOf V S.E₂ S.E₁ i respPolys, some (V.opens S.E₁ i)) else none := by
  rw [send8, if_pos ⟨hu, ho⟩, if_neg (mt (fails8_iff ho).mp (by simp [h]))]
end Pieces
section Piece
variable {m : Finals} {ν a : Index}
theorem piece8_none (h : ∀ a, m (ν, a) = none) : piece8 C.a C.t C.J C.n C.p m ν = [0] := by
  have : ((C.items.filter (·.1 = ν)).findSome? fun i => (m i).map (i, ·)) = none :=
    List.findSome?_eq_none_iff.mpr fun x hx => by
      have : x.1 = ν := by simpa using (List.mem_filter.mp hx).2
      rw [show x = (ν, x.2) from Prod.ext this rfl, h]; rfl
  unfold piece8; dsimp only; rw [this]
variable (T : C.Named) (G : C.Good N b) (hJ : C.S.E₂ ≠ C.J) (hi : (ν, a) ∈ C.items) (off : ∀ a', a' ≠ a → m (ν, a') = none)
include T G hJ hi off
theorem piece8_resp {r : Fin 5} (h : m (ν, a) = some (claimOf C.V C.S.E₂ C.S.E₁ (ν, a) {.inl r}, none)) :
    piece8 C.a C.t C.J C.n C.p m ν = 1 :: (le 4 a ++ r.castLE (by norm_num) :: C.L₂.shows (ν, a) [.inl r]) := by
  unfold piece8; dsimp only
  rw [(lays_of_valid G.valid.1).findSome hi _ fun a' ha => by rw [off a' ha]; rfl, h, Option.map_some]
  dsimp only
  rw [claimOf_ps, find_inl, Option.elim_some, written₂ T G hJ hi (List.nodup_singleton _) (by simp)]
theorem piece8_final (h : m (ν, a) = some (claimOf C.V C.S.E₂ C.S.E₁ (ν, a) respPolys, some (C.V.opens C.S.E₁ (ν, a)))) :
    piece8 C.a C.t C.J C.n C.p m ν = 2 :: (le 4 a ++ C.L₂.shows (ν, a) highs ++
      bitPack 3 (fun k => (dither (C.L₂.X ν C.S.E₁) k).val) ++ bitPack 8 fun k => ((C.L₂.P (ν, a) C.S.E₁).1 k).val) := by
  have e : (fun j => ((C.V.opens C.S.E₁ (ν, a)).2 j + 126).toNat) = fun k => ((C.L₂.P (ν, a) C.S.E₁).1 k).val :=
    funext fun j => by
      show ((((C.L₂.P (ν, a) C.S.E₁).1 j : ℕ) : ℤ) - 126 + 126).toNat = _
      omega
  unfold piece8; dsimp only
  rw [(lays_of_valid G.valid.1).findSome hi _ fun a' ha => by rw [off a' ha]; rfl, h, Option.map_some]
  show 2 :: (le 4 a ++ written _ _ _ _ _ _ _ _ highs _ ++ bitPack 3 _ ++
    bitPack 8 fun j => ((C.V.opens C.S.E₁ (ν, a)).2 j + 126).toNat) = _
  rw [e, written₂ T G hJ hi highs_nodup fun r => (mem_highs r).mp]
  rfl
end Piece
theorem failed_closed {S : Session} {items : List Item} {O F : Item → Prop} {ν : Index}
    (h : ∀ a, ¬ (UpTo S O (ν, a) ∧ O (ν, a))) : Failed S items O F ν ↔ (ν, 1023) ∈ items :=
  ⟨fun x => x.elim (fun ⟨a, h1, h2, _⟩ => absurd ⟨h1, h2⟩ (h a)) (·.2),
    fun x => .inr ⟨fun _ hl ho => let ⟨a, y⟩ := exists_upTo hl ho; h a y, x⟩⟩
theorem failed_open {S : Session} {items : List Item} {O F : Item → Prop} {ν a : Index} (hu : UpTo S O (ν, a))
    (ho : O (ν, a)) : Failed S items O F ν ↔ F (ν, a) :=
  ⟨fun x => x.elim (fun ⟨_, h1, h2, h3⟩ => upTo_unique h1 h2 hu ho ▸ h3) fun y => absurd ho (y.1 a hu.1),
    fun x => .inl ⟨a, hu, ho, x⟩⟩
theorem answer8_send8 (T : C.Named) (G : C.Good N b) (hJ : C.S.E₂ ≠ C.J) {es : List Entry} (h : Read7 C.items [] es)
    (l pre : List Index) (free : Bool) (e : pre ++ l = (C.items.map (·.1)).dedup)
    (hfree : free = true ↔ ∀ ν ∈ pre, Failed C.S C.items (Opens (claimsOf es)) (Fails8 C.V C.S (claimsOf es)) ν) :
    C.L₂.answer8 es l free = (l.flatMap (piece8 C.a C.t C.J C.n C.p (send8 C.V C.S (claimsOf es))),
      l.flatMap (told8 es (send8 C.V C.S (claimsOf es)))) := by
  have Y := lays_of_valid G.valid.1
  induction l generalizing pre free with
  | nil => rw [Setting.answer8_nil, List.flatMap_nil, List.flatMap_nil]
  | cons ν l ih =>
    have ih' := fun f => ih (pre ++ [ν]) f (by simpa using e)
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, ← hfree] at ih'
    have key : ∀ x ∈ es, x.claim.ps = respPolys → (UpTo C.S (Opens (claimsOf es)) x.i ∧ Opens (claimsOf es) x.i) ∧
        ∃ cl, es.filter (·.i = x.i) = [⟨x.i, cl, .pass⟩, ⟨x.i, x.claim, .none⟩] ∧ x.test = .none := fun x hx hp => by
      have hm : x ∈ es.filter (·.i = x.i) := List.mem_filter.mpr ⟨hx, by simp⟩
      rcases h.upTo Y x.i with ⟨-, hf⟩ | ⟨hu, ⟨cl, r, hf, hc⟩ | ⟨cl, hf, hc⟩ | ⟨cl, cl', hf, hc, hc'⟩⟩ <;> rw [hf] at hm
      · cases hm
      · rw [List.mem_singleton.mp hm, hc.1] at hp; exact absurd hp (inr_ne r).2.2
      · rw [List.mem_singleton.mp hm, hc.1] at hp; exact absurd hp low_ne_resp
      · rcases List.mem_pair.mp hm with hm | hm
        · rw [hm, hc.1] at hp; exact absurd hp low_ne_resp
        · exact ⟨⟨hu, _, claimsOf_pair hf hc hc', rfl⟩, cl, by rw [hf, hm], by rw [hm]⟩
    rw [List.flatMap_cons, List.flatMap_cons, told8]
    by_cases ho : ∃ a, UpTo C.S (Opens (claimsOf es)) (ν, a) ∧ Opens (claimsOf es) (ν, a)
    · obtain ⟨a, hu, ho⟩ := ho
      have hi := (Y.lists _).mp hu.1
      obtain ⟨cl, cl', hf, hc, hc'⟩ : ∃ cl cl', es.filter (·.i = (ν, a)) = [⟨(ν, a), cl, .pass⟩, ⟨(ν, a), cl', .none⟩] ∧
          On cl lowPolys ∧ On cl' respPolys := by
        obtain ⟨c, h1, h2⟩ := ho
        rcases h.upTo Y (ν, a) with ⟨x, -⟩ | ⟨-, ⟨cl, r, hf, hc⟩ | ⟨cl, hf, hc⟩ | ⟨cl, cl', hf, hc, hc'⟩⟩
        · exact absurd hu x
        · rw [claimsOf_single hf] at h1; cases h1; exact absurd (hc.1 ▸ h2) (inr_ne r).1
        · rw [claimsOf_single hf] at h1; cases h1; exact absurd (hc.1 ▸ h2) low_ne_univ
        · exact ⟨cl, cl', hf, hc, hc'⟩
      have hfind : (es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) = some ⟨(ν, a), cl', .none⟩ :=
        find_unique (mem_of_filter hf (by simp)) (by simp [hc'.1]) fun ⟨⟨ν', a'⟩, c, τ⟩ hy hp => by
          obtain ⟨rfl, hq⟩ : ν' = ν ∧ c.ps = respPolys := by simpa using hp
          obtain ⟨⟨h1, h2⟩, _, h3, h4⟩ := key _ hy hq
          obtain rfl := upTo_unique h1 h2 hu ho
          rw [hf] at h3
          cases h3; cases h4; rfl
      have hr : (Setting.firstOut InResponseWindow fun r => C.L₂.seen (ν, a) cl' (.inl r)) =
          firstResp (resp8 C.V C.S (claimsOf es) (ν, a)) := by
        rw [firstOut_resp, resp8, claimsOf_pair hf hc hc', Option.elim_some, seen_pair_resp _ _ _ hc, seen_eq T]
      have off := fun a' => send8_other (V := C.V) hu ho (a' := a')
      rw [failed_open hu ho, fails8_iff ho] at ih'
      cases hv : firstResp (resp8 C.V C.S (claimsOf es) (ν, a)) with
      | some r =>
        have hs := send8_fails hu ho hv
        rw [Setting.answer8_fails _ _ _ hfind (hr.trans hv), ih' free (by simp [hv]), piece8_resp T G hJ hi off hs,
          if_pos ⟨_, rfl, _, hs, rfl⟩, List.append_assoc]
        rfl
      | none =>
        have hs := send8_passes hu ho hv
        rw [Y.lower e, ← hfree] at hs
        have hn : ¬ ∃ i : Item, i.1 = ν ∧ ∃ x ∈ send8 C.V C.S (claimsOf es) i, x.2 = none := by
          rintro ⟨⟨_, a'⟩, rfl, x, hx, h0⟩
          by_cases ha : a' = a
          · rw [ha, hs] at hx
            split_ifs at hx <;> cases hx
            cases h0
          · rw [off a' ha] at hx; cases hx
        rw [Setting.answer8_passes _ _ _ hfind (hr.trans hv), ih' false (by simp [hv]), if_neg hn, List.append_nil]
        cases free
        · rw [piece8_none fun a' => by
            by_cases ha : a' = a
            · rw [ha, hs]; exact if_neg Bool.false_ne_true
            · exact off a' ha]
          rfl
        · rw [piece8_final T G hJ hi off (hs.trans (if_pos rfl)), if_pos rfl, other_eq, other_E₂ G.valid.1]
    · have hn := not_exists.mp ho
      have hfind : (es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) = none :=
        List.find?_eq_none.mpr fun ⟨⟨ν', a'⟩, c, τ⟩ hy hp => by
          obtain ⟨rfl, hq⟩ : ν' = ν ∧ c.ps = respPolys := by simpa using hp
          exact hn a' (key _ hy hq).1
      rw [failed_closed hn] at ih'
      rw [Setting.answer8_none _ _ _ hfind, items_eq, ih' _ (by simp), piece8_none fun a => send8_off (hn a), if_neg, List.append_nil]
      · rfl
      · rintro ⟨⟨_, a'⟩, rfl, x, hx, -⟩
        rw [send8_off (hn a')] at hx; cases hx

end Refine.Stateless.Code
