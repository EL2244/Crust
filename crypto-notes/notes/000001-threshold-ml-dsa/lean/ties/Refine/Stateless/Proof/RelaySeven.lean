import Refine.Stateless.Proof.RelayLists
import Refine.Stateless.Proof.RelayEqns
/-! # Step 7 of the relay -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf ctOf dither signature)
open Refine.Nunatak (H sigBytes bitsAt Accepts)
open nunatak_stateless (Abort)

variable {C : Ctx} {N : Notes} {b : Book}

/-! ## Claims and their readings -/

theorem lows_toFinset : lows.toFinset = lowPolys := by decide
theorem highs_toFinset : highs.toFinset = respPolys := by decide
theorem lows_nodup : lows.Nodup := by decide
theorem highs_nodup : highs.Nodup := by decide
theorem mem_lows (r : Sessions.Poly) : r ∈ lows ↔ r ∈ lowPolys := by rw [← lows_toFinset, List.mem_toFinset]
theorem mem_highs (r : Sessions.Poly) : r ∈ highs ↔ r ∈ respPolys := by rw [← highs_toFinset, List.mem_toFinset]
theorem low_ne_univ : lowPolys ≠ univ := by decide
theorem resp_ne_univ : respPolys ≠ univ := by decide
theorem low_union_resp : lowPolys ∪ (respPolys ∪ ∅) = univ := by decide
theorem inr_ne (r : Fin 6) : ({.inr r} : Finset Sessions.Poly) ≠ univ ∧ ({.inr r} : Finset Sessions.Poly) ≠ lowPolys ∧
    ({.inr r} : Finset Sessions.Poly) ≠ respPolys := by revert r; decide
theorem inl_ne (r : Fin 5) : ({.inl r} : Finset Sessions.Poly) ≠ respPolys := by revert r; decide
theorem low_ne_resp : lowPolys ≠ respPolys := by decide
theorem find_inr (r : Fin 6) : (List.finRange 6).find? (fun x => decide (.inr x ∈ ({.inr r} : Finset Sessions.Poly))) = some r := by
  revert r; decide
theorem find_inl (r : Fin 5) : (List.finRange 5).find? (fun x => decide (.inl x ∈ ({.inl r} : Finset Sessions.Poly))) = some r := by
  revert r; decide
theorem low_apply (v : Polys) (r : Fin 6) (k : Fin 256) : v.low (finProdFinEquiv (r, k)) = v (.inr r) k := by
  have h := finProdFinEquiv.symm_apply_apply (r, k)
  rw [Polys.low, show (finProdFinEquiv (r, k)).divNat = r from congrArg Prod.fst h,
    show (finProdFinEquiv (r, k)).modNat = k from congrArg Prod.snd h]
theorem resp_apply (v : Polys) (r : Fin 5) (k : Fin 256) : v.resp (finProdFinEquiv (r, k)) = v (.inl r) k := by
  have h := finProdFinEquiv.symm_apply_apply (r, k)
  rw [Polys.resp, show (finProdFinEquiv (r, k)).divNat = r from congrArg Prod.fst h,
    show (finProdFinEquiv (r, k)).modNat = k from congrArg Prod.snd h]
theorem firstOut_low (v : Polys) : Setting.firstOut InLowWindow (fun r => v (.inr r)) = firstLow v.low := by
  simp only [Setting.firstOut, firstLow, low_apply]
theorem firstOut_resp (v : Polys) : Setting.firstOut InResponseWindow (fun r => v (.inl r)) = firstResp v.resp := by
  simp only [Setting.firstOut, firstResp, resp_apply]

theorem entry_cases (i : Item) (ps : List Sessions.Poly) (test : Test) (x : Bytes) (rest : Bytes → Reading) :
    entry i ps test x rest = stop .Malformed ∨ ∃ cl y, cl.ps = ps.toFinset ∧ (∀ r, r ∉ ps → cl.val r = 0) ∧
      entry i ps test x rest = (⟨i, cl, test⟩ :: (rest y).1, (rest y).2) := by
  unfold entry
  cases h : readClaim ps x with
  | none => exact .inl rfl
  | some z => exact .inr ⟨z.1, z.2, (readClaim_some h).1, (readClaim_some h).2.1, rfl⟩
theorem filter_single {es : List Entry} (h : (es.map (·.i)).Nodup) {e : Entry} (he : e ∈ es) :
    es.filter (·.i = e.i) = [e] := by
  induction es with
  | nil => cases he
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp he with rfl | he
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr fun y hy => by
        simpa using fun e' => h.1 (List.mem_map.mpr ⟨y, hy, e'⟩)]
    · rw [List.filter_cons_of_neg (by simpa using fun e' => h.1 (List.mem_map.mpr ⟨e, he, e'.symm⟩)), ih h.2 he]
theorem claimsOf_single {es : List Entry} {i : Item} {e : Entry} (h : es.filter (·.i = i) = [e]) :
    claimsOf es i = some e.claim := by
  simp [claimsOf, h]
theorem refusal_none {L : Setting} {r : Reading} (h : L.refusal r = none) :
    r.2 = none ∧ ∀ e ∈ r.1, L.Holds e ∧ L.tests e = none := by
  simp only [Setting.refusal, Option.or_eq_none_iff, List.findSome?_eq_none_iff] at h
  refine ⟨h.2, fun e he => ?_⟩
  have := h.1 e he
  split_ifs at this with hh
  exact ⟨hh, this⟩
theorem claimOf_ps (V : Values) (P W : Party) (i : Item) (ps : Finset Sessions.Poly) : (claimOf V P W i ps).ps = ps := rfl
theorem ok_claimOf (P W : Party) (i : Item) (ps : Finset Sessions.Poly) : C.V.ok P W i (claimOf C.V P W i ps) :=
  expectedTag_congr fun _ hr => (if_pos hr).symm
theorem c_eq (W : Party) (i : Item) : (C.L W).c i = chal H C.pk C.V C.S i := rfl
theorem t_eq (W : Party) : (C.L W).t = C.t := rfl
theorem w1_eq (W : Party) : (C.L W).w1 = C.V.w1 := rfl
theorem items_eq (W : Party) : (C.L W).items = C.items := rfl
theorem other_eq (W : Party) : (C.L W).other = C.S.other W := rfl
theorem holds_iff (W : Party) (e : Entry) : (C.L W).Holds e ↔ C.V.ok (C.S.other W) W e.i e.claim :=
  Iff.rfl

/-! ## Step 6 as read -/

theorem read6_entries (l : List Item) (x : Bytes) :
    (∀ e ∈ (read6 l x).1, e.i ∈ l ∧ e.test = .none ∧ e.claim.ps = lowPolys) ∧
      ((read6 l x).2 = none → (read6 l x).1.map (·.i) = l) := by
  induction l generalizing x with
  | nil => simp [read6, close]
  | cons i l ih =>
    rw [read6]
    rcases entry_cases i lows .none x (read6 l) with h | ⟨cl, y, h1, -, h⟩ <;> rw [h]
    · simp [stop]
    · refine ⟨fun e he => ?_, fun h2 => by rw [List.map_cons, (ih y).2 h2]⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨List.mem_cons_self .., rfl, h1.trans lows_toFinset⟩
      · exact ⟨List.mem_cons_of_mem _ ((ih y).1 e he).1, ((ih y).1 e he).2⟩

/-! ## The reply of step 7 -/

/-- The message of step 6 that the model reads. -/
def sixOf (J : Party) (V : Values) (S : Session) (es : List Entry) : Claims := if S.E₂ = J then claimsOf es else send6 V S
/-- The bytes and the facts that the relay writes for one attempt. -/
def piece7 (a : Rho × Mat) (t : Vec 6 Fq) (J : Party) (n : Named) (p : Passed) (m : Claims) (i : Item) : Bytes :=
  (m i).elim [] fun cl =>
  let w := written a t J n p p.s.model.E₁ p.s.model.E₂ i
  if cl.ps = univ then 2 :: (w lows cl.val ++ w highs cl.val) else if cl.ps = lowPolys then 1 :: w lows cl.val else
    ((List.finRange 6).find? (.inr · ∈ cl.ps)).elim [] fun r => 0 :: r.castLE (by norm_num) :: w [.inr r] cl.val
def told7 (m : Claims) (i : Item) : List Told := (m i).elim [] fun cl => if cl.ps = univ then [] else failed i

theorem written₁ (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) {i : Item} (hi : i ∈ C.items)
    {ps : List Sessions.Poly} (hps : ps.Nodup) {qs : Finset Sessions.Poly} (hq : ∀ r ∈ ps, r ∈ qs) :
    written C.a C.t C.J C.n C.p C.S.E₁ C.S.E₂ i ps (claimOf C.V C.S.E₁ C.S.E₂ i qs).val = C.L₁.shows i ps := by
  have := written_eq T G h hi hps (claimOf C.V C.S.E₁ C.S.E₂ i qs).val fun r hr => by
    rw [other_E₁]; exact if_pos (hq r hr)
  rwa [other_E₁] at this
theorem written₂ (T : C.Named) (G : C.Good N b) (h : C.S.E₂ ≠ C.J) {i : Item} (hi : i ∈ C.items)
    {ps : List Sessions.Poly} (hps : ps.Nodup) {qs : Finset Sessions.Poly} (hq : ∀ r ∈ ps, r ∈ qs) :
    written C.a C.t C.J C.n C.p C.S.E₂ C.S.E₁ i ps (claimOf C.V C.S.E₂ C.S.E₁ i qs).val = C.L₂.shows i ps := by
  have := written_eq T G h hi hps (claimOf C.V C.S.E₂ C.S.E₁ i qs).val fun r hr => by
    rw [other_E₂ G.valid.1]; exact if_pos (hq r hr)
  rwa [other_E₂ G.valid.1] at this
theorem piece7_send7 (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (m : Claims) {i : Item}
    (hu : UpTo C.S (Pass7 H C.pk C.t C.V C.S m) i) : piece7 C.a C.t C.J C.n C.p (send7 H C.pk C.t C.V C.S m) i =
      if Pass7 H C.pk C.t C.V C.S m i then 2 :: (C.L₁.shows i lows ++ C.L₁.shows i highs) else
      (firstLow (low6 C.V C.S m i)).elim (1 :: C.L₁.shows i lows)
        fun r => 0 :: r.castLE (by norm_num) :: C.L₁.shows i [.inr r] := by
  have hi := (lists_iff G.valid.1).1 hu.1
  rw [piece7, send7, if_pos hu, Option.elim_some]
  dsimp only
  by_cases hq : Pass7 H C.pk C.t C.V C.S m i
  · rw [if_pos hq, if_pos hq, claimOf_ps, if_pos rfl, written₁ T G h hi lows_nodup (by simp),
      written₁ T G h hi highs_nodup (by simp)]
  · rw [if_neg hq, if_neg hq]
    cases firstLow (low6 C.V C.S m i) with
    | none =>
      rw [Option.elim_none, Option.elim_none, claimOf_ps, if_neg low_ne_univ, if_pos rfl, written₁ T G h hi lows_nodup fun r => (mem_lows r).mp]
    | some r =>
      rw [Option.elim_some, Option.elim_some, claimOf_ps, if_neg (inr_ne r).1, if_neg (inr_ne r).2.1, find_inr r,
        Option.elim_some, written₁ T G h hi (List.nodup_singleton _) (by simp)]
theorem told7_send7 (m : Claims) {i : Item} (hu : UpTo C.S (Pass7 H C.pk C.t C.V C.S m) i) :
    told7 (send7 H C.pk C.t C.V C.S m) i = if Pass7 H C.pk C.t C.V C.S m i then [] else failed i := by
  rw [told7, send7, if_pos hu, Option.elim_some]
  split_ifs with hq h1 h1
  · rfl
  · exact absurd rfl h1
  · cases hf : firstLow (low6 C.V C.S m i) <;> rw [hf] at h1
    · exact absurd h1 low_ne_univ
    · exact absurd h1 (inr_ne _).1
  · rfl
theorem answer7_send7 (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (m : Claims)
    (l : List Entry) (hlow : ∀ e ∈ l, low6 C.V C.S m e.i = (C.L₁.seen e.i e.claim).low) (pre opened : List Item)
    (e : pre ++ l.map (·.i) = C.items)
    (hop : ∀ ν, ν ∈ opened.map (·.1) ↔ ∃ j ∈ pre, j.1 = ν ∧ Pass7 H C.pk C.t C.V C.S m j)
    (hopen : ∀ i, i ∈ opened ↔ i ∈ pre ∧ UpTo C.S (Pass7 H C.pk C.t C.V C.S m) i ∧ Pass7 H C.pk C.t C.V C.S m i) :
    (C.L₁.answer7 l opened).1 = (l.map (·.i)).flatMap (piece7 C.a C.t C.J C.n C.p (send7 H C.pk C.t C.V C.S m)) ∧
    (C.L₁.answer7 l opened).2.1 = (l.map (·.i)).flatMap (told7 (send7 H C.pk C.t C.V C.S m)) ∧
    ∀ i, i ∈ (C.L₁.answer7 l opened).2.2 ↔ UpTo C.S (Pass7 H C.pk C.t C.V C.S m) i ∧ Pass7 H C.pk C.t C.V C.S m i := by
  have Y := lays_of_valid G.valid.1
  induction l generalizing pre opened with
  | nil =>
    rw [Setting.answer7_nil, List.map_nil, List.flatMap_nil, List.flatMap_nil]
    refine ⟨rfl, rfl, fun i => (hopen i).trans ⟨fun x => x.2, fun x => ⟨?_, x⟩⟩⟩
    rw [List.map_nil, List.append_nil] at e
    exact e ▸ (Y.lists i).mp x.1.1
  | cons x l ih =>
    have hu := Y.upTo (O := Pass7 H C.pk C.t C.V C.S m) e
    have ih' := fun o => ih (fun y hy => hlow y (List.mem_cons_of_mem _ hy)) (pre ++ [x.i]) o (by simpa using e)
    have hq : Pass7 H C.pk C.t C.V C.S m x.i ↔ PassesLow C.L₁.t (C.L₁.c x.i) (C.L₁.w1 x.i) (C.L₁.seen x.i x.claim).low := by
      rw [Pass7, hlow x (List.mem_cons_self ..), c_eq, t_eq, w1_eq]
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]
    by_cases ho : x.i.1 ∈ opened.map (·.1)
    · have hn : ¬ UpTo C.S (Pass7 H C.pk C.t C.V C.S m) x.i := fun hu' => by
        obtain ⟨j, hj, h1, h2⟩ := (hop _).mp ho; exact hu.mp hu' j hj h1 h2
      have := ih' opened (fun ν => (hop ν).trans ⟨fun ⟨j, hj, y⟩ => ⟨j, List.mem_append_left _ hj, y⟩, fun ⟨j, hj, y⟩ => by
          rcases List.mem_append.mp hj with hj | hj
          · exact ⟨j, hj, y⟩
          · rw [List.mem_singleton.mp hj] at y; exact (hop ν).mp (y.1 ▸ ho)⟩)
        fun i => (hopen i).trans ⟨fun y => ⟨List.mem_append_left _ y.1, y.2⟩, fun y => ⟨by
          rcases List.mem_append.mp y.1 with hj | hj
          · exact hj
          · rw [List.mem_singleton.mp hj] at y; exact absurd y.2.1 hn, y.2⟩⟩
      rw [Setting.answer7_skip _ _ ho, piece7, told7, send7, if_neg hn]
      exact this
    · have hu' : UpTo C.S (Pass7 H C.pk C.t C.V C.S m) x.i := hu.mpr fun j hj h1 h2 => ho ((hop _).mpr ⟨j, hj, h1, h2⟩)
      rw [piece7_send7 T G h m hu', told7_send7 m hu']
      by_cases hp : Pass7 H C.pk C.t C.V C.S m x.i
      · have := ih' (x.i :: opened) (fun ν => by
            simp only [List.map_cons, List.mem_cons, hop ν, List.mem_append, List.not_mem_nil, or_false]
            exact ⟨fun y => y.elim (fun y => ⟨_, .inr rfl, y.symm, hp⟩) fun ⟨j, hj, y⟩ => ⟨j, .inl hj, y⟩,
              fun ⟨j, hj, y⟩ => hj.elim (fun hj => .inr ⟨j, hj, y⟩) fun hj => .inl (hj ▸ y.1.symm)⟩)
          fun i => by
            simp only [List.mem_cons, hopen i, List.mem_append, List.not_mem_nil, or_false]
            exact ⟨fun y => y.elim (fun y => ⟨.inr y, y ▸ hu', y ▸ hp⟩) fun y => ⟨.inl y.1, y.2⟩,
              fun y => y.1.elim (fun z => .inr ⟨z, y.2⟩) .inl⟩
        rw [Setting.answer7_pass _ _ ho (hq.mp hp), if_pos hp, if_pos hp, ← this.1, ← this.2.1]
        exact ⟨rfl, rfl, this.2.2⟩
      · have := ih' opened (fun ν => (hop ν).trans ⟨fun ⟨j, hj, y⟩ => ⟨j, List.mem_append_left _ hj, y⟩, fun ⟨j, hj, y⟩ => by
            rcases List.mem_append.mp hj with hj | hj
            · exact ⟨j, hj, y⟩
            · rw [List.mem_singleton.mp hj] at y; exact absurd y.2 hp⟩)
          fun i => (hopen i).trans ⟨fun y => ⟨List.mem_append_left _ y.1, y.2⟩, fun y => ⟨by
            rcases List.mem_append.mp y.1 with hj | hj
            · exact hj
            · rw [List.mem_singleton.mp hj] at y; exact absurd y.2.2 hp, y.2⟩⟩
        rw [Setting.answer7_fail _ _ ho (mt hq.mpr hp), if_neg hp, if_neg hp, ← this.1, ← this.2.1, firstOut_low,
          hlow x (List.mem_cons_self ..)]
        exact ⟨rfl, rfl, this.2.2⟩

/-! ## The model's answers -/

/-- The book keeps its sessions, approved messages and cookies. -/
def Grows (b b' : Book) : Prop := b'.passed = b.passed ∧ b'.approved = b.approved ∧ b.cookies ⊆ b'.cookies
theorem Grows.refl (b : Book) : Grows b b := ⟨rfl, rfl, fun _ h => h⟩
theorem Grows.trans {b b' b'' : Book} (h : Grows b b') (h' : Grows b' b'') : Grows b b'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h.2.2.trans h'.2.2⟩
theorem grows_give (b : Book) (e : Party) (l : Dig) (fs : Set Fact) : Grows b (b.give e l fs) :=
  ⟨rfl, rfl, Set.subset_union_left⟩
theorem mem_give (b : Book) (e : Party) (l : Dig) {fs : Set Fact} {f : Fact} (h : f ∈ fs) :
    (e, l, f) ∈ (b.give e l fs).cookies := .inr ⟨rfl, rfl, h⟩
theorem good_grows {b' : Book} (G : C.Good N b) (h : Grows b b') : C.Good N b' := ⟨G.valid, h.1 ▸ G.passed, G.w1, G.g⟩
theorem sem_need_of {α : Type} {x : Run (Option α)} {y : Option α} {b' : Book} (e : Option Abort)
    (h : sem C.host x N b = pure ((.ok y, N), b')) :
    sem C.host (need e x) N b = pure ((y.elim (.error e) .ok, N), b') := by
  rw [sem_need, h, pure_bind]; cases y <;> rfl
theorem ask6 (G : C.Good N b) (h : C.S.E₂ ≠ C.J) (e : Option Abort) :
    sem C.host (need e (ask (.step6 C.S))) N b = pure ((.ok (send6 C.V C.S), N), b) :=
  sem_need_of (y := some _) e (by rw [sem_bookHost_ask, respond_step6, if_pos ⟨G.passed, h⟩]; rfl)
theorem ask7 (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (e : Option Abort) (es : List Entry)
    (ht : Takes6 C.V C.S (sixOf C.J C.V C.S es)) :
    sem C.host (need e (ask (.step7 C.S (claimsOf es)))) N b =
      pure ((.ok (send7 H C.pk C.t C.V C.S (sixOf C.J C.V C.S es)), N),
        b.give C.S.E₁ (label C.mu) (facts7 H C.pk C.t C.V C.S (sixOf C.J C.V C.S es))) :=
  sem_need_of (y := some _) e (by rw [sem_bookHost_ask, respond_step7]; dsimp only; rw [if_pos ⟨G.passed, h, ht⟩]; rfl)

theorem sem_passedAt {k : ℕ} (hk : N.passed[k]? = some C.p) (speaks : Session → Party) (h : speaks C.S ≠ C.J) :
    sem C.host (passedAt C.J k speaks) N b = pure ((.ok C.p, N), b) := by
  simp [passedAt, hk, h]

/-! ## Step 7 -/

/-- The message of step 6 that E₁ hears, and its reading. -/
abbrev Ctx.heard (C : Ctx) (m6 : Bytes) : Bytes := Code.heard C.a C.s C.J C.key C.F C.κ C.p m6
abbrev Ctx.read6 (C : Ctx) (m6 : Bytes) : Reading := Stateless.read6 C.items (C.heard m6)
abbrev Ctx.six (C : Ctx) (m6 : Bytes) : Claims := sixOf C.J C.V C.S (C.read6 m6).1
abbrev Ctx.seven (C : Ctx) (m6 : Bytes) : Claims := send7 H C.pk C.t C.V C.S (C.six m6)

theorem sem_heard6 (T : C.Named) (G : C.Good N b) (m6 : Bytes) :
    sem C.host (heard6 C.a C.t C.J C.n C.p m6) N b = pure ((.ok (C.heard m6), N), b) := by
  unfold heard6 Ctx.heard heard
  by_cases h : C.S.E₂ = C.J
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, sem_map, sem_bind_ok _ _ _ (ask6 G h none), sem_pure, bytes6_send6 T G h]
theorem claimOn_val (P W : Party) (i : Item) (ps : List Sessions.Poly) (τ : Tag) :
    (claimOn ps (C.V.part W i) τ).val = (claimOf C.V P W i ps.toFinset).val := by
  funext r; simp only [claimOn, claimOf, List.mem_toFinset]
theorem six_read (T : C.Named) (G : C.Good N b) (m6 : Bytes) (hr : C.L₁.refusal (C.read6 m6) = none) :
    (C.read6 m6).1.map (·.i) = C.items ∧ Takes6 C.V C.S (C.six m6) ∧
      ∀ e ∈ (C.read6 m6).1, low6 C.V C.S (C.six m6) e.i = (C.L₁.seen e.i e.claim).low := by
  obtain ⟨h2, hh⟩ := refusal_none hr
  have hm := (read6_entries _ _).2 h2
  have hn : ((C.read6 m6).1.map (·.i)).Nodup := hm ▸ listed_nodup G.valid.1
  refine ⟨hm, ?_⟩
  by_cases h : C.S.E₂ = C.J
  · have h6 : C.six m6 = claimsOf (C.read6 m6).1 := if_pos h
    rw [h6]
    refine ⟨fun i hi => ?_, fun e he => ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hm ▸ (lists_iff G.valid.1).1 hi : i ∈ (C.read6 m6).1.map (·.i))
      refine ⟨e.claim, claimsOf_single (filter_single hn he), ((read6_entries _ _).1 e he).2.2, ?_⟩
      have := (holds_iff _ e).mp (hh e he).1
      rwa [other_E₁] at this
    · rw [low6, claimsOf_single (filter_single hn he), Option.elim_some, seen_eq T]
  · have h6 : C.six m6 = send6 C.V C.S := if_neg h
    rw [h6]
    refine ⟨fun i hi => ⟨_, if_pos hi, rfl, ok_claimOf ..⟩, fun e he => ?_⟩
    have hi := ((read6_entries _ _).1 e he).1
    have hx : C.heard m6 = C.items.flatMap fun i => C.L₂.shows i lows := if_neg h
    simp only [Ctx.read6, hx, Setting.shows, read6_bytes] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    rw [low6, send6, if_pos ((lists_iff G.valid.1).2 hi), Option.elim_some, seen_eq T]
    dsimp only
    unfold seen
    rw [part_eq, other_eq, other_E₂ G.valid.1, claimOn_val C.S.E₂, lows_toFinset]
theorem judge6 (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (m6 : Bytes) :
    sem C.host (judge C.a C.t C.J C.n C.p C.S.E₁ (C.read6 m6) (fun _ => none) fun _ => pure ()) N b =
      pure ((match C.L₁.refusal (C.read6 m6) with | none => .ok () | some e => .error (some e), N), b) :=
  judge_plain G h (.inl rfl) _ _ (fun e he => ((read6_entries _ _).1 e he).1) fun e he _ => by
    have ht := ((read6_entries _ _).1 e he).2.1
    simp only [Setting.tests, Entry.claims, ht, ite_self, Option.or_none]
theorem seven_refused (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (m6 : Bytes) {e : Abort}
    (hr : C.L₁.refusal (C.read6 m6) = some e) :
    sem C.host (seven C.a C.t C.J C.n C.p m6) N b = pure ((.error (some e), N), b) := by
  unfold seven
  rw [sem_bind_ok _ _ _ (sem_heard6 T G m6)]
  exact sem_bind_error _ _ _ (by rw [judge6 G h, hr])
theorem seven_taken (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (m6 : Bytes)
    (hr : C.L₁.refusal (C.read6 m6) = none) :
    sem C.host (seven C.a C.t C.J C.n C.p m6) N b = pure ((.ok ((C.read6 m6).1, C.seven m6), N),
      b.give C.S.E₁ (label C.mu) (facts7 H C.pk C.t C.V C.S (C.six m6))) := by
  unfold seven
  rw [sem_bind_ok _ _ _ (sem_heard6 T G m6)]
  rw [sem_bind_ok (a := ()) (N₁ := N) (b₁ := b) _ _ _ (by rw [judge6 G h, hr]),
    sem_bind_ok _ _ _ (ask7 G h none _ (six_read T G m6 hr).2.1)]
  rfl
/-- Step 7 on bytes, in the terms of the model's reply. -/
theorem step7_taken (T : C.Named) (G : C.Good N b) (h : C.S.E₁ ≠ C.J) (m6 : Bytes)
    (hr : C.L₁.refusal (C.read6 m6) = none) : ∃ opened, C.L₁.step7 (C.heard m6) =
      .ok (bytes7 C.a C.t C.J C.n C.p (C.seven m6), C.items.flatMap (told7 (C.seven m6)), opened) ∧
      ∀ i, i ∈ opened ↔ UpTo C.S (Pass7 H C.pk C.t C.V C.S (C.six m6)) i ∧ Pass7 H C.pk C.t C.V C.S (C.six m6) i := by
  obtain ⟨hm, -, hl⟩ := six_read T G m6 hr
  obtain ⟨h1, h2, h3⟩ := answer7_send7 T G h (C.six m6) _ hl [] [] hm (by simp) (by simp)
  refine ⟨_, ?_, h3⟩
  rw [hm] at h1 h2
  have : C.L₁.step7 (C.heard m6) = .ok (C.L₁.answer7 (C.read6 m6).1 []) := by
    unfold Setting.step7; dsimp only; rw [items_eq, hr]; rfl
  rw [this]
  exact congrArg Except.ok (Prod.ext h1 (Prod.ext h2 rfl))
theorem step7_refused (m6 : Bytes) {e : Abort} (hr : C.L₁.refusal (C.read6 m6) = some e) :
    C.L₁.step7 (C.heard m6) = .error e := by
  unfold Setting.step7; dsimp only; rw [items_eq, hr]; rfl
theorem failed_fact {i : Item} {f : Told} (h : f ∈ failed i) :
    f.fact = .failedAttempt i ∨ (f.fact = .failedNonce i.1 ∧ (i.2 : ℕ) = 1023) := by
  unfold failed at h
  split_ifs at h with hl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl
    · exact .inl (by simp [Told.fact])
    · exact .inr ⟨by simp [Told.fact], hl⟩
  · exact .inl (by simp [h, Told.fact])
theorem told7_facts (m : Claims) {f : Told} (h : f ∈ C.items.flatMap (told7 (send7 H C.pk C.t C.V C.S m))) :
    f.fact ∈ facts7 H C.pk C.t C.V C.S m := by
  obtain ⟨i, -, hf⟩ := List.mem_flatMap.mp h
  by_cases hu : UpTo C.S (Pass7 H C.pk C.t C.V C.S m) i
  · rw [told7_send7 m hu] at hf
    split_ifs at hf with hp
    · cases hf
    · exact ⟨i, hu, hp, failed_fact hf⟩
  · rw [told7, send7, if_neg hu] at hf; cases hf

end Refine.Stateless.Code
